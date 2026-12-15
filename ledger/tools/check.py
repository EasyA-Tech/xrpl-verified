"""Offline replay for the pinned release with pre-installed tools. No server needed."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, sys, tarfile, tempfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
SRC=ROOT/'sources'
EV=ROOT/'evidence'
LEGACY=ROOT/'close-time'
MACHINE=ROOT/'machine'
PIN='fc46e966d221aea0b78d9d3088c5c0be4151b79f'
IMAGE='d3a122cb660ef9731f746f825f909aa009cd4a36f3cf3e92dda1c742e3bb5e9f'
DECISIONS='ff4c4d85962c52602782a7e69a52db6da215dfac5a646d86bb4deb06c6eb333d'
PAYMENT='f4de5144d5b473b833bf23f5500c50905f5615b5ab6a1c94d658a4c5fdb3516b'
TRANSACTOR='48c63b6183c9b30d14ca2884bcad1780886fe93fddb8640323fef10b969ba80a'
OPERATOR='69b7c365c4c9f32b28998eee416cb3bb803b518105246d456a9173312158f133'
RESET='53bd27d98f0374477fc59737d4be300889be7efaa260d372dd7ed8a495caaa43'
CHANNEL='98d0b05d13eb1405fe4fef7555df0979a6add34b45564948ca0c554edb459036'
LPS='d3f3a701d99afeee638963228562f4b5ff6e96ba'

INVARIANT='2c752ded1fe7962bcf998da4470846f74be211a898e9a861aa1479761f594f33'

VAULT='062a99a91b0313cea898bb9f77edd248beb76ff9f4d4a718e03e79a7c2fc3c0e'
FIELDS='51ec284639341dbae38b469de38c208b4182321ededfd07e217065787cf8b524'
GUARDS='8256f502ab00aab2e234348faa528f562e4e4bb0697426083e8d45b50fb9c255'

def require(ok,hint):
    if not ok:
        raise RuntimeError(hint)
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def run(*cmd,cwd=ROOT,**env):
    r=subprocess.run(cmd,cwd=cwd,env={**os.environ,**env},text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError(f'{cmd}: {r.stdout}')
    return r.stdout

def inputs(tmp,checkout):
    require(sha(SRC/'blobs.json')=='93a2ea1ee344eb0e6a020660a8f3f377c0f76eccddef79ca506603caa59d7641','manifest')
    require(sha(SRC/'date.h')=='bb1e68b8f17f900508e151844221050cbbdf33f39d160410c9bc8fbd6a612ae7','date.h')
    manifest=json.loads((SRC/'blobs.json').read_text())
    if checkout:
        check=run('git','-C',checkout,'rev-parse','HEAD').strip()
        require(check==PIN,'checkout must be pinned')
        tree=run('git','-C',checkout,'ls-tree','-r',PIN).splitlines()
        db={line.split('\t')[1]:line.split('\t')[0].split()[-1] for line in tree}
        require(all(db.get(k)==v for k,v in manifest.items()),'manifest vs release')
    base=tmp/'release'
    seen=set()
    with tarfile.open(SRC/'xrpl-3.5.0.tar.gz','r:gz') as f:
        for item in f:
            name=item.name
            require(item.isfile() and name in manifest and name not in seen and
                    not Path(name).is_absolute() and '..' not in Path(name).parts,name)
            seen.add(name)
            data=f.extractfile(item).read()
            checksum=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
            require(manifest[name]==checksum,name)
            path=base/name
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
    require(seen==set(manifest),'incomplete source')
    (tmp/'date').mkdir()
    shutil.copyfile(SRC/'date.h',tmp/'date/date.h')
    run(sys.executable,ROOT/'tools/catalog.py',base,tmp)
    require((tmp/'Catalog.lean').read_bytes()==(ROOT/'proofs/Catalog.lean').read_bytes(),'catalog claims')
    require((tmp/'Registry.lean').read_bytes()==(ROOT/'proofs/Registry.lean').read_bytes(),'template registry')
    for name in ('InnerTable.lean','MptTable.lean','SigningMask.lean'):
        require((tmp/name).read_bytes()==(ROOT/'proofs'/name).read_bytes(),name)
    require((tmp/'catalog.json').read_bytes()==(EV/'catalog.json').read_bytes(),'catalog fields')
    run(sys.executable,'-B',ROOT/'tools/amendment_table.py',tmp/'catalog.json',tmp/'AmendmentTable.lean')
    require((tmp/'AmendmentTable.lean').read_bytes()==(ROOT/'proofs/AmendmentTable.lean').read_bytes(),
            'amendment table regeneration')
    scan=run(sys.executable,'-B',ROOT/'tools/invariant_table.py',base,ROOT/'proofs/InvariantDispatch.lean')
    print(scan.strip(),flush=True)
    creation=run(sys.executable,'-B',ROOT/'tools/creation_table.py',base,ROOT/'proofs/InvariantCreation.lean')
    print(creation.strip(),flush=True)
    run(sys.executable,'-B',MACHINE/'immutable_table.py',base,tmp/'catalog.json',tmp/'FixedTable.lean')
    require((tmp/'FixedTable.lean').read_bytes()==(ROOT/'proofs/FixedTable.lean').read_bytes(),
            'immutable field table regeneration')
    for helper,params in [
            ('mpt_sources.py',[ROOT/'proofs/PrivilegeMasks.lean']),
            ('sponsor_sources.py',[]),
            ('domain_table.py',[ROOT/'proofs/InvariantDomain.lean']),
            ('transfer_table.py',[ROOT/'proofs'])]:
        print(run(sys.executable,'-B',ROOT/'tools'/helper,base,*params).strip(),flush=True)
    print('PASS source hashes and registry extraction',flush=True)
    return base

def check_templates(label,text):
    transcript=EV/'template-cases.txt'
    require(sha(transcript)=='7589c4a55c62b19d8a90024bb621e2493257cd733c479f5b2c0e9b9c119b773a','template case digest')
    require(text==transcript.read_text(),label+' template result or output order')
    lines=text.splitlines()
    counts={tag:sum(x.startswith(tag+' ') for x in lines) for tag in ('OK','MISSING','DISALLOWED','DEFAULT')}
    require(len(lines)==8276 and list(counts.values())==[4593,955,2680,48],'case inventory')
    return f'PASS {label} template cases: {len(lines)} across 118 formats {counts}\n'

def check_fees(label,text):
    transcript=EV/'fee-cases.txt'
    require(sha(transcript)=='de3b34946e66a2eafbf84b1827eb32c54a4a38653b29f9e3e422a4fbb4d74332',
            'fee case digest')
    require(text==transcript.read_text(),label+' fee assignment results')
    lines=text.splitlines()
    rejected=sum(row.endswith(' rejected') for row in lines)
    require(len(lines)==6916 and rejected==6705,'fee assignment case inventory')
    return f'PASS {label} fee settings cases: {len(lines)} total, {len(lines)-rejected} accepted, {rejected} rejected\n'

def query_group(lean,folder,kind,names):
    step=1600
    def part(i):
        chunk=names[i:i+step]
        imports=sorted({t.split('.')[1] for t in chunk})
        file=folder/(kind+str(i)+'.lean')
        cmd='#print axioms' if kind=='Audit' else '#check'
        file.write_text(''.join(f'import {m}\n' for m in imports)+
                        ''.join(f'{cmd} {t}\n' for t in chunk))
        return run(lean,'--trust=0','-DwarningAsError=true','--tstack=32768',
                   file.name,cwd=folder,LEAN_PATH=str(folder))
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        return ''.join(pool.map(part,range(0,len(names),step)))

def check_lean(tmp,logs):
    lean=os.environ.get('LEAN','lean')
    version=run(lean,'--version').strip()
    require('version 4.19.0,' in version,version)
    files=sorted((ROOT/'proofs').glob('*.lean'))
    modules={f.stem:f for f in files}
    require(set(modules)==set('AMMChecks AMMNumber AMMPool AMMRoot AMMTrace AccountCreation AccountDelete AccountFlags AccountJournal AccountSettings Accounting Activation AmendmentTable Amendments AmountWalk AmountWords Ancestry ApplyPayment ApplyPaymentClaim ApplyPaymentCleanup ApplyPaymentCreate ApplyPaymentDeposit ApplyPaymentDispatch ApplyPaymentDomain ApplyPaymentFlight ApplyPaymentNative ApplyPaymentPassed ApplyPaymentPrefix ApplyPaymentReserve ApplyPaymentRoute ApplyPaymentStored ApplyPaymentSweep ApplySteps Arithmetic Authorization Batch BatchAdmission BatchCosts BatchExecution BatchRoles Book BookBalance BookBalances BookBounds BookBuild BookChain BookChoice BookClose BookDemo BookExpiry BookFailure BookHistory BookIndex BookLinks BookMemory BookOrder BookOrdered BookPass BookPath BookPolicy BookPost BookProof BookRange BookRead BookReplay BookResult BookRun BookSequence BookSet BookSnapshot BookStep BookStepConsume BookStepFee BookStepGate BookStepLimits BookStepMarket BookStepStream BookStepTrace BookStepWalk BookSupply BookTip BookTipApply BookTipBatch BookTipBest BookTipHistory BookTipPage BookTipQueue BookTipRange BookTipWalk BookTrial BookTx BookWindow BridgeAllocate BridgeArrival BridgeAttest BridgeAuto BridgeBounds BridgeCommit BridgeCommitments BridgeCreateExamples BridgeCreateVotes BridgeCrossing BridgeFinalize BridgeIDs BridgeLock BridgeManual BridgeMessage BridgeOrigin BridgePath BridgePost BridgePosted BridgeQuorum BridgeReward BridgeSeries BridgeSetup BridgeShare BridgeSignature BridgeSigned BridgeSigners BridgeSource BridgeStep BridgeTraceExample BridgeTransfer BridgeWindow BridgeWitness BrokerAssets BrokerHistory BrokerJoint BrokerPolicy BrokerScale BrokerVisit Catalog ChannelAuthorization ChannelDispatch ChannelHistory ChannelLedger ChannelRules ChannelTime CheckLedger CheckRules CheckTrace ClaimLabels ClawAmount ClawRequest CloseVotes Closure Codec CommonClaim CommonFlight CommonStages Consensus CredAccess CredActions CredArray CredBook CredBounds CredBuild CredCases CredCleanup CredCount CredDispatch CredDomain CredDomainBook CredDomainDispatch CredDomainExamples CredDomainJournal CredDomainKeys CredDomainOwners CredDomainPolicy CredDomainRecord CredEncoding CredExample CredGrant CredKey CredOrigin CredProof CredRecord CredScenario CredStore CredTree CredVectors CredentialPayment CredentialPolicy Crossing CrossingAmounts CrossingCleanup CrossingDecision CrossingErase CrossingFrame CrossingMath CrossingPrice CrossingReplay CrossingRequest CrossingResidual CrossingRound CrossingSelect DID DIDLedger DecisionWidth Decoded DelegateAccess DelegateAccount DelegateArray DelegateBook DelegateCases DelegateCount DelegateDemo DelegateDirectory DelegateDispatch DelegateEncoding DelegateExample DelegateExamples DelegateFields DelegateFlow DelegateFormats DelegateGrant DelegateJoint DelegateKey DelegateMPT DelegateOrigin DelegateOwner DelegatePayment DelegatePolicy DelegateProof DelegateRecord DelegateRegistry DelegateReserve DelegateRights DelegateScenario DelegateSet DelegateTree DelegateTrust DelegateTypes DelegateUtils DelegateVectors DeleteDirectory DeleteEligibility DepositEntry DigestBridge DirectIou DirectIouBinary DirectIouBound DirectIouCache DirectIouErrors DirectIouExact DirectIouExample DirectIouParity DirectIouPath DirectIouPosting DirectIouQuality DirectIouQuote DirectIouRun DirectIouSend DirectIouStrand DirectPayments DirectoryAddress DirectoryBook DirectoryBookCheck DirectoryBuild DirectoryChain DirectoryCycle DirectoryExample DirectoryExamples DirectoryFrame DirectoryGrow DirectoryIndexes DirectoryLength DirectoryLinks DirectoryMember DirectoryOrder DirectoryOverlay DirectoryProof DirectoryRange DirectoryRecord DirectoryScan DirectoryShrink DirectorySlots DirectoryTyped DirectoryVectors DomainAdmission DomainCredentials EntryHistory EscrowCondition EscrowCount EscrowLedger EscrowRules EscrowTrace Establish Exchange FeeOnly FeeSettings FieldMask FieldPolicy FieldTerms Finality FixedTable FlightKey FlightValidity FlowAccounting FlowBudget FlowCap FlowCleanup FlowCleanupTrace FlowCleanupViews FlowEngine FlowExample FlowFinish FlowHistory FlowInterface FlowInterfaceBounds FlowInterfaceCrossing FlowInterfaceErase FlowInterfaceExample FlowInterfaceIntegral FlowInterfaceRoute FlowOutcome FlowPriority FlowRound FlowStrand FlowSums Footprint FormatCheck FreezeGroups FreezeLines FreezePolicy FreezeTransfers GateDispatch GranularPayment GuardBounds GuardCreation GuardEscrow GuardExample GuardLines GuardMachine GuardOffers GuardRoute GuardState GuardTerms GuardView History HistoryPayment Indexed InnerTable InvariantAMM InvariantAmounts InvariantBook InvariantBroker InvariantClaw InvariantCleanup InvariantCommit InvariantCreation InvariantDEX InvariantDispatch InvariantDomain InvariantEscrow InvariantExample InvariantFallback InvariantFold InvariantLoan InvariantMPTBalance InvariantProposal InvariantPseudo InvariantRouting InvariantRun InvariantSponsor InvariantTerms InvariantVault InvariantView InvariantWords IouAmount IouAmountAdjust IouAmountExact IouAmountExample IouAmountFit IouAmountGrow IouAmountLaw IouAmountOrder IouAmountProduct IouAmountRound IouAmountScale IouAmountSum JointJournal JointMPT JointMPTCases JournalChecks JournalLinks JournalSupply KeyManagement LedgerPayment LegacyMpt LegacyMptBalance LegacyMptBridge LegacyMptExample LegacyMptNumber LegacyMptNumberLaw LegacyMptOld LegacyMptPayment LegacyMptPolicy LegacyMptQuote LegacyMptResult LegacyMptSend LoadCharge LoanHistory LoanSchedule LoanValues LocalChecks LocalPayment MPTArithmetic MPTCases MPTCipher MPTCombined MPTConservation MPTFacts MPTHolders MPTIndex MPTIssuePolicy MPTIssueScan MPTPolicy MPTRows MPTSecretArithmetic MPTSecretFinite MPTSecretPolicy MPTSecretScan MPTTransfer MapKeys MapOrder MapSupport MapWalk Measured Memo Metadata MptCheck MptEndpoint MptEndpointAmount MptEndpointBalances MptEndpointBound MptEndpointCache MptEndpointCheck MptEndpointExample MptEndpointGuard MptEndpointLedger MptEndpointPath MptEndpointPolicy MptEndpointQuality MptEndpointRun MptEndpointStrand MptTable Mutation NFTChain NFTCounts NFTLayout NFTPage NFTSerial NativeErase NativeExample NativeMix NativeMoves NativeResult NativeSupply NativeWire Nested ObjectOrder OfferAccept OfferAdditional OfferAdmission OfferAmount OfferAuth OfferBook OfferBookKey OfferBookView OfferBuild OfferCall OfferCancel OfferCancelGate OfferCancelSample OfferCancelState OfferCanonical OfferChain OfferCodec OfferCreate OfferDecision OfferDemo OfferDetach OfferDispatch OfferDomain OfferEdit OfferExample OfferFIFO OfferFee OfferFreeze OfferFunds OfferHistory OfferIndex OfferPages OfferPricing OfferProof OfferQuality OfferRate OfferRecord OfferRelease OfferReleaseJournal OfferResult OfferRollback OfferState OfferStore OfferTick OfferTrace OfferTrade OfferVectors OfferView OfferWitness OracleApply OracleBytes OracleCheck OracleCounters OracleDispatch OracleExample OracleExec OracleHistory OracleKey OracleLedger OracleOrigin OraclePacket OracleRecord OracleReserve OracleRow OracleSeries OracleStore OracleVectors OracleWidths OracleWire Ordered Ordering PathBits PathCompare PathExamples PathField PathProof PathRoute PathScan PathSet PathSplit PauseRule PayArchive PayBasic PayBlock PayCache PayCertificate PayCharge PayChecks PayClose PayCommit PayDispatch PayEffects PayEncoding PayEvidence PayExecute PayExtras PayFootprint PayGuards PayHistory PayInput PayJournal PayLedger PayMaintenance PayMetadata PayOps PayOrderRows PayOrdering PayPath PayPathSeq PayProof PayRead PayReceipt PayResult PayRows PaySchedule PaySequence PaySigned PaySignedFast PayStage PayStop PaySupply PayUniverse PayWindow PayWindows PaymentAdmission PaymentApply PaymentBranch PaymentChoice PaymentClaim PaymentDecision PaymentDelivery PaymentDisposition PaymentFlow PaymentInput PaymentMinimum PaymentPacket PaymentResult PaymentRouteCase PaymentSettlement PaymentTerms PaymentToken PaymentWireCase PaymentWord PhaseProgress Pipeline PipelineWitness PollWindow PositiveScan PreflightRange PrivilegeMasks Progress ProposalAdmission ProposalApply ProposalArrays ProposalAuthority ProposalBalance ProposalBook ProposalCancel ProposalCreate ProposalExample ProposalHelpers ProposalJournal ProposalPayload ProposalPayment ProposalPolicy ProposalProof ProposalSpend ProposalStream ProposalTrace ProtocolExact ProtocolExecution ProtocolHistory ProtocolIff ProtocolInputs ProtocolSupply ProtocolVault ProtocolView Reachable ReachableForward ReachableMix ReachablePrior ReachableReverse Record Registry ResetSafety RippleCalculate RippleTerms RootAgreement RootBuilder RootCodec RootEffects RootExample RootLog RootMachine RootReplay RootSeal RootTotals RootUndo RootVector RootView Roster RoundStall RouteBuild RouteCaps RouteCases RouteChain RouteDirect RouteFactory RouteMade RouteOrder RoutePermissions RouteResult RouteSample RouteSeen RouteSelect RouteShape RouteSlots RouteStamp Routing SHAHalf SHAMap Sandbox SandboxBalance SandboxCases SandboxHook SandboxMerge SandboxOwners SandboxRecord SandboxTrace SandboxXrp Seal SealWitness Series Settlement Shapes SharedLedger SharedOwners SignatureEncoding SignedClose SignedFields SignerPolicy Signing SigningMask SkipClose SkipCodec SkipEntry SponsorArithmetic SponsorCases StateCell StateExample StateJournal StatePush StateTable StepBounds StepBudget StepCache StepComplete StepDrive StepJoint StepLedger StepNear StepNearBinary StepNearCache StepNearGrid StepPass StepPolicy StepPolicyCheck StepPolicyCompose StepPolicyFees StepPolicyHistory StepPolicyLink StepPolicyQuality StepPolicyTip StepPolicyTransfer StepProof StepRoute StepSample StepTotal StoredPayment StoredPolicy Strand StrandBook StrandBound StrandExample StrandForward StrandInvariant StrandPath StrandResult StrandReverse StrandSelect StrandSelectCurve StrandSelectExact StrandSelectFold StrandSelectFunds StrandSelectLimit StrandSelectPrice StrandSelectPrior StrandSelectPriority StrandSelectQuality StrandTrace Stream StreamBudget StreamCleanup StreamDomain StreamDust StreamFilter StreamFunds StreamSelection StreamTip Template TicketBook TicketCreate TicketFee TipAccess TipExample TokenProjection TreeInsert TreeUpdate TxMap ValidatedClose Validation VaultAction VaultBalance VaultData VaultDelta VaultFeeWords VaultFlow VaultJournal VaultMath VaultPhase VaultTerms VaultTotals VaultTrade VaultWords Wire XrpEndpoint XrpEndpointBound XrpEndpointExample XrpEndpointHistory XrpEndpointHook XrpEndpointLiquid XrpEndpointPath XrpEndpointQuality XrpEndpointSend XrpEndpointStrand'.split()),'module list changed')
    folder=tmp/'lean'
    folder.mkdir()
    env={'LEAN_PATH':str(folder)}
    names={}
    def compile_module(name):
        text=modules[name].read_text()
        require(not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|ofReduceBool)\b',text),name)
        theorems=re.findall(r"^(?:@\[simp\] )?theorem ([\w']+)",text,re.M)
        require(theorems and len(theorems)==len(set(theorems)),name)
        names[name]=['XRPL.'+name+'.'+t for t in theorems]
        run(lean,'--trust=0','-DwarningAsError=true','-o',folder/(name+'.olean'),name+'.lean',
            cwd=ROOT/'proofs',**env)
    pending=set(modules)
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        while pending:
            group=sorted(m for m in pending if not
                (set(re.findall(r'^import (\w+)',modules[m].read_text(),re.M)) & pending))
            require(group,'cyclic imports')
            list(pool.map(compile_module,group))
            pending.difference_update(group)
    all_names=[t for m in modules for t in names[m]]
    log=query_group(lean,folder,'Audit',all_names)
    report={}
    for line in log.splitlines():
        match=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*?)\])",line)
        require(match,line)
        name,deps=match.groups()
        deps=[] if not deps else deps.split(', ')
        require(set(deps)<={'propext','Quot.sound','Classical.choice'},line)
        require(name not in report,name)
        report[name]=deps
    require(sorted(report)==sorted(all_names),'axiom audit coverage')
    logs['statements.txt']=query_group(lean,folder,'Statements',all_names)
    require(len(report)==10535,'theorem count changed')
    inventory=folder/'theorems.txt'
    inventory.write_text(''.join(n+'\n' for n in all_names))
    kernel=run(lean,'--trust=0','-DwarningAsError=true','--run',ROOT/'tools/KernelReplay.lean',
               inventory,*sorted(modules),cwd=folder,**env)
    require(kernel==(EV/'kernel.log').read_text(),'kernel replay counts')
    logs['kernel.log']=kernel
    print('PASS '+kernel.strip(),flush=True)
    result=dict(lean='4.19.0',trust=0,named_theorems=len(report),
                modules={m:len(names[m]) for m in modules},dependencies=report)
    fixture=run(lean,'--trust=0','-DwarningAsError=true','Fixture.lean',cwd=ROOT/'tools/codec',**env)
    require(fixture==(EV/'fixture-bytes.txt').read_text(),'fixture output changed')
    arrays=json.loads('['+re.sub(r'\]\s*\[','],[',fixture.strip())+']')
    require(list(map(len,arrays))==[171,109,291,151] and
            all(type(x)==int and 0<=x<256 for a in arrays for x in a),'fixture bytes')
    print('PASS Lean fixture export, four byte strings',flush=True)
    account=run(lean,'--trust=0','-DwarningAsError=true','AccountFixture.lean',
                cwd=ROOT/'tools/codec',**env)
    require(account==(EV/'account-bytes.txt').read_text(),'account fixture output changed')
    exported=tmp/'account-bytes.txt'
    exported.write_text(account)
    print(run(sys.executable,'-B',ROOT/'tools/codec/check_account.py',exported).strip(),flush=True)
    print('PASS Lean account fixture export, 47 byte strings',flush=True)
    payment=run(lean,'--trust=0','-DwarningAsError=true','PayFixture.lean',
                cwd=ROOT/'tools/codec',**env)
    require(payment=='PASS PayExecute 3 paid 1 fee-only 1 history fee-only 10 rejected\n',
            'signed transaction execution')
    print(payment.strip(),flush=True)
    histories=run(lean,'--trust=0','-DwarningAsError=true','PaySignedFixture.lean',
                  cwd=ROOT/'tools/codec',**env)
    require(histories=='PASS PaySigned 3 traces 6 children 3 paid 3 fee-only 8 rejected\n',
            'signed payment histories')
    print(histories.strip(),flush=True)
    batches=run(lean,'--trust=0','-DwarningAsError=true','BookFixture.lean',
                cwd=ROOT/'tools/codec',**env)
    require(batches=='PASS proposed payments, ordered metadata, history boundary, fees and rejection\n',
            'multi-payment children')
    print(batches.strip(),flush=True)
    book=run(lean,'--trust=0','-DwarningAsError=true','BookExport.lean',
             cwd=ROOT/'tools/codec',**env)
    require(book==(EV/'book-bytes.txt').read_text(),'two-payment ledger changed')
    require([len(bytes.fromhex(s)) for s in book.splitlines()]==
            [171,32,171,32,32,122,32,291,465,286,460,87,87,38,8178,32,32,122,32],
            'payment set buffer lengths')
    print('PASS two-payment ledger export, 19 byte strings',flush=True)
    messages=run(lean,'--trust=0','-DwarningAsError=true','BridgeExport.lean',
                 cwd=ROOT/'tools/codec',**env)
    require(messages==(EV/'bridge-bytes.txt').read_text(),'bridge witness messages changed')
    require([len(bytes.fromhex(s)) for s in messages.splitlines()]==[153,32,175,32,185,32]*2,
            'bridge witness message and digest lengths')
    print('PASS six bridge messages and six digests',flush=True)
    oracle=run(lean,'--trust=0','-DwarningAsError=true','OracleExport.lean',
               cwd=ROOT/'tools/codec',**env)
    require(oracle==(EV/'oracle-bytes.txt').read_text(),'oracle examples changed')
    require([len(bytes.fromhex(s)) for s in oracle.splitlines()]==[278, 271, 334, 272, 146, 84, 26, 32, 32, 32],
            'oracle packet, row, signing message and digest lengths')
    print('PASS two oracle rows, two packets, two signing messages, one keylet and three digests',flush=True)
    cred=run(lean,'--trust=0','-DwarningAsError=true','CredExport.lean',
               cwd=ROOT/'tools/codec',**env)
    require(cred==(EV/'cred-bytes.txt').read_text(),'cred examples changed')
    require([len(bytes.fromhex(s)) for s in cred.splitlines()]==[127, 150, 105, 145, 139, 45, 26, 23, 32, 32, 32],
            'cred packet, row, signing message and digest lengths')
    print('PASS five credential and domain records, three preimages and three digests',flush=True)
    delegate=run(lean,'--trust=0','-DwarningAsError=true','DelegateExport.lean',
               cwd=ROOT/'tools/codec',**env)
    require(delegate==(EV/'delegate-bytes.txt').read_text(),'delegate examples changed')
    require([len(bytes.fromhex(s)) for s in delegate.splitlines()]==[135, 127, 110, 214, 42, 42, 42, 32, 32, 32],
            'delegate packet, row, signing message and digest lengths')
    print('PASS four Delegate rows, three preimages and three digests',flush=True)
    offer=run(lean,'--trust=0','-DwarningAsError=true','OfferExport.lean',
               cwd=ROOT/'tools/codec',**env)
    require(offer==(EV/'offer-bytes.txt').read_text(),'offer examples changed')
    require([len(bytes.fromhex(s)) for s in offer.splitlines()]==[26, 32, 270, 26, 32, 22, 32, 32, 114, 32, 32, 32, 32, 82, 32, 32, 32, 32, 208, 26, 32, 22, 32, 32, 67, 32, 32, 32, 32, 231, 26, 32, 22, 32, 42, 32, 67, 32, 32, 32, 42, 32, 193, 26, 32, 22, 32, 42, 32, 51, 32, 32, 32, 42, 32],
            'offer record, preimage and key lengths')
    print('PASS four Offer rows, book and page identifiers, 55 buffers',flush=True)
    directory=run(lean,'--trust=0','-DwarningAsError=true','DirectoryExport.lean',
               cwd=ROOT/'tools/codec',**env)
    require(directory==(EV/'directory-bytes.txt').read_text(),'directory examples changed')
    require([len(bytes.fromhex(s)) for s in directory.splitlines()]==[32, 35, 98, 32, 35, 207, 32, 35, 173, 32, 35, 155, 32, 35, 164, 32, 35, 146, 32, 35, 177, 32, 3, 66, 32, 195, 258, 32, 228, 291, 32, 1028, 1091, 109, 32, 32, 32, 32, 1],
            'directory record, preimage and key lengths')
    print('PASS 12 DirectoryNode rows, page addresses and indexes, 39 buffers',flush=True)
    intervals=run(lean,'--trust=0','-DwarningAsError=true','BookBoundsExport.lean',
                  cwd=ROOT/'tools/codec',**env)
    require(intervals==(EV/'intervals.txt').read_text() and intervals.strip()=='true',
            'hybrid book interval checks changed')
    first,other,owner,offerid=[int(z,16) for z in directory.splitlines()[-5:-1]]
    for key in (first,other):
        base=(key>>64)<<64
        end=(base+2**64)%2**256
        found=[j for j in (first,other,owner,offerid) if base<j<end]
        require(found==[key] and key-base==79*2**56+10**15,'hybrid book range')
    print('PASS both hybrid intervals and selected price',flush=True)
    history=run(lean,'--trust=0','-DwarningAsError=true','SkipFixture.lean',
                cwd=ROOT/'tools/codec',**env)
    require(history==(EV/'skip-bytes.txt').read_text(),'skip-list examples changed')
    sizes=[len(bytes.fromhex(s)) for s in history.splitlines()]
    require(sizes==[32,32,3154,32,122,32,87,87,291,465,3186,32,32,32,122,32,
                    32,32,8178,32,122,32,87,87,291,465,8210,49,32,32,32,122,32,
                    32,32,8210,49,32,122,32,87,87,291,465,8210,49,32,32,32,122,32],
            'skip-list buffer lengths')
    print('PASS Lean ledger history export, 51 byte strings',flush=True)
    cases=run(lean,'--trust=0','-DwarningAsError=true','TemplateFixture.lean',cwd=ROOT/'tools',**env)
    print(check_templates('Lean',cases).strip(),flush=True)
    decoded=run(lean,'--trust=0','-DwarningAsError=true','DecodedFixture.lean',cwd=ROOT/'tools',**env)
    require(decoded==('formats 86 required 591 arrays 4 objects 1\nmissing 591 duplicates 591\n'
                      'payment order tag mpt mask signers OK\nmemo depth 10 11 duplicates OK\n'
                      'local 83 pseudo 3 length account paths memos batch OK\n'),
            'decoded fixtures changed: '+decoded)
    print('PASS decoded transaction structure, signing field and depth cases',flush=True)
    run(lean,'--trust=0','-DwarningAsError=true','AmendmentFixture.lean',cwd=ROOT/'tools',**env)
    print('PASS 113 amendment identifiers against Lean SHA implementation',flush=True)
    fees=run(lean,'--trust=0','-DwarningAsError=true','FeeFixture.lean',cwd=ROOT/'tools',**env)
    print(check_fees('Lean',fees).strip(),flush=True)
    transcript=EV/'preflight-cases.txt'
    require(sha(transcript)=='7d84bcec7557f82a4fd79781030a5629ebbc1b7a6348c19b4a1138dc203aa4fd',
            'preflight case digest')
    flight=run(lean,'--trust=0','-DwarningAsError=true','FlightFixture.lean',cwd=ROOT/'tools',**env)
    require(flight==transcript.read_text() and len(flight.splitlines())==21858,'preflight transcript')
    print('PASS Lean preflight cases: 21858',flush=True)
    enc=EV/'encoding-cases.txt'
    require(sha(enc)=='444f4535231bed6866f887de63ed6724c8d5a2b399cc5901ef2d28d14aa0052b',
            'encoding case digest')
    values=run(lean,'--trust=0','-DwarningAsError=true','EncodingFixture.lean',cwd=ROOT/'tools',**env)
    require(values==enc.read_text() and len(values.splitlines())==806,'public encoding transcript')
    print('PASS Lean public encoding cases: 806',flush=True)
    for label,fixture,rows,digest in [
        ('batch','BatchFixture.lean',40681,'14387bfc0a4e697014c6ab85b3bca31416638bd690d177bcfbe279462340b435'),
        ('did','DIDFixture.lean',4881,'af5a2b526cbf7dcc0ae0a498b3af30fb06bdfdbd4f448af6c0009015da0da442')]:
        path=EV/(label+'-cases.txt')
        require(sha(path)==digest,label+' cases digest')
        text=run(lean,'--trust=0','-DwarningAsError=true',fixture,cwd=ROOT/'tools',**env)
        require(text==path.read_text() and len(text.splitlines())==rows,label+' transcript')
        print('PASS Lean',label,'cases',rows,flush=True)
    path=EV/'pause-cases.txt'
    require(sha(path)=='7b750b31d5b4c0c27120dc2319b7b597c58b5934042153d5601454a86585ad83','pause digest')
    pause=run(lean,'--trust=0','-DwarningAsError=true','--run','PauseFixture.lean',path,
              cwd=ROOT/'tools',**env)
    require(pause==path.read_text() and len(pause.splitlines())==5208,'pause results')
    print('PASS Lean 5208 pause inputs with two evaluation orders',flush=True)
    transcript=EV/'amm-cases.txt'
    require(sha(transcript)=='3cfcc8e370b344964f1fdd2de08301596149e0a011d4bbbaff57a9f681edbe11','AMM digest')
    amm=run(lean,'--trust=0','-DwarningAsError=true','AMMFixture.lean',cwd=ROOT/'tools',**env)
    require(amm==transcript.read_text() and len(amm.splitlines())==22176,'AMM fixture')
    print('PASS Lean AMM cases, 22176',flush=True)
    print('PASS Lean',len(report),'named theorems and all dependency checks',flush=True)
    return result

def check_native(tmp,base):
    run(sys.executable,ROOT/'tools/bridge.py',base,tmp)
    text=''
    for name,source in [('codec',tmp/'codec.cpp'),('quorum',ROOT/'quorum_check.cpp')]:
        run('c++','-std=c++23','-O2','-fno-fast-math',source,'-o',tmp/name)
        text+=run(tmp/name)
    cases=run(sys.executable,'-B',ROOT/'tools/template_native.py',base,tmp/'catalog.json',tmp)
    text+=check_templates('C++',cases)
    fees=run(sys.executable,'-B',ROOT/'tools/fee_native.py',base,tmp)
    text+=check_fees('C++',fees)
    text+=run(sys.executable,'-B',ROOT/'tools/flight_native.py',base,tmp,EV/'preflight-cases.txt')
    text+=run(sys.executable,'-B',ROOT/'tools/encoding_native.py',base,tmp,EV/'encoding-cases.txt')
    for label in ['batch','did']:
        text+=run(sys.executable,'-B',ROOT/'tools'/(label+'_native.py'),base,tmp,EV/(label+'-cases.txt'))
    text+=run(sys.executable,'-B',ROOT/'tools/phase_native.py',base,tmp,EV/'pause-cases.txt')
    text+=run(sys.executable,'-B',ROOT/'tools/amm_native.py',base,tmp/'amm',EV/'amm-cases.txt')
    print(text.strip(),flush=True)
    return text

def check_smt(tmp,base):
    def compare(folder,answers):
        expected=EV/folder.name
        require((folder/'results.json').read_bytes()==(expected/'results.json').read_bytes(),
                folder.name+' summary changed')
        for loc in [folder,expected]:
            require({f.stem for f in loc.glob('*.smt2')}==set(answers),str(loc)+' queries')
        for key,status in answers.items():
            f=folder/(key+'.smt2')
            require(f.read_bytes()==(expected/f.name).read_bytes(),'query changed '+str(f))
            require(run('z3','-T:60',f).strip()==status,f)
    run(sys.executable,'-B',MACHINE/'payment_terms.py',tmp/'PaymentTerms.lean')
    require((tmp/'PaymentTerms.lean').read_bytes()==(ROOT/'proofs/PaymentTerms.lean').read_bytes(),
            'Payment SMT terms in Lean')
    print('PASS payment formula regeneration, 11 wrappers',flush=True)
    run(sys.executable,'-B',MACHINE/'invariant_terms.py',tmp/'InvariantTerms.lean')
    require((tmp/'InvariantTerms.lean').read_bytes()==(ROOT/'proofs/InvariantTerms.lean').read_bytes(),
            'invariant SMT terms in Lean')
    print('PASS invariant formula regeneration, 5 wrappers',flush=True)
    run(sys.executable,'-B',MACHINE/'guard_terms.py',tmp/'GuardTerms.lean')
    require((tmp/'GuardTerms.lean').read_bytes()==(ROOT/'proofs/GuardTerms.lean').read_bytes(),
            'ledger guard SMT terms in Lean')
    print('PASS ledger guard formula regeneration, 6 wrappers',flush=True)
    run(sys.executable,'-B',MACHINE/'field_terms.py',tmp/'FieldTerms.lean')
    require((tmp/'FieldTerms.lean').read_bytes()==(ROOT/'proofs/FieldTerms.lean').read_bytes(),
            'field SMT terms in Lean')
    print('PASS field formula regeneration, 4 wrappers',flush=True)
    run(sys.executable,'-B',MACHINE/'vault_terms.py',tmp/'VaultTerms.lean')
    require((tmp/'VaultTerms.lean').read_bytes()==(ROOT/'proofs/VaultTerms.lean').read_bytes(),
            'vault SMT terms in Lean')
    print('PASS vault formula regeneration, 6 wrappers',flush=True)
    rv=tmp/'rv'
    result=''
    for tag,digest,count,controls in [
            ('entry',IMAGE,19,3),('decisions',DECISIONS,3,0),
            ('payment',PAYMENT,11,3),('transactor',TRANSACTOR,21,1),
            ('operator_apply',OPERATOR,6,1),('reset',RESET,16,3),('channel',CHANNEL,6,2),
            ('invariant',INVARIANT,5,2),('guards',GUARDS,6,2),('fields',FIELDS,4,2),('vault',VAULT,6,2)]:
        exe=tag+'.elf'
        require(sha(MACHINE/exe)==digest,exe+' hash')
        if tag=='entry':
            run('sh',MACHINE/'build.sh',base,tmp,rv,ZIG_GLOBAL_CACHE_DIR=str(tmp/'zig'))
            script='verify.py'
            folder=tmp/'smt'
        else:
            run(sys.executable,'-B',MACHINE/(tag+'.py'),base,rv,ZIG_GLOBAL_CACHE_DIR=str(tmp/'zig'))
            script='check_'+tag+'.py'
            folder=tmp/tag
        require(sha(rv/exe)==digest,exe+' build changed')
        result+=run(sys.executable,'-B',MACHINE/script,rv/exe,folder)
        report=json.loads((folder/'results.json').read_text())
        require(report['elf_sha256']==digest and len(report['functions'])==count,exe+' coverage')
        negative=report.get('negative_controls',{})
        require(len(negative)==controls and all(c['query_result']=='sat' for c in negative.values()),
                exe+' controls')
        compare(folder,{key:'unsat' for key in report['functions']})
        print('PASS',exe,count,'wrapper contracts,',controls,'negative controls and CLI replay',flush=True)
    folder=tmp/'flow'
    result+=run(sys.executable,'-B',MACHINE/'check_flow.py',rv/'payment.elf',rv/'transactor.elf',folder)
    answers=dict.fromkeys('complete_paths admission fee_and_sequence debit credit reserve destination local_failure conservation'.split(),'unsat')
    answers.update(dict.fromkeys('success denied unfunded small_deposit preauthorized wrong_sequence'.split(),'sat'))
    report=json.loads((folder/'results.json').read_text())
    require(report['queries']==answers and report['payment']==PAYMENT and report['transactor']==TRANSACTOR
            and len(report['payment_entries'])==11 and len(report['transactor_entries'])==7,'flow coverage')
    compare(folder,answers)
    print('PASS composed payment flow, 9 safety checks, 6 feasibility checks and CLI replay',flush=True)
    folder=tmp/'commit'
    result+=run(sys.executable,'-B',MACHINE/'check_commit.py',rv/'payment.elf',rv/'transactor.elf',
                rv/'operator_apply.elf',rv/'reset.elf',folder)
    answers=dict.fromkeys('paths local_codes decision result_code reset_rebuild fee_burn sequence charge_only full_effects excluded'.split(),'unsat')
    answers.update(dict.fromkeys('transfer denied_claim unfunded_claim invariant_claim metadata_claim double_oversize protocol_rejection'.split(),'sat'))
    report=json.loads((folder/'results.json').read_text())
    require(report['queries']==answers,'commit checks')
    for name,digest,count in [('payment',PAYMENT,4),('transactor',TRANSACTOR,2),
                              ('operator_apply',OPERATOR,6),('reset',RESET,5)]:
        require(report[name]==digest and len(report[name+'_entries'])==count,'commit coverage '+name)
    compare(folder,answers)
    print('PASS composed commit, 10 safety checks, 7 feasibility checks and CLI replay',flush=True)
    return result

def check_rocq(tmp):
    fv=Path(os.environ.get('XRPL_FV_HOME',Path.home()/'.cache/xrpl-fv')).resolve()
    env={'OPAMROOT':str(fv/'opam')}
    opam=['opam','exec','--switch','lps','--']
    require(run('git','-C',fv/'lps','rev-parse','HEAD').strip()==LPS,'LPS pin')
    require('version 9.2' in run(*opam,'rocq','--version',**env),'Rocq')
    rocq=tmp/'rocq35'
    th=rocq/'theories'
    th.mkdir(parents=True)
    shutil.copy(LEGACY/'proof/dune-project',rocq)
    for f in ['Word32.v','CloseTimeSpec.v','SegsApp.v','dune']:
        shutil.copy(LEGACY/'proof/theories'/f,th)
    shutil.copy(MACHINE/'Timing.v',th)
    run(sys.executable,fv/'lps/tools/elf_snapshot.py',MACHINE/'entry.elf',th/'HarnessMemImage.v',
        '--prefix','HarnessMemImage','--module-name','Harness','--namespace','XrplVerify')
    run(*opam,sys.executable,LEGACY/'tools/gen-code-facts.py',th,'11138','1117c',**env)
    run(sys.executable,LEGACY/'tools/check-proofs.py','sources',*th.glob('*.v'))
    log=run(*opam,'dune','build',cwd=rocq,**env)
    require((rocq/'_build/default/theories/Timing.vo').is_file(),'compiled proof')
    allowed={s for s in (LEGACY/'allowed-axioms.txt').read_text().splitlines() if s and s[0]!='#'}
    for key in ['rounded_code','effective_code','effective_boundary']:
        block,=re.findall('<'+key+'>(.*?)</'+key+'>',log,re.S)
        lines=block.strip().splitlines()
        require(lines[0]=='Axioms:' and len(lines)>1,key)
        for line in lines[1:]:
            require(' : ' in line and line.split(' : ')[0] in allowed,line)
    print('PASS Rocq 3.5.0 instruction proofs, boundary theorem and assumptions',flush=True)
    return log

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--mode',choices=['release','lean','smt','rocq','native'],default='release')
    parser.add_argument('--checkout',type=Path,help='Cross-check bundled source IDs against this git checkout')
    parser.add_argument('--save',type=Path,help='Save logs in a new directory outside the package')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='xrpl-check-') as where:
        tmp=Path(where)
        logs={}
        if args.mode!='rocq':
            base=inputs(tmp,args.checkout.resolve() if args.checkout else None)
        if args.mode in ('release','lean'):
            proof=check_lean(tmp,logs)
            logs['lean.json']=json.dumps(proof,indent=2)+'\n'
        if args.mode in ('release','native'):
            logs['native.log']=check_native(tmp,base)
        if args.mode in ('release','smt'):
            logs['machine.log']=check_smt(tmp,base)
        if args.mode in ('release','rocq'):
            require(sha(MACHINE/'entry.elf')==IMAGE,'ELF changed')
            logs['rocq-3.5.0.log']=check_rocq(tmp)
        if args.save:
            args.save.mkdir(parents=True)
            for name,s in logs.items(): (args.save/name).write_text(s)
        print('PASS selected checks only. Full ledger verification remains open.')
if __name__=='__main__':
    main()
