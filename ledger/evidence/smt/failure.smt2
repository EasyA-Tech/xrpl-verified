(set-logic QF_UFBV)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun code () (_ BitVec 32))
(assert
 (let ((?x141 (ite (and (bvsge code (_ bv4294967097 32)) (bvsle code (_ bv4294967196 32))) (_ bv1 64) (_ bv0 64))))
(let (($x4194 (= ((_ extract 6 6) code) (_ bv0 1))))
(let (($x961 (and $x4194 (bvule ((_ extract 5 0) code) (_ bv56 6)) (or (not (= ((_ extract 6 5) code) (_ bv0 2))) (bvule (_ bv29 5) ((_ extract 4 0) code))))))
(let (($x2368 (and (= ((_ extract 31 7) (bvadd (_ bv199 32) code)) (_ bv0 25)) (= ((_ extract 31 31) (bvadd (_ bv199 32) code)) (_ bv0 1)))))
(let ((?x508 (ite (or (not $x2368) $x961) (_ bv0 64) (_ bv1 64))))
(let (($x427 (or (and true (and (distinct ?x508 ?x141) true)))))
(let (($x160 (not (or true))))
(or $x160 $x427)))))))))
(check-sat)
