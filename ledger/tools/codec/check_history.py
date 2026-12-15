"""Regenerate the 69 signed-history buffers and compare with the packaged vectors."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / 'protocol-test'))
from check_protocol import build_model


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', default=os.environ.get('LEAN', 'lean'))
    parser.add_argument('--lean-path', type=Path, help='Use precompiled package proof modules')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='xrpl-history-') as folder:
        tmp = Path(folder)
        fixture = HERE / 'PaySignedFixture.lean'
        lib = (args.lean_path.resolve() if args.lean_path else
               build_model(args.lean, ROOT/'proofs', tmp, fixture))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, str(lib)]))
        lean = [args.lean, '--trust=0', '-DwarningAsError=true']
        subprocess.run(lean + ['-o', tmp/'PaySignedFixture.olean', fixture.name],
                       check=True, cwd=HERE, env=env)
        actual = subprocess.check_output(lean + ['PayExport.lean'], cwd=HERE, env=env)
    expected = (ROOT/'evidence'/'signed-history.txt').read_bytes()
    if len(actual.splitlines()) != 69 or actual != expected:
        raise SystemExit('Signed history export differs from the evidence')
    print('PASS 69 signed history buffers')


if __name__ == '__main__':
    main()
