"""Check source coverage and Lean references. This does not decide semantic equivalence."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
DIGEST = 'e7e4a6e94a70cd834637e2253d3c3a209da243ba9e09239da5812476dab82037'


def verify(path=None):
    source = None
    if path:
        data = Path(path).read_bytes()
        assert sha256(data).hexdigest() == DIGEST, 'Wrong JDG source version'
        source = data.decode()
        covered = bytearray(len(source))
    checks = set(re.findall(r'^#check Yau\.(\S+)', (HERE.parent/'Audit.lean').read_text(), re.M))
    counts = Counter()
    refs = set()
    prev = 0
    rows = (HERE/'Sentences.tsv').read_text().splitlines()[1:]
    assert len(rows) == 537
    for i, line in enumerate(rows, 1):
        key, low, high, start, stop, tag, names = line.split('\t')
        a, b = int(start), int(stop)
        assert key == f'S{i:03}' and prev <= a < b and tag in set('TDPRHA'), key
        assert (names == '-') == (tag == 'H'), key
        if tag != 'H':
            for name in names.split():
                assert name in checks, (key, name)
                refs.add(name)
        counts[tag] += 1
        if source:
            assert source.count('\n', 0, a) + 1 == int(low), key
            assert source.count('\n', 0, b-1) + 1 == int(high), key
            assert source[a:b].strip(), key
            covered[a:b] = b'1'*(b-a)
        prev = b
    if source:
        offset = proofs = 0
        for n, line in enumerate(source.splitlines(True), 1):
            if line.startswith(r'\begin{proof}'):
                proofs += 1
            if 57 <= n < 699 and not re.match(
                    r'^(%|\\(?:(?:begin|end)\{(?!align|pmatrix)|section|subsection|paragraph|Needspace|appendix|maketitle))', line):
                for j, ch in enumerate(line):
                    assert ch.isspace() or covered[offset+j], (n, j, ch)
            offset += len(line)
        assert proofs == 17
        print('Source digest, offsets and coverage verified for all 17 proofs and surrounding prose.')
    print(len(rows), 'segments,', len(refs), 'distinct references in Audit.lean,', dict(counts))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify(*sys.argv[1:])
