"""One packet of the two-group fixture in probe.py, projected to a word.

Pin inputs are symbolic. Each entry in a four-by-four lookup table is the
closed Hermite projection of a pair of chosen packet entries. The CNF asks
whether the sum over nodes and mode pairs can differ from scaled equality.
The LRAT proof checks the Boolean miter given these constants. The Python
assertions check their construction separately.
"""
from itertools import product
from pathlib import Path
import sys
from traces import Proof
from probe import packet, dot, nodes, pair, mul, d, D


def terms(t, u, v):
    # Row 0 sees column 1 locally, and row 1 sees column 0 locally.
    left = [packet(t, 0, y, x, u, v) for y, x in pair]
    right = [packet(t, 1, y, x, v, u) for y, x in pair]
    return [dot(t, mul(a, b)) for a, b in product(left, right)]


def main(out):
    p = Proof()
    pins = p.word(4)
    y0, x1, y1, x0 = pins
    w = d + 5
    rows = list(product([0, 1], repeat=4))
    tables = [terms(t, u, v) for t in nodes for u, v in pair]
    for j, (a, b, c, e) in enumerate(rows):
        assert sum(row[j] for row in tables) == D * int(a == e and c == b)

    def lookup(table):
        # Select the two groups successively. No assignment is fixed in the CNF.
        words = [[-p.z if (n >> i) & 1 else p.z for i in range(w)] for n in table]
        for bit in reversed(pins):
            words = [p.select(bit, a, b) for a, b in zip(words[::2], words[1::2])]
        return words[0]

    word = [p.z] * w
    for table in tables:
        word = p.plus(word, lookup(table))[0]
    match = p.gate(lambda a, b, c, e: (a == b and c == e), y0, x0, y1, x1)
    differs = p.gate(lambda a, b: a != b, word[d], match)
    p.given(*word[:d], differs, *word[d+1:])
    p.show([], pins)
    p.save(out, 'packet')


if __name__ == '__main__':
    main(Path(sys.argv[1]))
