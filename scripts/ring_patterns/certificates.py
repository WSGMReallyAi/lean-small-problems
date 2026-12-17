"""Rebuild the packed witnesses in Data.lean for arXiv:2612.25891v1.

Run without arguments to compare. The Lean checker verifies the tables
independently of this search and the particular order of the candidates.
"""
import argparse
import re
from itertools import permutations, product
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / "LeanSmallProblems/RingPatterns/Data.lean"
GRID = [(0, 1), (0, -1), (1, 0), (-1, 0), (1, 1), (1, -1), (-1, 1), (-1, -1), (0, 0)]
TESTS = [
    ("00011", "01201", "00101"),
    ("00011", "01201", "01001"),
    ("00012", "01201", "01001"),
    ("00000", "01234", "00001"),
    ("00000", "01234", "00123"),
]


def normalize(word):
    labels = {}
    return "".join(str(labels.setdefault(x, len(labels))) for x in word)


def orbit(*words):
    for order in permutations(range(5)):
        rows, columns, *rest = [normalize(w[i] for i in order) for w in words]
        yield (rows, columns, *rest), order, False
        yield (columns, rows, *rest), order, True


def pack(entries, width):
    result = 0
    for i, value in enumerate(entries):
        if not 0 <= int(value) < 1 << width:
            raise ValueError((value, width))
        result |= int(value) << (width * i)
    return result


def assign(rows, columns, symbols, split):
    """Backtrack on five cells, keeping both product coordinates in {-1,0,1}."""
    order = sorted(range(5), key=lambda i: -2 * (rows.count(rows[i]) +
                   columns.count(columns[i])) - symbols.count(symbols[i]))
    row_map, col_map, image = {}, {}, {}

    def candidates(mapping, key):
        if key in mapping:
            return [mapping[key]]
        return [point for point in GRID if point not in mapping.values()]

    def visit(depth):
        if depth == 5:
            return [GRID.index(row_map[r]) for r in rows] + [GRID.index(col_map[c]) for c in columns]
        i = order[depth]
        r, c, s = rows[i], columns[i], symbols[i]
        for a, b in candidates(row_map, r):
            for x, y in candidates(col_map, c):
                value = (a * x, b * y if split else a * y + b * x)
                if value not in GRID:
                    continue
                if any((s == label) != (value == point) for label, point in image.items()):
                    continue
                pending = [(row_map, r), (col_map, c), (image, s)]
                added = [(mapping, key) for mapping, key in pending if key not in mapping]
                row_map[r], col_map[c], image[s] = (a, b), (x, y), value
                answer = visit(depth + 1)
                if answer is not None:
                    return answer
                for mapping, key in added:
                    del mapping[key]
        return None

    result = visit(0)
    if result is None:
        raise ValueError((rows, columns, symbols, split))
    return result


def certificates():
    words = sorted({normalize(w) for w in product(range(5), repeat=5)})
    supports = {}
    representatives = []
    for rows, columns in product(words, repeat=2):
        if (rows, columns) in supports or len(set(zip(rows, columns))) != 5:
            continue
        index = len(representatives)
        representatives.append((rows, columns))
        for pair, order, swap in orbit(rows, columns):
            supports[pair] = pack(order, 3) | (swap << 15) | (index << 16)
    if (len(words), len(supports), len(representatives)) != (52, 1153, 20):
        raise ValueError("unexpected support census")
    yield pack((pack(w, 4) for w in words), 20)
    for axis in (0, 1):
        yield pack((pack(pair[axis], 4) for pair in representatives), 20)
    for r in words:
        yield pack((supports.get((r, c), 0) for c in words), 21)

    exceptions = {}
    for tag, test in enumerate(TESTS, start=1):
        for triple, order, swap in orbit(*test):
            exceptions[triple] = pack(order, 3) | (swap << 15) | (tag << 80)
    for r, c in representatives:
        block = []
        for s in words:
            if (r, c, s) in exceptions:
                block.append(exceptions[r, c, s])
            else:
                block.append(pack(assign(r, c, s, False) + assign(r, c, s, True), 4))
        yield pack(block, 83)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="update the packed fields in Data.lean")
    args = parser.parse_args()
    text = DATA.read_text()
    values = list(certificates())
    pattern = r"0x[0-9a-f]+"
    if len(re.findall(pattern, text)) != len(values):
        raise ValueError("Data.lean layout changed")
    fields = iter(values)
    rebuilt = re.sub(pattern, lambda _: hex(next(fields)), text)
    if args.write:
        DATA.write_text(rebuilt)
    elif rebuilt != text:
        raise SystemExit("packed certificate mismatch")
    print("Verified 52 words, 1153 supports and 20 × 52 representative profiles.")


if __name__ == "__main__":
    main()
