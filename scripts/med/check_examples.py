"""Replay fixed MED witnesses only. Run with python3 scripts/med/check_examples.py."""
from collections import Counter


class Table:
    def __init__(self, k, r, keep_zero):
        self.k, self.r, self.keep_zero = k, r, keep_zero
        self.c = {}
        self.events = []
        self.n = 0

    def feed(self, updates):
        for x, w in updates:
            assert w > 0
            self.n += 1
            if x in self.c or len(self.c) < self.k:
                self.c[x] = self.c.get(x, 0) + w
                continue
            d = sorted(self.c.values(), reverse=True)[self.r - 1]
            self.events.append((self.n, d))
            self.c = {y: v - d for y, v in self.c.items() if v > d}
            if w > d or (self.keep_zero and w == d):
                self.c[x] = w - d
        return self

    def merge(self, right):
        return self.feed((x, w) for x, w in right.c.items() if w > 0)


def check(table, stream, expected):
    f = Counter()
    for x, w in stream:
        f[x] += w
    tail = sum(f.values()) - max(f.values())
    error = max(f[x] - table.c.get(x, 0) for x in f)
    assert (tail, error) == expected
    print(table.events, table.c, tail, error)


if __name__ == "__main__":
    left = list(zip("ABCD", [5, 4, 1, 1]))
    right = [("E", 1)]
    t = Table(4, 2, True).feed(left).merge(Table(4, 2, True).feed(right))
    assert t.c == {"A": 1}
    check(t, left + right, (7, 4))

    left = list(zip("ABCDEABCF", [1, 1, 1, 1, 1, 2, 2, 2, 1]))
    right = list(zip("ABGHIJKX", [1] * 8))
    t = Table(4, 3, True).feed(left)
    u = Table(6, 4, True).feed(right)
    t.merge(u)
    assert t.events == [(5, 1), (9, 2)] and u.events == [(7, 1)]
    check(t, left + right, (16, 4))

    strict = list(zip("ABCDEFGHIJK", [6, 1, 1, 1, 2, 1, 1, 5, 1, 1, 1]))
    t = Table(4, 2, False).feed(strict)
    assert t.events == [(5, 1), (8, 1), (11, 4)]
    check(t, strict, (15, 6))

    keep = list(zip("ABCDEFGHIJK", [6, 1, 1, 1, 1, 1, 1, 1, 4, 1, 1]))
    t = Table(4, 2, True).feed(keep)
    assert t.events == [(5, 1), (8, 1), (11, 4)]
    check(t, keep, (13, 6))
