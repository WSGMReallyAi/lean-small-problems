"""Local threats in the 4-even game, with total gap excess at most five.

A '+' is a cut still available to Alice. A '-' is a cut spent by Alice.
All cuts are available to Bob. This is a finite local check only.
"""
from itertools import product


def witness(gaps, cuts):
    """Spend four tokens spanning every cut so that any merge leaves >=4."""
    # Key = (tokens spent in the last gap, total spent).
    states = {(i, i): [i] for i in range(gaps[0] + 1)}
    for j, cut in enumerate(cuts):
        new = {}
        for (left, total), moves in states.items():
            slack = gaps[j] + cut + gaps[j + 1] - 4 - left
            for at_cut in range(1 + min(cut, 4 - total, slack)):
                if j == 0 and left + at_cut == 0:
                    continue
                limit = min(gaps[j + 1], 4 - total - at_cut, slack - at_cut)
                for right in range(limit + 1):
                    if j + 1 == len(cuts) and at_cut + right == 0:
                        continue
                    new[right, total + at_cut + right] = moves + [at_cut, right]
        states = new
    return next((v for (_, t), v in states.items() if t == 4), None)


def gap_lists(budget, length):
    if length == 0:
        yield ()
        return
    for g in range(min(3, budget + 1) + 1):
        for tail in gap_lists(budget - max(0, g - 1), length - 1):
            if not tail or g + tail[0] >= 3:
                yield (g,) + tail


def display(g, c):
    return ''.join(str(i) + ('+' if j else '-') for i, j in zip(g, c)) + str(g[-1])


def main():
    checked = 0
    minimal = []
    for s in range(2, 7):
        for g in gap_lists(5, s + 1):
            for c in product((0, 1), repeat=s):
                checked += 1
                if (g[::-1], c[::-1]) < (g, c):
                    continue
                # Earlier patterns occur inside this window, so Alice could
                # already force a win in a smaller or poorer interval.
                if any(all(x >= y for x, y in zip(g[j:], u))
                       and all(x >= y for x, y in zip(c[j:], v))
                       for u, v in minimal for j in range(len(g) - len(u) + 1)):
                    continue
                hit = witness(g, c)
                if hit:
                    assert sum(hit) == 4 and hit[0] + hit[1] and hit[-2] + hit[-1]
                    assert all(g[i] + c[i] + g[i+1] - sum(hit[2*i:2*i+3]) >= 4
                               for i in range(s))
                    print(sum(max(0, i-1) for i in g), display(g, c), hit)
                    minimal.extend([(g, c), (g[::-1], c[::-1])])
    print(checked)


if __name__ == '__main__':
    main()
