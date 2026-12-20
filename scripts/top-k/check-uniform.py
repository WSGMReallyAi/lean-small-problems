"""Fixed arithmetic checks for the 200-copy rule, including both incoming rates."""
from winner import _transfers, _stride, select


def example(votes):
    ranks = [[v.index(x) if x in v else 3 for x in range(5)] for v in votes]
    hits = [sum(row[x] < 3 for row in ranks) for x in range(5)]

    def comparisons(x, y):
        return (sum(row[x] < row[y] for row in ranks),
                sum(row[x] == row[y] == 3 for row in ranks))

    data = votes, ranks, {0: 1, 1: 2, 2: 0}, comparisons, hits
    fees = _transfers(*data)
    assert all(sum(row.values()) == 200 and set(row).isdisjoint(v)
               for v, row in zip(votes, fees, strict=True))
    return fees, _stride(*data)


# Two genuine strict failures even at 67/50. Only 2 -> 0 can be removed.
votes = [[0,3,4]]*2 + [[1,0,3]]*5 + [[1,3,4]] + [[2,1,0]]*2 + [[2,1,3]]*7
fees, w = example(votes)
assert 50*15 > 67*11 and 50*11 > 67*8
assert w == 2 and fees[0] == {1: 111, 2: 89} and fees[7] == {0: 125, 2: 75}
assert select(votes) == (2, '11/3')
print('17 ballots: winner', w, 'charges', fees[0], fees[7])
# A fixed target map, with no claim that all three edges are possible failures.
# h_01=.15, m_0=.2, q_12=.12, h_12=.35, h_21=.53.
votes = [[2,3,4]]*20 + [[0,3,4]]*12 + [[0,1,2]]*3 + [[1,2,0]]*32 + [[2,1,0]]*33
fees, w = example(votes)
assert fees[0] == {0: 106, 1: 94} and fees[20] == {1: 111, 2: 89}
assert fees[32] == {3: 100, 4: 100}
print('100 ballots: charges', fees[0], fees[20], fees[32])
