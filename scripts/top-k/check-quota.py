"""Fixed checks for both sides of the cut criterion, without a search."""
from quota import allocate, certify, six

# Rerouting: the first batch can give up a slot to the second.
f, c = allocate({0:2, 1:1}, {0:['a','b'], 1:['a']}, {'a':2, 'b':1})
assert c is None and f[0] == {'a':1,'b':1} and f[1] == {'a':1}
f, c = allocate({0:2, 1:1}, {0:['a','b'], 1:['a']}, {'a':2, 'b':0})
assert f is None and c == dict(slots=['a','b'], forced=3, budget=2)

def ranks(votes):
    k = len(votes[0])
    return [[v.index(a) if a in v else k for a in range(k+2)] for v in votes]

# The known two-edge 17-vote obstruction, with a third target fixed.
votes = [[0,3,4]]*2 + [[1,0,3]]*5 + [[1,3,4]] + [[2,1,0]]*2 + [[2,1,3]]*7
target = {0:1,1:2,2:0}
r = ranks(votes)
plan = certify(votes,r,target)
assert plan['edge'] == [2,0] and six(votes,r,target) == 2
print('17 ballots, removed:',plan['edge'])
# Balanced cyclic ballots. In this profile every omission is internal.
votes = [[0,1,2],[1,2,3],[2,3,4],[3,4,0],[4,0,1]]
r = ranks(votes)
plan = certify(votes,r,{0:1,1:2,2:3,3:4,4:0})
assert 'edge' in plan
print('5 ballots, removed:',plan['edge'])
# Four names with t=33/64 have h=1/4. The four budgets cover
# strictly less than the internal loss. A cut excludes this budget choice.
votes = [[1,0,4],[2,1,4],[3,2,4],[0,3,4]]*15 + [[3,2,1],[0,3,2],[1,0,3],[2,1,0]]
r = ranks(votes)
plan = certify(votes,r,{0:1,1:2,2:3,3:0})
bad = plan['cut']
assert bad['forced'] == 60*plan['copies'] and bad["budget"] == bad["forced"] - 4
print('Exact budget deficit:',bad['forced']-bad['budget'],'of',bad['forced'])
# The name 1 can accept more than half of its pair's charge.
votes = [[2,3,4],[2,3,4],[0,2,1],[2,0,1]]
r = ranks(votes)
plan = certify(votes,r,{0:2,1:0,2:0})
assert 'edge' in plan and sum(dict(row)[1] for row in plan['charges'][:2]) > plan['copies']
print('Asymmetric transfer, removed:',plan['edge'])
