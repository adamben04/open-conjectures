"""Exact reproducible verifier, Python 3 standard library. Run: python -B verify369.py"""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def family(h):
    assert h >= 3
    # An ordered spine: consecutive hub pairs, separated first by one, then
    # by two, degree-two vertices. All off-spine vertices are private leaves.
    roles = []
    for i in range(h):
        if i:
            roles.extend('X' * (1 if i == 1 else 2))
        roles.extend('HH')
    hubs = tuple(i for i, role in enumerate(roles) if role == 'H')
    n = len(roles)
    edges = [(i, i+1) for i in range(n-1)]
    for u in hubs:
        current = 1 if u in (0, len(roles)-1) else 2
        for _ in range(2*h-1-current):
            edges.append((u,n)); n += 1
    return n, edges, hubs


def trace(degrees):
    row = sorted(degrees, reverse=True)
    trace = [row]
    while row[-1] > 0:
        d, *rest = row
        assert 0 < d <= len(rest)
        row = sorted([v-int(i < d) for i,v in enumerate(rest)], reverse=True)
        assert row[-1] >= 0
        trace.append(row)
    return trace


def verify(h, brute=False):
    n, edges, hubs = family(h)
    assert len(edges) == n-1 and len(set(tuple(sorted(e)) for e in edges)) == n-1
    N = [set() for _ in range(n)]
    for a,b in edges:
        assert 0 <= a < n and 0 <= b < n and a != b
        N[a].add(b); N[b].add(a)
    seen = {0}; stack = [0]
    while stack:
        for w in N[stack.pop()] - seen:
            seen.add(w); stack.append(w)
    assert len(seen) == n
    deg = list(map(len,N)); freq = Counter(deg)
    unique_modes = sorted(d for d,f in freq.items() if f == max(freq.values()))
    rows = trace(deg); k = len(rows)-1
    # Simultaneous upper and lower certificates for the literal open-neighborhood definition.
    forced = set.union(*(N[v] for v in range(n) if deg[v] == 1))
    assert forced == set(hubs) and all(N[v] & forced for v in range(n))
    gamma = len(forced)
    rhs = len(unique_modes) + n%2*k
    assert n == 2*h*(2*h-1)-1
    assert freq == {1:4*h*h-6*h+2, 2:2*h-3, 2*h-1:2*h}
    assert unique_modes == [1] and gamma == 2*h
    assert k == 2*h-2+(2*h)//3 and rhs-gamma == (2*h)//3-1 > 0
    if brute:
        masks = [sum(1<<w for w in neighbors) for neighbors in N]
        tested=0; full=(1<<n)-1
        for D in combinations(range(n), gamma-1):
            dominating = 0
            for v in D: dominating |= masks[v]
            assert dominating != full
            tested += 1
        assert tested == comb(n,gamma-1)
        assert set.union(*(N[v] for v in hubs)) == set(range(n))
        print('brute force: no total dominating set among all',tested,'sets of size',gamma-1)
    return {'n':n,'edges':edges,'hubs':hubs,'frequency':dict(freq),'modes':unique_modes,
            'hh_rows':[dict(sorted(Counter(row).items(),reverse=True)) for row in rows],
            'k':k,'gamma_t':gamma,'rhs':rhs,'gap':rhs-gamma}


def all_profiles(n):
    # Multiplicity enumeration, independent of the descending-list partition
    # generator used in screen369.py. Enumerate multiplicities of d-1>0.
    def visit(weight, left, prefix):
        if weight == 1:
            nonzero = prefix + [2]*left
            yield nonzero + [1]*(n-len(nonzero))
        else:
            for m in range(left//weight+1):
                yield from visit(weight-1, left-m*weight, prefix+[weight+1]*m)
    yield from visit(n-2,n-2,[])


def minimal_order():
    # If D of size b totally dominates a tree, sum(deg(v),v in D) >= n.
    # For b odd, T[D] has no isolates and cannot be a matching: some vertex
    # occurs in two selected open neighborhoods. Thus the sum is >= n+1.
    # If gamma < RHS and b=RHS-1, enlarge the violating set to size b;
    # the b largest degrees must sum to at least n+(b mod 2).
    N = 0; exceptions=[]; per_order={}
    for n in range(3,29):
        count=0
        for seq in all_profiles(n):
            count+=1
            assert len(seq)==n and min(seq)==1 and sum(seq)==2*(n-1)
            f=Counter(seq); modes=sum(c==max(f.values()) for c in f.values())
            b=modes + (n%2)*(len(trace(seq))-1) - 1
            assert b<=n
            if b>=2:
                volume=sum(sorted(seq,reverse=True)[:b]); need=n+b%2
                if volume>=n: exceptions.append((n,b,volume,tuple(sorted(f.items()))))
                assert volume<need,(n,b,seq)
        per_order[n]=count;N+=count
    # Independent count through Euler's generating function for partitions.
    totals=[1]+[0]*26
    for part in range(1,27):
        for s in range(part,27):totals[s]+=totals[s-part]
    assert all(totals[n-2]==c for n,c in per_order.items())
    assert N==11731
    print('minimum order: excluded all',N,'degree profiles at orders 3..28; ordinary union-bound exceptions:',exceptions)


if __name__=='__main__':
    result=verify(3,brute=True)
    (HERE/'certificate369.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('n, gamma_t, k, modes, RHS:',*[result[key] for key in ('n','gamma_t','k','modes','rhs')]);print('Havel-Hakimi histograms:',result['hh_rows'])
    minimal_order()
    for h in range(4,23):verify(h)
    print('Additional family checks: h=4..22; largest order',family(22)[0])
