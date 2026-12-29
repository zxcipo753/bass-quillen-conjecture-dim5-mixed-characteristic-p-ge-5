#!/usr/bin/env python3
"""Exact finite tests for the Bass–Quillen notes. Python 3.9+, standard library.

Tests are independent of files and network. This is not a formalization of
the commutative algebra, group stability, motivic steps or freeness theorem.
"""
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement
from math import comb, factorial, gcd

if not __debug__:
    raise SystemExit("Assertions are required. Run without -O.")


def trimmed(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def plus(a, b):
    a, b = (a, b) if len(a) >= len(b) else (b, a)
    return trimmed([a[i] + x for i, x in enumerate(b)] + list(a[len(b):]))


def scale(c, a):
    return trimmed(c * x for x in a)


def times(a, b):
    if not a or not b:
        return ()
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x*y
    return trimmed(r)


def dot(a, b):
    assert len(a) == len(b)
    c = ()
    for x, y in zip(a, b):
        c = plus(c, times(x, y))
    return c


def translate(v, t, w):
    return [plus(x, times(t, y)) for x, y in zip(v, w)]


def basis(n):
    return [[(1,) if i == j else () for j in range(n)] for i in range(n)]


def shear(rows, dual, i, j, p):
    """Left row addition and inverse right column operation, columns listed."""
    assert i != j
    rows[i] = translate(rows[i], p, rows[j])
    dual[j] = translate(dual[j], scale(-1, p), dual[i])


def degree(v):
    return max(map(len, v)) - 1


def check_word(p, n, h):
    rows, dual = basis(n), basis(n)
    # The original row has integral coefficients. Intermediate bases below
    # involve genuine p-denominators even when that row is congruent to e.
    word = [(0, 1, (0, p, -p)), (1, 2, (1, p)), (0, 2, (0, 0, p))]
    if n > 3:
        word.append((0, n-1, (0, -2*p, 1*p)))
    for move in word:
        shear(rows, dual, *move)
    u = rows[0]
    a, b = (0, Q(1, p)), (Q(1, p), Q(1, p*p))
    moves = [(0, 2, a), (0, 1, b), (0, 2, scale(-1, a)),
             (0, 1, scale(-1, b))]
    moves += [(i, j, scale(-1, w)) for i, j, w in reversed(word)]
    chain = []
    for i, j, q in moves:
        if i == 0:
            chain.append((dual[0], rows[j]))
        shear(rows, dual, i, j, q)
        if i == 0:
            chain.append((dual[j], rows[0]))
        for k in range(n):
            for l in range(n):
                assert dot(rows[k], dual[l]) == ((1,) if k == l else ())
    e = basis(n)[0]
    assert rows == basis(n)
    previous = u
    integrals = []
    denominator_seen = False
    degree_bound = degree(u)
    for z, v in chain:
        assert dot(previous, z) == (1,) and dot(v, z) == ()
        entries = [times(x, y) for x in z for y in v]
        degree_bound += degree(entries)
        d = h
        for poly in entries:
            for x in poly:
                denominator_seen |= x.denominator != 1
                while (p**(d-h) * x).denominator != 1:
                    d += 1
        for poly in entries:
            assert all((p**d*x).denominator == 1 and int(p**d*x) % p**h == 0
                       for x in poly)
        integrals.append((z, v, d))
        previous = v
    assert previous == e and denominator_seen
    # Expand the entire row, including every proper subproduct, then undo it.
    step = degree_bound + 1
    r = u
    for z, v, d in integrals:
        r = translate(r, (0,)*step + scale(p**d, dot(r, z)), v)
    assert degree(r) == step * len(chain)
    assert r[0][-1] == p**sum(d for _, _, d in integrals)
    assert degree(r[1:]) < degree(r)
    for x, y in zip(r, u):
        diff = plus(x, scale(-1, y))
        assert not diff or diff[0] == 0
        assert all(t.denominator == 1 and t % p**h == 0 for t in diff)
    for z, v, d in reversed(integrals):
        r = translate(r, (0,)*step + scale(-p**d, dot(r, z)), v)
    assert r == u
    return len(chain)


def words():
    count = 0
    for p in (2, 3, 5, 7, 11):
        for n, h in product((3, 4, 5, 6), (1, 3)):
            count += check_word(p, n, h)
    return f"40 full polynomial expansions and inverses, {count} adjacent pairs"


def remainder(poly, monic, p):
    assert monic[-1] == 1
    r = trimmed(x % p for x in poly)
    while len(r) >= len(monic):
        v = (0,)*(len(r)-len(monic)) + scale(-r[-1], monic)
        r = trimmed(x % p for x in plus(r, v))
    return r


def rank_mod(columns, p):
    a = [list(row) for row in zip(*columns)]
    h = 0
    for c in range(len(columns)):
        pivot = next((j for j in range(h, len(a)) if a[j][c] % p), None)
        if pivot is None:
            continue
        a[h], a[pivot] = a[pivot], a[h]
        a[h] = [x * pow(a[h][c], -1, p) % p for x in a[h]]
        for j in range(len(a)):
            if j != h:
                a[j] = [(x-a[j][c]*y) % p for x, y in zip(a[j], a[h])]
        h += 1
    return h


def fibers():
    count = repeated = mixed = 0
    for p in (2, 3, 5, 7):
        for l in (1, 2, 3):
            for roots in combinations_with_replacement(range(1, p), l):
                F = (1,)
                for y in roots:
                    F = times(F, (-y, 1))
                for v in product(range(p), repeat=l):
                    if any(sum(x*y**i for i, x in enumerate(v)) % p == 0
                           for y in roots):
                        continue
                    C = []
                    for i in range(l+1):
                        r = remainder((0,)*i + v, F, p)
                        C.append(r + (0,)*(l-len(r)))
                    assert rank_mod(C[:-1], p) == l
                    # A value at zero in addition to the nonzero affine scheme.
                    assert rank_mod([(int(j == 0),) + c
                                     for j, c in enumerate(C)], p) == l+1
                    count += 1
                    repeated += int(len(set(roots)) < l)
                    mixed += 1
    assert repeated and mixed
    # A length-three nonreduced fiber that obstructs uniform linear interpolation.
    for p in (2, 3, 5, 7):
        F = times(times((-1, 1), (-1, 1)), (-1, 1))
        assert all(remainder((-a, -b, 1), F, p) for a, b in product(range(p), repeat=2))
    return f"{count} unit multiplication tests, {repeated} repeated-root and {mixed} boundary tests"


def binom(m, j):
    r = Q(1)
    for i in range(j):
        r *= Q(m-i, i+1)
    return r


def valuation(a, p):
    assert a > 0
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v


def differences(x, m, multiplier):
    return [multiplier*sum((-1)**(i-j) * binom(x, i) * comb(i, j)
                           for i in range(j, m+1)) for j in range(1, m+1)]


def interpolation():
    def test(weights, points, multiplier, target, m):
        assert all(w.denominator == 1 for w in weights)
        r = (1,)
        for w, z in zip(weights, points):
            expo = int(w)*multiplier
            r = times(r, tuple(binom(expo, i)*z**i for i in range(m+1)))[:m+1]
        assert trimmed(r) == trimmed(binom(target, i) for i in range(m+1))
        for i in range(1, m+1):
            assert sum(multiplier*w*z**i for w,z in zip(weights, points)) == target
    count = 0
    for m in range(1, 11):
        for k in (2, 3, 5, 6, 12, 24, 120, 480):
            L = k
            while any(comb(L, i) % k for i in range(1, m+1)):
                L *= k
            test(differences(L, m, Q(1,k)), [Q(j,L) for j in range(1,m+1)], k, 1, m)
            count += 1
        for p, u in product((2, 3, 5, 7, 11), (1,2,4)):
            P = p**u
            h = u*m + valuation(factorial(m),p)
            test(differences(Q(1,P), m, p**h), [P*j for j in range(1,m+1)], 1, p**h, m)
            count += 1
    return f"{count} Newton products and all moments through the chosen orders"


def mm(a,b):
    assert len(a[0]) == len(b)
    return [[sum(x*y for x, y in zip(row,col)) for col in zip(*b)] for row in a]


def tr(a):
    return list(map(list, zip(*a)))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def matplus(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]


def neg(a):
    return [[-x for x in row] for row in a]


def block(a,b,c,d):
    return [r+s for r,s in zip(a,b)] + [r+s for r,s in zip(c,d)]


def bilinear(a,J,b):
    return mm(mm([a],J),tr([b]))[0][0]


def mat_checks():
    I, Z, J = eye(2), [[0,0],[0,0]], [[0,1],[-1,0]]
    J4 = block(J,Z,Z,J)
    K = block(Z,I,neg(I),Z)
    n = 0
    for b,f,g,x,y in product((-2,1,3),repeat=5):
        z = Q(1-f*x-g*y,b)
        X, Y = [[f,g],[-y,x]], [[x,-g],[y,f]]
        # The operation in (6) is a stable matrix-class identity.
        A = [[0,b,f,g],[-b,0,y,-x],[-f,-y,0,z],[-g,x,-z,0]]
        D = eye(4)
        D[1][1] = -1
        B = block(I,Z,Z,J)
        M = mm(mm(mm(mm(mm(B,D),A),D), block(Z,I,I,Z)),B)
        assert M == block(X, [[b,0],[0,b]], [[-z,0],[0,-z]], Y)
        assert matplus(mm(Y,X),neg(I)) == [[-b*z,0],[0,-b*z]]
        L = [[y,0,b*y**2,f*y**2],[0,y,g*y**2,x*y**2]]
        assert mm(mm(L,neg(K)),tr(L)) == [[0,(f-g)*y**3],[(g-f)*y**3,0]]
        for sign in (1,-1):
            a,t,v = b,f,[g,x]
            w = [y,sign]
            def shear4(row):
                r,s = row[0],row[1]
                d = bilinear(v,J,row[2:])
                if sign == 1:
                    return [r+d+y*s,s,row[2]+s*g,row[3]+s*x]
                return [r,s-d+y*r,row[2]+r*g,row[3]+r*x]
            Q4 = [shear4(row) for row in eye(4)]
            assert mm(mm(Q4,J4),tr(Q4)) == J4
            assert [shear4([a,t]+w)] == mm([[a,t]+w],Q4)
        n += 1
    # H fixes e. Only H^{-1}G is guaranteed to have first row eG.
    bad = 0
    for p,x,y in product((2,3,5,7,11), (1,2,3), (-2,1,3)):
        H, Hinv = [[1,0],[x,1]], [[1,0],[-x,1]]
        G = mm(H, [[1,p*y],[0,1]])
        C = mm(Hinv,G)
        assert C[0] == G[0]
        assert all((C[i][j]-I[i][j]) % p == 0 for i,j in product(range(2),repeat=2))
        bad += int(mm(G,Hinv)[0] != G[0])
    assert bad == 45
    return f"{n} transfer and Schur tests, {2*n} shears, {bad} wrong-order controls"


def one_plane():
    # Row convention. S fixes e. Verify the block read from diag(I,C)S^{-1}
    # using nontrivial directions and noncommuting C and W.
    J = [[0, 1], [-1, 0]]
    Z = [[0, 0], [0, 0]]
    J4 = block(J, Z, Z, J)
    J6 = [[J[i][j] if i < 2 and j < 2 else
           J4[i-2][j-2] if i >= 2 and j >= 2 else 0 for j in range(6)]
          for i in range(6)]
    count = wrong = 0
    for a, b, c in product((-3, -1, 1, 2), repeat=3):
        v = [a, b, 1, c]
        W = eye(4)
        W[0][1], W[3][2] = a, b
        S = []
        for r, s, *x in eye(6):
            S.append([r+bilinear(v, J4, x)+c*s, s] +
                     mm([[u+s*w for u, w in zip(x, v)]], W)[0])
        assert S[0] == eye(6)[0] and mm(mm(S, J6), tr(S)) == J6
        Si = neg(mm(mm(J6, tr(S)), J6))
        Wi = neg(mm(mm(J4, tr(W)), J4))
        E = eye(6)
        E[3][4], E[2][5] = c, a+b
        C = [row[2:] for row in E[2:]]
        M = mm(E, Si)
        assert M[0] == E[0] and M[1][1] == 1
        assert [row[1] for row in M[2:]] == [0]*4
        assert [row[2:] for row in M[2:]] == mm(C, Wi)
        wrong += int(mm(Wi, C) != mm(C, Wi))
        count += 1
    assert wrong
    return f"{count} symplectic block tests, {wrong} noncommuting controls"


def group_and_curve():
    # Verify P_(1+lk) = 1+l P_k as endomorphisms of a free module
    # with the involution swapping its two basis elements.
    def power(j, x):
        y = (j//2)*sum(x)
        return tuple(y+(j % 2)*t for t in x)
    count = 0
    for p, k in product((5, 7, 11, 13), (2, 6, 24, 120, 720, 5040)):
        if gcd(p, k) != 1:
            continue
        h = next(i for i in range(1, k+1) if pow(p, i, k) == 1)
        j = p**h
        l = (j-1)//k
        for x in ((1, 0), (0, 1), (3, -3), (-4, -6)):
            assert power(j, x) == tuple(a+l*b for a,b in zip(x, power(k, x)))
            count += 1
    # Appendix A, equations (A.3) and (A.5).
    def low(u):
        return [[1, 0], [u, 1]]
    def up(u):
        return [[1, u], [0, 1]]
    curves = 0
    for u, a, b in product(range(-3, 4), repeat=3):
        V, U = [[b-a], [(b-a)*u]], [[-u, 1]]
        X = matplus(eye(2), mm(V, U))
        assert X == mm(mm(low(u), up(b-a)), low(-u))
        def upper(t):
            return block(eye(2), [[t*r[0]] for r in V], [[0, 0]], [[1]])
        def lower(t):
            return block(eye(2), [[0], [0]], [[t*r for r in U[0]]], [[1]])
        comm = mm(mm(upper(1), lower(1)), mm(upper(-1), lower(-1)))
        assert comm == block(X, [[0], [0]], [[0, 0]], [[1]])
        curves += 1
    return f"{count} involution identities, {curves} pair and commutator tests"


def last_slot():
    count = 0
    for a,b in product((-5,-1,2,7),(-3,1,4)):
        for M in range(1,9):
            g = tuple((i+1)**2+2*a-b for i in range(M+1))
            constant = sum(x*(-a)**i*b**(M-i) for i,x in enumerate(g))
            f = plus(scale(b**M,g),(-constant,))
            # Exact division by a+bT in Z[T], including nonunit leading coefficients.
            while len(f) >= 2:
                c, r = divmod(f[-1],b)
                assert r == 0
                f = plus(f,(0,)*(len(f)-2)+(-a*c,-b*c))
            assert not f
            count += 1
    for t in range(-10,11):
        B = [[1-t,t],[-1+(1-2*t)*(1-t),1+(1-2*t)*t]]
        assert mm(mm(B,[[0,1],[-1,0]]),tr(B)) == [[0,1],[-1,0]]
        for j in (2,6,24,120,480):
            assert t**j + (1-t)*sum(t**i for i in range(j)) == 1
    return f"{count} constant substitutions, 21 pointed path and 105 dual identities"


def ranges():
    for d in range(5,101):
        for j in range(d,5,-1):
            m = j-3
            assert 2*m > j-1
            assert j-2-2*m < 0
        assert (d-1)-(d-5) == 4
    assert 3*2 > 5 and not 3*2 > 6
    assert 5-2-4 < 0 and 6-2-4 == 0
    tested = 0
    for p in (7,11,13,17,19,23,29,31,37):
        for d in range(5,p):
            modulus = 4*factorial(d-2)
            assert gcd(p,modulus) == 1
            # A multiple of the Carmichael exponent of every prime power suffices.
            l = factorial(d-2)*4
            for q in range(2,d):
                l *= q-1
            assert pow(p,l,modulus) == 1
            tested += 1
    for p in (2,3):
        assert all(pow(p,i,24) != 1 for i in range(1,100))
    assert pow(5,2,24) == 1 and gcd(5,480) == 5
    return f"96 dimension bounds, {tested} transport exponents, small-prime controls"


def multiple(a, M):
    return [[a*x for x in row] for row in M]


def symp(n):
    return [[(1 if i % 2 == 0 else -1) if j == (i ^ 1) else 0
             for j in range(n)] for i in range(n)]


def transvection(n, i, j, a=1):
    assert i != j
    out = eye(n)
    out[i][j] = a
    return out


def determinant(A):
    if not A:
        return 1
    return sum((-1)**j * x * determinant([r[:j]+r[j+1:] for r in A[1:]])
               for j, x in enumerate(A[0]) if x)


def pivot():
    # (21) before any stabilization. Every tested dual satisfies the
    # Bezout identity over the integers, so no unit division is needed.
    count = 0
    for a,b,h,x,y,z in product(range(-2, 3), repeat=6):
        if a*x+b*y+h*z != 1:
            continue
        M = [[0,a,b,h], [-a,0,z,-y], [-b,-z,0,x], [-h,y,-x,0]]
        assert determinant(M) == 1
        for row in M:
            row[1] += -x*row[0]+h*row[2]-b*row[3]
        assert M[1][1] == 1
        I = (0,2,3)
        G = [[M[i][j]-M[i][1]*M[1][j] for j in I] for i in I]
        assert G[0] == [a*a,b-a*z,h+a*y]
        K = matplus(eye(2), multiple(a, mm([[y],[z]], [[z,-y]])))
        assert determinant(K) == 1
        for row in G:
            u,v = mm([row[1:]], K)[0]
            row[1:] = [u+row[0]*x*z, v-row[0]*x*y]
        assert G[0] == [a*a,b,h] and determinant(G) == 1
        F = block([[1]], [[0]*3], [[0]]*3, G)
        assert mm(mm(tr(F),symp(4)),F)[0] == [0,a*a,b,h]
        count += 1
    assert count > 500
    return f"{count} integral alternating pivots with both signs"


def periods():
    # (13) over Z/q. The ideals (1-dx) or (1-ay) here are upper
    # bounds on which congruences are required, expressed via gcd.
    count = odd = even = 0
    for q in (2,3,4,5,6,8,9,12,15,16,25,27,30):
        for a,y,m in product(range(q), range(q), range(1,10)):
            x = a**m
            if m % 2:
                d = y
                t = x*(-2+d*x-a)
                r = gcd(q, 1-d*x)
                F = 1+d*t
                assert F == (1-d*x)**2-d*a**(m+1)
                assert (x+t+a**(m+1)) % r == (F+a) % r == 0
                f = gcd(q,F)
                if f != 1:
                    assert gcd(a,f) == 1
                    w = (1-d*x)*pow(a,-((m+1)//2),f)
                    assert (w*w-d) % f == 0
                    odd += 1
            else:
                d = y**m
                t = x*(a-1)
                F = 1+d*t
                r = gcd(q, 1-a*y)
                f = gcd(q,F)
                assert x+t == a**(m+1) and (F-a) % r == 0
                assert (y**(m//2))**2 == d
                even += int(f > 1)
            assert (1+d*t) % f == 0 and gcd(d,f) == gcd(t,f) == 1
            count += 1
    assert odd and even
    return f"{count} head congruences, {odd} odd and {even} even nonzero quotient tests"


def mixed_words():
    # Multiply the four polynomial matrices by full convolution.
    J = symp(6)
    I = eye(6)
    Z = multiple(0,I)
    def letter(i, j):
        return matplus(mm(tr([I[i]]), [J[j]]),mm(tr([I[j]]), [J[i]]))
    def pmul(a,b):
        c = [Z]*(len(a)+len(b)-1)
        for i,U in enumerate(a):
            for j,V in enumerate(b):
                c[i+j] = matplus(c[i+j],mm(U,V))
        return c
    count = 0
    for i in (2,3):
        for j in (4,5):
            A,B,C = letter(0,i),letter(1,j),letter(i,j)
            for M in (A,B,C):
                assert pmul(pmul([I,tr(M)],[J]),[I,M]) == [J,Z,Z]
            result = [I]
            for M in (A,B,neg(A),neg(B)):
                result = pmul(result,[I,M])
            assert result == [I,Z,C,Z,Z] and C != Z
            for p in (2,3,5):
                assert any(t % p for row in C for t in row)
            count += 1
    return f"{count} full polynomial symplectic commutators, nonzero at 2, 3, 5"


def normalization():
    H,Hi = transvection(4,0,1),transvection(4,0,1,-1)
    U,Ui = transvection(4,1,2),transvection(4,1,2,-1)
    assert mm(mm(tr(H),symp(4)),H) == symp(4)
    row = [mm(H,Ui)[0]]
    good = mm(mm(row,U),Hi)[0]
    bad = mm(mm(row,Hi),U)[0]
    assert good == eye(4)[0]
    count = 0
    for p in (5,7,11,13,17,19):
        assert any((x-y) % p for x,y in zip(bad,good))
        for h in range(1,10):
            for k in (24,480):
                if gcd(k,p) == 1:
                    m = pow(k,-1,p**h)
                    assert (k*m-1) % p**h == 0
                    count += 1
                else:
                    assert p == 5 and k == 480
    return f"{count} correct power inverses, reversed frame order fails at six primes"


def descent():
    # g = D * U, D=diag(b^-k,b^k); h=D^-1. Exact integral
    # numerators for g and h. A nearby matrix need not be symplectic.
    I,J = eye(2),symp(2)
    count = neg_count = 0
    for b,k,t in product((2,3,5,7),range(1,8),(-3,-1,1,5)):
        q = b**(2*k)
        U = transvection(2,0,1,t)
        M = mm([[1,0],[0,q]],U)
        C = [[q,0],[0,1]]
        assert mm(mm(tr(C),J),C) == multiple(q,J)
        assert mm(C,M) == multiple(q,U)
        wrong = matplus(C,multiple(q,I))
        assert all(x % q == 0 for row in mm(wrong,M) for x in row)
        assert determinant(wrong) != q
        # (28) M' has determinant b^k f and Delta*M'=M*diag(1,f).
        f = 1+b*t
        V = [[1, t*f],[0,b**k*f]]
        assert determinant(V) == b**k*f and f % b == 1
        assert mm(mm(C,[[1,0],[0,b**k]]),V) == multiple(q,[[1,t*f],[0,f]])
        if k >= 3:
            u = transvection(2,0,1,b**4)
            D,Di = [[Q(1,b**k),0],[0,b**k]], [[b**k,0],[0,Q(1,b**k)]]
            assert mm(mm(D,u),Di)[0][1] == Q(b**4,q)
            assert Q(b**4,q).denominator > 1
            neg_count += 1
        count += 1
    return f"{count} exact symplectic and linear tests, {neg_count} fourth-order counterchecks"


def boundaries():
    assert 5-1+6-6 < 6 and 5-2+6-4 < 6
    for j,m,r in ((4,3,1),(3,2,1),(6,3,1),(5,2,2),(5,3,1),(4,2,1)):
        assert (r+1)*m > j-1
    assert 2-3 < 0 and 3-3 == 0
    for d in range(4,201):
        assert 2*(d-2) > d-1
    # Parameterization of the generic cusp after adjoining pi with pi^2=p.
    for pi,t in product((2,3,5,7),(-7,-3,-1,1,4)):
        p,a,b = pi**2,t**2,pi*t**3
        T = Q(-a,b)
        assert b*b == p*a**3 and 1+p*b*T**3 == 0
        for N in range(2,15):
            assert b**N*T**2 == a*a*b**(N-2)
    return "strict incidence bounds and 260 generic cusp substitutions"


def wild_exponents():
    # (16) on the swap involution. Work with the exact quotient
    # relations generated by P_{p^h} x and its image under the swap.
    checks = 0
    def op(j):
        return [j//2+j%2, j//2]
    for d in range(4, 45):
        for p,h in product((2,3,5,7,11), (1,2,5,8)):
            for factor in ((1,4) if d%2 == 0 else (1,)):
                order = factor*factorial(d-1)
                prime_part = p**valuation(order,p)
                t = order//prime_part
                m = pow(t,-1,p**h)
                assert (t*m-1) % p**h == 0
                a,b = [r-s for r,s in zip(op(order*m),op(prime_part))]
                c,e = op(p**h)
                if p == 2:
                    assert a == b and a % c == 0
                else:
                    # determinant of [[c,e],[e,c]] equals p^h
                    assert (a*c-b*e) % p**h == (b*c-a*e) % p**h == 0
                checks += 1
    return f"{checks} uniform factorial reductions in the involution module"


def paired_support():
    # Section 9.1 corrects all errors using the retained coordinates.
    cases = 0
    for a,v,h,w in product(range(-4,5),repeat=4):
        s = 1-a*h-v*w
        U = matplus(eye(2),multiple(v,mm([[h],[w]],[[-w,h]])))
        assert determinant(U) == 1
        x,y = mm([[a,v]],U)[0]
        assert [x-(1+v*w)*s,y+v*h*s] == [a*(1+h)-1,v*(1+h)]
        cases += 1
    return f"{cases} disjoint-support transvections and corrections"


def divided_relation():
    # Exhibit the divided pairing identity in rings with p-torsion.
    cases = 0
    for p,h in product((2,3,5,7),(1,2,3,4)):
        q = p**(h+2)
        for a,b in product(range(-5,6),repeat=2):
            x = [a,b,1,2]
            u = [int(i == 0)+p**h*t for i,t in enumerate(x)]
            z = [pow(u[0],-1,q),0,0,0]
            y = [-a*t for t in z]
            assert (x[0]+y[0]+p**h*sum(i*j for i,j in zip(x,y))) % q == 0
            bad = [y[0]+p**2]+y[1:]
            wrong = a+bad[0]+p**h*sum(i*j for i,j in zip(x,bad))
            assert wrong % q and (p**h*wrong) % q == 0
            cases += 1
    return f"{cases} divided relations including torsion controls"


if __name__ == "__main__":
    for group in (words, fibers, interpolation, mat_checks, one_plane,
                  last_slot, group_and_curve, ranges, pivot, periods,
                  mixed_words, normalization, descent, boundaries,
                  wild_exponents, paired_support, divided_relation):
        print("PASS", group.__name__, "-", group())
    print("All finite checks passed. These checks do not certify the general theorems.")
