r"""Checks for Zhang's Conjecture 3.1 (CDM 21(1) (2026), 49-59).

E_n^A(y) is defined by sum_n E_n^A(y) x^n/n! = exp(sum_{n>=1} A_n(y) x^n/n!), where A_n(y) is the
Eulerian polynomial. The script checks, with exact integer arithmetic and the stdlib only:

1. A_{n,0} = 1 and A_{n,1} = 2^n - n - 1 by brute force over S_n (n <= 8) and against the Eulerian
   recurrence (n <= 60).
2. E_n^{A,1} = B_{n+2} - 2B_{n+1} - nB_n for n <= 60, with E_n^A computed from the exponential
   recurrence E_{n+1} = sum_k C(n,k) E_k A_{n-k+1}.
3. u_1(n+1) = B_{n+2} - 2B_{n+1} - nB_n, where u_1 is given by the Claesson-Mansour recurrence
   (n <= 60) and by brute-force counting of 12-3 occurrences (n <= 9).
4. Hence E_n^{A,1} = u_1(n+1) (Zhang's Conjecture 3.1) in the checked range.

Run: python -O -W error verify.py
"""
from itertools import permutations
from math import comb

N = 60
BRUTE_A = 8
BRUTE_U = 9


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def des(w):
    return sum(1 for i in range(len(w) - 1) if w[i] > w[i + 1])


def occ123(w):
    n = len(w)
    return sum(1 for i in range(n - 2) if w[i] < w[i + 1]
               for j in range(i + 2, n) if w[j] > w[i + 1])


def padd(u, v):
    r = [0] * max(len(u), len(v))
    for i, t in enumerate(u):
        r[i] += t
    for i, t in enumerate(v):
        r[i] += t
    return r


def pmul(u, v, s):
    r = [0] * (len(u) + len(v) - 1)
    for i, s1 in enumerate(u):
        for j, s2 in enumerate(v):
            r[i + j] += s * s1 * s2
    return r


def coeff(p, k):
    return p[k] if k < len(p) else 0


# Eulerian polynomials A_n(y) as coefficient lists, by the recurrence
# A_{n,k} = (k+1) A_{n-1,k} + (n-k) A_{n-1,k-1}.
A = [[1]]
for m in range(1, N + 2):
    p = A[-1]
    A.append([(k + 1) * coeff(p, k) + (m - k) * (p[k - 1] if 0 < k <= len(p) else 0)
              for k in range(m)])
for n in range(BRUTE_A + 1):
    counts = [0] * max(n, 1)
    for w in permutations(range(n)):
        counts[des(w)] += 1
    require(counts == A[n], f"Eulerian recurrence vs brute force, n={n}")
for n in range(N + 2):
    require(coeff(A[n], 0) == 1, f"A_(n,0) = 1, n={n}")
    require(coeff(A[n], 1) == 2 ** n - n - 1, f"A_(n,1) = 2^n - n - 1, n={n}")

# E_n^A(y): coefficient form of F' = F G' with F = exp(G), G = sum_{n>=1} A_n x^n/n!.
E = [[1]]
for n in range(N):
    acc = [0]
    for k in range(n + 1):
        acc = padd(acc, pmul(E[k], A[n - k + 1], comb(n, k)))
    E.append(acc)

Bell = [1]
for n in range(N + 3):
    Bell.append(sum(comb(n, k) * Bell[k] for k in range(n + 1)))
closed = [Bell[n + 2] - 2 * Bell[n + 1] - n * Bell[n] for n in range(N + 1)]

for n in range(N + 1):
    require(coeff(E[n], 0) == Bell[n], f"E_n^(A,0) = B_n, n={n}")
    require(coeff(E[n], 1) == closed[n], f"E_n^(A,1) closed form, n={n}")

# u_1 from Claesson-Mansour Theorem 4: u1(0) = u1(1) = 0,
# u1(n+2) = 2 u1(n+1) + sum_{k<n} C(n,k) (u1(k+1) + B_{k+1}).
u1 = [0, 0]
for n in range(N):
    u1.append(2 * u1[n + 1] + sum(comb(n, k) * (u1[k + 1] + Bell[k + 1]) for k in range(n)))
for n in range(BRUTE_U + 1):
    cnt = sum(1 for w in permutations(range(n)) if occ123(w) == 1)
    require(cnt == u1[n], f"u1 recurrence vs brute force, n={n}")
for n in range(N + 1):
    require(u1[n + 1] == closed[n], f"u1(n+1) closed form, n={n}")
    require(coeff(E[n], 1) == u1[n + 1], f"Conjecture 3.1, n={n}")

require(closed[:7] == [0, 0, 1, 7, 39, 211, 1168], "first values")
print(f"ALL CHECKS PASSED: E_n^(A,1) = u_1(n+1) = B_(n+2) - 2B_(n+1) - nB_n for n <= {N}; "
      f"brute force A_n for n <= {BRUTE_A}, u_1 for n <= {BRUTE_U}")
