r"""Checks for the periodic points of the {213,231}-avoiding stack-sorting map.

Run: python -O -W error verify.py

Conventions follow the Lean file: permutations of size n use values 0..n-1, a stack is a
list whose first element is the top, and s213_231 is the literal machine of Berlow /
Cerbai-Claesson-Ferrari (push x if the stack x::S read top to bottom avoids 213 and 231,
otherwise pop the top of S to the output; finally pop the stack).

  1. The literal machine equals the min/max machine, and maps S_n to S_n (n <= 7).
  2. (F1) the last output entry is the first input entry; (F2) during the run on b w the
     stack is X + [b], entries above b increase going up, entries below b decrease going up
     (n <= 7).
  3. Complement x -> n-1-x commutes with s213_231 (n <= 7).
  4. Lemma A: ext(s(p)) >= ext(p) + [p_1 not in {0, n-1}] (n <= 8).
  5. s213_231 swaps id and rev (n <= 30).
  6. Periodic points of s213_231 on S_n are exactly {id, rev} (n <= 8).
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)


def avoids(stack, pat):
    """stack is read top to bottom (index 0 = top)."""
    k = len(pat)
    for c in itertools.combinations(stack, k):
        if all((c[i] < c[j]) == (pat[i] < pat[j]) for i in range(k) for j in range(i + 1, k)):
            return False
    return True


def legal(stack):
    return avoids(stack, (2, 1, 3)) and avoids(stack, (2, 3, 1))


def run(p, push_ok, trace=None):
    st, out = [], []  # st[0] is the top
    for x in p:
        while st and not push_ok(x, st):
            out.append(st.pop(0))
        st.insert(0, x)
        if trace is not None:
            trace.append(list(st))
    return tuple(out + st)


def s_literal(p, trace=None):
    return run(p, lambda x, st: legal([x] + st), trace)


def s_fast(p):
    return run(p, lambda x, st: len(st) <= 1 or not (min(st) < x < max(st)))


def ext(u):
    return sum(1 for i in range(len(u)) if u[i] in (min(u[i:]), max(u[i:])))


def comp(n, p):
    return tuple(n - 1 - x for x in p)


for n in range(1, 8):
    for p in itertools.permutations(range(n)):
        trace = []
        q = s_literal(p, trace)
        require(q == s_fast(p), f"literal vs fast {p}")
        require(sorted(q) == list(range(n)), f"perm {p}")
        require(q[-1] == p[0], f"F1 {p}")
        b = p[0]
        for st in trace:
            require(st[-1] == b, f"bottom {p} {st}")
            hi = [x for x in st[:-1] if x > b]
            lo = [x for x in st[:-1] if x < b]
            require(hi == sorted(hi, reverse=True) and lo == sorted(lo), f"F2 {p} {st}")
        require(s_fast(comp(n, p)) == comp(n, q), f"complement {p}")
print("1-3. literal = fast machine, S_n -> S_n, F1, F2, complement symmetry: n <= 7")

for n in range(1, 9):
    for p in itertools.permutations(range(n)):
        q = s_fast(p)
        require(ext(q) >= ext(p) + (p[0] not in (0, n - 1)), f"Lemma A {p}")
print("4. Lemma A (ext monovariant): n <= 8")

for n in range(1, 31):
    idn, rev = tuple(range(n)), tuple(range(n - 1, -1, -1))
    require(s_fast(idn) == rev and s_fast(rev) == idn, f"id/rev n={n}")
print("5. s(id) = rev, s(rev) = id: n <= 30")

for n in range(1, 9):
    cur = {s_fast(p) for p in itertools.permutations(range(n))}
    while True:
        nxt = {s_fast(p) for p in cur}
        if nxt == cur:
            break
        cur = nxt
    require(cur == {tuple(range(n)), tuple(range(n - 1, -1, -1))}, f"periodic n={n}")
print("6. periodic points = {id, rev}: n <= 8")
print("ALL CHECKS PASSED")
