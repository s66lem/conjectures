# A counterexample to Conjecture 2.2 for Version B

## Statement and moves

Let $a=(a_1,\ldots,a_n)$ count piles by size. A player may remove one token from any one pile, or one token from each nonempty pile. Empty piles disappear. The player unable to move loses. Danai, Ellis, and Thanatipanonda (*Discrete Math. Lett.* **18** (2026), 129–136, DOI `10.47443/dml.2026.142`; [arXiv:2605.23213v1](https://arxiv.org/abs/2605.23213v1), §2.2) conjectured that for $n\ge3$ and $a_n\ge2n-4$, the parities of $a_1,\ldots,a_{n-1}$ determine the outcome.

Write $e_i$ for the $i$th unit vector and put $e_0=0$. For each $a_i>0$ there is a move to $a-e_i+e_{i-1}$. From a nonempty position there is also a move to $(a_2,\ldots,a_n,0)$. Each move strictly decreases $\sum_{i=1}^n i a_i$. Consequently the empty position is P and a position is P precisely when every option is N. Here P means a loss for the player to move, and N means a win.

## The disproof

| Position | Counts in order of increasing size | Outcome |
|---|---|---|
| $A$ | $(0,1,0,0,0,8)$ | P |
| $Q$ | $(0,1,0,0,7,7)$ | P |
| $A'$ | $(0,1,0,0,6,8)$ | N, by reducing one six-pile to a five-pile to reach $Q$ |

Both $A$ and $A'$ have $a_6=8=2\cdot6-4$. Their lower parity vector is $(0,1,0,0,0)$. The two outcomes therefore contradict Conjecture 2.2. The proposed preliminary six-size rule in the same section also predicts P for $A'$.

The following finite calculation reproduces the first two rows. It uses one entry per visited position. By induction on token count, each returned value is the normal-play outcome.

~~~text
P(a), memoized:
    for each i with a[i] > 0:
        b = a copy of a
        decrease b[i] by 1
        if i > 1: increase b[i-1] by 1
        if P(b): return false
    if any coordinate is positive and P((a[2], ..., a[n], 0)): return false
    return true
~~~

For $A$, $Q$ and $A'$ the pile count never exceeds 15. Thus at most $\binom{21}{6}=54{,}264$ positions can arise, by inserting a slack coordinate for unused piles. The Lean certificate uses only 2,994 positions. Its 923 P entries require N certificates for every legal reply. Each of the other 2,071 entries requires one move to a certified P entry. The token measure proves the validity of this check by induction. The independent Python calculation uses the recurrence above. [Lean certificate](../../lean/Conjectures/OooooobVersionB.lean) · [Python verifier](verify.py)

## Periodicity transfer

For a nonnegative integer $c$ put $\kappa_c(v)=v$ if $v\le c$ and $\kappa_c(v)=c+1+((v-c-1)\bmod2)$ otherwise. Apply $\kappa_c$ to vectors coordinatewise.

**Lemma.** Suppose $f$ assigns P or N according to the $\kappa_c$-image of its input. If the normal-play recurrence holds for $f$ throughout $[0,c+3]^n$, then $f$ is the true outcome everywhere. The recurrence at zero includes the empty-position condition.

**Proof.** Given $a$, leave every coordinate at most $c+3$ unchanged and replace each larger coordinate by the member of $\{c+2,c+3\}$ with its parity. Write $r$ for the result. Corresponding coordinates have equal $\kappa_c$-images, and are positive at exactly the same indices. Their images still agree after adding one, or after subtracting one from a positive coordinate. Indeed, a replaced pair stays at least $c+1$ after either change and retains equal parity. Hence the move at index $i$ from $a$ corresponds to the move at $i$ from $r$ with equal images of the targets. The all-piles move is available on both boards together and shifts corresponding coordinates, appending zero. Thus the recurrence at $r$ implies it at $a$. Induction on token count identifies $f$ with the true outcome. $\square$

## Constructing and checking the finite tables

Set $B=c+3$. Store a bit $g(a)$ for each class representative $a\in[0,B-1]^n$ at index $\sum_{i=1}^n a_i B^{i-1}$. Write $F(a)=g(\kappa_c(a))$. Construct $g$ in increasing index order, then independently test the recurrence on the larger box as follows.

~~~text
for index from 0 to B^n - 1:
    a = the n base-B digits of index, least significant first
    g[a] = no legal option b of a satisfies g[kappa(b)]
for each a in {0,...,B}^n:
    require F(a) equals (no legal option b of a satisfies F(b))
~~~

A single-pile move decreases the highest digit it changes, while an increment of the preceding digit stays in range after applying $\kappa_c$. The all-piles move divides the index by $B$, rounding down, and is legal only at a positive index. Every construction lookup is therefore available. The second loop includes the boundary where decrementing a large coordinate can change its representative differently. The transfer lemma then applies.

| $n$ | $c$ | Class representatives | Positions tested in the larger box |
|---|---|---|---|
| 3 | 1 | $4^3$ | 125 |
| 4 | 3 | $6^4$ | 2,401 |
| 5 | 5 | $8^5$ | 59,049 |
| 6 | 7 | $10^6$ | 1,771,561 |
| 7 | 7 | $10^7$ | 19,487,171 |

The verifier groups positions with the same tail $(a_2,\ldots,a_n)$ into one integer. Bit $j$ records the outcome at $a_1=j$. When checking a row $R$, a move from a singleton pile reaches a P-position at precisely the indices marked by $2R$. A move from a two-pile reads the preceding tail row one bit to the right, since it increases $a_1$. Moves from larger piles keep the bit index. The all-piles target is independent of $a_1$ and its legality excludes the all-zero input. The verifier compares each row against the complement of the union of these move masks, restricted to $0\le a_1\le B$. It also checks every position with counts at most three and at most 40 tokens against plain recursion.

## Consequences

For $n=3,4,5$, encode the lower parity vector by $s=\sum_{i=1}^{n-1} (a_i\bmod2)\,2^{i-1}$. The following table gives all P classes when $a_n\ge T$. Each pair in the last two columns has equal lower parities and both top counts at least $T-1$, so every smaller threshold fails.

| $n$ | $T=2n-4$ | P classes $s$ | P below the proposed range or paired at its boundary | N in the same parity class |
|---|---|---|---|---|
| 3 | 2 | $2$ | $(0,1,2)$ | $(0,1,1)$ |
| 4 | 4 | $0,2,7$ | $(0,1,0,3)$ | $(0,1,2,3)$ |
| 5 | 6 | $2,6,8,12$ | $(0,1,0,0,5)$ | $(0,1,0,4,5)$ |

To reproduce these classes, take every lower coordinate from $0$ through $c+2$ and take the top coordinate from $\{c+1,c+2\}$. These choices cover all required $\kappa_c$-images since $T=c+1$ in these cases, and reduction preserves parity.

For $n=6$, the table gives P at $(0,1,0,0,0,t)$ and N at $(0,1,0,0,6,t)$ for $t=3,\ldots,9$. Every $t\ge8$ maps to 8 or 9 under $\kappa_7$, so the same pair disproves every proposed top-count threshold. Exactly 16 of the 32 lower parity classes contain both outcomes for $a_6\ge8$.

For $n=7$, $(0,1,0,0,0,0,10)$ is P and $(0,1,0,0,0,4,10)$ is N. The checked table gives the same outcomes with any even top count at least 8, all of which have image 8. For $n=8$, plain recursion gives N at $(1,0,1,0,0,0,0,12)$ and P at $(1,0,1,0,0,0,4,12)$. Each displayed threshold pair has equal lower parities.

## Verification Scope

- **Lean 4 (`lean/Conjectures/OooooobVersionB.lean`):** Machine-checks the game definition and recurrence (`isP_iff`), the general transfer lemma (`kappa_periodicity_transfer`), the $2{,}994$-state certificate proving the $n = 6$ disproof (`A_isP`, `Q_isP`, `Aprime_moves_to_Q`, `Aprime_isN`, `conjecture_2_2_false`), and the positive periodicity theorems for $n = 3$ and $n = 4$ (`parity_above_3`, `parity_above_4`), using standard axioms only.
- **Python (`verify.py`, stdlib-only):** Independently verifies the $n = 6, 7, 8$ direct witnesses by plain recursion, the $\kappa_c$-periodicity boxes for $n = 3, 4, 5, 6, 7$, the $n = 5$ positive case, threshold sharpness for $n = 3, 4, 5$, the $n = 6$ infinite family ($t \ge 3$) and $16$ mixed parity classes, and the $n = 7$ even-top-count family.
