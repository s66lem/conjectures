# Proof: an involution between Duck words and 3D Balanced ballot paths by peaks

## Statement

Fix $d \ge 2$ and $n \ge 1$. Let $W_{d,n}$ be the set of words in the letters $1, \dots, d$ in which each letter occurs
$n$ times and every prefix satisfies $\#1 \ge \#2 \ge \dots \ge \#d$. These are the $d$-dimensional Balanced ballot paths
of Inagaki–Pramatarova (Def. 2.1), with step $e_a$ written as the letter $a$. For $w \in W_{d,n}$ let

- $xy(w)$ be the number of factors $12$;
- $xx(w)$ be the number of factors $11$;
- $pk(w)$ be the number of maximal runs of the letter $1$.

A run of $1$s is never at the end of $w$ (see Step 1), so it is followed by a letter $\ge 2$ and $pk(w)$ is the number
of peaks in the sense of Def. 6.1. Every $1$ either ends a run or is followed by $1$, so $pk(w) = n - xx(w)$.

For $d = 3$ the letters $1, 2, 3$ are Axelrod-Freed's $X, Y, Z$. An $(n,i)$-Duck word is a word of $W_{3,n}$ with
exactly $i$ letters $Y$ not immediately preceded by $X$. Since every $Y$ is either preceded by $X$ or not, this
number is $n - xy(w)$.

**Open Problem 6.1** (Inagaki–Pramatarova). Establish a bijection between the $(n, \ell)$-Duck words and the
3-dimensional Balanced ballot paths with $3n$ steps and $\ell$ peaks.

**Indexing.** Duck words are indexed by $i \in \{0, \dots, n-1\}$ and peak counts by $\ell \in \{1, \dots, n\}$. The
paper compares the two triangles row by row, so the intended statement is $\ell = i + 1$. Read with $\ell = i$ the
statement is false: for $n = 1$ the word $XYZ$ is the unique $(1,0)$-Duck word and no path has $0$ peaks.

**Theorem.** There is an involution $\Phi$ on $W_{d,n}$ such that $xy(\Phi w) = xx(w) + 1$ and
$xx(\Phi w) + 1 = xy(w)$. It preserves the subword of letters $\ge 2$ and the set of letters $\ge 3$ immediately
preceded by $1$. Consequently $pk(\Phi w) = n + 1 - xy(w)$.

**Corollary.** For $d = 3$, $\Phi$ maps the $(n,i)$-Duck words bijectively onto the paths with $i + 1$ peaks, so
$\mathrm{Duck}(n,i) = N_{3,i+1,n}$. For $d = 2$, $xy = pk$ and $pk(\Phi w) = n + 1 - pk(w)$, which is Narayana symmetry.

## Proof

Write $X = 1$ and $Y = 2$. Let $v$ be the subword of letters $\ge 2$ of $w$, of length $N = (d-1)n$, with positions
$0, \dots, N-1$. Let $P$ be the set of positions of $Y$ in $v$, and for a position $t$ let $c(t)$ be the number of $Y$s
before position $t$ of $v$. The map $t \mapsto c(t)$ is an increasing bijection from $P$ onto $\{0, \dots, n-1\}$.

**Step 1 (shape of $w$).** The first letter of $v$ is $Y$: if it were $a \ge 3$, the prefix of $v$ of length 1 would
have $\#a = 1 > 0 = \#(a-1)$. The word $w$ does not end with $X$: otherwise the prefix before the last letter has
$n - 1$ letters $X$ and $n$ letters $Y$. Hence $w$ is obtained from $v$ by inserting $g(t) \ge 0$ letters $X$
immediately before position $t$ of $v$, with $\sum_t g(t) = n$, and $(v, g)$ determines $w$.

**Step 2 (ballot condition).** Prefixes of $w$ restricted to letters $\ge 2$ are prefixes of $v$, and conversely. So
$w \in W_{d,n}$ iff $v$ satisfies the ballot conditions on $2, \dots, d$ and the $X$/$Y$ condition holds. The $X$/$Y$
condition only has to be checked right after each $Y$; with $G(k) = g(0) + \dots + g(k-1)$ it reads
$c(k) \le G(k)$ for all $k \le N$, equivalently $c(t) + 1 \le G(t+1)$ for $t \in P$.

**Step 3 (corners).** Let $T = \{t : g(t) > 0\}$ and $B = \{G(t+1) : t \in T\}$. Then $t \mapsto G(t+1)$ is strictly
increasing on $T$, $B \subseteq [1, n]$, $n \in B$ and $|B| = |T|$. Conversely, for such $T, B$ define
$G(k) = \#\{a \in [1, n] : |B \cap [1, a-1]| < |T \cap [0, k-1]|\}$. For $1 \le r \le |B|$ the set
$\{a \in [1,n] : |B \cap [1,a-1]| < r\}$ is $[1, b_r]$, where $b_r$ is the $r$-th smallest element of $B$. So $G(k)$ is
the $|T \cap [0,k-1]|$-th smallest element of $B$, the gaps $g(t) = G(t+1) - G(t)$ are positive exactly on $T$, and the
cumulative values at $T$ are exactly $B$. Starting from $g$, the same formula returns $G$: for $a \ge 1$,
$|B \cap [1,a-1]| < |T \cap [0,k-1]|$ holds iff $a \le G(k)$. This gives a bijection between gap functions and
pairs $(T, B)$.

**Step 4 (splitting the corners).** By the ballot condition at the first $Y$, $0 \in T$. Put

- $Q = T \setminus P$, the positions of letters $\ge 3$ preceded by $X$;
- $A = B \setminus \{n\} \subseteq [1, n-1]$: $a \in A$ iff the $a$-th $X$ is followed by a letter $\ne X$;
- $J = \{c(t) : t \in T \cap P\} \setminus \{0\} \subseteq [1, n-1]$: $j \in J$ iff the $(j+1)$-th $Y$ is preceded by $X$.

Then $T = Q \cup \{t \in P : t = 0 \text{ or } c(t) \in J\}$ and $B = A \cup \{n\}$, so $(T, B) \leftrightarrow (Q, A, J)$
is a bijection, and $|T| = |B|$ becomes

- **(S)** $|A| = |J| + |Q|$.

For $t \in P$ with $s = c(t)$, Step 3 turns $s + 1 \le G(t+1)$ into $|B \cap [1, s]| < |T \cap [0, t]|$. Here
$|B \cap [1,s]| = |A \cap [1,s]|$ since $s < n$, and $|T \cap [0,t]| = q(s+1) + 1 + |J \cap [1, s]|$, where
$q(s+1) = |\{u \in Q : u < t\}|$ is the number of elements of $Q$ before the $(s+1)$-th $Y$. As $t$ runs over $P$,
$s$ runs over $\{0, \dots, n-1\}$. So the ballot condition is

- **(C)** $|A \cap [1, s]| \le |J \cap [1, s]| + q(s+1)$ for $s = 0, \dots, n-1$.

So $w \mapsto (v, Q, (A, J))$ is a bijection from $W_{d,n}$ onto the triples with $v$ a valid skeleton,
$Q \subseteq [0, N) \setminus P$, $A, J \subseteq [1, n-1]$, (S) and (C).

**Step 5 (the involution).** Let $\Phi$ fix $v$ and $Q$ and send $(A, J)$ to $(A', J') = ([1,n-1] \setminus J,\ [1,n-1] \setminus A)$.

- (S): $|A'| = n - 1 - |J| = n - 1 - |A| + |Q| = |J'| + |Q|$.
- (C): for $s \le n - 1$, $|A' \cap [1,s]| = s - |J \cap [1,s]|$ and $|J' \cap [1,s]| = s - |A \cap [1,s]|$, so (C) for
  $(A', J')$ is $s - |J \cap [1,s]| \le s - |A \cap [1,s]| + q(s+1)$, which is (C) for $(A, J)$.
- Complementing twice is the identity, so $\Phi$ is an involution.

**Step 6 (statistics).** The runs of $X$ correspond to $T$. A run is followed by $Y$ iff its position is in $P$, so
$xy(w) = |T \cap P| = |J| + 1$. Also $pk(w) = |T| = |B| = |A| + 1$, hence $xx(w) = n - 1 - |A|$. Therefore
$xy(\Phi w) = |J'| + 1 = n - |A| = xx(w) + 1$ and $xx(\Phi w) = n - 1 - |A'| = |J| = xy(w) - 1$. Since
$1 \le xy(w) \le n$, $pk(\Phi w) = n - xx(\Phi w) = n + 1 - xy(w)$. $\square$

**Proof of the corollary.** For $d = 3$, $\mathrm{duck}(w) = n - xy(w)$, so $\mathrm{duck}(w) = i$ iff
$pk(\Phi w) = n + 1 - xy(w) = i + 1$. For $d = 2$ every letter of $v$ is $Y$, so $Q = \emptyset$, $|A| = |J|$ and
$xy(w) = pk(w)$; thus $pk(\Phi w) = n + 1 - pk(w)$.

## Example

$d = 3$, $n = 4$, $w = XYXXZYYZXZYZ$: $v = YZYYZZYZ$, $A = \{1, 3\}$, $J = \emptyset$, $Q = \{1, 5\}$ (0-based positions of
the letters $Z$ of $v$ preceded by $X$). Then $A' = \{1, 2, 3\}$, $J' = \{2\}$ and $\Phi w = XYXZYXYZXZYZ$. Here
$xy(w) = 1$, $xx(w) = 1$, $pk(w) = 3$, and $xy(\Phi w) = 2$, $xx(\Phi w) = 0$, $pk(\Phi w) = 4$.
