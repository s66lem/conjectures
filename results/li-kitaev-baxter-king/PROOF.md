# Enumeration of Baxter king permutations

Li and Kitaev ask in Problem 2 for the number $K_n$ of permutations of $[n]$ that are both king and Baxter. A king permutation has $|\pi_{i+1}-\pi_i|>1$ at every adjacent pair. A Baxter permutation avoids $2\text{-}41\text{-}3$ and $3\text{-}14\text{-}2$. Thus, at positions $i<j<j+1<k$ with entries $(a,b,c,d)$, the orders $c<a<d<b$ and $b<d<a<c$ are forbidden. Write $B_n$ for the ordinary Baxter count and take $B_0=K_0=1$. [Li and Kitaev, pp. 1, 16–17](https://math.colgate.edu/~integers/aa59/aa59.pdf)

## Marking and cancellation

A bond is an adjacent pair whose entries differ by one. For each Baxter permutation mark any subset $M$ of its bonds. If it has $t$ bonds, its total contribution is $\sum_{M}(-1)^{|M|}=(1-1)^t$. This is $1$ for a king permutation and $0$ otherwise, so the total signed count at length $n$ is $K_n$.

For $n>0$, cut after each unmarked edge. A block has distinct entries and successive steps of size one. Its direction is constant because the first change of direction would revisit a value. Its values therefore form an integer interval. Rank the disjoint intervals from smallest to largest. In position order, their ranks form a permutation $\sigma$ of length $m=n-|M|$.

## Block lemma

Inflating the entries of $\sigma$ by monotone blocks of consecutive values preserves and reflects the Baxter property. Here every block is nonempty, and every value in a lower-ranked block is smaller than every value in a higher-ranked block.

An occurrence in $\sigma$ lifts by taking the last entry of its second block and the first entry of its third block, together with arbitrary entries in its first and fourth blocks. The two middle entries are adjacent in the inflation and all four comparisons are preserved.

Conversely, suppose $(a,b,c,d)$ is a forbidden occurrence in the inflation. The adjacent middle entries $b,c$ straddle a block boundary because the distinct values $a,d$ both lie strictly between them. If $a,b$ lay in the same block, its interval would contain $d$, although $d$ occurs after $c$. If $c,d$ lay in the same block, its interval would contain $a$, although $a$ occurs before $b$. Position order now puts all four entries in distinct blocks. The middle blocks are adjacent, so their ranks realize the same forbidden occurrence in $\sigma$.

## Bijection and finite count

A marked permutation determines its Baxter quotient $\sigma$, its positive block lengths in position order, and one orientation bit for each length at least two. Conversely, given these data, allocate successive value intervals in the rank order of $\sigma$, using the length attached to each position. Write the intervals in position order, each in its assigned direction, and mark every within-block edge. Leave every boundary unmarked, including boundaries where the two entries happen to differ by one. Cutting recovers the original lengths, ranks and directions. Conversely, a cut word is reconstructed because its intervals exhaust $[n]$ and their ranks and lengths determine their endpoints. The block lemma gives the Baxter condition in both directions.

For $1\le m<n$, write $e=n-m$ and suppose exactly $j$ blocks have length at least two. Choose their positions in $\binom mj$ ways. Subtract one from each of the $m$ lengths. The $j$ positive excesses sum to $e$ and are encoded by $j-1$ cuts in the $e-1$ interior gaps of a row of $e$ units. This gives $\binom{e-1}{j-1}$ choices. The directions contribute $2^j$, and the sign is $(-1)^e$. For $m=n$ the unique composition consists of singletons. Consequently, for $n\ge1$,

$$
K_n=B_n+\sum_{m=1}^{n-1}(-1)^{n-m}B_m
\sum_{j=1}^{\min(m,n-m)}2^j\binom mj\binom{n-m-1}{j-1}.
$$

Equivalently, a single block has signed series $w(x)=x+2\sum_{k\ge2}(-1)^{k-1}x^k=x(1-x)/(1+x)$. The constant term of $w$ vanishes, so the substitution is defined coefficientwise and gives $\sum_{n\ge0}K_nx^n=\sum_{m\ge0}B_m w(x)^m$.

## Ordinary Baxter numbers

The classical enumeration gives, for $m\ge1$,

$$
B_m=\frac{\sum_{r=1}^{m}\binom{m+1}{r-1}\binom{m+1}{r}\binom{m+1}{r+1}}
{(m+1)\binom{m+1}{2}}.
$$

This is the cited input used by the numerical verifier. The Lean definition of $B_m$ is the cardinality of the Baxter subtype. [Chung, Graham, Hoggatt and Kleiman, *J. Combin. Theory Ser. A* **24** (1978), 382–394](https://doi.org/10.1016/0097-3165(78)90068-7)
