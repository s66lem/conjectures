# Proof of strong NP-completeness

## Exact question and scope

> 6) Is there an efficient algorithm to determine whether a given \(r \times r\) matrix of integers is representable as a product of matrices of the form \(I + E_{ij}\)?

Verbatim from “Open questions,” page 15 of the authors' 1989 Stanford report CS-TR-1989-1268. Robert W. Floyd and Donald E. Knuth published *Addition Machines* in SIAM J. Comput. 19(2), 329–340 (1990). Page 14 of the report defines \(E_{ij}\) as the matrix with its only 1 at \((i,j)\). The question leaves “efficient” and the dimension regime implicit. Here efficiency means deterministic polynomial bit time for explicitly listed binary entries and variable \(r\). Allow the empty product and consider both index conventions, \(i\ne j\) and unrestricted \(i,j\). [Stanford report](https://purl.stanford.edu/dh384tb3446) · [SIAM DOI](https://doi.org/10.1137/0219022)

Write \(\mathcal A_r\) for the monoid with \(i\ne j\) and \(\mathcal D_r\) for the monoid allowing \(i=j\). Left multiplication adds row \(j\) to row \(i\) for \(i\ne j\) and doubles row \(i\) for \(i=j\). All entries are nonnegative and increase weakly during a product constructed from the identity, with strictly increasing total entry sum. Every diagonal entry stays at least 1. A double has determinant 2, so the determinant-one slice of \(\mathcal D_r\) is exactly \(\mathcal A_r\). Exhaustive backward subtraction and even-row halving decide membership since the entry sum falls at every move. The binary encoding makes a bound in terms of this sum insufficient for polynomial bit time.

## Membership is in NP

Let \(M\) be a member and \(H\) the largest row sum of \(M\). The level of a current row is \(\lfloor\log_2 s\rfloor\), where \(s\ge1\) is its row sum. Starting from \(I\), all levels start at zero, are nondecreasing, and are at most \(L=\lfloor\log_2 H\rfloor\). In any word for \(M\), at most \(rL\) individual steps raise a level, even when some raise it by more than one. Keep those steps individually. Between them, partition the word into intervals with constant levels.

In one such interval, every addition uses a donor of strictly lower level than its recipient. In fact, if the recipient has level \(\ell\), a donor of level at least \(\ell\) would make the new row sum at least \(2^{\ell+1}\). A double always raises a level. Let \(B\) be the left multiplier for the interval, computed by starting from \(I\) and applying just that interval. Induction on the interval shows that \(B_{ii}=1\) and that its only possible nonzero off-diagonal coefficients \(B_{ij}\) have \(\mathrm{level}(j)<\mathrm{level}(i)\). If \(P\) is the state at the start of the interval, the end state is \(BP\). Taking row sums gives \(\sum_j B_{ij}s_j(P)\le H\), and \(s_j(P)\ge1\) gives \(B_{ij}\le H\).

Process recipients \(i\) in decreasing order of level, with arbitrary order among ties. For each nonzero off-diagonal \(B_{ij}\), add \(B_{ij}\) times row \(j\) to row \(i\) in one batched step. Every donor is still its row of \(P\), and row \(i\) is \(P_i+\sum_{j\ne i} B_{ij}P_j\) at completion. This reproduces \(BP\) in at most \(\binom r2\) batched steps. The multiplier for a batch is \(I+kE_{ij}=(I+E_{ij})^k\) since \(E_{ij}^2=0\) for \(i\ne j\).

Consequently there is a certificate with at most \((rL+1)\binom r2+rL\) operations and coefficients at most \(H\). Check the operation syntax and bounds, replay from \(I\) using integer arithmetic and compare with \(M\). One may reject immediately if a replay entry exceeds its target entry, which guarantees polynomial-size intermediate integers. A successful replay expands to a finite generator word, so verification is sound for arbitrary inputs. This proves both languages are in NP.

## NP-hardness on determinant-one matrices with polynomially bounded entries

Reduce from Exact Cover by 3-Sets (X3C). Its input consists of a universe \(X\) of size \(3q\) and an indexed family of \(m\) three-element subsets \(S_s\subseteq X\). It asks whether some of them partition \(X\). X3C is NP-complete (Garey and Johnson, *Computers and Intractability*, 1979, problem SP2). An empty universe is a trivial yes-instance and \(m<q\) is a trivial no-instance. Map those cases to \(I\) and a \(3\)-cycle permutation matrix padded to the output dimension, respectively. A \(3\)-cycle has determinant 1 and zero diagonal.

Use identical labels for rows and columns. They are \(g,t,p\), one \(u_x\) per \(x\in X\), and two labels \(a_s,b_s\) per triple. Write \(e_i\) for the unit row at label \(i\), and \(U_s=\sum_{x\in S_s}e_{u_x}\). Define the target \(M\) by its rows

\[
\begin{array}{c|l}
g & e_g+e_t\\
u_x & e_{u_x}+e_g\\
p & e_p+3e_g\\
a_s & e_{a_s}+U_s\\
b_s & e_{b_s}+e_{a_s}+e_p+U_s+3e_g\\
t & e_t+\displaystyle\sum_{x\in X}e_{u_x}
        +\displaystyle\sum_{s=1}^{m}(e_{a_s}+e_{b_s})+(m-q)e_p .
\end{array}
\]

The output has dimension \(3+3q+2m\) and entries at most \(\max(3,m-q)\). Its determinant is always 1. Let \(d_x\) count the triples containing \(x\). Replace row \(t\) by the integer linear combination

\[
M_t-\sum_s M_{b_s}+\sum_x(d_x-1)M_{u_x}+qM_p .
\]

The coefficient of row \(t\) is 1, so the determinant is preserved. In each token column the new entry is \(1-d_x+d_x-1=0\). In column \(p\) it is \((m-q)-m+q=0\), and in column \(g\) it is \(-3m+\sum_x(d_x-1)+3q=0\), since \(\sum_x d_x=3m\). In each column \(a_s\) or \(b_s\) it is \(1-1=0\), and in column \(t\) it is 1, so the new row is \(e_t\). In the order \(t,g,u_x,p,a_s,b_s\), the new matrix is lower triangular with unit diagonal.

### A cover gives a factorization

Suppose the triples indexed by \(C\) partition \(X\), with \(|C|=q\). Initially all rows are unit rows. Perform the following operations in order.

1. For each \(s\notin C\), add the current \(a_s\) and \(p\) to \(b_s\). These two donors are still unit rows.
2. For each \(s\), add the current \(u_x\) for all \(x\in S_s\) to \(a_s\). These donors are still unit rows.
3. Add row \(g\) to each \(u_x\) once and to \(p\) three times. Then add row \(t\), still a unit row, to \(g\).
4. For each \(s\), add \(b_s\) to \(t\). If \(s\in C\), also add \(a_s\) to \(t\), then add \(a_s\) and \(p\) to \(b_s\). If \(s\notin C\), add the current \(u_x\) for all \(x\in S_s\) to \(b_s\).

Every \(b_s\) ends at its specified target. Row \(t\) gets \(e_{b_s}+e_{a_s}+e_p\) for \(s\notin C\) and \(e_{b_s}+e_{a_s}+U_s\) for \(s\in C\). This gives exactly the target row \(t\).

### A factorization gives a cover

Suppose a word of row operations produces \(M\). Its determinant forces every operation to be a row addition between distinct rows. Every row retains its initial unit coordinate, and a row can receive only donors whose labels occur in the support of its final row. These restrictions follow from entrywise monotonicity.

**The addition to \(g\).** Row \(g\) has only one possible donor, \(t\), and receives it exactly once. At that step row \(t\) must still be the unit row \(e_t\), since the result for \(g\) is \(e_g+e_t\). Thus row \(t\) has had no additions before this step. The only donor of \(u_x\) and \(p\) is \(g\). Their targets have zero \(t\)-coordinate, so all their additions from \(g\) take place before the step. They are already at their final values when row \(t\) starts receiving additions. Each \(a_s\) can receive only its own \(u_x\) rows, and cannot do so after those rows acquire a positive \(g\)-coordinate. Consequently every \(a_s\) is also finished before row \(t\) starts receiving additions.

**Donations carrying \(p\).** Row \(t\) has only two types of usable donors, \(a_s,b_s\). The \(g\)-coordinate would forbid \(g,u_x,p\) whenever row \(t\) can receive an addition. For every \(s\), row \(t\) receives \(b_s\) exactly once, since \(b_s\) alone among the usable donors carries column \(b_s\). At that moment \(b_s\) has \(g\)-coordinate zero. Suppose it carries \(p\). The only way \(b_s\) can acquire \(p\) is to receive \(p\) itself, exactly once. That addition must have happened while \(p\) still had \(g\)-coordinate zero. Row \(b_s\) then has to acquire its entire final \(g\)-coordinate of 3 after donating to \(t\). Its only possible donors after donation are \(a_s,p,u_x\) for \(x\in S_s\), since \(g\) now carries \(t\). Row \(a_s\) has zero \(g\)-coordinate and \(b_s\) has already used \(p\). The required 3 must therefore come from three additions of the current \(u_x=e_{u_x}+e_g\). The three available token coordinates of \(b_s\) each have final capacity 1. All three are filled by these additions, so no token was present at donation. Also, \(b_s\) must already have received \(a_s\) by donation. Otherwise it would have to receive the completed \(a_s=e_{a_s}+U_s\) after donation to acquire \(a_s\)'s label, overfilling all three token coordinates. Thus a donation carrying \(p\) also carries \(a_s\)'s label. The target coefficient 1 at \((t,a_s)\) forbids a separate donation from \(a_s\) to \(t\) in this case. In total such an index contributes zero tokens to \(t\).

**Counting.** Exactly \(m-q\) of the \(b_s\) donations carry \(p\), as they alone account for the \(p\)-coordinate of row \(t\) and each carries at most one. There are \(q\) remaining indices. Each contributes only tokens in \(S_s\), whether by its \(b_s\) donation, its \(a_s\) donation, or both. Each contributes at most three, since the target uses each token at most once. Row \(t\) needs \(3q\) tokens, so each of the remaining indices contributes all three of its tokens and there are no overlaps. The corresponding triples form an exact cover.

The two implications give a polynomial-time many-one reduction even if matrix entries are written in unary. With membership in NP, this proves NP-completeness of both \(\mathcal A_r\) and \(\mathcal D_r\) membership for variable \(r\), including their determinant-one restriction. Hence a deterministic polynomial-bit-time decision algorithm exists exactly if \(\mathsf P=\mathsf{NP}\).

## Dimension two, and counterexamples in higher dimension

In dimension two, \(\mathcal A_2=SL_2(\mathbb N)\), with \(\mathbb N\) including zero. For a nonnegative determinant-one matrix with rows \((a,b),(c,d)\), incomparability means either \(a<c,\ b>d\), which gives negative determinant, or \(a>c,\ d>b\). In the latter case \(1=(a-c)d+c(d-b)\) forces \(a=d=1,\ b=c=0\). Every nonidentity matrix therefore has a dominating row. It is unique because equality of the rows makes the determinant zero. Subtract the largest positive integer multiple of the other row that preserves nonnegativity. The determinant stays 1. The entry sum falls, so reduction reaches \(I\). This is the familiar two-dimensional Euclidean factorization. For the bit-time bound, consecutive maximal steps must alternate recipients. If the row sums before a pair are \(a'\ge b'\), after the first step they are \(a''\le a'-b'\) and \(b'\). After the second the total is at most \(a''+(b'-a'')=b'\le(a'+b')/2\). There are \(O(\log H)\) batches. The generation result appears explicitly in Nathanson, *Free monoids and forests of rational numbers*, §2. [Nathanson](https://arxiv.org/abs/1406.2054)

In dimension three, let

\[
A=\begin{pmatrix}1&1&1\\1&1&0\\1&2&2\end{pmatrix},
\qquad
B=\begin{pmatrix}1&1&1\\1&1&0\\0&1&2\end{pmatrix}.
\]

Matrix \(A\) reduces to \(I\) by subtracting row 1 from row 3, row 3 from row 1, row 1 from row 2, and row 2 from row 3 in that order. Subtracting row 2 from row 3 at the start instead gives \(B\) with positive diagonal and determinant 1. Its only nonnegative subtraction is row 1 minus row 2, which makes the first diagonal entry zero. Every member other than the identity needs at least one member predecessor, and every predecessor in the monoid has positive diagonal. Hence \(B\) is a nonmember. Padding with an identity block extends the obstruction to \(r\ge3\), since any cross-block addition would create a forbidden nonzero entry. This proves strict containment in \(SL_r(\mathbb N)\) and disproves greedy subtraction even when each greedy step preserves positive diagonal.

If doubling is allowed, greedy subtraction already fails in dimension two. The rows \((3,1),(4,4)\) reduce to the identity by halving row 2 twice, subtracting row 2 from row 1, halving row 1, and subtracting row 1 from row 2. The alternative first step subtracting row 1 from row 2 gives \((3,1),(1,3)\). Neither row dominates the other and neither can be halved. The variable-dimension reduction gives no fixed-dimension hardness result.

