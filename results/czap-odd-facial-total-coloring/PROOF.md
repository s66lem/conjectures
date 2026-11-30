# Proof: connected outerplane graphs with triangular internal faces need at most 11 colors

Source: J. Czap, *Odd facial total-coloring of maximal plane and outerplane graphs*,
Contrib. Math. 10 (2024) 20–24, doi:10.47443/cm.2024.045, Problem 2.1.

## Definitions

A *facial total-coloring* of a plane graph colors vertices and edges so that adjacent vertices,
an edge and its endvertices, and facially adjacent edges (adjacent and consecutive around their
common vertex) get different colors. It is *odd* if for every face $f$ and color $c$ the number of
elements (vertices and edges) incident with $f$ of color $c$ is $0$ or odd. $\chi''_o(G)$ is the
least number of colors.

Let $G$ be a connected outerplane graph whose internal faces are all triangles, with outer face $O$.
Every vertex lies on $O$. An edge lies on $O$ unless it is a *chord*, i.e. lies on two triangles.

**Theorem.** $\chi''_o(G) \le 11$. The bowtie (two triangles sharing a vertex) and two triangles
joined by a bridge have $\chi''_o = 11$. Hence Problem 2.1 has a negative answer.

## Combinatorial model

$G$ with $n \ge 2$ vertices is described by the list of corners $(p, c, q)$ of $O$ (the walk of $O$
passes $p \to c \to q$) and the list of triangles. Facially adjacent edges are exactly the two edges
at a corner of some face. Every such map arises from $K_2$ by two operations:

- *pendant*: a new vertex $x$ in an outer corner $(p, u, q)$; the corner becomes
  $(p, u, x), (u, x, u), (x, u, q)$;
- *ear*: a new vertex $x$ on an outer side $a \to b$, with corners $(p, a, b), (a, b, q)$; these
  become $(p, a, x), (a, x, b), (x, b, q)$, and $a b x$ is a new triangle.

Conversely, such a map with $n \ge 3$ has a pendant vertex or a degree-2 vertex on exactly one
triangle (a leaf block is $K_2$, or a triangulated polygon with an ear vertex other than its cut
vertex); deleting it reverses one of the operations. `verify.py` checks that for $n \le 6$ the
generated maps coincide with all genus-0 rotation systems of connected simple graphs in which one
face contains every vertex and the others are triangles.

Along the construction, every edge $e$ satisfies $W(e) + T(e) = 2$, where $W(e)$ counts the sides of
$O$ on $e$ and $T(e)$ the triangles containing $e$; $|E| = n - 1 + t$ for $t$ triangles; triangles
have distinct vertex sets. Consequently the number of elements on $O$ is
$N = n + |\{e : W(e) \ge 1\}|$.

## Step 1: Czap's Lemma

Call a facial total-coloring *nice* if every triangle is rainbow. Two elements are *dependent* if
they must differ in a nice coloring (adjacent vertices, an edge and an endvertex, facially adjacent
edges, or two elements of one triangle).

**Lemma.** $G$ has a nice coloring with colors $\{0, \dots, 5\}$.

By induction on the construction. For a pendant $x$ at corner $(p, u, q)$: the edge $ux$ avoids the
colors of $u$, $pu$, $uq$, and $x$ avoids the colors of $u$, $ux$. For an ear $x$ on $a \to b$
with corners $(p, a, b), (a, b, q)$: $ax$ avoids $a, b, ab, pa$; $xb$ avoids $a, b, ab, bq, ax$;
$x$ avoids $a, b, ab, ax, xb$. At most five colors are excluded each time.

## Step 2: bad colors

A color is *bad* if it occurs an even, positive number of times on $O$. Recoloring one outer element
of a bad color with a fresh color keeps the coloring nice and makes both colors odd on $O$. Repeating
this for every bad color gives an odd facial total-coloring with $k + |B|$ colors from a nice
$k$-coloring with bad set $B$. (Internal faces stay rainbow, hence odd.)

If at most five of the six colors are bad, this gives at most 11 colors. Assume all six are bad.
Then each color occurs an even number $\ge 2$ of times on $O$, so $N \ge 12$ and $N$ is even.

## Step 3: ends

By induction on the construction, $G$ is $K_2$, a triangle, or has two non-adjacent *ends*, where
an end is a pendant vertex or an *ear vertex* $z$: $z$ has exactly two neighbors $z_1, z_2$ and lies
on exactly one triangle, $z z_1 z_2$. (A new vertex is an end; an old end stays an end unless the
operation attaches to it; for an ear on $a \to b$ the two old ends cannot both lie in
$\{a, b\}$ because they are not adjacent.) $K_2$ and the triangle have $N = 3$ and $N = 6$.

Every element dependent on an ear vertex $z$ lies in its triangle. Every element dependent on a
pendant vertex $z$ with neighbor $u$ is $u$ or $zu$.

## Step 4: three recolorings

Each recoloring keeps the coloring nice, and Step 2 finishes with at most 11 colors.

1. **Pendant vertex $z$.** Give $z$ a color $\beta \ne \varphi(z), \varphi(u), \varphi(zu)$.
   The colors $\varphi(z)$ and $\beta$ become odd on $O$: four bad colors, at most $6 + 4 = 10$.
2. **Ear vertex $z$ whose opposite edge $z_1 z_2$ is a chord.** Give $z_1 z_2$ the fresh color 6
   (it is not on $O$), then give $z$ the old color $\kappa$ of $z_1 z_2$. Only elements of the
   triangle depend on $z$, and none of them now has color $\kappa$. The colors $\varphi(z)$ and
   $\kappa$ become odd and color 6 does not occur on $O$: at most four bad colors among seven,
   at most $7 + 4 = 11$.
3. **Three pairwise independent outer elements of distinct colors.** Give all three the fresh
   color 6. It occurs three times on $O$ and at most once in each triangle; their three old colors
   become odd: at most $7 + 3 = 10$.

## Step 5: finding a recoloring

Take two non-adjacent ends $z, w$. If one is pendant, use recoloring 1. Otherwise both are ear
vertices, with triangles $z z_1 z_2$ and $w w_1 w_2$; non-adjacency gives
$w \notin \{z, z_1, z_2\}$ and $z \notin \{w, w_1, w_2\}$. If an opposite edge is a chord, use
recoloring 2. Assume both $z_1 z_2$ and $w_1 w_2$ lie on $O$, i.e. each lies on one triangle only.

The ear edges $z z_i$ lie on one triangle, so they lie on $O$. Dependencies:

- $z$ depends only on elements of $z z_1 z_2$; similarly for $w$.
- A vertex $y \notin \{z, z_1, z_2\}$ is independent of $z z_i$.
- If $z z_i$ and $w w_j$ are dependent, they are facially adjacent (no triangle contains both),
  so they share a vertex, and then $z_i = w_j$.

**Case A: a vertex $y$ outside both triangles.** Let $\gamma = \varphi(y)$.
If $\varphi(z) \ne \gamma$, one of $w, w w_1, w w_2$ (three distinct colors) avoids $\gamma$ and
$\varphi(z)$, and it forms an independent triple with $z$ and $y$. The case $\varphi(w) \ne \gamma$
is symmetric. If $\varphi(z) = \varphi(w) = \gamma$, look for $i, j$ with $z_i \ne w_j$ and
$\varphi(z z_i) \ne \varphi(w w_j)$; then $z z_i, w w_j, y$ is an independent triple (the colors
differ from $\gamma$ because the triangles are rainbow). If no such pair exists, the four pairs are
covered by the two matchings "equal color" and "$z_i = w_j$"; both are partial matchings, so both
are perfect and $\{z_1, z_2\} = \{w_1, w_2\}$. Then $z_1 z_2$ lies on two triangles, a
contradiction.

**Case B: every vertex is in $\{z, z_1, z_2, w, w_1, w_2\}$.** Every triangle is one of the two
ear triangles: a triangle through $z$ or $w$ is that ear's triangle, and a triangle on
$\{z_1, z_2, w_1, w_2\}$ contains $z_1 z_2$ or $w_1 w_2$, which would then lie on two triangles.
So $t = 2$ and $|E| = n + 1$. If some edge is a chord, it lies on both ear triangles, which then
share two vertices; then $n \le 4$ and $N \le n + |E| \le 9 < 12$. Otherwise every edge is on $O$
and $N = n + |E| = 2n + 1$ is odd. Both contradict Step 2.

This proves $\chi''_o(G) \le 11$. ∎

## Lower bounds

In an odd facial total-coloring every triangle is rainbow: within a triangle only a vertex and the
opposite edge do not conflict, and if they share a color, the odd count gives a third element of
that color, which conflicts with one of them.

- **Bowtie** (triangles $T_1, T_2$ sharing vertex $v$; all 11 elements on $O$). With 10 colors the
  two rainbow triangles share at least two colors, so some shared color $k \ne \varphi(v)$. Then $k$
  occurs exactly twice on $O$, which is not allowed.
- **Two triangles and a bridge $e$** (13 elements, all on $O$). With 10 colors two distinct colors
  are shared by the triangles. Each occurs twice in the triangles, so each must also be the color
  of $e$, which is impossible.

Both graphs therefore have $\chi''_o = 11$.
