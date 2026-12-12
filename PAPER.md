# When the spine costs one path

### Completely balanced colourings, rainbow books and the Erdős–Tuza problem

QingCaiA · 13 December 2026 · [formal statements](CLAIMS.md) · [literature and scope](PRIORITY.md) · [credits](NOTICE.md)

## 1. Results

Write $K_{2,r}$ as two poles joined by $r$ internally disjoint paths of length two. The book $B_r$ adds the edge joining the poles, called the spine. Copies are non-induced. Rainbow always means that **all** edges of the copy have distinct colours.

Let $n=md+1$. Every vertex of our edge-coloured $K_n$ has degree exactly $d$ in each of $m$ specified colours. We take $m,d\ge1$. In particular, quantification over colourings at an infeasible order is harmless. For a target $G$, write $\mathcal E(G)$ for the assertion in [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060%2808%2970377-7) in the graph-by-graph form of [Problem 811](https://www.erdosproblems.com/811). With $m=e(G)>0$, every such colouring contains a rainbow $G$ for every sufficiently large $n\equiv1\bmod m$. At these orders a lower bound of $d$ on every vertex-colour degree forces equality by summation. Forcing a smaller pattern in a larger palette will be an intermediate statement.

**Theorem 1 (two thresholds at the same edge count).** Put $q_j=(3^j-1)/2$. Fix $k\ge1$, $s=q_k$ and $m=q_{k+1}=3s+1$. Start with one of the two patterns above and add vertices in any specified order. Each new vertex starts a component or sends a single edge to a specified earlier vertex. Require exactly $m$ edges in the final graph $G$. Then

| Initial pattern | Necessary and sufficient for $\mathcal E(G)$ |
| --- | --- |
| $K_{2,r}$ | $r\le s+1$ |
| $B_r$ | $r\le s$ |

The plan may place trees at any vertices and add independent forest components. The positive side holds for $d\ge\max(3,v(G))$. In the negative cases a single sequence of colourings works simultaneously for all excluded sizes and plans. The allowed edge counts begin $4,13,40,121,\ldots$.

For $k\ge2$, start with $K_{2,s+1}$ and $s-1$ pendant edges at its first pole. Replace one pendant edge and its leaf by the spine. The property changes from true to false. At $m=13$, these are $K_{2,5}$ with three leaves and $B_5$ with two leaves. These are graphs of slightly different orders. The shared parameter is the number of edges.

**Theorem 2 (uniform core bounds).** For an arbitrary palette size, the following hold.

1. For $r\ge1$ and $m\ge3r$, there is a rainbow $B_r$ with a prescribed first pole.
2. For $s\ge1$, $m\ge3s+1$ and $d\ge3$, there is a rainbow $K_{2,s+1}$. The degree-two exception cannot be removed uniformly.
3. At $m=q_{k+1}$, arbitrarily large orders admit simultaneous avoidance of $B_{s+1}$ and $K_{2,s+2}$. At the base order $3^{k+1}$ even $K_{2,s+1}$ can be avoided.

**Theorem 3 (removing columns at the critical palette).** Let $s\ge1$, $m=3s+1$. For every ordered pair of distinct vertices $x,y$, let $P_{xy}$ be the set of $z\notin\{x,y\}$ for which $xz,yz$ differ in colour. Retain any $U_{xy}\subseteq P_{xy}$. If no pair has $s+1$ retained columns whose $2(s+1)$ edges are globally rainbow, then

$$
\sum_{x\ne y}|P_{xy}\setminus U_{xy}|+nd\ \ge\ d^3. \tag{1}
$$

The choices can depend on the entire colouring and on the ordered pair. They need not arise from any one set of deleted edges. Two concrete guarantees follow.

* If $nd+n(n-1)h<d^3$, some fixed pole pair survives **every** ban on at most $h$ middle vertices.
* List unavailable incidences at each pole $x$ by a set $E_x$. If $nd+2n\sum_x|E_x|<d^3$, there is a rainbow $K_{2,s+1}$ using none of them. This covers arbitrary edge deletions and recolourings with both incidences of each changed edge listed. No regularity of the resulting colouring is needed.

The strict budgets are sufficient. We have no optimality assertion for them. For small $d$ they can be empty. The finite conclusion of Theorem 2 uses the exact equality argument below.

## 2. Column capacity and its deficit

For a fixed pair of poles, each column $z$ of $P_{xy}$ gives the two-element set $e_z=\{f(x,z),f(y,z)\}$. Equal columns at different middle vertices keep their multiplicity. In any retained family $R$, a colour has degree at most $2d$. Selecting disjoint sets gives precisely the two distinctness requirements on rainbow paths. For a book, discard all columns containing $f(x,y)$ before making the selection.

**Lemma 4.** In any indexed family of two-element sets of maximum degree at most $2d$, let $p$ be an upper bound for the size of a matching and $M$ the number of indices. Then $M\le3dp$. For every colour $a$ of positive degree,

$$
2d-\deg(a)\ \le\ 2(3dp-M). \tag{2}
$$

If $M=3dp>0$, some colour has degree $2d$ with only two possible partners.

**Proof.** Take a maximum matching of size $t$ and write $W$ for its colours. Every column meets $W$. For a matched pair $u,v$ let $X_u,X_v$ count the columns joining the corresponding endpoint to a colour outside $W$. If only one side has such columns then $X_u+X_v<2d$, as the matched pair consumes a slot. If both sides do, every outside neighbour on one side must equal every outside neighbour on the other. Two different ones give an augmentation. Thus all these columns use a single outside colour $w$ and $X_u+X_v\le\deg(w)\le2d$. Summing

$$
\deg(u)+\deg(v)+X_u+X_v\le6d
$$

over matched pairs counts each column exactly twice. This proves the first bound. At equality each pair attains equality, so both sides reach outside and their common neighbour is full with only those two partners.

One can require any active $a$ to be covered by a maximum matching. If it is missed, take an incident column $ab$. Its other endpoint is matched, and replacing that matched column by $ab$ preserves size. Now the unused degree of $a$ is at most the slack in the sum, proving (2). In particular every active colour is full at equality. $\square$

There are other routes to the numerical bound. For example [Shannon's multigraph edge-colouring theorem](https://doi.org/10.1002/sapm1949281148) splits the family into at most $3d$ matchings. A proper two-row bound also follows from [Keevash, Mubayi, Sudakov and Verstraëte, Lemma 2.3](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-journal.pdf#page=7). For the specific matching cap two, [6l5uar](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/K23Uniform.lean) gives an equality analysis and stronger small-degree results. Our use of (2) below is quantitative, for arbitrary matching caps and separately thinned arrays.

## 3. Why the endpoint count improves at equality

Fix $x$. Counting first by the middle vertex $z\ne x$ gives exactly

$$
\sum_{y\ne x}|P_{xy}|=(n-1)(m-1)d. \tag{3}
$$

Indeed, at $z$ we may choose any neighbour with colour different from $zx$. There are $(m-1)d$ choices, none equal to $x$.

Choose $y$ with at least the mean. To obtain pages, discard at most $2(d-1)$ columns for the spine. Any further set of $b$ forbidden middle vertices costs at most $b$. By Lemma 4 we have $r$ pages whenever

$$
3d(r-1)+2(d-1)+b < (m-1)d.
$$

This proves the first assertion of Theorem 2 and the stronger form with deletions. The same $y$ works for every such deletion.

For the second assertion suppose the desired biclique is absent. For every pair $|P_{xy}|\le3ds$. Since the mean in (3) is at least that number, **every pair attains equality**. The spine colour has degree at most $2(d-1)$ in its array, hence is absent by (2). Thus $f(x,z)=f(x,y)$ forces $f(y,z)=f(x,y)$ on any distinct three vertices. This closure is global and uses the equality at all pole pairs.

It follows that no two columns of $P_{xy}$ have the same ordered pair of colours. Otherwise their middle vertices would be joined by both colours, by closure at $x$ and at $y$. Lemma 4 gives a full colour with at most two partners. With either order it occurs at most four times, so $2d\le4$, a contradiction. This argument requires no classification of the equality designs at degree two.

## 4. Turning local slack into a global removal bound

Now $m=3s+1$. Work under the avoidance assumption of Theorem 3. Set $\delta_{xy}=3ds-|U_{xy}|\ge0$ for $x\ne y$. For colour $a$, write $N_a(x)$ for its neighbourhood at $x$ and

$$
L_a(x,y)=|N_a(x)\cap N_a(y)|.
$$

The following is the point at which counting columns alone would lose the conclusion. For **any two fixed distinct colours** $a,b$ and $x\ne y$,

$$
L_a(x,y)L_b(x,y)\ \le\ d\delta_{xy}. \tag{4}
$$

Indeed an active colour $a$ in the retained array has degree at most $2d-2L_a(x,y)$. Every common neighbour spends two of the original incidences and gives no eligible column. By (2), $L_a(x,y)\le\delta_{xy}$. The other factor is at most $d$. This also treats the case where only $b$ is active. If both colours are silent, the retained set misses the two disjoint $d$-sets $N_a(x),N_b(x)$ in the first row. It has size at most $(m-2)d$, giving $\delta_{xy}\ge d$. This proves (4) in all cases.

There is a lower bound for the very same mixed product, now including the diagonal. Let $A,B$ be the symmetric zero-one adjacency matrices of the two colours, with zero diagonal. Let $R_{ij}$ count the middle vertices of walks with colours $a,b$ in that order from $i$ to $j$. Expanding the squares and exchanging the roles of the two endpoints and the two middle vertices gives

$$
\sum_{z,w} L_a(z,w)L_b(z,w)
=\sum_{i,j}\left(\sum_z A_{iz}B_{jz}\right)^2
=\sum_{i,j}R_{ij}^2\ \ge\ d^4. \tag{5}
$$

The last step is Cauchy–Schwarz on $n^2$ entries of sum $nd^2$. The diagonal on the left contributes $nd^2$. By (3), for each fixed $x$,

$$
\sum_{y\ne x}\delta_{xy}
= \sum_{y\ne x} (|P_{xy}|-|U_{xy}|).
$$

Thus (4) and (5) yield (1) after division by $d$. In particular the deficits may vary from pair to pair. Requiring them all to be small would have introduced an unjustified uniformity assumption.

If every pole pair could be destroyed by banning at most $h$ middle vertices, choose one such ban separately for each pair. The total loss is at most $n(n-1)h$, proving the first consequence. For unavailable incidences take $U_{xy}=P_{xy}\setminus(E_x\cup E_y)$. The total loss is at most $2n\sum_x |E_x|$ by the union bound, even allowing the diagonal in this upper estimate. The surviving edges keep their old colours under any modification confined to the listed incidences. This proves Theorem 3.

## 5. An obstruction on every spine at once

In dimension $j=k+1$, use the affine space $\mathbb F_3^j$ as the vertex set. For $x\ne y$ give $xy$ the direction $[y-x]$, where $[u]=\{u,-u\}$. This is symmetric. For each nonzero direction $[u]$ the neighbours of $x$ in that colour are $x+u,x-u$, distinct since $2u\ne0$. Hence $d=2$ and $m=(3^j-1)/2$.

Fix a spine $xy$, let $a=y-x$, and put $u=z-x$ for a candidate page. A rainbow page has $u\notin\{0,a,-a\}$. Its two legs use two members of

$$
D_a(u)=\{[u],[u+a],[u-a]\}.
$$

These are three distinct, nonzero directions different from $[a]$. For example $[u]=[u+a]$ would give $a=0$ or $2u=-a$, the latter giving $u=a$. Shifting $u$ by $a$ gives the other comparisons. The triple is unchanged by shifting $u$ by $a$ or negating it. Any two such triples with a common member therefore coincide. Two pages in one triple cannot have disjoint leg colours. So $r$ rainbow pages require $3r\le m-1$.

In this base every eligible two-edge path also avoids the spine colour. In fact a leg of that colour would put all three points on the same three-point affine line, making both legs the same colour. The base therefore misses $K_{2,s+1}$ as well. This last statement will **not** be propagated to larger orders.

### Products

For two colourings $f,g$ on $X,Y$ with the same palette, colour pairs in $X\times Y$ by $f$ on different first coordinates and by $g$ within one fibre. If the degrees were $d_f,d_g$ the new degree is $|Y|d_f+d_g$ in each colour.

The triple condition on rainbow pages is closed under this product. For a spine inside one fibre every rainbow page stays inside that fibre, as the two outside legs would coincide. For a spine across two fibres a page must use a third fibre, since a leg would otherwise repeat the spine. Projecting gives a rainbow page in the first factor. In either case use the triples of that factor, with the same disjointness rule. This proves the claim for all powers, without assuming that arbitrary rainbow-free patterns survive a product.

The $\ell$-fold product has order $(3^{k+1})^\ell$ with the same $m$. The book bound remains $s$. A rainbow family of two-edge paths can use the spine colour in at most one column. Removing it leaves pages, giving at most $s+1$ paths. This proves the simultaneous negative assertion, including unbounded host order. Together with Section 3 it gives the sharp eventual guarantees. Arbitrarily large witnesses suffice for non-forcing. There is no assertion of an avoiding colouring at every order.

## 6. Passing to exactly as many colours as edges

Start with the two poles followed by the $r$ chosen middle vertices in an arbitrary order. Every subsequent vertex either starts a new tree or specifies a parent among earlier indices. These steps specify the target including every attachment site. There are $2r$ core edges, one more if the spine is required, then one edge for each parent step. For a fixed plan this sum is $m$, exactly the palette size. The number of vertices $v$ counts all steps including new roots.

Having embedded the core, keep the set of colours already used by the whole embedding. A root can be placed at any unused vertex. Before a parent step fewer than $m$ colours have been spent. Pick an unused colour and one of its $d$ neighbours of the designated parent outside the embedded set. For $d\ge v$ such a choice exists, and all choices preserve global distinctness. Restriction to the core proves the converse. This elementary extension is included to track quantifiers. It is available independently of the new estimates.

Now apply the bounds in Section 3 to $m=3s+1$ and, for smaller patterns, keep the required number of columns. Section 5 rules out every larger pattern along the indicated sequence. This proves Theorem 1. For the exchange of a leaf and a spine both edge counts are $3s+1$. The unspined size $s+1$ meets its bound while the spined size exceeds its bound by one.

## 7. Scope and attribution

In the prescribed-count problem of [Wu and Yan](https://arxiv.org/abs/2309.05606), a colouring realising a given vector may be chosen. Here the input is an arbitrary locally regular colouring. No prescribed-count existence theorem produces that input. The transferable operation is to encode colours as intersecting marks, retain the full set of competing choices, and charge deletions before extracting a disjoint family. Here the accounting is per pair of poles and per active colour. The product of overlaps in (4) makes it comparable with the global identity (5). The matching argument by itself stops exactly at the mean. Equality alone gives no allowance for positive losses.

For the ternary comparison see [Gilboa and Hefetz, pp. 11–12](https://arxiv.org/pdf/1507.07381#page=11), who use oriented differences in a proper bipartite colouring. For the product operation see [Axenovich and Clemen](https://doi.org/10.1002/jgt.23063). The contributions under consideration are the precise balanced-host conclusions and their combination with (1). The finite and asymptotic boundaries, the relation to the seven-colour proof, and limitations of the search are detailed in [the literature record](PRIORITY.md). In particular the six-colour $K_{2,3}$ case and a general classification in Problem 811 are outside the conclusions.
