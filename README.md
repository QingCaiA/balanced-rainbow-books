# When the spine costs one path

**Completely balanced edge-colourings and [Erdős Problem 811](https://www.erdosproblems.com/811)**

[中文成果说明](README.zh-CN.md) · [Paper and proofs](PAPER.md) · [Lean correspondence](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification transcript](verification/check.txt)

Take $K_{2,5}$ with three leaves at one pole. Replace one leaf and its edge by the edge joining the poles. Each graph has 13 edges. In sufficiently large completely balanced 13-colourings the first is forced rainbow. The second can be avoided at arbitrarily large orders. [Checked statement](verification/check.txt#L298)

## Exact classification on an infinite sequence

Let $n=md+1$ and require exactly $d$ incidences **at every vertex in every colour** of $K_n$. All edges of a rainbow copy must differ in colour. Put $s=(3^k-1)/2$ and $m=3s+1$, for $k\ge1$. Start with either core below. Add vertices one at a time with zero or one edge to earlier vertices, following any fixed plan. Require $m$ total edges.

| Starting graph | Forced at every sufficiently large admissible order iff |
| --- | --- |
| $K_{2,r}$ | $r\le s+1$ |
| $B_r$, obtained by joining the poles of $K_{2,r}$ | $r\le s$ |

The [classification](Books/Classification.lean) allows arbitrary tree attachments and extra forest components. The positive side holds for $d\ge\max(3,v(G))$. The negative side uses the same sequence of ternary colourings for all excluded targets at each fixed $m$.

[Uniform bounds](Books/Forcing.lean) also apply off this sequence. For $s\ge1$, $m\ge3s+1$ and $d\ge3$, a rainbow $K_{2,s+1}$ exists. At $m\ge3r$ and $r,d\ge1$ a rainbow $B_r$ exists with any first pole prescribed.

## Resilience at equality

For $m=3s+1$, each ordered pair $x,y$ can lose its own set of candidate middle vertices $z$ with differently coloured $xz,yz$. If no pair retains a rainbow $K_{2,s+1}$, the number of deleted candidates summed over ordered pairs is at least $d^3-nd$. The [removal theorem](verification/check.txt#L319) uses the degree deficit of an active colour and a mixed four-walk count. It yields [pole-pair resilience](verification/check.txt#L325) and a [global recolouring bound](verification/check.txt#L337).

The six-colour $K_{2,3}$ case and the general classification remain outside the scope. Separate antecedents include the [seven-colour argument](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/K23Uniform.lean) and the [ternary bipartite construction](https://arxiv.org/pdf/1507.07381#page=11). No claim of worldwide priority, first formalisation or peer review is made.

## Reproduction

Use Lean 4.19.0 (commit `6caaee842e94`), Git, Python 3.10+ and the pinned [Lake packages](lake-manifest.json). In a fresh checkout with elan, run

~~~sh
lake exe cache get
python verify.py
python experiments.py
~~~

If all nine pinned dependency checkouts and their compiled libraries are available, put the pinned Lean on PATH and replace the first two commands with

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The latter route was tested. The script verifies dependency revisions and checks tracked changes. It compiles all project modules in a fresh directory with one Lean worker, treating warnings as errors. Pass `--record` to write [verification/check.txt](verification/check.txt) after success. External dependencies are trusted at their pinned builds. They are not recompiled or replayed.

* [Audit.lean](Audit.lean) prints definitions and checks 48 named public statements and their transitive axioms individually. The aggregate audit covers every library declaration. Only propext, Quot.sound and Classical.choice occur.
* [Replay.lean](Replay.lean) loads only external imports into the second environment. It submits all 267 declarations across 11 modules, including 227 theorem declarations, to the Lean kernel. Project axioms and unsafe or partial declarations are rejected. This is a second pass using the same kernel.
* [experiments.py](experiments.py) independently computes matching sizes on small examples. [Output](verification/experiments.txt) is illustrative. The formal proofs do not call the experiment or depend on its output.

QingCaiA · 13 December 2026. OpenAI Codex contributed mathematical research, proofs, implementation, verification, searches and writing. [MIT for code and CC BY 4.0 for text](NOTICE.md).
