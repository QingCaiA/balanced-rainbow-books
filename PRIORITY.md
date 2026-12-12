# 逐项查新与适用边界

核对日期为 2026 年 12 月 13 日，北京时间。对象是[正文](PAPER.md)和[正式声明](CLAIMS.md)中的具体量词。查新只判断所见来源之间的包含关系。未请外部研究者评审，未向期刊投稿。

## 1. 原问题的时间与量词

* [T. F. Bloom 的 #811](https://www.erdosproblems.com/811)及其 [Er91 索引](https://www.erdosproblems.com/search_bib/Er91?sources_only=1)将线索追溯到 1991 年，记载 Erdős 将问题归于自己、Pyber 和 Tuza。该页另引 1993、1996 年资料，特别提到六色六环和四点团。没有核定最早口头提出的日期。
* [P. Erdős 与 Zs. Tuza，Rainbow Subgraphs in Edge-Colorings of Complete Graphs](https://doi.org/10.1016/S0167-5060%2808%2970377-7)，Annals of Discrete Mathematics 55 (1993)，81–88，问题 1 见第 81 页。原文以最小色度门槛的有限性询问所有图。以 [1993 章的逐页记录](https://erdosproblems.ai/wiki/library/ramsey_theory/erdos_tuza_1993_rainbow_subgraphs_edge_colorings_complete_graphs)、[Clemen–Wagner 的问题 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i3p17/pdf#page=1)、[Axenovich–Clemen 的问题 1.1](https://doi.org/10.1002/jgt.23063)及数据库原页互核。出版商 1993 年章节的完整排版原件未在本次独立逐页重读。
* $m=e(G)>0$，$n=md+1$。每点总度为 $md$，故各色度至少 $d$ 就是各色度均为 $d$。取 $m>1$ 时这也等于数据库的 $\lfloor n/m\rfloor$。本文分类的 $m\ge4$。取某一个配额向量，或只控制每种颜色的全图边数，均不足以支持第 3、4 节的证明。我们证明的是逐图分类的一部分。对所有规模去掉同余限制、任意最小色度门槛和整部 #811 均未解决。

## 2. 必须先排除的已知情形

| 来源 | 具体范围与比较 |
| --- | --- |
| [Clemen 和 Wagner，2023-08-11，定理 2](https://doi.org/10.37236/11965) | 每个正整数 $\ell$ 都有六色均衡的 $K_{13^\ell}$ 避开彩虹 $K_4$。本文的 13 是颜色数，不是那个六色基例的顶点数。 |
| [Axenovich 和 Clemen，2022-09-28 初稿](https://arxiv.org/abs/2209.13867)，[JGT 106 (2024), 57–66](https://doi.org/10.1002/jgt.23063) | 定理 1.2 排除密度一的团阶。出版版定理 1.4 明写 $q\ge8$ 且 $q\equiv2,3\pmod4$ 的团，早期稿下限有差别。论文另处理大团子图和额外颜色的变体。均衡字典积已有，不能据团的保持性直接断言二部图也保持。 |
| [Kitamura，2026-09，版本 08db498](https://github.com/KitaKen1/erdos-811-lean/tree/08db49838fe629ed1d9b9d1190d5091c2bbbb407) 与 [UCLA 等公开手稿](https://github.com/uclanlp/continual-graph-memory/blob/23367c6568c344d9c4dbf59be3f39b39f5d54324/results/erdos_811.pdf) | 对所有 $q\ge4$ 的团已有公开证明主张。前者提供 Lean 源码。后者[仓库说明](https://github.com/uclanlp/continual-graph-memory/tree/23367c6568c344d9c4dbf59be3f39b39f5d54324)提示有未附计算。本文未重验这些独立工程。 |
| [6l5uar，2026-12-06，e110923](https://github.com/6l5uar/erdos-811/tree/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2) | [原稿](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/paper/erdos811.tex)列出不含孤立点且 1 至 5 条边的 45 个图均肯定，六边时 63 个肯定、一个否定、四个当时未决。空核、三角形、四环、菱形、五环、房子图及其森林扩张已有正向结果。还给出七色的两个三角形及蝴蝶图反例、八色起的正向结果、部分完全三部图与稠密图反例。其表格的开放状态须与更晚资料分开。 |
| [samsonmaximus，2026-12-08，b5665b6](https://github.com/samsonmaximus/c6-proof/tree/b5665b6102434d8deb57fce51865753026abad4d) | 六色 $C_6$ 大规模肯定的公开证明主张。其说明列出 1,835 次 native_decide 检查。本文既未复验也未导入。 |
| [coleski，2026-09](https://github.com/coleski/erdos811-class-a/tree/32932d01877b4bd1f6b94f4bad0fa588172de864) 与 [Cinna Davis、GPT-6.3 Astra，2026-12-12](https://itsdavis.com/solved-conjectures/results/erdos-tuza-rainbow-triangles/proof/) | 前者给归约，后者报告六色 $2K_3$ 在 $d\ge104$ 时成立，有整数证书及[审计说明](https://itsdavis.com/solved-conjectures/results/erdos-tuza-rainbow-triangles/audit/)。[相关奇偶割障碍](https://itsdavis.com/solved-conjectures/docs/research-results/erdos-tuza-rainbow-triangles/)提示对某些使用全色的欧拉图不能期待统一的强鲁棒性。本文没有把核心的抗删结论外推给最终的每一个带树目标。 |

以上是外部文献或公开工程的主张，未由本库的 Lean 证明背书。六色 $K_{2,3}$ 的特殊情况与本文的充分条件相差一色。这里没有给出它的判定。

## 3. 各项结论和最近的前作

### 容量、等号、抗删除

[Shannon 1949](https://doi.org/10.1002/sapm1949281148) 的多重图边着色定理已够推出正文引理 4 的数值上界。另一条路线是按两行分别复制颜色，形成最大度至多 $d$ 的二部多重图。用二部图边着色分成 $d$ 层，每层两行内各自无重复，列内也无重复。[Keevash、Mubayi、Sudakov、Verstraëte 2007，引理 2.3](https://people.maths.ox.ac.uk/keevash/papers/rainbow-turan-journal.pdf#page=7)在两行时给出同一系数 3。由此加平均即可得到正文的书图正界及严格超过局部界时的普通二部图正界。预先去掉书脊色、再减去有限列数也是直接计数。没有对这些单独主张新方法。

最接近的是 [6l5uar 的 K23Uniform.lean](https://github.com/6l5uar/erdos-811/blob/e11092399de5a6ebe5d1db57aa4ef1a9587b1af2/lean/Erdos811/K23Uniform.lean)。该文件开头列出 no_3matching_nonloop_bound、hasRainbow_K23_m7_ge3 和低度分支，相关 TeX 中也有 Tutte–Berge 证明。它已将匹配数至多二时的等号结构、七色的同色闭合及抽屉论证用于 $K_{2,3}$，而且在 $m\ge7$ 时做到 $d\ge1$ 无例外。我们的七色结论在低度更弱，不能算改进。一般匹配数的等号结论可沿其思路或标准匹配理论继续推广。本文给出统一证明并为无穷多组参数配上匹配的反例。

更有区别的是[删除下界](Books/Resilience.lean)。最初的平均恰等于容量，少量逐对删列就能使“处处等号”的前提失效。我们只追踪两个任取的不同颜色。把一个活跃色换入最大匹配后，它的空余度数至多是容量缺口的两倍。结合两色都不活跃时第一行的损失，得到正文式 (4)，再与相同两色的四步闭游走总数式 (5) 对接。该论证容许不同端点对互不一致的保留集，推出 $d^3-nd$ 的总损失下界及两种具体抗扰动结论。换入、增广路和 Cauchy–Schwarz 本身均为经典手段。没有发现上述定量组合已在所查先例中给出，也没有证明旧工具经过新的组合不可能得到它。

### 三元方向、放大与分类

[Gilboa 和 Hefetz，2015-07-27 初稿](https://arxiv.org/abs/1507.07381)，[第 11–12 页，式 (6) 后](https://arxiv.org/pdf/1507.07381#page=11)已在正常染色的完全二部图用 $\mathbb F_3^j$ 上的有向差，同时处理所有同侧端点对，并在 $t-1$ 为三的幂的相应范围得到 $f(2,t)=3t-2$。三元差分、三平移不交和三分之一系数已有明确先例。6l5uar 还用到 $AG(2,3)$ 的四色四环障碍与 $AG(2,5)$ 的六色 $K_{2,3}$ 有限障碍。有限几何作为构造来源也已有先例。

本文将无向方向压成正负一对，在完全图而非二部宿主上给每个脊构造非脊色的三元组。字典积放大时只传递彩虹页的分组证书。省略书脊会允许一列使用书脊色，这个损失恰好由正向定理补齐。特别是底层禁图和所有幂上的禁图不同。单一有限例、简单乘积闭性、二部图正常染色结论都不足以直接给出 [classification](Books/Classification.lean)。任意接树的贪心扩张可独立获得，前述 6l5uar 工程亦有，本文只用它严密对齐 $e(G)=m$。13 色特例和换边图对是一般定理的推论。

### 配额方法的迁移范围

[Wu–Yan 2023，定义 1.3](https://arxiv.org/pdf/2309.05606v1#page=2)研究给定全图逐色边数后的存在性。[风车的颜色相交族](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043)、[任意固定风车](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c)、[书图](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1)和[非邻接共端路径](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501)提供选择互不冲突的颜色标记、分开处理脊色的思路。本次迁移还要求在选择副本前允许对手删除候选。本文逐对计费并转成两色重叠的上界，全程重新推导，没有借用存在配额作为逐点均衡假设。

[含环伪森林](https://github.com/QingCaiA/rainbow-cycle-budgets)、[退化度二](https://github.com/QingCaiA/rainbow-degeneracy-two)、[划分障碍](https://github.com/QingCaiA/split-obstructions)、[小型 2-树](https://github.com/QingCaiA/rainbow-triangle-trees)、[仙人掌](https://github.com/QingCaiA/rainbow-cactus-order)、[单边分离](https://github.com/QingCaiA/rainbow-quota-separations)、[共端书脊粘合](https://github.com/QingCaiA/rainbow-book-gluing)及[五点反例](https://github.com/QingCaiA/rainbow-cone-obstruction)所讨论的增长率、划分条件与全邻点限制没有进入本文的假设。本文的分类不要求配额问题只有若干特定增长阶。

## 4. 检索方式与限制

* 组合检索作者、题名、DOI、811、completely balanced、regular edge-colourings、balanced rainbow property、local / degree anti-Ramsey、Shannon、Tutte–Berge、rainbow book、biclique、$K_{2,t}$、$K_{2,r}$、$K_{2,3}$、two-row、Latin rectangles、direction colouring、affine plane、ternary differences、lexicographic powers、resilience、column deletion、four-walk，以及中文“均衡染色、共端路径、书图、反拉姆齐”等。检查了 arXiv、出版页面、数据库原页、[早期工作报告](https://www.erdosproblemaday.com/report/811)及公开代码。
* Semantic Scholar 按 10.1002/jgt.23063、10.37236/11965 返回的引用题名包括图记忆论文及[反 Ramsey 分解](https://arxiv.org/abs/2405.19812)等。后者按全图颜色数及色类形状提问。Crossref 两条记录报告的引用数与前者并不一致。[OpenAlex 的 1993 章](https://openalex.org/W52585686)引用列表连续返回 HTTP 429，无法全部核查。
* GitHub 仓库及代码检索包含 erdos 811、Erdos811、K23Uniform、rainbow balanced K23、rainbow balanced book、completely balanced rainbow，配合 Lean 和 TeX 后缀。另按已知路径查原稿、源码和版本。全文搜索有噪声，甚至准确词组亦有漏检。没有发现覆盖本文完整界、同一无限序列的充要条件或式 (1) 的既有形式化。未复验其他作者的全部构建。
* 无法排除未索引预印本、新上传代码、付费全文、其他语言、学位论文、不同术语下的等价定理或独立同时发现。未检出、编译成功和内核重放分别只能说明检索结果或形式推导。均不构成数学、方法或首次形式化的优先权证明。
