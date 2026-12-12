# 数学证明与 Lean 声明对照

[论文](PAPER.md) · [全部声明与传递公理](verification/check.txt) · [逐项查新](PRIORITY.md)

源码使用 Books 命名空间。方向部分在 Books.Ternary 中。每个条目指向声明起始行，日志列指向同一行所列的最后一条公共定理。非公开辅助引理和自动生成声明一并纳入全库公理审计和内核重放。

| 数学内容 | 定义及证明入口 | 日志 |
| --- | --- | --- |
| 主定理 1，完整大规模量词 | [Forces](Books/Forest.lean#L39) · [Copy](Books/Forest.lean#L34) · [Valid](Books/Forest.lean#L9) · [edges](Books/Forest.lean#L16) · [limit](Books/Classification.lean#L9) · [classification](Books/Classification.lean#L82) | [L287](verification/check.txt#L287) |
| 在充分大阶时为真，给出起效点 | [positive](Books/Classification.lean#L63) · [guarantee](Books/Classification.lean#L11) | [L263](verification/check.txt#L263) |
| 叶边换书脊及其 13 色实例 | [leaves](Books/Classification.lean#L92) · [leaves_ok](Books/Classification.lean#L94) · [switch](Books/Classification.lean#L104) · [thirteen](Books/Classification.lean#L120) | [L298](verification/check.txt#L298) |
| 同一组任意大反例同时限制两类核心 | [counterexamples](Books/Classification.lean#L25) | [L267](verification/check.txt#L267) |
| 定义及逐点均衡的计数 | [nbr](Books/Model.lean#L10) · [Balanced](Books/Model.lean#L13) · [size](Books/Model.lean#L53) · [deg_le](Books/Model.lean#L61) | [L174](verification/check.txt#L174) |
| 两腿、书脊、中间点及跨列全局异色 | [pair](Books/Model.lean#L18) · [paths](Books/Model.lean#L20) · [pages](Books/Model.lean#L23) · [FanAt](Books/Model.lean#L27) · [Contains](Books/Model.lean#L31) · [mem_paths](Books/Model.lean#L36) · [pair_size](Books/Model.lean#L39) | [L162](verification/check.txt#L162) |
| 从更大的副本抽取子族 | [restrict_fan](Books/Model.lean#L42) · [take_fan](Books/Model.lean#L48) | [L168](verification/check.txt#L168) |
| 引理 4，容量、等号与近等号 | [Packed](Books/Packing.lean#L13) · [star](Books/Packing.lean#L16) · [packing](Books/Packing.lean#L219) · [deficit](Books/Packing.lean#L293) | [L154](verification/check.txt#L154) |
| 局部度数和逐行平均，第 3 节 | [star_sub](Books/Model.lean#L70) · [star_le](Books/Model.lean#L79) · [path_sum](Books/Model.lean#L87) · [surviving](Books/Forcing.lean#L21) | [L188](verification/check.txt#L188) |
| 书图，允许预先指定一个端点 | [robust_book](Books/Forcing.lean#L30) · [book](Books/Forcing.lean#L73) | [L198](verification/check.txt#L198) |
| 同色闭合与临界匹配 | [closure](Books/Forcing.lean#L118) · [biclique](Books/Forcing.lean#L150) | [L207](verification/check.txt#L207) |
| 按书脊分组及去掉一条路径 | [Blocks](Books/Blocks.lean#L11) · [block_bound](Books/Blocks.lean#L19) · [drop_spine](Books/Blocks.lean#L43) · [block_paths](Books/Blocks.lean#L59) | [L217](verification/check.txt#L217) |
| 字典积的均衡性和三元组保持 | [lex](Books/Blocks.lean#L65) · [lex_balance](Books/Blocks.lean#L70) · [lex_blocks](Books/Blocks.lean#L100) | [L224](verification/check.txt#L224) |
| 无向方向染色及三元组 | [Space](Books/Directions.lean#L10) · [dir](Books/Directions.lean#L14) · [palette](Books/Directions.lean#L15) · [paint](Books/Directions.lean#L16) · [twice](Books/Directions.lean#L18) · [direction](Books/Directions.lean#L29) · [balanced](Books/Directions.lean#L41) · [count](Books/Directions.lean#L59) · [blocks](Books/Directions.lean#L140) | [L237](verification/check.txt#L237) |
| 方向数、递推与无穷性 | [q](Books/Powers.lean#L7) · [palette_size](Books/Powers.lean#L9) · [recurrence](Books/Powers.lean#L14) · [unbounded](Books/Powers.lean#L21) | [L243](verification/check.txt#L243) |
| 有限低度反例及任意阶放大 | [base_bound](Books/Powers.lean#L39) · [degree_two](Books/Classification.lean#L54) · [powers](Books/Powers.lean#L57) | [L248](verification/check.txt#L248) |
| 森林计划、全局已用颜色与贪心扩张 | [Plan](Books/Forest.lean#L7) · [cost](Books/Forest.lean#L13) · [Grows](Books/Forest.lean#L22) · [used](Books/Forest.lean#L29) · [grow](Books/Forest.lean#L54) · [core_iff](Books/Forest.lean#L88) | [L259](verification/check.txt#L259) |
| 式 (5)，按两种颜色的闭游走换序 | [common](Books/Squares.lean#L12) · [squares](Books/Squares.lean#L72) | [L303](verification/check.txt#L303) |
| 式 (4)，局部匹配缺口控制两色重叠 | [overlap](Books/Resilience.lean#L54) | [L307](verification/check.txt#L307) |
| 式 (1)，逐行及全图删除下界 | [loss](Books/Resilience.lean#L77) · [row_bound](Books/Resilience.lean#L80) · [removal](Books/Resilience.lean#L109) | [L319](verification/check.txt#L319) |
| 固定端点对、删边与改色 | [robust_pair](Books/Resilience.lean#L125) · [edge_resilience](Books/Resilience.lean#L163) · [recolor](Books/Resilience.lean#L197) | [L337](verification/check.txt#L337) |

## 怎样审阅量词

1. 有限顶点和颜色分别由任意类型上的有限集 S、A 表示。f 对称，只有 S 内的非对角值参与计数。外部及对角值任取对称扩充即可。颜色所属条件和每点每色的精确度数均在 Balanced 中明写。

2. 布尔参数 false 表示只需要二边路径，true 表示还要使用端点之间的边。T 的每个元素必须异于两个端点。列内两色不同，由 Packed 再要求不同列的颜色集两两不交。书图的额外过滤排除了书脊色。二部图允许完全图中存在未取用的端点边。

3. 初始编号依次为两个端点及任意排列的全部中间点。计划的 none 步新增根，some i 步添一条到旧编号 i 的边。Valid 检查编号。Grows 按序折叠，逐步选取未使用的顶点及颜色。每一步都排除全体先前使用的颜色。其定义直接表示这种构造的非诱导嵌入，没有借助预设的图同构分类。

4. Forces 的起点在所有宿主和染色之前量化。它要求 A 的大小等于全部目标边数，并要求 |S| = |A| d + 1。反例同时保证 d 和 |S| 可超越任意给定下限。该蕴含对没有均衡染色的阶真空成立，反例有实际的均衡见证。

5. 删除下界对每个有序端点对独立的保留集量化。loss 只统计有资格的列。edge_resilience 接收每个端点的禁用邻居表，recolor 以有向改变数计费。该两条结论的目标为二部图核心。书图另用 robust_book，森林扩张另用未扰动的均衡宿主。

## 检查范围

[公共声明清单](Audit.lean)对全部 48 条具名公共定理和引理各执行一次类型显示和一次公理溯源。完整检查见[传递公理](verification/check.txt#L343)、[内核重放](verification/check.txt#L357)和[输入摘要](verification/check.txt#L358)。外部包经过版本核对并复用已有编译件。数学优先权和形式语义是否合题仍需读者独立判断。
