# 插入覆盖码删除影中的必含词

梁家聪（英文稿采用 Jiacong Liang），2026 年 12 月 2 日，本地研究手稿 v1.1。本版的阈值方向、边界情形和两份本地稿本间的关系见 REVIEW.md。两个语言版本报告同一项研究。手稿尚未公开、投稿或经过同行评议。

## 先读结果

设字母表大小为 q、短词长度为 m、半径 R 为正整数。如果一个长度为 m+R 的码本能够通过插入恰好 R 个字母覆盖所有长度为 m+2R 的词，哪些短词一定可以从某个码字删去 R 个字母得到？

一个短词具有这种保证，当且仅当它至多使用两种字母，而且所有相邻字母发生变化的位置连续，允许没有变化。对非空短词，数量是 **q + q(q−1)m(m−1)/2**。对二元字母表，码字长度要达到 **R+4** 才有机会遗漏目标短词。字母表含至少三种字母时，最早可在码字长度 **R+3** 发生遗漏。

在半径 1 下，避开 0110 的五位二元码本有 26 个码字，可以覆盖全部 64 个六位串。避开 0101 的码本同样有 26 个码字，却恰好遗漏六位串 010101。删去 010101 的任意一位，都还能读出子序列 0101。中文论文第 2、3 节把这对例子的差别推广到了任意长度和正半径。

## 文件与复现

| 文件 | 用途 |
| --- | --- |
| forced-shadows-zh.pdf 和同名 .tex | 中文论文和可编辑排版源文件 |
| forced-shadows.pdf 和同名 .tex | 英文论文和可编辑排版源文件 |
| ForcedShadows.lean、lean-toolchain、lakefile.toml | Lean 4.19.0 证明工程，仅依赖标准库 |
| ExactDeletesAudit.lean | 显式删除次数与定长码本的等价证明、零半径、空词、一元字母表和反向蕴含反例 |
| audit_independent.py、audit-independent.csv、audit-independent.log | 独立的最少删除次数动态规划与逐词核查 |
| REVIEW.md | 复核结论和版本变更说明 |
| lean-verification.txt | 干净目录中的编译命令、返回状态、源码摘要和公理审计 |
| verify.py、finite-checks.csv、finite-checks.log | 独立 Python 程序、64 组逐项结果和直接码本穷举日志 |
| prior-art-index.json | 两个文献索引的原查询、返回题录，以及最近前作的引文索引快照 |
| SHA256SUMS.txt | 本地版本各文件的 SHA-256 摘要 |

安装 Lean 4.19.0 或用 Elan 按随附的 lean-toolchain 选择版本，在解压后的工程目录执行以下命令即可重跑证明。后两条命令将警告视为错误。

```text
lake build
lake env lean --trust=0 -DwarningAsError=true ForcedShadows.lean
lake env lean --trust=0 -DwarningAsError=true ExactDeletesAudit.lean
```

本文的核心接口是 **ForcedShadows.forced_iff_interval**。其中 Forced 对所有满足插入覆盖定义的码本量化，AtMostTwo 约束目标词的字母数，changeMask 直接从输入词计算每对相邻位置是否发生改变。IntervalMask 表示掩码具有零串、连续一串、再接零串的形式。任一段都允许为空。该声明没有有限长度截断。

计数由 palette_spec、palette_unique、palette_length 共同证明。三者分别断言枚举包含且仅包含必含词、没有重复、长度等于闭式公式。binary_threshold 与 larger_alphabet_threshold 分别证明二元和较大字母表的精确分界。avoidance_code 给出每个可遗漏目标的覆盖码。主文件的 13 条声明和补充文件列出的 6 条声明的审计只列出 Lean 的标准基础公理 propext、Classical.choice、Quot.sound 的相应子集。源文件没有证明占位符或自设公理。

运行以下命令可独立复算。程序仅使用 Python 标准库，CSV 输出到标准输出，摘要和具体反例输出到标准错误。

```text
python verify.py
python audit_independent.py
```

程序逐词核对 64 组参数，处理 539,002 个长词实例。它还对五组小参数完整枚举了 131,856 个码本，并对四个指明的目标直接构造避开该目标的码本。各项原始数字列于 finite-checks.log。源文件可用 Tectonic 或 XeLaTeX 排版，中文字体优先使用宋体，另提供 Fandol 字体后备配置。

## 截至 2026 年 12 月 2 日的文献比对

| 原始研究 | 已发表或已公开的内容 | 与本文的交界 |
| --- | --- | --- |
| Lenz、Rashtchian、Siegel、Yaakobi，IEEE Transactions on Information Theory，2021 | 给出插入覆盖和删除覆盖的码规模界及构造。 | 本文沿用相同的覆盖方向。研究量是所有插入覆盖码删除影的逐词交集。[期刊论文](https://doi.org/10.1109/TIT.2020.2985691) |
| Xie、Sun、Ge，arXiv v1，2026-06-13 | 定理 III.2 已经用 0110 构造了对所有半径有效的二元反例。注 III.3 已把分离推广至所有更长码字。 | 本文把该反例作为前作，补充任意目标和字母表的充要条件、精确计数，以及更短码字长度下插入覆盖必然蕴含删除覆盖的结论。[定理 III.2 与注 III.3](https://arxiv.org/html/2606.15379v1#S3) |
| Bar-Lev、Sabary、Gershon、Yaakobi，IEEE ITW，2021 | 计算给定中心的一次插入球与一次删除球的交集，并给出一般半径的算法。 | 本文进一步问，对给定短词，是否存在某个规定长度的长词，使其整个删除球都落在短词的插入球中。这一量化差异可由论文的长词引理直接检验。[作者的工作说明](https://www.omersabary.com/publication/2021-intersection) |
| Ron、Rosin，ACM Transactions on Computation Theory，2022 | 研究给定文本对避开指定子序列这一性质的距离及其抽样检验。 | 本文在长度预算固定时允许选择长词，并导出关于所有覆盖码的结构结论。[原论文](https://doi.org/10.1145/3512750) |

检索使用了 insertion/deletion covering、avoiding 0110、deletion shadow、intersection of insertion and deletion balls、subsequence-freeness、deletion-robust supersequence、短词变化位置等中英文表达。核对了论文原文、作者论文页和出版社记录，并分别在 OpenAlex 与 Crossref 执行了两组查询，每组保存排名靠前的八条题录。OpenAlex 在检索时对最近前作返回 0 条已索引的施引作品。题录存在收录时差，相关结果也可能藏于不同术语或未数字化的资料中。在此次核查范围内，未找到给出本文完整分类的更早工作。公开前宜更新前向引文检索，并请熟悉删除球的研究者检查是否存在等价表述。[前作版本记录](https://arxiv.org/abs/2606.15379v1) · [OpenAlex 条目](https://openalex.org/W7164916852)

## 同时筛过的相邻方向

- **组合博弈。** 有一次跳过机会的减法博弈适合用递推程序发现规律，再按堆大小做形式化归纳。Larsson、Manabe、Miyadera 已分析一族三着减法集。Low 在 2026 年 11 月的预印本中已对两元素集的相容扩张给出分类。若继续这个方向，具体机会是核对新的着法族是否超出这两项定理，再求可以归纳证明的闭式结果。本次没有在该方向建立新定理。[三着模型](https://arxiv.org/abs/2605.14321) · [相容扩张](https://arxiv.org/abs/2611.30147)
- **组合设计与通信编码。** 差三角组允许用一份短整数构造验证上界，再用计数下界判定某些构造是否最优。期刊中的参数表之外也有公开证书，包括 2026 年 11 月公布的五标记、16 至 21 把尺子实例。适合筛查的单元是尚有上下界间隙，并已与最新公开证书对照的具体参数。本次没有把某个表外参数宣称为开放纪录。[期刊论文](https://doi.org/10.1002/jcd.22009) · [作者发布的后续证书与说明](https://cyborgmathematics.com/writing/difference-triangle-sets-from-zero)

选择插入覆盖码的理由是最近前作提供了精确可追溯的单个反例，而这个例子背后还有一个能逐词判断、对无穷多参数有效的命题。这使新增内容可以直接与前作的定理逐项对照。

## 署名、公开时间与发现优先权

1. 两版手稿和 PDF 作者元数据均标明梁家聪。按实际情况，研究任务由梁家聪提出，具体选题、猜想、证明、实现与初稿由 OpenAI Codex 完成。手稿保留这项披露。若本人随后独立核验、修改或扩展，应如实记录所做的具体工作。
2. 本地日期和 SHA-256 用于辨认这份文件。可向第三方核验的公开时间，应以实际公开平台的版本记录为据。就本稿的 AI 使用程度而言，alphaXiv 的 AI Track 明确接受以 AI 撰写和执行实验的工作。本人确认署名、贡献、许可和文件版本后，可以在该轨道公开英文稿，保存版本网址与公开日期，并在支持的位置关联 Lean 源码、中文译稿及校验清单。平台会筛查投稿，其筛查与期刊同行评议属于不同程序。已上传的后续版本保留既有版本记录。[平台提交与版本政策](https://www.alphaxiv.org/docs/submission-policy)
3. 若拟使用 Zenodo，需考虑它要求有可验证的人类研究基础，对核心想法或发现源于 AI 输出的上传有专门规定。本次工作的生成过程更符合上述 AI Track 的明文范围。期刊投稿仍须依目标期刊的署名与 AI 使用政策，并由作者审阅和承担责任。[Zenodo 官方 AI 使用规则](https://support.zenodo.org/help/en-gb/13-policies/227)
4. 学术优先权要比对写明同一定理和证明的公开材料、版本与时间。若后发论文遗漏引用，可将两文题录、准确的定理位置、首次公开版本及时间提交编辑，请求核查署名归属或补充引用。若他人已经更早公开同一结果，后来发表的这份稿件不能把更早记录转移到本人名下。独立发现、新证明、推广及复制原文是不同情形，应分别比对。[欧洲数学学会出版行为规范](https://euromathsoc.org/code-of-practice)
5. 世界知识产权组织将著作权的保护对象界定为具体表达，数学概念本身不在该范围内。署名、日期或公开存档可以为归属争议提供证据，不能据此排除同行独立证明、使用或推广定理。[世界知识产权组织说明](https://www.wipo.int/en/web/copyright/protection)
