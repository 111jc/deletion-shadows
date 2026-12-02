# 插入覆盖码必然覆盖哪些删除后代？

**梁家聪 · 稿本 v1.0 · 2026 年 12 月 2 日（北京时间）**

中文稿与英文稿是同一项工作的两种语言版本。作者栏和两份 PDF 的作者元数据均使用“梁家聪”。文件内的日期标记本次稿本。正式公开时，应另外保存平台生成的版本记录。

## 结果与定理定位

令短串长为 m，码字长为 m+r，需要插入覆盖的长串长为 m+2r。以下三个主结果对任意正整数 r 成立。

| 论文结果 | 数学内容 | Lean 声明 |
| --- | --- | --- |
| 定理 1 | 一个短串属于每个插入覆盖码的删除后代，恰当且仅当它至多使用两种符号，并且每个内部游程长度为一。 | `alphabet_classification`，`forced_iff_thin` |
| 推论 5 | 当 m≥1 时，必覆盖串有 q + q(q−1)m(m−1)/2 个。二元与至少三元的全覆盖阈值分别为 m≤3 与 m≤2。 | `forced_count`，`binary_threshold`，`larger_alphabet_threshold` |
| 定理 6 | m=4 的二元情形有十四个指名必覆盖串。每个码还至少覆盖 0110、1001 中的一个，单个码最少覆盖十五个四位串。 | `joint_witness`，`sharp_fifteen` |

`Forced` 对所有符合定义的码本量化。对于给定的可漏短串，`avoiding_cover` 证明所有避开它的中间长度码字构成一个插入覆盖码。`sharp_fifteen` 同时给出了十五的普遍下界和实现等号的码本。所有声明都在命名空间 `ForcedDescendants` 中。

## 复核

解压后在本目录运行。证明只依赖 Lean 4.19.0 的标准发行版，版本固定在 `lean-toolchain`。若已装好此版本，运行下面的命令即可。源码中的 `#print axioms` 会列出主要声明的公理依赖。

```sh
lean --version
lean --trust=0 -DwarningAsError=true Forced.lean
python check.py
```

`lean-check.txt` 保存编译器版本、源码摘要、执行命令、依赖的公理以及退出状态。在这次检查中，列出的公理为 `propext`、`Classical.choice` 和 `Quot.sound`。局部有限状态表由内核可归约的 `decide` 检查。任意长度与任意半径的部分由一般证明和归纳处理。

`check.py` 使用 Python 标准库。分类检查直接对单次删位所得的字串做并集与交集，最后与游程判据逐串比较。52 组参数的具体计数在 `enumeration.csv`。合计 641,152 个长串、11,050 项带参数的短串判定。另一个检查直接从成对排列的长串列出中间串，并验证避开 0110 的码本在半径 1 至 7 上既覆盖所有长串，又恰有十五个四位删除后代。

两份 PDF 的可编辑稿为 `paper-zh.tex` 和 `paper-en.tex`，共用 `layout.tex`、`references.tex`。可在本目录用 Tectonic 构建，也可用 XeLaTeX 连续编译两次以解析交叉引用。排版优先使用宋体，其他系统可安装 Fandol 字体。

```sh
tectonic paper-zh.tex
tectonic paper-en.tex
```

## 选题与在先成果核对

检索日期为北京时间 2026 年 12 月 2 日。初筛比较了向量减法博弈的胜负分区、短码的删除纠错纪录、删除与插入覆盖三个问题。第一个方向已有针对特定规则的分区证明和更一般的猜想，第二个方向已有搜索改进的数值纪录。本稿选取第三个方向，因为近期原文留下了一个可以直接与已知反例比较的结构问题。前两条只用于选题，没有对其所有未解问题作普查。[向量减法博弈原文](https://doi.org/10.1016/j.tcs.2024.114775)；[删除纠错码搜索原文](https://arxiv.org/abs/2504.00613)。

| 已核查的原始工作 | 已有成果与本稿的位置 |
| --- | --- |
| [Lenz、Rashtchian、Siegel、Yaakobi，IEEE TIT 2021](https://doi.org/10.1109/TIT.2020.2985691) | 定义插入与删除覆盖，研究最小码本规模及其上下界。本文对给定短串量化全体插入覆盖码。 |
| [Pikhurko、Verbitsky、Zhukovskii，IEEE TIT 2025](https://doi.org/10.1109/TIT.2025.3557393) | 第 I 节定义覆盖插入码并研究最优密度，第 II 节引理 1 讨论逐符号映射下的原像。本文的数量公式计算指定长度的必覆盖短串。 |
| [Xie、Sun、Ge，arXiv:2606.15379v1，2026-06-13](https://arxiv.org/html/2606.15379v1#S3) | 最接近的在先工作。定理 III.2 已构造可漏掉 0110 的二进制插入覆盖码，注 III.3 已延伸至更长码字。本文给这项构造署明出处。逐串充要条件、全字母表计数和四位至少十五的下界是本稿所研究的增量。 |
| [Cohen Sidon、Ron，Algorithmica 2024](https://doi.org/10.1007/s00453-024-01233-4) | 相邻术语核查。该文研究给定文本到子序列避免性质的抽样距离估计，量化对象和任务与本稿不同。 |

用英文、中文关键词检索了学术网页、arXiv 原文和期刊或作者公开版本，查阅最接近论文的第 III 节，并以 Crossref 核对两篇 IEEE 论文的卷页与 DOI。检索组合包括 `insertion covering deletion covering codes`、`forced deletion descendants`、`minimum deletion shadow of insertion covering code`、`0110 1001 insertion covering`、`robust supersequence after deletions` 和“插入覆盖码 删除后代 游程 0110”。另外核查了相似词“删除球交集”“子序列避免”“固定长度 Levenshtein 度量”，以区分纠错、同层度量覆盖和此处跨三个长度的覆盖问题。

OpenAlex 对最接近的预印本给出记录 W7164916852。检索时该记录的前向引用结果为 0，记录的更新时间为 2026-11-30。Semantic Scholar 的直接引用接口当时返回 HTTP 429，故这项检索未计入覆盖范围。以上来源中未检出本稿三个主结果的等价陈述。索引延迟、术语差异、未收录文本和未公开工作仍可能影响新颖性判断。[OpenAlex 记录](https://openalex.org/W7164916852)；[前向引用查询](https://api.openalex.org/works?filter=cites%3AW7164916852)。

## 署名、公开记录与优先权

建议的稿本引文为“梁家聪，《插入覆盖码必然覆盖哪些删除后代？》，稿本 v1.0，2026 年 12 月 2 日”。中英文版本沿用同一版本号。公开后应在引文中加入实际平台记录、发布日和该版本的 DOI。本人已有 ORCID 时可在创建公开记录时关联。请先核读定理、证明与 AI 使用说明，并按所选期刊的署名与工具披露要求确认作者责任。论文已经披露 Codex 参与选题、推导、代码与写作。[伦敦数学学会作者伦理规范](https://www.lms.ac.uk/publications/policies/ethicalpolicy)。

SHA256SUMS.txt 记录交付文件的 SHA-256，可用于核对内容是否与这一版相同。个人电脑上的摘要和日期本身不能独立证明首次公开时间。若确认公开，可在本人账户下把两份稿件、证明和复验文件作为同一作品上传至认可的存储库，保留第一版的公开记录、版本 DOI 和文件。Zenodo 在记录发布后注册 DOI，并支持后续修订另建版本。[Zenodo 记录说明](https://help.zenodo.org/docs/deposit/about-records/)；[版本管理](https://help.zenodo.org/docs/deposit/manage-versions/)。

数学概念本身不享有著作权排他性，独立研究与扩展仍可发表。对具体抄袭或漏引争议，可逐条对照定理、假设、证明及可核验的公开时间，向相关作者或编辑提供证据。较晚记录若要支持更早发现的主张，仍需另有更早的可靠材料。学术优先权要结合这些证据判断。[世界知识产权组织版权条约第 2 条](https://www.wipo.int/wipolex/en/text/295166)；[伦敦数学学会发表伦理](https://www.lms.ac.uk/publications/policies/ethicalpolicy)。
