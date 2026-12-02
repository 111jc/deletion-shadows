# 插入覆盖码必然覆盖哪些删除后代？

复现包 v1.0.0 已在 Zenodo 归档，版本 DOI 为 `10.5281/zenodo.24741888`。[Zenodo 归档](https://doi.org/10.5281/zenodo.24741888) · [GitHub Release](https://github.com/111jc/deletion-shadows/releases/tag/v1.0.0)

[中文阅读稿](paper/zh.pdf) · [英文阅读稿](paper/en.pdf) · [本次运行日志](review/run.log)

一个词必含当且仅当它至多用两种字母且每个内部游程长度为一。二元长度四时，14 个指名的词在所有码本中都出现，而每个码本至少覆盖 15 个词，且 15 可达。

## 复核结果与发表范围

两份稿的 Lean 证明都重建。主稿检查了 52 组参数及半径 1 至 7 的达到构造，互补稿的两套有限程序重现了 64 组与 124 组参数的表格。

主稿 v1.0 包含最小值 15 的附加定理。v1.1《插入覆盖码删除影中的必含词》补充阈值方向、零半径及逐次删除模型。两个稿本共享的分类只计一项，计划合并投稿。 [Xie、Sun 与 Ge，第三节](https://arxiv.org/html/2606.15379v1#S3)

仓库引用条目沿用稿内姓名梁家聪（Jiacong Liang），版本状态为作者审阅稿。[引用条目](CITATION.cff)

## 代码、原稿与证据

[主稿及证明](source/descendants/README.md) · [互补稿与两稿关系](source/shadows/REVIEW.md) · [互补稿中文 PDF](source/shadows/forced-shadows-zh.pdf) · [独立码本枚举](evidence/descendants/independent_check.py)

`source/` 保存核验时所用的原版工程和原稿相对路径。`paper/` 给出本次整理的阅读稿，原稿版本或本地校订号为 1.0。[文件摘要](FILES.sha256)

## 复现

需要Lean 4.19.0、Lake、Python 3.10+。在整理总库根目录运行以下命令。脚本在临时目录中从源码构建，逐项核对 SHA-256 与原包清单，输出写到 `verification-run/`。

```sh
python research/verify.py deletion-shadows
```

单项导出包根目录的对应命令为 `python verify.py`。可用 `--lean-bin` 指定 Lean 与 Lake 的 bin 目录。[本项复核命令](checks.json)

## 引用与许可

作者为梁家聪（Jiacong Liang）。代码及 Lean 证明采用 MIT，论文和自制图表采用 CC BY 4.0，第三方材料沿用原许可。[引用信息](CITATION.cff) · [许可适用范围与全文](LICENSE)
