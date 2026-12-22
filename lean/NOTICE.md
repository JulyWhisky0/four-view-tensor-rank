# 发布校验和依赖说明

本文件对应 [四视图一致性张量 Lean 研究札记](proof.pdf)。源文件和脚本均以本目录为根。两个 ZIP 的解压根目录同为 `ATG-Lean`，选取一种即可。

- `ATG-Lean.zip` 含工程源文件、原始观测子集、中文稿、定理索引与验证记录。
- `ATG-Lean-full.zip` 另外含压缩证明对象 `ATG.export.gz`。该对象连同依赖一起导出，可以只用匹配版本的 Lean SDK 和 Python 重放。
- 两个包均不含完整 BAL 文件、Lean 或 Mathlib 安装。安装和复核入口见 [README](README.md)。在现有本机项目里可直接执行复核命令。

## 校验

解压后执行 `python check_release.py`，先核对 `SHA256SUMS` 中随包文件，再校对 [源码验证记录](logs/verification.json)、[独立重放记录](logs/offline.txt) 和 [证明对象摘要](proof-object.json)。原始压缩证明的字节摘要单列于 `proof-object.json`，仅在该文件存在时核对。压缩文件内的清单能发现文件损坏或意外改动，本身不构成第三方数字签名。重新构建后日志和导出顺序可能变化，请在首次运行改写日志的命令之前核对发布清单。

导出内容中含具名定理和生成的辅助声明。用 `python replay_export.py` 做空环境重放，或运行完整的 `verify.py` 从源文件重新验证。重放的证明对象与此次导出相同，未改写证明项。下列是解压后的 SHA-256。

```text
7de75292ab472f1708e830cab1bb3ac67fecd17166841da1dc7ef983001e407a
```

## 依赖和数据

- [Lean 4](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) 提供核心语言、标准库、证明导出和默认内核。参见 [Lean 许可文本](licenses/Lean.txt)。
- [Mathlib 4](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) 提供矩阵、有限集、交换代数、实数与内积空间等基础。参见 [Mathlib 许可文本](licenses/Mathlib.txt)。其他构建依赖固定在该提交的 [Lake 清单](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/lake-manifest.json)。
- [Lean4Lean](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436) 由 Mario Carneiro 等贡献者开发。此处只提供调用方式和逐模块复核记录，参见 [许可文本](licenses/Lean4Lean.txt)。
- [BAL](https://grail.cs.washington.edu/projects/bal/) 数据来自 Sameer Agarwal、Noah Snavely、Steven M. Seitz 与 Richard Szeliski 的 *Bundle Adjustment in the Large* 项目。保留的 408 条观测见 [tracks.csv](data/tracks.csv)。压缩原件与 CSV 的固定摘要分别由 [audit_bal.py](audit_bal.py) 和 [make_survey.py](make_survey.py) 核查。

本地生成的研究材料没有上传或对外发布。本说明用于标识原始数据、研究背景、证明依赖和复核范围。
