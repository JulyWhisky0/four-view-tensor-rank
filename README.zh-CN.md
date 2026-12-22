# 四视图一致性张量：两切割边界秩、谱上界、非负结构与 Lean 4 形式化

[English](README.md) | 简体中文

本仓库收录两篇配套数学研究稿（均含英文与中文精排 PDF）、独立的 Python/SymPy 符号与数值复核脚本，以及一套零 `sorry`、零自定义公理的 **Lean 4.36.0** 形式化库（**70 个模块**、**5,955 行代码**、**336 条具名定理**，经 `leanchecker-paranoid` 与独立类型检查器 **Lean4Lean** 复核），系统研究非对称张量环直和资源在四视图一致性张量 $Y_d$ 上的单次表示障碍、非负最优结构与多份渐近转换行为。

---

## 论文列表

| 论文 | 核心内容 | 英文版 PDF | 中文版 PDF |
| :--- | :--- | :---: | :---: |
| **论文 I** | 一般有限简单二分图分块张量的两切割严格边界分割秩（$\underline{\rho}(T_G) > q|G|$，赋值环提升 + 刚性引理）、任意维欧氏平均宽度谱精确上确界、全体普通谱点的 CAT(0) 一致上界、单次不可行与多份联合编码的精确分离（$d=4$ 与 $d=34$）、双误差子式法的核空间预算改进，以及单块边界秩锐界。 | [paper-en.pdf](papers/paper1-border-rank-and-spectral-bounds/paper-en.pdf) | [paper-zh.pdf](papers/paper1-border-rank-and-spectral-bounds/paper-zh.pdf) |
| **论文 II** | 非负四视图张量网络在错项数（$L_0$）与平方 Frobenius 误差（$L_2$）下的精确最小损失、锐稳定性 $\Delta \ge (1 - b/a)D$ 与唯一性充要条件、平方误差最优解的严格方块结构定理、单位权重下全部可达数对 $(k, E)$ 的完整整数判定（$g(e)=e^2+e+1$、$+3$ 空缺与强边 $33/34/35$ 相变）、有符号精确 $d+1$ 下界与 BAL 实测样本的 Lean 4 内核重算。 | [paper-en.pdf](papers/paper2-nonnegative-structure-and-lean/paper-en.pdf) | [paper-zh.pdf](papers/paper2-nonnegative-structure-and-lean/paper-zh.pdf) |

---

## 核心结论速览

考虑四视图一致性张量

```math
Y_d = \sum_{a,b,c,j \in [d]} e_{bcj} \otimes e_{acj} \otimes e_{abj} \otimes e_{abc}
```
以及横向环 $H_d = (d^2, d, d^2, d)$、纵向环 $V_d = (d, d^2, d, d^2)$ 构成的资源包 $S_d = H_d \oplus V_d$。尽管 $S_d$ 通过了全部七种单一二分切割的展平秩预算检查：

1. **单次严格边界分割秩（论文 I，定理 2）**：对任意非空有限简单二分图 $G$ 与 $q \ge 2$，在任意域（含特征 $2$）上均有 $\underline{\rho}(T_G) > q|G|$。从而无筛选 $Y_d$ 即便允许 Zariski 极限也至少需要 $d + 1$ 路（$d = 34$ 时至少 $35$ 路）。
2. **欧氏与 CAT(0) 全谱精确比较（论文 I，定理 3–4）**：

   ```math
   \sup_{\Phi_{\mathrm{Euclidean}}} \frac{\Phi(Y_d)}{\Phi(S_d)} = \max\left\{\frac{d^{\sqrt{2}-1}}{2},\; \frac{d^2}{d^2+1}\right\}, \qquad \sup_{\Phi_{\mathrm{ordinary}}} \frac{\Phi(Y_d)}{\Phi(S_d)} \le \max\left\{\frac{d^{6\sqrt{2}-8}}{2},\; \frac{d^2}{d^2+1}\right\}.
   ```

   当 $d \ge 5$ 时正方形布点在任意欧氏维数中全局最优；当 $d \in \lbrace 2, 3, 4 \rbrace$ 时两对顶点重合的退化布点更强。
3. **单次与多份联合编码的精确分离（论文 I，定理 5）**：
   - $d = 4$ 时，单份 $S_4$ 连极限逼近都无法生成 $Y_4$，但对充分大的 $n$ 存在精确联合转换 $S_4^{\otimes n} \succeq Y_4^{\otimes n}$（依赖 OpenAI [1]）；
   - $d = 34$ 时，$1$ 包或 $2$ 包在任何正整数幂下均不可行，$3$ 包对充分大的幂精确可行（尽管单次 $34$ 路仍不够）。
4. **双误差子式法的核空间预算改进（论文 I，定理 6）**：扣除误差矩阵在核空间 $\ker(I_N - E')$ 上已耗掉的范数预算，严格收紧 [2] 定理 2.1（在 $d=34, b=1, q=8, \varepsilon=1/2$ 下将路数下界从 $21$ 提至 $23$）。
5. **非负最优方块结构与 Lean 4 形式化（论文 II，定理 1–8）**：
   - 任意非负权重下，$\min E = N - r$、$\min F = \sum_{k > r} w_k^2$，最少错项输出恰有 $\binom{N}{r}$ 个，且满足锐稳定性 $\Delta \ge (1 - b/a)D$；
   - 单位权重（$R \le N$）下，所有达到 $F = N - R$ 的可达 $(k, E)$ 充要对应 $k = R + \sum e_i \le N$、$E = N - R + \sum g(e_i)$（$g(0)=0, g(e)=e^2+e+1$），严格给出错项数 $+3$ 空缺以及 BAL 实测样本（$N=1{,}333{,}922, R=2{,}312, F_*=E_*=1{,}331{,}610$）上强边状态数 $33/34/35$ 的精确相变门槛。

---

## 仓库目录结构

```text
.
├── papers/
│   ├── paper1-border-rank-and-spectral-bounds/   # 论文 I（中英 Typst 源码与 PDF）
│   └── paper2-nonnegative-structure-and-lean/    # 论文 II（中英 Typst 源码与 PDF）
├── lean/                                         # 完整 Lean 4.36.0 形式化工程
│   ├── ATG/                                      # 70 个 Lean 模块（5,955 行，0 sorry）
│   ├── ATG.lean & Audit.lean                     # 总入口与公理审计入口
│   ├── THEOREMS.md                               # 全部 336 条具名定理索引
│   ├── logs/                                     # verification.json、Audit.txt、Lean4Lean 日志
│   └── *.py                                      # 离线整数/有理数与 BAL 核对脚本
└── scripts/                                      # 论文 I 的 Python 与 SymPy 独立复核脚本
    ├── verify.py                                 # 精确有理夹逼与 F_2/F_16/F_101 检验
    ├── symbolic.py                               # SymPy 代数与 Ferrers 格形验证
    ├── checks.txt                                # 完整运行记录
    └── tracks.csv                                # 408 条 BAL 观测子集（相机 9, 12, 14, 15）
```

---

## 快速复核

### 1. 复核论文 I 的 Python 与 SymPy 脚本（无需安装 Lean）

```bash
cd scripts
python verify.py       # 仅需 Python 3.10+ 标准库
python symbolic.py     # 需安装 SymPy
```

### 2. 复核论文 II 的整数/有理数算例与数据表（无需安装 Lean）

```bash
cd lean
python make_survey.py      # 核对 tracks.csv 与 ATG/Coordinates.lean 逐字一致
python audit_examples.py   # 独立复算有理数反例与 BAL 精确计数
```

### 3. 从源码重建 Lean 4.36.0 形式化库

工具链版本固定于 [`lean/lean-toolchain`](lean/lean-toolchain)（`leanprover/lean4:v4.36.0`）与 [`lean/lakefile.toml`](lean/lakefile.toml)（`mathlib4` 提交 `fc4f59e`）。

```bash
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

**形式化审计摘要**（完整记录见 [`lean/logs/verification.json`](lean/logs/verification.json)）：
- **70 个模块**、**5,955 行代码**、**336 条具名定理**，以 `-DwarningAsError=true` 零警告通过；
- **0** `sorry`、**0** `admit`、**0** `native_decide`、**0** 自定义公理；
- 仅依赖三个标准逻辑公理（`propext`、`Classical.choice`、`Quot.sound`）；
- 通过 `leanchecker`、`leanchecker-paranoid` 以及独立类型检查器 **Lean4Lean**（`d0d21c1`，逐模块复核 **958** 个声明）。

---

## 范围边界、依赖与说明

- **自洽与条件依赖界线**：论文 I 第 2、3、6 节与附录 A，以及整个 `lean/` 形式化库均完全自洽，不将任何外部预印本设为公理。论文 I 第 4–5 节的欧氏/CAT(0) 谱极值与多份联合编码存在性依赖 OpenAI [1]，渐近双误差算术障碍依赖 OpenAI [2]。
- **尚未进入 Lean 的部分**：论文 I 中一般二分图的赋值环严格边界秩（`lean/` 中仅形式化了精确 $m \ge d + 1$ 与多项式零点闭包 $m \ge d$）、欧氏/CAT(0) 谱极值、张量幂联合转换与双误差核空间改进。
- **数据来源**：$d = 34$ 实测样本取自华盛顿大学 [BAL Ladybug](https://grail.cs.washington.edu/projects/bal/) 数据集（`problem-49-7776-pre.txt.bz2`）的 9、12、14、15 号相机。
- **AI 辅助研究声明**：本仓库中的推导、验证脚本、Lean 4 形式化代码及论文排版均在 AI 辅助下完成，并经独立脚本与 Lean 内核/Lean4Lean 检验。不主张全球文献穷尽意义上的绝对首创性。

## 许可协议

采用 [MIT License](LICENSE) 开源。第三方依赖与数据声明见 [`lean/NOTICE.md`](lean/NOTICE.md) 及 [`lean/licenses/`](lean/licenses/)。
