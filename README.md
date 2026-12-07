# Deterministic Enumeration of Primes in Linear Bit Time on Multitape Turing Machines

## Overview

Writing all primes $p \le N$ in binary requires

$$\sum_{p \le N} \bigl(\lfloor \log_2 p \rfloor + 1\bigr) = (\log_2 e + o(1)) N = \Theta(N) \text{ bits,}$$

imposing an $\Omega(N)$ step lower bound on any fixed-alphabet multitape Turing machine (MTM). This repository contains the paper, a self-contained modular [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) exposition (`Pseudo-Proofs/`), and the accompanying Lean 4 formalization showing that a fixed-tape deterministic MTM matches this lower bound while using sublinear working space:

- **Theorem 1 (Optimal Binary Prime Enumeration):** There exists a deterministic MTM that, given $N \ge 2$ in binary, enumerates all primes $p \le N$ in ascending binary order with worst-case cost

  $$\text{time } \Theta(N) \text{ bit operations}, \qquad \text{space } O\left(\frac{N}{\log N} \exp\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bits.}$$

  The working space is $o(N / \log N)$ bits, fewer than one bit per prime on average.
- **Theorem 2 (Strictly Sublinear Gap-Encoded Enumeration):** There exists a deterministic MTM that, given $N \ge 2$ in binary, outputs the ascending gap-encoded prime stream $(2, p_2 - p_1, p_3 - p_2, \dotsc)$ for all primes $p_1 = 2 < p_2 < \dotsb \le N$ with worst-case cost

  $$\text{time } O\left(N \exp\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ bit operations}, \qquad \text{space } O\left(\frac{N \log\log N}{\log N}\right) \text{ bits.}$$

The construction combines Harvey's binary quadratic-form generating functions, evaluation over a quartic extension $K \cong \mathbb{F}_{p_0^4}$ via OpenAI's September 23, 2026 sub-$n\log n$ deterministic integer multiplication theorem ($\kappa = 2^{-182}$), exact base-$2^{R_4}$ digit-sum carry detection, deterministic batch prime counting at decoupled spacing, table-free characteristic-two syndrome decoding, and amortized gap-encoded square-multiple elimination.

## Repository Structure

```text
Prime-MTM/
├── README.md                 # Project overview (this file)
├── Paper/
│   ├── main.tex              # Paper LaTeX source
│   ├── refs.bib              # BibTeX bibliography
│   ├── main.pdf              # Compiled PDF
│   └── figures/              # Standalone TikZ vector figures (fig0–fig4)
├── Pseudo-Proofs/            # Modular Pseudo Proofs exposition (8 modules + references + figures)
│   ├── README.md             # Module dependency DAG, file overview, and reading order
│   ├── references.md         # Literature references with pinpoint locations
│   ├── mtm_model.md
│   ├── moduli_syndrome.md
│   ├── nt_bounds.md
│   ├── field_carry.md
│   ├── compressed_conv.md
│   ├── batch_counting.md
│   ├── decoding_elim.md
│   ├── main_theorems.md
│   └── figures/              # High-resolution diagrams embedded in PP modules
├── Lean-Math/                # Lean 4 library PrimeMTM: the mathematical lemmas
│   ├── README.md             # Module-to-paper mapping and verification summary
│   ├── lean-toolchain        # leanprover/lean4:v4.34.1
│   ├── lakefile.toml         # Lake project configuration
│   ├── PrimeMTM.lean         # Root file importing the 9 modules and the axiom audit
│   ├── PrimeMTM/             # 9 modules and AxiomAudit.lean
│   └── logs/FullBuild.log    # Log of the full build
└── Lean-FinTM2/              # Lean 4 library PrimeFinTM2: Theorems 1 and 2 on Mathlib's Turing.FinTM2
    ├── README.md             # Statements, machine model, module graph, build instructions
    ├── lean-toolchain        # leanprover/lean4:v4.34.1
    ├── lakefile.toml         # Lake project configuration (Mathlib, Lean-Math, the multiplier)
    ├── PrimeFinTM2.lean      # Root file importing the 14 modules and the axiom audit
    ├── PrimeFinTM2/          # 14 modules and AxiomAudit.lean
    └── logs/FullBuild.log    # Log of the full build
```

## Building the Paper

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Pseudo Proofs

The directory [`Pseudo-Proofs/`](Pseudo-Proofs/README.md) provides a complete, self-contained modular proof written in the **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX format. It organizes the full argument into a strictly acyclic 8-module DAG with typed semantic anchors, explicit `<<` definition/assumption dependency lists for every statement, cross-linked literature references, and embedded diagrams. Start with [`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md) for the dependency graph and topological reading order.

## Verifying the Lean 4 Formalization

The Lean 4 code is in two folders, both under Lean `v4.34.1` with Mathlib `v4.34.1`.

- [`Lean-Math/`](Lean-Math/README.md): the library `PrimeMTM` (2,942 lines) verifies the **core mathematical lemmas** underlying the paper, namely the modulus and quadratic-residue bounds, the divisor second-moment bound and binary quadratic-form unit uniqueness, the Bostan–Schost algebraic identities, exact digit-sum carry detection, the Kronecker/block-convolution and $H_3$ dyadic-transform invariants, Legendre's prime-counting identity, characteristic-two syndrome injectivity and one-sided weight certification, the Jensen gap-stream and amortized borrow potential bounds, and the abstract asymptotic cost assembly (`MainTheorem.lean`). It contains no Turing machine.
- [`Lean-FinTM2/`](Lean-FinTM2/README.md): the library `PrimeFinTM2` (277,681 lines in 119 files) proves Theorems 1 and 2 for a concrete machine in Mathlib's finite multi-stack Turing machine model `Turing.FinTM2`, with a strict input and output discipline. It builds on `Lean-Math` and imports one external result, the sub-$n \log n$ `FinTM2` integer multiplier of [`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean). Its README states the theorems, describes the machine model and its correspondence with the MTM of the paper, and lists where the Lean proof departs from the paper.

Each build ends with an axiom check over every declaration of the library, which allows only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`; a `sorry` fails this check. The logs of the full builds are [`Lean-Math/logs/FullBuild.log`](Lean-Math/logs/FullBuild.log) and [`Lean-FinTM2/logs/FullBuild.log`](Lean-FinTM2/logs/FullBuild.log). To rebuild, run in either folder:

```bash
lake build
```

The build of `Lean-FinTM2` needs about 30 GB of disk for its dependencies and about one hour.

---

# 多带图灵机上线性比特时间的确定性素数枚举

## 概述

以二进制形式写出所有不超过 $N$ 的素数需要

$$\sum_{p \le N} \bigl(\lfloor \log_2 p \rfloor + 1\bigr) = (\log_2 e + o(1)) N = \Theta(N) \text{ 比特，}$$

这为任意固定字母表的多带图灵机（MTM）施加了 $\Omega(N)$ 步的时间下界。本仓库包含相应的学术论文、基于 [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) 格式撰写的自包含模块化证明（`Pseudo-Proofs/`）以及配套 Lean 4 形式化验证代码，证明存在一台固定带数的确定性 MTM，在保持次线性工作空间的同时达到该最优时间下界：

- **定理 1（最优二进制素数枚举）：** 存在一台确定性 MTM，对以二进制给出的 $N \ge 2$，按升序以二进制形式枚举所有素数 $p \le N$，其最坏情况代价为

  $$\text{时间 } \Theta(N) \text{ 比特操作}, \qquad \text{空间 } O\left(\frac{N}{\log N} \exp\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ 比特。}$$

  工作空间为 $o(N / \log N)$ 比特，平均每个素数不到 1 比特。
- **定理 2（严格次线性差分编码枚举）：** 存在一台确定性 MTM，对以二进制给出的 $N \ge 2$，对所有素数 $p_1 = 2 < p_2 < \dotsb \le N$ 按升序输出差分编码素数流 $(2, p_2 - p_1, p_3 - p_2, \dotsc)$，其最坏情况代价为

  $$\text{时间 } O\left(N \exp\left(-\bigl(\log 2 - o(1)\bigr) \frac{\log\log N}{\log\log\log N}\right)\right) \text{ 比特操作}, \qquad \text{空间 } O\left(\frac{N \log\log N}{\log N}\right) \text{ 比特。}$$

算法构造结合了 Harvey 的二元二次型生成函数、基于 OpenAI（2026 年 9 月 23 日）亚 $n \log n$ 确定性整数乘法定理（$\kappa = 2^{-182}$）的四次扩域 $K \cong \mathbb{F}_{p_0^4}$ 求值、精确的 $2^{R_4}$ 进制数位和进位检测、解耦间距下的确定性批量素数计数、无表特征 2 伴随式解码，以及均摊的差分编码平方倍数消除。

## 仓库结构

```text
Prime-MTM/
├── README.md                 # 项目总览（本文件）
├── Paper/
│   ├── main.tex              # 论文 LaTeX 源码
│   ├── refs.bib              # BibTeX 参考文献库
│   ├── main.pdf              # 编译后的 PDF 论文
│   └── figures/              # 独立 TikZ 矢量示意图源码与 PDF（fig0–fig4）
├── Pseudo-Proofs/            # Pseudo Proofs 模块化证明（8 个证明模块 + 文献表 + 配图）
│   ├── README.md             # 模块依赖 DAG、文件总览与拓扑阅读顺序
│   ├── references.md         # 带精确定位的文献索引
│   ├── mtm_model.md
│   ├── moduli_syndrome.md
│   ├── nt_bounds.md
│   ├── field_carry.md
│   ├── compressed_conv.md
│   ├── batch_counting.md
│   ├── decoding_elim.md
│   ├── main_theorems.md
│   └── figures/              # 嵌入 PP 文档的高清示意图
├── Lean-Math/                # Lean 4 库 PrimeMTM：数学引理
│   ├── README.md             # 模块与论文对应关系及验证摘要
│   ├── lean-toolchain        # leanprover/lean4:v4.34.1
│   ├── lakefile.toml         # Lake 项目配置
│   ├── PrimeMTM.lean         # 导入 9 个模块与公理审计的根文件
│   ├── PrimeMTM/             # 9 个模块与 AxiomAudit.lean
│   └── logs/FullBuild.log    # 完整编译日志
└── Lean-FinTM2/              # Lean 4 库 PrimeFinTM2：Mathlib 的 Turing.FinTM2 上的定理 1 与定理 2
    ├── README.md             # 定理陈述、机器模型、模块依赖图与编译说明
    ├── lean-toolchain        # leanprover/lean4:v4.34.1
    ├── lakefile.toml         # Lake 项目配置（Mathlib、Lean-Math、整数乘法库）
    ├── PrimeFinTM2.lean      # 导入 14 个模块与公理审计的根文件
    ├── PrimeFinTM2/          # 14 个模块与 AxiomAudit.lean
    └── logs/FullBuild.log    # 完整编译日志
```

## 编译论文

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Pseudo Proofs 结构化证明

[`Pseudo-Proofs/`](Pseudo-Proofs/README.md) 目录包含采用 **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX 规范撰写的完整自包含模块化证明。全证明组织为严格无环的 8 模块依赖有向无环图（DAG），提供语义锚点、显式 `<<` 定义/假设依赖链、精确定位的文献引用以及嵌入式示意图。模块依赖图与拓扑阅读顺序见 [`Pseudo-Proofs/README.md`](Pseudo-Proofs/README.md)。

## 验证 Lean 4 形式化证明

Lean 4 代码分为两个目录，均使用 Lean `v4.34.1` 与 Mathlib `v4.34.1`。

- [`Lean-Math/`](Lean-Math/README.md)：库 `PrimeMTM`（2,942 行）验证论文背后的**核心数学引理**，包括模数构造与二次剩余密度、二元二次型单位唯一性与除数二阶矩上界、Bostan–Schost 代数恒等式、精确数位和进位检测、Kronecker 与分块卷积及 $H_3$ 二进变换不变量、Legendre 素数计数恒等式、特征 2 伴随式单射性与单边权重认证、Jensen 间隙流与均摊借位势能界，以及抽象代价函数的渐近合并（`MainTheorem.lean`）。该库不包含图灵机。
- [`Lean-FinTM2/`](Lean-FinTM2/README.md)：库 `PrimeFinTM2`（119 个文件、277,681 行）在 Mathlib 的有限多栈图灵机模型 `Turing.FinTM2` 上，对一台满足严格输入输出约束的具体机器证明定理 1 与定理 2。该库以 `Lean-Math` 为基础，并引入一个外部结果：[`platypii/integer-mult-bounds-lean`](https://github.com/platypii/integer-mult-bounds-lean) 中 `FinTM2` 上的亚 $n \log n$ 整数乘法器。其 README 给出定理陈述、机器模型及其与论文中 MTM 的对应关系，并列出 Lean 证明与论文不同之处。

每次编译的最后一步是对库中全部声明的公理检查，只允许 Lean 标准公理 `propext`、`Classical.choice` 与 `Quot.sound`；出现 `sorry` 则检查失败。完整编译日志见 [`Lean-Math/logs/FullBuild.log`](Lean-Math/logs/FullBuild.log) 与 [`Lean-FinTM2/logs/FullBuild.log`](Lean-FinTM2/logs/FullBuild.log)。在任一目录下运行以下命令即可重新编译：

```bash
lake build
```

`Lean-FinTM2` 的编译需要约 30 GB 磁盘空间存放依赖，并耗时约一小时。
