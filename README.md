# Deterministic Enumeration of Primes in Linear Bit Time on Multitape Turing Machines

## Overview

Writing all primes $p \le N$ in binary requires

$$\sum_{p \le N} \bigl(\lfloor \log_2 p \rfloor + 1\bigr) = (\log_2 e + o(1)) N = \Theta(N) \text{ bits,}$$

imposing an $\Omega(N)$ step lower bound on any fixed-alphabet multitape Turing machine (MTM). This repository contains the paper, a self-contained modular [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) exposition (`Paper/pp/`), and the accompanying Lean 4 formalization showing that a fixed-tape deterministic MTM matches this lower bound while using sublinear working space:

- **Theorem 1 (Optimal Binary Prime Enumeration):** A deterministic MTM enumerates all primes $p \le N$ in ascending binary order in worst-case bit time $\Theta(N)$ and worst-case working space $O\bigl((N / \log N) \exp(-(\log 2 - o(1)) \log\log N / \log\log\log N)\bigr) = o(N / \log N)$ bits (fewer than one bit per prime on average).
- **Theorem 2 (Strictly Sublinear Gap-Encoded Enumeration):** Under stripped binary gap-encoded output $(2;\, p_2 - p_1,\, p_3 - p_2,\, \dots)$, the same framework runs in worst-case bit time $O\bigl(N \exp(-(\log 2 - o(1)) \log\log N / \log\log\log N)\bigr)$ and worst-case working space $O(N \log\log N / \log N)$ bits.

The construction combines Harvey's binary quadratic-form generating functions, evaluation over a quartic extension $K \cong \mathbb{F}_{p_0^4}$ via OpenAI's September 23, 2026 sub-$n\log n$ deterministic integer multiplication theorem ($\kappa = 2^{-182}$), exact base-$2^{R_4}$ digit-sum carry detection, deterministic batch prime counting at decoupled spacing, table-free characteristic-two syndrome decoding, and amortized gap-encoded square-multiple elimination.

## Repository Structure

```text
Prime-MTM/
├── README.md                 # Project overview (this file)
├── Paper/
│   ├── main.tex              # Paper LaTeX source
│   ├── refs.bib              # BibTeX bibliography
│   ├── main.pdf              # Compiled PDF
│   ├── figures/              # Standalone TikZ vector figures (fig0–fig4)
│   └── pp/                   # Modular Pseudo Proofs exposition (8 modules + references + diagrams)
│       ├── README.md         # Module dependency DAG, file overview, and reading order
│       ├── references.md     # Literature references with pinpoint locations
│       ├── mtm_model.md
│       ├── moduli_syndrome.md
│       ├── nt_bounds.md
│       ├── field_carry.md
│       ├── compressed_conv.md
│       ├── batch_counting.md
│       ├── decoding_elim.md
│       ├── main_theorems.md
│       └── images/           # High-resolution diagrams embedded in PP modules
└── Lean/
    ├── README.md             # Module-to-paper mapping and verification summary
    ├── verification.log      # Complete build, forbidden-token, and #print axioms log
    ├── lean-toolchain        # leanprover/lean4:v4.33.1
    ├── lakefile.toml         # Lake project configuration
    ├── PrimeMTM.lean         # Root module importing all 9 formalization modules
    └── PrimeMTM/
        ├── Moduli.lean
        ├── BostanSchost.lean
        ├── BlockConvolution.lean
        ├── CarryDetection.lean
        ├── LegendreSieve.lean
        ├── SyndromeDecoding.lean
        ├── DivisorMoments.lean
        ├── AmortizedElimination.lean
        └── MainTheorem.lean
```

## Pseudo Proofs

The directory [`Paper/pp/`](Paper/pp/README.md) provides a complete, self-contained modular proof written in the **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX format. It organizes the full argument into a strictly acyclic 8-module DAG with typed semantic anchors, explicit `<<` definition/assumption dependency lists for every statement, cross-linked literature references, and embedded diagrams. Start with [`Paper/pp/README.md`](Paper/pp/README.md) for the dependency graph and topological reading order.

## Building the Paper

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Verifying the Lean 4 Formalization

All 9 Lean 4 modules (2,893 lines across 10 files, 55 headline theorems) compile cleanly under Lean `v4.33.1` + Mathlib with 0 errors, 0 warnings, 0 `sorry`, and only standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). See [`Lean/README.md`](Lean/README.md) for the module-to-paper map and [`Lean/verification.log`](Lean/verification.log) for the full transcript, or rebuild locally via:

```bash
cd Lean
lake build
```

**Verification scope:** The Lean 4 code verifies the **core mathematical lemmas** underlying the paper—specifically the modulus and quadratic-residue bounds, divisor second-moment bound and binary quadratic-form unit uniqueness, Bostan–Schost algebraic identities, exact digit-sum carry detection, Kronecker/block-convolution and $H_3$ dyadic-transform invariants, Legendre's prime-counting identity, characteristic-two syndrome injectivity and one-sided weight certification, Jensen gap-stream and amortized borrow potential bounds, and abstract asymptotic cost-assembly / parameter-margin checks (`MainTheorem.lean`). It does **not** formalize an explicit multitape Turing machine model (e.g., Mathlib's `TM2` / `TM2ComputableInTime`), tape-level algorithm semantics, end-to-end machine correctness, or the cited external theorems (such as OpenAI's integer multiplication bound, AKS primality testing, Selberg's sieve, and the prime number theorem).

---

# 多带图灵机上线性比特时间的确定性素数枚举

## 概述

以二进制形式写出所有不超过 $N$ 的素数需要

$$\sum_{p \le N} \bigl(\lfloor \log_2 p \rfloor + 1\bigr) = (\log_2 e + o(1)) N = \Theta(N) \text{ 比特，}$$

这为任意固定字母表的多带图灵机（MTM）施加了 $\Omega(N)$ 步的时间下界。本仓库包含相应的学术论文、基于 [Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs) 格式撰写的自包含模块化证明（`Paper/pp/`）以及配套 Lean 4 形式化验证代码，证明存在一台固定带数的确定性 MTM，在保持次线性工作空间的同时达到该最优时间下界：

- **定理 1（最优二进制素数枚举）：** 存在一台确定性 MTM，能够按升序以二进制形式枚举所有素数 $p \le N$，最坏情况比特时间复杂度为 $\Theta(N)$，最坏情况工作空间复杂度为 $O\bigl((N / \log N) \exp(-(\log 2 - o(1)) \log\log N / \log\log\log N)\bigr) = o(N / \log N)$ 比特（平均每个素数不到 1 比特工作空间）。
- **定理 2（严格次线性差分编码枚举）：** 若采用省略前导零的二进制相邻素数差编码输出 $(2;\, p_2 - p_1,\, p_3 - p_2,\, \dots)$，同一框架的最坏情况比特时间复杂度为 $O\bigl(N \exp(-(\log 2 - o(1)) \log\log N / \log\log\log N)\bigr)$，最坏情况工作空间复杂度为 $O(N \log\log N / \log N)$ 比特。

算法构造结合了 Harvey 的二元二次型生成函数、基于 OpenAI（2026 年 9 月 23 日）亚 $n \log n$ 确定性整数乘法定理（$\kappa = 2^{-182}$）的四次扩域 $K \cong \mathbb{F}_{p_0^4}$ 求值、精确的 $2^{R_4}$ 进制数位和进位检测、解耦间距下的确定性批量素数计数、无表特征 2 伴随式解码，以及均摊的差分编码平方倍数消除。

## 仓库结构

```text
Prime-MTM/
├── README.md                 # 项目总览（本文件）
├── Paper/
│   ├── main.tex              # 论文 LaTeX 源码
│   ├── refs.bib              # BibTeX 参考文献库
│   ├── main.pdf              # 编译后的 PDF 论文
│   ├── figures/              # 独立 TikZ 矢量示意图源码与 PDF（fig0–fig4）
│   └── pp/                   # Pseudo Proofs 模块化证明（8 个证明模块 + 文献表 + 配图）
│       ├── README.md         # 模块依赖 DAG、文件总览与拓扑阅读顺序
│       ├── references.md     # 带精确定位的文献索引
│       ├── mtm_model.md
│       ├── moduli_syndrome.md
│       ├── nt_bounds.md
│       ├── field_carry.md
│       ├── compressed_conv.md
│       ├── batch_counting.md
│       ├── decoding_elim.md
│       ├── main_theorems.md
│       └── images/           # 嵌入 PP 文档的高清示意图
└── Lean/
    ├── README.md             # 模块与论文对应关系及验证摘要
    ├── verification.log      # 完整编译、禁用关键字审计与 #print axioms 日志
    ├── lean-toolchain        # leanprover/lean4:v4.33.1
    ├── lakefile.toml         # Lake 项目配置
    ├── PrimeMTM.lean         # 导入全部 9 个形式化模块的根文件
    └── PrimeMTM/
        ├── Moduli.lean
        ├── BostanSchost.lean
        ├── BlockConvolution.lean
        ├── CarryDetection.lean
        ├── LegendreSieve.lean
        ├── SyndromeDecoding.lean
        ├── DivisorMoments.lean
        ├── AmortizedElimination.lean
        └── MainTheorem.lean
```

## Pseudo Proofs 结构化证明

[`Paper/pp/`](Paper/pp/README.md) 目录包含采用 **[Pseudo Proofs](https://github.com/xuda-ye-math/Pseudo-Proofs)** Markdown/KaTeX 规范撰写的完整自包含模块化证明。全证明组织为严格无环的 8 模块依赖有向无环图（DAG），提供语义锚点、显式 `<<` 定义/假设依赖链、精确定位的文献引用以及嵌入式示意图。模块依赖图与拓扑阅读顺序见 [`Paper/pp/README.md`](Paper/pp/README.md)。

## 编译论文

```bash
cd Paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## 验证 Lean 4 形式化证明

全部 9 个 Lean 4 模块（共 10 个文件、2,893 行代码、55 个主要定理）在 Lean `v4.33.1` + Mathlib 下完整通过编译，零错误、零警告、零 `sorry`，且仅依赖 Lean 标准公理（`[propext, Classical.choice, Quot.sound]`）。模块对照表见 [`Lean/README.md`](Lean/README.md)，完整验证记录见 [`Lean/verification.log`](Lean/verification.log)，也可通过以下命令在本地复现：

```bash
cd Lean
lake build
```

**验证范围说明：** 本 Lean 4 形式化验证的是论文背后的**核心数学引理**，包括模数构造与二次剩余密度、二元二次型单位唯一性与除数二阶矩上界、Bostan–Schost 代数恒等式、精确数位和进位检测、Kronecker 与分块卷积及 $H_3$ 二进变换不变量、Legendre 素数计数恒等式、特征 2 伴随式单射性与单边权重认证、Jensen 间隙流与均摊借位势能界，以及抽象代价函数的渐近合并与参数裕度检查（`MainTheorem.lean`）。本代码**不包含**显式多带图灵机模型（如 Mathlib 的 `TM2` / `TM2ComputableInTime`）、磁带级算法实现与端到端机器正确性证明，也不重新形式化论文所引用的外部经典定理（如 OpenAI 整数乘法界、AKS 素性测试、Selberg 筛法与素数定理）。
