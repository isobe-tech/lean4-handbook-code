# Lean 4 数学ハンドブック / Lean 4 Mathematics Handbook — コード / Code

このリポジトリには、日本語版・英語版と、翻訳6版の例題コードが入っています。
This repository contains the examples for the Japanese and English editions and six translations.

| | 書籍 / Book | ディレクトリ / Directory |
|---|---|---|
| 日本語 | 『Lean 4 数学ハンドブック — 高校数学から現代数学まで』 | `Handbook/` |
| English | *Lean 4 Mathematics Handbook — From High-School Mathematics to Modern Mathematics* | `Handbook_EN/` |
| 한국어 · Deutsch · Français · Italiano · Español · हिंदी | 2026年12月初版 / December 2026 first editions | [`translations/`](translations/) |

[日本語](#日本語) ・ [English](#english) ・ [翻訳6版 / Six translations](translations/) ・ [正誤表 / Errata](ERRATA.md)

## Which English Lean 4 book should you read first?

| Your goal | Where to start |
|---|---|
| Learn how to turn a paper proof into Lean code. | [Writing Mathematical Proofs in Lean 4](https://www.amazon.com/dp/B0G6RTDS69). Follow proofs step by step through logic, induction, and classic examples such as the infinitude of primes. |
| Explore mathematics topic by topic with runnable Lean examples. | [Lean 4 Mathematics Handbook](https://www.amazon.com/dp/B0HHD6TWM7). Start with equations and progress through linear algebra, analysis, and modern mathematics. |

Prove one direction of De Morgan's law by cases, then check both directions of a linear equation over the integers. Both examples use built-in tactics. Run `lean examples/ProofExamples.lean` from this repository with Lean installed. [Try both proofs](examples/ProofExamples.lean)

---

## 日本語

書籍『Lean 4 数学ハンドブック — 高校数学から現代数学まで』に掲載した
Lean 4 コードの完全版です。

本書のコード枠は、すべてこのリポジトリの実ファイルから機械的に切り出して
います。本文用に書き直したコードは存在しません。したがって、本に載っている
コードはここでそのまま動きます。

### 動かす

```bash
lake exe cache get   # ビルド済み mathlib を取得(これを飛ばすと数時間かかる)
lake build           # 全コードを検証(日本語版・英語版の両方)
```

`lean-toolchain` に書かれた版を elan が自動で導入するので、Lean の
バージョンを手で指定する必要はありません。

日本語版だけを検証したいときは `lake build Handbook`、
英語版だけなら `lake build Handbook_EN` を使ってください。

### 検証環境

| | |
|---|---|
| Lean | v4.32.0 |
| mathlib | v4.32.0 |

版を固定しています。mathlib は活発に開発されており、版が違えば宣言名が
変わっていることがあります。本書のコードが手元で通らないときは、まず
`lean-toolchain` を照合してください。

日本語版は 218、英語増訂版は 268 の Lean ファイルで構成しています。
`sorry` は使っていません。

### 構成

章ごとのディレクトリの下に、節ごとのファイルが並びます。

```
Handbook/              日本語版
├── C02_Tour/          第2章 Lean 4 ツアー
├── C03_Setup/         第3章 環境構築
├── C04_Language/      第4章 Lean 言語の基礎
├── C05_Proofs/        第5章 証明の基本
├── C06_Numbers/ …     第6章以降(第II部 高校数学)
├── C16_Sets/ …        第16章以降(第III部 大学教養)
├── C28_Foundations/ … 第28章以降(第IV部 現代数学)
├── C40_Mathlib/ …     第40章以降(第V部 Lean の深層)
└── AppA_Tactics/      付録A tactic リファレンス

Handbook_EN/           英語増訂版（演習と研究特集を含む）
```

第1章(読み方)と第43章(プロジェクトの設計)にはコードがないため、
対応するディレクトリはありません。

英語版の増訂内容、初版当時のファイル、別の Lean バージョンで実行する
手順は [英語版の改訂記録](Handbook_EN/REVISION.md) にまとめました。
英語版の第1章と第43章に対応する演習は `Handbook_EN/Workshop/` にあります。

### 本文との対応

各ファイルには `-- BOOK: begin <タグ>` と `-- BOOK: end <タグ>` の
マーカーが入っています。本に載っているのはこの区間です。マーカーの外にも
検証済みのコードがあり、本では紙幅の都合で省いています。

### 正誤表

[ERRATA.md](ERRATA.md) に置いています。誤りを見つけたら Issue で
知らせてください。

### ライセンス

このリポジトリのコードは MIT ライセンスです([LICENSE](LICENSE))。
書籍の本文・図版の著作権は著者に帰属します。

---

## English

**Lean 4 Mathematics Handbook · EN-2026-12** is the expanded English companion.
Use [the revision guide](Handbook_EN/REVISION.md) to match the files to your copy.
The [first-release snapshot](https://github.com/isobe-tech/lean4-handbook-code/tree/f80239ef4e6429be593b3448bbfbd7e744d7f461/Handbook_EN)
preserves the August 2026 examples.

### Check the reference project

```sh
lean --version
lake exe cache get
lake build Handbook_EN
lake env lean Handbook_EN/C03_Setup/S01_FirstProof.lean
```

The root uses Lean and mathlib v4.32.0. `lake build Handbook_EN` checks 268 English source modules.
A bare `lake build` also checks the Japanese project. The libraries are separate.
Examples for the other six languages remain in [translations](translations/).

### Find an example

| In the book | Where to look |
|---|---|
| A code box | The file named on its tab. Read the surrounding imports, namespace and hypotheses. |
| The final case study | [Sums of cubes](Handbook_EN/C44_CaseStudy/S02_Explore.lean) |
| Landmark Proofs in Lean | [The three sets of worked examples](Handbook_EN/Afterword/) |
| Proof Workshop | [44 problems](Handbook_EN/Workshop/), one file per chapter |
| Reference material | [Tactics](Handbook_EN/AppA_Tactics/), [lookup](Handbook_EN/AppB_Dictionary/), [notation](Handbook_EN/AppC_Symbols/), [diagnostics](Handbook_EN/AppD_Troubleshooting/) |

Search for `-- BOOK: begin` to locate the source passages. Diagnostic exercises can
contain a deliberate error inside `#guard_msgs`. Run the whole file to check both the
expected message and the repair.

### Try the newer toolchain

The [v4.37.1 project](compatibility/lean-4.37.1/) has its own toolchain, manifest
and source tree. Open that folder as the project root. Keep the reference project intact.

```sh
cd compatibility/lean-4.37.1
lean --version
lake exe cache get
lake build Handbook_EN
```

See [English errata](ERRATA.md#english) for corrections.
The companion code is distributed under the [MIT license](LICENSE).
The author retains copyright in the book text and illustrations.
