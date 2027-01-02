# 正誤表 / Errata

[日本語](#日本語) ・ [English](#english)

[한국어](#ko) ・ [Deutsch](#de) ・ [Français](#fr) ・ [Italiano](#it) ・ [Español](#es) ・ [हिंदी](#hi)

---

## 日本語

『Lean 4 数学ハンドブック』(日本語版・英語版)の正誤表です。

日本語版については現時点で報告された誤りはありません。英語版の訂正は [English](#english) をご覧ください。

誤りを見つけたら、このリポジトリの Issue で知らせてください。
報告の際に、版(奥付の初版年月)・章節・ページ番号を添えていただけると
確認が早くなります。英語版か日本語版かも書き添えてください。

### 書式

修正が出たら、次の形で新しいものから順に並べます。

| 版 | ページ | 箇所 | 誤 | 正 |
|---|---|---|---|---|

### mathlib の版について

本書は Lean v4.32.0 / mathlib v4.32.0 で検証しています。これより新しい
mathlib では宣言名が変わっていることがありますが、それは本書の誤りでは
ないため、この正誤表には載せません。版の違いによる読み替えは本書の
付録Eを参照してください。

---

## English

### Corrections to the December 2026 English revision (EN-2026-12)

**2 January 2027.** Page numbers below refer to the numbers printed at the foot of the pages in the December English eBook. Kindle locations and paperback pages differ. These corrections concern the exposition. The accompanying Lean source files are unchanged.

#### Corrections

| Where to look | What to change |
|---|---|
| §7.3, pp. 176–177 | Linear combinations of inequalities alone do not settle every integer problem. For example, `0 < n < 1` has a real solution but no integer solution. Use `omega` for the integer contradiction. For `div_le_div_of_nonneg_left`, assume `0 ≤ a` and `0 < b ≤ c`. The conclusion is `a/c ≤ a/b`, with equality possible. |
| §§19.2 and 19.6, pp. 529 and 545 | Complex differentiability **throughout an open set** implies analyticity there. A derivative at a single point is insufficient. The function $z \mapsto \lvert z\rvert^2$ is complex differentiable only at zero. For real functions, continuity at a point is a limit condition. Connectedness of the graph is not a definition of continuity. |
| Table 19.5, p. 545 | The Taylor series of $\ln(1+x)$ about zero converges for $-1 < x \leq 1$. At $x=1$ it is the alternating harmonic series and sums to $\ln 2$. At $x=-1$ it diverges. The geometric series for $1/(1-x)$ diverges at both endpoints. |
| §19.6, pp. 545–546 | Convergence to the original function implies convergence of the Taylor series. The converse can fail. Extend $e^{-1/x^2}$ by zero at the origin. Its Taylor series at zero converges everywhere to zero, while the function is positive away from zero. |
| Chapter 20, pp. 559 and 575–576, especially Table 20.3 | Riemann sums use signed contributions. The area between two continuous graphs on $[a,b]$, with $a<b$, is $\int_a^b \lvert f(x)-g(x)\rvert\,dx$. The formula without the absolute value requires $f\geq g$. For $f(x)=x$ and $g(x)=0$ on $[-1,1]$, the area is 1 and the signed integral is 0. |
| Table 20.3, p. 576 | The graph-length formula shown assumes a continuously differentiable graph. For a probability density $f$ on the real line the finite mean is $\int_{\mathbb R} x f(x)\,dx$, assuming $\int_{\mathbb R} \lvert x\rvert f(x)\,dx < \infty$. |
| Chapter 20, pp. 580–581 | The space of integrable functions modulo equality almost everywhere is $L^1$. The general notation $L^p$ requires a condition on the power $p$ of the absolute value for finite positive $p$. Pointwise convergence alone does not justify passing a limit through an integral, even for Lebesgue integration. |
| §22.9, pp. 635–636 | A complement need not be unique. For the zero subspace the only complement is the whole space, and for the whole space it is the zero subspace. The quotient map restricts to an isomorphism from each complement onto the quotient. A derivative is a covector in the real-valued case discussed here. |
| §27.9, p. 802 | To define $P(A\mid B)$ by restricting to $B$ and normalizing, require $P(B)>0$. |
| §33.2, p. 969 | The example using `hf.measurable` equips both real lines with their Borel σ-algebras. An arbitrary choice of measurable structures need not make a continuous function measurable. |

#### Proof details and hypotheses

- **§14.5, p. 380.** Each row of the table of nonzero residues modulo 7 permutes the six entries. The product gives $a^6\cdot 6!\equiv 6!\pmod 7$. Cancellation works because $6!$ is invertible modulo 7.
- **Chapter 20, pp. 575–576 and 580–581.** The symmetric principal value of the integral of $x$ on the real line is zero. The ordinary improper integral diverges because each tail must converge separately. For the shrinking-interval example on $[0,1]$, replacing height $n$ by $\sqrt n$ yields integral $1/\sqrt n$. An integrable bound is $1/\sqrt x$ for positive $x$, extended by zero at zero.
- **§26.12, p. 776.** On an open disc, `DiffContOnCl` requires differentiability in the interior and continuity on the closure. The principal square root of $1-z$ on the unit disc illustrates why a derivative at the boundary point $1$ would be too strong.
- **§44.10, p. 1264.** In `cube_interval`, the caller supplies `hmn : m ≤ n`. The proof uses `nicomachus` twice in reverse and `Nat.succ_le_succ hmn` to split the range. At $m=n$ the interval is empty.
- **Arithmetic tensor geometry, p. 1284.** Primality enters the argument over a field. Once divisibility is given, `smallDet` needs only an integer modulus $M>2B^2$.

### Corrections to the August 2026 release

The following corrections are incorporated in the expanded English revision `EN-2026-12`. Chapter references work across printings. See the [revision guide](Handbook_EN/REVISION.md) for the two Lean environments and [the original snapshot](https://github.com/isobe-tech/lean4-handbook-code/tree/f80239ef4e6429be593b3448bbfbd7e744d7f461/Handbook_EN) for the earlier files.

| Where to look | Correction |
|---|---|
| Chapters 3 and 44 | The English library target is `Handbook_EN`. Chapter 44 now includes the proof of `nicomachus_closed` in `C44_CaseStudy/S02_Explore.lean`. Evaluating several inputs does not establish the universal formula. |
| Chapter 7 | The lower bound on x² − 2x is global. Its upper bound of 3 holds exactly for −1 ≤ x ≤ 3. The original interval [0, 3] is useful for the separate extremum problem. |
| Chapter 8 | Monotonicity of the identity needs the order structure but no extra bound on either argument. |
| Chapter 11 | Strict monotonicity gives injectivity. To show that every positive real number occurs as an exponential, use `Real.exp_log` with its positivity hypothesis. The other inverse law, `Real.log_exp`, holds for every real input. |
| Chapter 13 | Independence is sufficient for the expectation of a product to factor when the expectations exist in the finite example. The reverse implication fails. |
| Chapter 16 and later chapters | Some references say “Theorem” for a definition or example. In Chapter 16, for instance, 16.3 defines a family of sets and 16.5 gives a counterexample about images of intersections. Use the number and the heading at the destination. |
| Chapters 18–20 | A punctured limit does not determine a value at the point. The uniform-continuity proof uses a finite cover by balls of half the chosen radii. Check the endpoint and continuity hypotheses for differentiation and integration. |
| Chapter 21 | An ordered series can converge without being `Summable` in mathlib. The fallback value of `tsum` alone cannot establish convergence. |
| Chapter 24 | At the origin, the directional derivative of x³/(x²+y²), extended by zero, in the direction (2, 0) is **2**. Failure of additivity shows why the directional derivatives do not define a total derivative. |
| Chapters 25–27 | The existence and uniqueness hypotheses for differential equations are separate. Complex logarithms depend on the branch. Zero covariance alone does not establish independence. |
| Chapters 29–31 | Both subgroups in an internal direct product must be normal. A localization can lose injectivity. The Galois correspondence requires hypotheses on the extension. |
| Chapters 35, 39 and 40 | Updated theorem names and their hypotheses. The first release's descriptions of research projects and library coverage can be out of date. Check the pinned source for each result. |
| Chapter 36, why one chart cannot cover a sphere | Removing a point from an open disk leaves it connected. The original disconnection argument fails. A global chart would give a continuous injection from the sphere into the plane. Borsuk–Ulam gives an antipodal pair with the same image, which rules out that injection. See Hatcher, *Algebraic Topology*, Theorem 1.10. |
| Appendices B–D | Corrected declaration names and meanings, input shortcuts and diagnostic examples. Use `\integral` for ∫. The input abbreviation `\int` produces ℤ in the extension used in this revision. |
| Tables, comparisons and indexes | Long comparisons now have room to continue across a page boundary. The three indexes have been rebuilt for the new pagination. |

Please include the revision, chapter and section in any issue. For a code example, add the file path, a minimal reproduction and the output of `lean --version`.

---

# 翻訳6版 / Six translations

<a name="ko"></a>

## 한국어판 (ko)

초판은 2026년 12월입니다. 현재 공개된 정오 사항은 없습니다.

오류를 발견하면 [GitHub 이슈](https://github.com/isobe-tech/lean4-handbook-code/issues)에 언어(`ko`), 판권면의 초판 발행 연월, 장·절, 페이지, 해당 문구와 수정 제안을 적어 주세요. 코드 문제라면 파일 경로와 Lean 오류 메시지도 함께 보내 주세요. [예제 코드](translations/)는 Lean과 mathlib v4.32.0을 사용합니다.

<a name="de"></a>

## Deutsche Ausgabe (de)

Erstausgabe vom Dezember 2026. Derzeit sind keine Korrekturen veröffentlicht.

Wenn Sie einen Fehler finden, eröffnen Sie bitte ein [GitHub-Issue](https://github.com/isobe-tech/lean4-handbook-code/issues). Geben Sie die Sprache (`de`), Monat und Jahr laut Impressum, Kapitel, Abschnitt, Seite, den betroffenen Text und Ihren Korrekturvorschlag an. Bei Codeproblemen helfen zusätzlich der Dateipfad und die Meldung von Lean. Der [Begleitcode](translations/) verwendet Lean und mathlib v4.32.0.

<a name="fr"></a>

## Édition française (fr)

Première édition de décembre 2026. Aucun erratum n’a encore été publié.

Pour signaler une erreur, ouvrez un [ticket sur GitHub](https://github.com/isobe-tech/lean4-handbook-code/issues). Indiquez la langue (`fr`), le mois et l’année de l’édition, le chapitre, la section, la page, le passage concerné et la correction proposée. Pour le code, ajoutez le chemin du fichier et le message de Lean. Le [code des exemples](translations/) utilise Lean et mathlib v4.32.0.

<a name="it"></a>

## Edizione italiana (it)

Prima edizione di dicembre 2026. Al momento non sono state pubblicate correzioni.

Per segnalare un errore, apri una [segnalazione su GitHub](https://github.com/isobe-tech/lean4-handbook-code/issues). Indica la lingua (`it`), il mese e l’anno riportati nel colophon, il capitolo, la sezione, la pagina, il passaggio e la correzione proposta. Se il problema riguarda il codice, aggiungi il percorso del file e il messaggio di Lean. Il [codice degli esempi](translations/) usa Lean e mathlib v4.32.0.

<a name="es"></a>

## Edición en español (es)

Primera edición de diciembre de 2026. Todavía no se han publicado correcciones.

Para comunicar un error, abra una [incidencia en GitHub](https://github.com/isobe-tech/lean4-handbook-code/issues). Indique el idioma (`es`), el mes y el año que figuran en los créditos, el capítulo, la sección, la página, el pasaje y la corrección propuesta. Si el problema está en el código, incluya la ruta del archivo y el mensaje de Lean. El [código de los ejemplos](translations/) utiliza Lean y mathlib v4.32.0.

<a name="hi"></a>

## हिंदी संस्करण (hi)

प्रथम संस्करण दिसंबर 2026 का है। अभी कोई प्रकाशित सुधार नहीं है।

त्रुटि मिलने पर [GitHub पर इश्यू](https://github.com/isobe-tech/lean4-handbook-code/issues) खोलें। भाषा (`hi`), प्रकाशन विवरण में दिया महीना और वर्ष, अध्याय, खंड, पृष्ठ, संबद्ध अंश और सुझाया गया सुधार लिखें। कोड की समस्या हो तो फ़ाइल का पथ और Lean का संदेश भी जोड़ें। [उदाहरणों का कोड](translations/) Lean और mathlib v4.32.0 का उपयोग करता है।
