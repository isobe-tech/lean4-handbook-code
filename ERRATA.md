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
