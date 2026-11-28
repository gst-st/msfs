# MSFS — The Moduli Space of Formal Systems

*The Moduli Space of Formal Systems: Classification, Stabilization, and a No-Go Theorem for Absolute Foundations.*

Max Sereda, 2026 · [Zenodo DOI 10.5281/zenodo.19755781](https://doi.org/10.5281/zenodo.19755781) · 41 pages as initially deposited (`paper-en/zenodo/`); current revision: **`paper-en/msfs-paper.pdf` (90 pages, 2,514 LaTeX lines)** and **`paper-ru/msfs-paper-ru.pdf` (100 pages, 2,435 LaTeX lines, 1-to-1 Russian edition)** · **105 formal environments** (25 definitions, 7 lemmas, 33 theorems, 8 corollaries, 16 propositions, 14 remarks, 2 conventions; 12 numbered sections, 3 appendices, 39 subsections, 57 proofs, 6 TikZ figures, 1 practical-domain table, 70 bibliography entries, 131 labels) · companion [Verum corpus](./verum-corpus/) (Wave 1–3: **15** standalone zero-axiom modules, **688/688** `verum verify` items comprising **67** `public theorem` multi-step declarations and **621** verified `public pure fn` helpers, Track B correspondence proofs `proofs/ss-membership/` + `proofs/afnt-alpha-id/`, and **43** quarantined legacy schematic axioms) and sibling constructive Lean 4 kernel `lean4-mf-kernel` (**107** modules including **32** in `Autogeny/`, **38,335** compiled `.olean` `env.constants` entries [**10,606** in `Autogeny.*`] / **8,562** top-level `.lean` source declarations [**2,213** in `Autogeny/`], **1,463** audited `#print axioms` [**650** in `Autogeny/`], **345** strictly zero-axiom theorems, **227** `NonVacuity` instances across **32/32** `Autogeny/` modules, `0 Classical.choice`).

For an engineer, MSFS asks when one formal model can replace another while preserving the observations, decisions or proofs a task requires. In a cognitive system such as SYNARC, two learned observers can agree throughout training yet distinguish different future actions. MSFS helps specify the comparison to test and the information it must preserve. An implementation still has to establish that comparison for its actual programs.

## The question this work changes

Instead of asking *which formal system is the single true foundation of mathematics*, MSFS studies the categorical space of coherent foundations and its outer boundary:

> **Which comparisons between Rich foundations survive changes of presentation, and which hypotheses exclude an absolute foundation?**

The totality of formal foundations satisfying the Rich-metatheory conditions `(R1)–(R5)` (with doctrine-preserving Makkai–Reyes model semantics in `(R5a)`) is organized into a $2$-category $\mathcal{F}$ and (modulo Morita/gauge equivalence) a classifying $2$-prestack / localized $2$-category $\mathfrak{M} := \mathcal{F}[\mathrm{gauge}^{-1}]$. This work cleanly separates:
1. **Boundary results (`AFN-T α`, `AFN-T β`, `Dual-AFN-T`)**, proved in $\mathsf{ZFC} + 2\text{-inacc}$ with explicit scope hypotheses (direct/slice-conservative identity mechanism $(\alpha_0)$ across all $\mathrm{R\text{-}S}$, and strong diagonal anti-absoluteness $(\alpha_{\mathrm{diag}})$ under canonical $\Sigma_1$-binumeration and classical or negative-translated relative proof-translation);
2. **Conditional interior comparison criteria & `B1–B6` sharp epistemic splits** (`thm:meta-mult`, `thm:meta-cat`, `thm:meta-cat-fib`, `thm:lateral`, `thm:slice-locality`, `thm:ac-oc-duality`, `thm:paraconsistent-afnt`, `thm:I-fragment`, `prop:q2-candidates`, `thm:q3-exhaustiveness-boundary`), where exact proved fragments `[Т]`, conditional criteria `[С]`, obstructions/countermodels `[✗]`, and remaining open barriers `[П]` are separated explicitly;
3. **Open frontier obligations** (`B1`: BSP21/$(\infty,\omega)$ external `(Stab-1)` & moduli bridge `thm:bergner-lurie-stab`; `B2`: universal meta-stabilization `thm:meta-stab`, `cor:meta-closure`; `B3`: full $(\infty,2)$-hyperstack `prob:131T` `(B3-Obs1)–(B3-Obs4)`; `B4`: `(O-AC3)–(O-AC5b)` `rem:oac5-godel-split`; `B5`: global `(I-4)` `rem:I4-isolation`; `B6`: single maximal `Q2` classifier & `(B-Q3.1)–(B-Q3.5)`) and **comparative placement** (`thm:subsumption`).

## Stratified architecture

```mermaid
flowchart LR
 classDef fnd fill:#bbdefb,stroke:#1976d2,color:#000
 classDef cls fill:#c8e6c9,stroke:#388e3c,color:#000
 classDef top fill:#fff9c4,stroke:#fbc02d,color:#000
 classDef abs fill:#ffccbc,stroke:#e64a19,color:#000,stroke-dasharray:5 5
 FND["𝓛_Fnd — Rich-foundations<br/>(R1)–(R5)"]:::fnd
 CLS["𝓛_Cls — classifiers<br/>(M1)–(M5)"]:::cls
 TOP["𝓛_Cls^⊤ — maximal<br/>(Max-1)–(Max-4)"]:::top
 ABS["𝓛_Abs^AFN = ∅<br/>(AFN-T scope; B-Q3.5 open)"]:::abs
 FND -- "Cls (horizontal meta)" --> CLS
 CLS -- "⊇ maximal subclass" --> TOP
 TOP -- "Gen (vertical meta)" --> ABS
```

| Stratum | Conditions | Status in current revision |
|---|---|---|
| $\mathcal{L}_{\mathrm{Fnd}}$ | `(R1)–(R5)` | Populated by $\mathsf{ZFC}$, $\mathsf{PA}$, $\mathsf{MLTT}$, $\mathsf{CIC}$, $\mathsf{HoTT}$, $\mathrm{Eff}$-theory, etc. |
| $\mathcal{L}_{\mathrm{Cls}}$ | `(M1)–(M5)` | Conditional plurality criterion (`thm:meta-mult`) for distinct essential classification images |
| $\mathcal{L}_{\mathrm{Cls}}^{\top}$ | `(Max-1)–(Max-4)` | Conditional biequivalence criterion (`thm:meta-cat`) given common comparison target & hom-equivalences |
| $\mathcal{L}_{\mathrm{Abs}}$ | $(F_S) \wedge (\Pi_{4, S, n}) \wedge (\Pi_{3\text{-max}, S, n})$ | **$\mathcal{L}_{\mathrm{Abs}}^{\mathrm{AFN}} = \emptyset$ across the AFN-T scopes (`thm:afnt-alpha`); residual frontier `(B-Q3.5)` open `[П]`** |

## Summary of principal results

1. **Two-mechanism `AFN-T α` (`thm:afnt-alpha`).** Emptiness of the AFN-T-scoped stratum $\mathcal{L}_{\mathrm{Abs}}^{\mathrm{AFN}} \subseteq \mathcal{L}_{\mathrm{Abs}}$ (with pointed-slice Morita-reducibility $\Phi/x$ aligned across `conv:notation`, `def:strcat`, and `def:pi4`) is established by two complementary mechanisms:
   - **Direct and structured slice-conservative presentations.** The model-code class and its evaluation assignment are fixed independently of the candidate. For a direct presentation the comparison is the specified pointed equivalence $e$ with the canonical syntactic representative. For a proper inclusion $K=\mathrm{Syn}(\iota_F)$ the presentation supplies the two structure isomorphisms and full faithfulness on the pointed slice. The target $Y$ is the translated syntactic point, and $K\circ e:X\to Y$ refutes $\Pi_4$.
   - **Strong Diagonal Anti-Absoluteness $(\alpha_{\mathrm{diag}})$**: for *arbitrary* faithful subtheory inclusions $\iota_F : F \hookrightarrow S$ (without slice-conservativity and even if $\Pi_4$ is punctured or omitted), under a canonical $\Sigma_1$-binumeration $\sigma_S$ of $S$'s axioms and classical first-order relative interpretability (or an explicit negative translation plus primitive-recursive proof-translation verifiable in $\mathsf{PA}$ for intuitionistic/linear/type-theoretic systems), $(F_S) \wedge (\Pi_{3\text{-max},S,n})$ is refuted by testing against $T_S := \mathsf{PA} + \mathrm{Con}_{\sigma_S}(S) \in \mathcal{F}$ (whose `(R3)` model is standard $\mathbb{N} \in \mathbf{U}_1 \subset \mathbf{U}_2$ and whose $\mathbf{U}_1$-carrier Boolean model category $\mathrm{Mod}_{\mathrm{elem}}^{\mathbf{U}_1}(T_S)$ is $\mathbf{U}_2$-small and $\kappa_1$-accessible via Makkai–Reyes) and applying Gödel–Feferman–Pudlák Second Incompleteness (Feferman 1960; Pudlák 1985). Outside both regimes, the residual frontier `(B-Q3.5)` remains open `[П]`.
2. **Transfinite & proper-class `AFN-T β` (`thm:afnt-beta`, `prop:proper-class`).** $\mathbf{U}_2$-cofinal diagrams with explicitly $S$-definable objects and coherent transitions whose colimit exists in $\mathbf{U}_2$ stay inside $\mathcal{S}_S^{\mathrm{global}}$ and fail $\Pi_4$, while arbitrary directed or proper-class towers obey an unconditional excluded-middle dichotomy on the limit object $A_\infty$ (illustrated by the terminal-collapse counterexample showing why diagram uniformity cannot be inferred from colimit definability).
3. **Two-stage `AC/OC` architecture (`sec:ac-oc-duality`, `thm:ac-oc-duality`, `def:o-ac-conditions`, `thm:ac-oc-2cat-loc`, `thm:perf-2cat-obstructions`, `rem:oac5-godel-split`, `thm:dual-afnt`).**
   - **Stage 1 (pre-localization)**: the section–forgetful adjunction $\varepsilon \dashv \alpha : \mathcal{E} \to \mathcal{F}$ is strictly asymmetric ($\alpha \circ \varepsilon = \mathrm{id}_{\mathcal{F}}$, counit $(\mathrm{id}_F, \iota) : \varepsilon(F) \to E$ distinct from retraction $(\mathrm{id}_F, r) : E \to \varepsilon(F)$, with non-invertible internal reflector unit $\eta_r$ in $\mathcal{E}$).
   - **Stage 2 (post-localization & `B4`)**: strict $2$-categorical Pronk span biequivalence for any `CompStrict2Cat` and `BiPushout2Data` `Perf` hold unconditionally (`[Т]`), accessible $(\infty, 1)$-localization and $n=1$ `Perf` hold on $\kappa$-accessible pushout fragments (`[Т]`), while $(\infty, 2)$ saturation/homotopy-pullback lifting is conditional (`[С]`), `CM-1..CM-4b` refute weakening `(BF3)/(BF4)/Perf` (`[✗]`), and `(O-AC5a)` definitional conservativity separates from `(O-AC5b)` Gödel II equiconsistency (`[✗]`/`[П]`). Independently of localization, `thm:dual-afnt` establishes $\mathcal{L}_{\mathrm{Abs}}^{\mathcal{E},\mathrm{AFN}} = \emptyset$ directly in $\mathcal{E}$ across both its syntactically conservative retraction branch (requiring `lem:SS-membership-E`~(i)–(iii)) and its general diagonal branch (`thm:afnt-alpha`~(ii)(a)–(b)). The dual global membership criterion uses a construction of the chosen reflective quadruple, including its pointing and retraction.
4. **Intensional refinement, grading, and `B1–B6` resolutions (`sec:intensional`, `sec:meta`, `sec:bypass-boundary`, `app:categorical`).**
   - **`B1` (`thm:enrichment-noncommutativity`, `thm:cond-infty-stab`, `thm:b1-stab-resolution`, `thm:bergner-lurie-stab`)**: `Alg_cat` commutes with $\mathbb{N}^{\mathrm{op}}$-limits `[Т]` and $\mathrm{Cat}(\mathrm{Cat}_{(\infty,\omega)}^{\mathrm{coind, GH}}) \simeq \mathrm{Cat}_{(\infty,\omega)}^{\mathrm{coind, GH}}$ holds unconditionally `[Т]` (and conditionally for BSP21 `[С]`), whereas `(Stab-2')` for $\mathrm{Cat}_{(\infty,\omega)}^{\tau\text{-}\mathrm{lim}}$ ($2^{\aleph_0} \neq 1$ via $\varprojlim^1$) and $T : \mathrm{Cat}^{\mathrm{coind, GH}} \to \mathrm{Cat}^{\tau\text{-}\mathrm{lim}}$ are refuted `[✗]`.
   - **`B2` (`def:meta-gauge-quotient`, `prop:meta-quotient-finite`, `thm:meta-nonidempotence-obstruction`, `thm:meta-conditional-idem`, `thm:b2-sigma2-bracket`–`thm:b2-finite-rank-nogo`)**: finite-stage quotient `[Т]`, class-separating `(M2)` & fibered `(M3)` obstructions `[Т]`, $\Sigma_2$-reflection consistency bracket strictly below Mahlo `[Т]`, common-signature decoupled `(Idem-1)–(Idem-4)` realizability (with $\mathbf{U}_1$-relative $\mathrm{Ind}_\lambda^{\mathbf{U}_1}$, object-equivalence-class injectivity $\mathrm{Ob}/\!\simeq_2$, and ambient site-level $L : \mathcal{C} \rightleftarrows \mathcal{C}^{(2)} : U$) & strict $2$-categorical mutual independence (`IdemNot1`–`IdemNot4`, with coordinate-support $\mathrm{Cl}$ on $\mathrm{IdemNot2}$ and $2^{\aleph_0}$ spine-plus-leaf $[P_S, \mathbf{Cat}(\mathbf{U}_1)]$ on $\mathrm{IdemNot3}$) `[Т]`, conditional idempotency `[С]`, sharp $n$-stage separation `[Т]`, and unconditional refutation of unstratified finite-rank closure in fixed $\mathbf{U}_n$ `[✗]`.
     For the two full accessible stages over the countable syntactic base, the minimal reachability classes grow from countably many to at least $\kappa_1$. Even two full subsites with two object-equivalence classes apiece can fail `Idem-4`. The positive comparison constructs an adjoint equivalence for matching full site presentations. [Reachability and powerset atoms](proofs/RestrictedMinima.lean) · [Ordinary sites and covering sieves](proofs/BoundedStageSites.lean) · [Native Verum verification](verum-corpus/scripts/verify_source_minimal_points.py).
     After descent, nonempty covers of the probes protect the reachability minima among represented objects. A finite pair of classifier sites with five and four objects nevertheless has equivalent represented stacks; on a shared two-chart observation base, one and two global point classifiers complete to the same eight compatible bit triples. Both the test site and the objects to be glued are part of the statement.
     Proposition 9.24 tests equality of represented powerset labels using the original arrows and covering sieves. On the full ordinary stage, nonempty probe covers preserve at least the cardinalities of the powersets. These already yield $\kappa_1$ labels in the rebuilt stage. A retained category-valued point probe recovers each rank from the atoms of its inclusion order.
   - **`B3` (`thm:meta-cat-fib`, `rem:fib-independence`, `rem:grothendieck-intermediate-model`, `prob:131T`)**: `(Fib-1)–(Fib-3)` independence (`NoFib1..NoFib3_faith`), Dual Actica 13-axiom audit, subcanonical sheafification preservation `(B3-Obs2)` vs. non-subcanonical $J_{\mathrm{ne}}$/$J_{\mathrm{ch}}$ collapses, and full $(\infty,2)$-hyperstack problem `131.T` (`(B3-Obs1)–(B3-Obs4)` `[П]`).
   - **`B5` (`def:Sint`, `def:I-fragment`, `thm:I-fragment`, `rem:I4-isolation`, `rem:grading-open`, `prop:resource-grading-model`)**: `thm:I-fragment` closes `(I-1)–(I-2)` and the syntactic display separation `(W2)` of `(I-3)` constructively on $\mathcal{F}_{\mathsf{MLTT}}$ `[Т]` (with Morita-equality $[T_{\mathrm{int}}] = [T_{\mathrm{ext}}]$ conditional `[С]` on matching Hofmann / Kapulkin–Li across $\Sigma_{\mathsf{MLTT}}$), `ActCostGrade` (`R-12`) and `Poset2Cat_Z2` (`A4`, $\operatorname{gr}_G(p_{2^{2^n}})=n$) realize non-collapsing gradings `[Т]`, while `(I-4a)–(I-4c)` split into bivariant bridges vs.\ Diamond/strict-pb BC/Option A/`(BF3)–(BF4)` obstructions `[✗]` and global open barriers `[П]`.
   - **`B6` (`prop:q2-candidates`, `thm:q3-exhaustiveness-boundary`, §12 `Q2`–`Q3`)**: `cAsm`/`Eff` non-cocompleteness `[Т]` (`Q2-Cnd.5`), open-ended `Q2` diagonal no-gos `[Т]`/`[✗]` vs.\ bounded relative completeness `[С]`, raw `Q3` overlap `[✗]` + 11-gate precedence partition $\mathcal{T}_8$ `[Т]`, 9th boundary `(B-Q3.5)` `[✗]`/`[П]`, and witnesses ($S_{\Pi_1}$, $\mathcal{D}_3$, $S_\infty(B)$, $\mathbf{B}\mathbb{Z}_2$) `[Т]`.
5. **Paraconsistent conditional transfer (`def:paraconsistent-rs`, `thm:paraconsistent-afnt`).** Formulated with existential non-explosion ($\exists \phi,\, \bot \not\vdash_{S'} \phi$) and explicit boundary-predicate-preserving classical-kernel translation hypotheses.

## Verification & companion formalizations

- **Portable Verum corpus (`verum-corpus/`)**:
  - **Wave 1 + Wave 2 + Wave 3 standalone zero-axiom modules (`src/theorems/msfs/wave{1,2,3}_*.vr`)**: **15** modules, **688/688** `verum verify` items proved comprising **67** `public theorem` multi-step declarations and **621** verified `public pure fn` helpers (`158` Wave 1 + `434` Wave 2 + `96` Wave 3: `wave3_certificate_adequacy` [5 theorems / `45` items] and `wave3_left_null_ips` [7 theorems / `51` items, concrete fixed-dimension integer/parametric templates complementing general-ring Lean 4 `LeftNullCertificates.lean`]), `15/15` `verum check` PASS, `30/30` `verum arch check --strict` and `verum check --parse-only` PASS across `src/theorems/msfs/*.vr`, and `proof_honesty_gate.sh` PASS (**141** declarations scanned, `0 ensures true`, **43** legacy schematic axioms quarantined; historical foreign exports in `certificates/` remain quarantined with zero proof-discharge authority).
  - **Track B.** For the three AFN-T declarations, the Python $\Pi/\mathrm{Id}$ checker verifies 9/9 positive cases at universe levels 0–2 and rejects 16 separate negative controls. Native source replay verifies the same nine types and terms and rejects nine ill-typed mutations. The Verum proof checks the fixed-point equality from the supplied diagonal witness. In [the Lean proof](proofs/Lawvere.lean), weak point-surjectivity supplies the representative and the product laws give diagonal naturality. Lean 4.35.0 reports no axioms for `MSFS.Lawvere.fixed_point`. The two SS-membership terms also pass the independent Noesis check through archive restoration with the documented binary pair. See [source correspondence](verum-corpus/proofs/afnt-alpha-id/correspondence.txt) and the native replay reports for [AFN-T](verum-corpus/proofs/afnt-alpha-id/replay-report.json) and [SS membership](verum-corpus/proofs/ss-membership/replay-report.json).
- **Size of the structured-category class.** Run `lean proofs/StrCatActions.lean` with Lean 4.35.0 for the coordinate actions and the finite-coordinate determination of open subgroups used in the proof. The paper derives relative accessibility and the cardinality of the class from these actions.
- **Lean 4 kernel formalization (sibling `math-foundations/lean4-mf-kernel/`)**: **107** `.lean` modules (**32** in `MathFoundations/Autogeny/` with **32/32** = **100%** `NonVacuity` coverage), **38,335** compiled `.olean` `env.constants` entries (**10,606** in `MathFoundations.Autogeny.*`; **8,562** top-level `.lean` source declarations, **2,213** in `Autogeny/`), **1,463** `#guard_msgs in #print axioms` checks centralized in `MathFoundations/Audit.lean` (**650** in `Autogeny/`), **345** strictly zero-axiom theorems, **227** `NonVacuity` instances (**32/32** `Autogeny/` modules), `0 Classical.choice`, `0 sorry`, `0 admit`, `0 axiom`, `0 unsafe`, `0 extern`, `0 native_decide`, `0 Lean.ofReduceBool`, `0` bare `: Bool` status fields, `0 forbidden_axioms` (`{propext, Quot.sound}` only), including all **15 `B1–B6` Tier I modules** (`EnrichmentTowerB1`, `MetaClassification{Quotient,Separation,Obstructions}` [incl. zero-axiom `bare_m2_satisfied_by_constant_za` & `bare_m3_satisfied_by_id_za`], `ConditionalIdempotenceIndependence`, `MetaCatFibration`, `DualActica13Axioms2Cat`, `SubcanonicalCofinalObstruction` [incl. 2-index Yoneda `coproduct_two_indices_not_representable`], `Pronk2CatGeneral`, `IntensionalFragmentSeparation`, `StrictVsBicategoricalCollapse`, `VarianceObstructions`, `RealPAOptionACollapse`, `MetaCompletenessQ2`, `Q3BypassPartition`), **12 Wave 3 choice-free modules** (Axes 1–4: `NullConeQGBoundaries` [67], `LeftNullCertificates` [322, incl. sparse `AlgDAGCircuit` compiler `4·nnz(v)-1`], `DyadicIntervalCert` [413, incl. pivoted & invertible SDD congruence], `CertificateAdequacy2Cat` [379, incl. `unconstrained_certSys_constant_collapse` & `no_poly_task_preserving_morphism_ips_to_dagres` for all $c(s+1)^d$]; M2: `CutEliminationHerbrand` [1,576], `AsymptoticCircuitBarriers` [921], `ConstructiveTierILifts` [676], `RealArithGodelCoding` [684]; M3: `ConstructiveC` [356], `PAdicCore` [407], `ModularFormsCore` [360], `ProofMiningCAT0` [247]), and **13 `Autogeny` spine modules** (Axis A-I: `AutReal2` [542], `Autopoiema` [400], `Autoplex` [220], `AutInv` [408]; Axis A-II: `HigherOrderLibrary` [1,167], `DPOSlottedRewriting` [1,225], `AlgebraicOpenSynthesis` [534]; Axis A-III: `NonstationaryTracking` [310], `AdaptiveProofMining` [133], `FloatFreeControlBridge` [255]; Axis A-IV: `HolonSheaf` [303], `CausalAlignmentBridge` [50], `AutogenicLanguage` [495]) alongside `StrongAFNT`, `ReifActAdjunction`, `PronkBicategoryFractions`, `Display2CatGrading`, `Diakrisis13Axioms2Cat`, `FoundationalReconstruction{,V2}`, and `TranslationAdequacy`.

### Reproduce the descent checks

From the repository root, run the following with Lean 4.35.0. Use a fresh directory for compiled imports.

```sh
(
  cd proofs
  build_dir=$(mktemp -d)
  export LEAN_PATH="$build_dir"
  for module in RestrictedMinima BoundedStageSites RebuiltPowersetDescent RawDescentRelation; do
    lean -o "$build_dir/$module.olean" "$module.lean" || exit 1
  done
  lean PointProbeValues.lean && lean DescentReachability.lean &&
    lean IntrinsicClassifierDescent.lean && lean EffectiveDescent.lean
)
```

For the four dependent Verum lemmas, run `python3 -B verum-corpus/scripts/verify_source_descent.py --checker /path/to/verum-source-replay --kernel /path/to/verum-proof`. The [retained report](verum-corpus/proofs/restricted-idem-descent/replay-report.json) pins the source, proposition, worker and kernel. It records independent proof-term comparisons and rejections of both altered source proofs and corrupted kernel certificates. Add `--suite rebuild` to replay the four reconstruction lemmas against Proposition 9.24. The [rebuild report](verum-corpus/proofs/rebuilt-powerset-descent/replay-report.json) covers restriction, gluing and the injection into rebuilt minima.

## Build

```bash
# English edition → paper-en/msfs-paper.pdf (90 pages)
bun scripts/build-paper.ts

# Russian 1-to-1 edition → paper-ru/msfs-paper-ru.pdf (100 pages)
bun scripts/build-paper.ts --paper msfs-ru

# Pandoc Markdown export & EN/RU parity verification
PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/build-markdown.py --output-dir output/markdown

# Verum corpus tests, honesty gate & strict paper correspondence
cd verum-corpus
env -u VERUM_STDLIB_PATH PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s tests -p 'test_*.py' -v
env -u VERUM_STDLIB_PATH bash tests/integration/proof_honesty_gate.sh
env -u VERUM_STDLIB_PATH PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/verify_wave1_proofs.py --strict-paper-sha
```

## Relationship to Diakrisis and Math Foundations

| Programme / Gateway | MSFS Labels |
|---|---|
| `AFN-T α` & `AFN-T β` | `lem:SS-membership`, `thm:afnt-alpha`, `thm:afnt-beta`, `prop:proper-class` (§4–§6) |
| Five-axis analysis | `thm:horizontal`, `thm:vertical`, `thm:meta-vertical`, `thm:lateral`, `thm:completeness` (§7) |
| Display slice, grading & certificate 2-cats (`B5`, Axes 2 & 4) | `def:Sint`, `def:I-fragment`, `thm:I-existence`, `thm:I-fragment`, `rem:I4-isolation`, `thm:slice-locality`, `prop:grading`, `cor:grade-collapse`, `rem:grading-open`, `prop:resource-grading-model`, `sec:cert-2cat-adequacy`, `thm:cert-sys-2cat-and-sharing`, `thm:left-null-bareiss-ips` (§8) |
| `Q2`/`Q3` completeness (`B6`) | `prop:q2-candidates` (§3), `thm:q3-exhaustiveness-boundary` (§8.3), §12 `(Q2)–(Q3)` |
| Classifier comparison, `131.T` & stabilization (`B2`/`B3`) | `thm:meta-cat`, `prop:max-independence-noncat`, `thm:meta-cat-fib`, `rem:fib-independence`, `rem:grothendieck-intermediate-model`, `prob:131T`, `thm:meta-mult`, `def:meta-gauge-quotient`, `prop:meta-quotient-finite`, `thm:meta-nonidempotence-obstruction`, `thm:meta-conditional-idem`, `thm:b2-sigma2-bracket`–`thm:b2-finite-rank-nogo`, `thm:meta-stab`, `cor:meta-closure`, `prop:restricted-idem-sites`–`prop:rebuilt-powerset-descent` (§9) |
| Two-stage `AC/OC`, conical `Adeq2Cat` & `Dual-AFN-T` (`B4`, `A2`) | `def:enactments`, `thm:ac-oc-duality`, `def:o-ac-conditions`, `prop:ac-oc-accessible-loc`, `thm:ac-oc-2cat-loc`, `prop:perf-noncyclic-bc`, `thm:perf-2cat-obstructions`, `thm:adeq2cat-and-cm-adeq`, `cor:ac-oc-conservativity`, `rem:oac5-godel-split`, `thm:dual-afnt` (§10) |
| $(\infty,\omega)$-enrichment (`B1`) & ledger | `thm:enrichment-noncommutativity`, `thm:cond-infty-stab`, `thm:b1-stab-resolution`, `thm:bergner-lurie-stab` (App. A.8), `app:verification-ledger` (App. C) |

Downstream integration of these categorical, resource-grading, and proof-theoretic foundations into autogenic systems is documented in `math-foundations` Part XVIII (`docs/18-autogeny/`, 35 chapters across 6 blocks) and the companion EN/RU preprint *Foundations of Autogeny* (`papers/foundations-of-autogeny/`).

## Licence

- **Paper content** (`paper-en/`, `paper-ru/`): CC BY 4.0 (`LICENSE`).
- **Build & audit scripts** (`scripts/`, `verum-corpus/scripts/`): MIT (`LICENSE` §B).
