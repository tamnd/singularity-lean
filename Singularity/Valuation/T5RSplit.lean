/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClosureCoordinate
import Singularity.Valuation.T5Unconditional
import Singularity.Valuation.T5TheoremB
import Singularity.Valuation.T5QFLevelState
import Singularity.Valuation.T5CompletionFlatness
import Singularity.Valuation.T5SupportedModification
import Singularity.Valuation.T5KindOne
import Singularity.Valuation.T5LambdaTwoInfinite
import Singularity.Valuation.T5QFTaylorCoeff

/-!
# The split of T5-R into (O2) and `R_bi`, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It links Corollary 9.100.17 (the leaf R-CP2 of the proof tree) to the top theorem of Target T5, and it states the top theorem with the leaves of the split of Corollary 9.105.53, part 2, of the handbook.

## The Setting (H) form of `QFChartChoices`

The statement `T5QFChartSplit.QFChartChoices` is false as stated (`T5QFLevelState.not_qfChartChoices_of_isAlgebraic`), because it has no data of Setting (H) of Section 9.96. The same holds for the form `T5QFTaylorCoeff.QFChartChoicesOne` with one element `d` (`not_qfChartChoicesOne_of_isAlgebraic`). No top theorem of Target T5 takes either statement as a hypothesis. This file gives its Setting (H) form: a base `B ⊆ F` with `F = B(t)`, `t` transcendental over `B`, elements of `B` of small value, a Krasner tower (`T5QFLevelState.IsKrasnerTower`) and the charts of each level (`T5QFLevelState.IsQFChartRefinement`, with the Taylor data and the coefficients). The statement `QFSettingH` holds the two open parts. With them, `QFChartChoices` holds (`qfChartChoices_of_settingH`), and so does `T5CPTwoPrime.LemmaQFChoices` (`lemmaQFChoices_of_settingH`).

## The QF chain on the data of T5-R

The statement `QFChainSettingH` asks for `QFSettingH` on one pair `(E_j, t_i)` of the data of T5-R in the Krasner class (Theorem 9.100.12 and Construction 9.96.9). For this pair the file proves the other hypotheses of Setting (H) (`levelPair_facts`, for each `m ≥ 1`), the state of `F` (`T5DenseTower.exists_isState_of_transcendental`) and the residue field of `F` (`hres_of_isRationalSecondLevel`). With `IsolationCriterion` from `T5CompletionFlatness.CompletionNormal` and `T5CompletionFlatness.CompletionKrullDim`, this gives `T5TheoremB.CorollaryInputsQF` (`corollaryInputsQF_of_settingH`), so `T5CPTwoPrime.CorollaryInputs`.

## The split of (N2-disc)

The class `R_bi` of Definition 9.101.1, part 2, lies in (O1-bi, disc) (Corollary 9.105.53, part 3), and the fields of (O1-bi, disc) outside `R_bi` are Krasner approximable in one order (Corollary 9.107.5). So M on (O1-bi, disc) is M on its Krasner part together with M on the fields that are Krasner approximable in neither order (`classONTwoDisc_iff`). The Krasner part follows from Corollary 9.100.17 (`classONTwoDiscKrasner_of_corollaryInputs`), because `m ≥ 2` for the data of T5-R (`T5LambdaTwoInfinite.two_le_of_hasFiniteDistance_second`). The other part is the named statement `ClassORBiM`, the leaf R-CP3.

## Main results

* `qfChartChoices_of_settingH`, `lemmaQFChoices_of_settingH`: the Setting (H) form of `QFChartChoices`.
* `not_qfChartChoicesOne_of_isAlgebraic`: `QFChartChoicesOne` is false if `F` is algebraic over `k`.
* `levelPair_facts`, `hres_of_isRationalSecondLevel`, `corollaryInputsQF_of_settingH`: the QF chain on the data of T5-R.
* `classONTwoDisc_iff`, `classONTwoDiscKrasner_of_corollaryInputs`, `classONTwoDisc_of_corollaryInputs`: the split of (N2-disc), and R-CP2 linked to it.
* `propertyMSecondLevel_iff_classORBiM`: the Lean form of Corollary 9.105.53, part 2, with (N1) as a hypothesis.
* `targetT5_of_classORBiM`: Target T5 from the leaves R-CP1, R-CP3.1, R-CP3, R-L9100, the completion statements, T5-HR.2, HR-SEP2, HR-NG2 and HR-NG1.

## What stays open

(N1), the leaf R-CP3.1, is `T5TauAlgebraic.ClassONOneCl`. The handbook proves it in Corollary 9.105.51, part 4, from Theorem 9.105.50 (the set `X_1` is empty). Lean has no form of Theorem 9.105.50, so `ClassONOneCl` stays a hypothesis of `targetT5_of_classORBiM`.
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5RSplit

open T5DescentStates T5DenseTower T5ChartSolves T5QFChartSplit T5FrobeniusLadder T5CPTwoPrime
  T5ClassO T5HenselDescent

/-! ### The Setting (H) form of `QFChartChoices` -/

section SettingH

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **The open parts of Setting (H)** (Volume 9 of the handbook: Definition 9.96.1, Construction 9.96.9 and Lemma 9.100.5; leaf R-L9100). The element `t` has a Krasner tower over `B` (`T5QFLevelState.IsKrasnerTower`), and for each level `V` of `IsQFLevel` the charts of `V` refine each state to a state with the Taylor data (`QFTaylorChoice`) and the coefficients (`QFCoeffChoice`) of this level (`T5QFLevelState.IsQFChartRefinement`). This is a definition of a proposition, not an axiom. It asks for the charts of every `π` with `v(π) < v(t - b)`, which is more than the handbook gives: `T5QFChain.not_qfSettingH_of_level` proves that it fails as soon as a level has an element that generates it over `F` and has a second conjugate over `F`. The corrected form is `T5QFChain.QFSettingHOne`. -/
def QFSettingH (W : ValuationSubring Ω) (B : IntermediateField k F) (t : F) : Prop :=
  T5QFLevelState.IsKrasnerTower W B t ∧
    ∀ (S : Finset F) (G : IntermediateField F Ω), G ∈ henselExt F W →
      ∀ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V) (π : F) (ω : G)
        (πV : V) (num den : F → V[X]), IsQFLevel W S V Φ roots b t π ω πV num den →
        IsLevel W B t G V →
        T5QFLevelState.IsQFChartRefinement W V
          (fun RV u wV => QFTaylorChoice W RV u wV ∧ QFCoeffChoice RV roots π)

variable {W : ValuationSubring Ω}

/-- **`QFChartChoices` in Setting (H)** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Let `t` be transcendental over `B` with `F = B(t)`, let `B` have elements of arbitrarily small value, and let `QFSettingH` hold. Then `QFChartChoices` holds. The level comes from `T5QFLevelState.exists_isQFLevel`, and the state with the Taylor data and the coefficients from `T5QFLevelState.exists_isQFState`. -/
theorem qfChartChoices_of_settingH [IsAlgClosed Ω] (B : IntermediateField k F) {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    (hH : QFSettingH k W B t) : QFChartChoices k F W := by
  intro S hS
  obtain ⟨G, hG, V, Φ, roots, b, π, ω, πV, num, den, hlevel, hlev⟩ :=
    T5QFLevelState.exists_isQFLevel B htr hadj hsmall hH.1 S hS
  have hsig : ∀ x ∈ sigmaV S num den b πV, x ≠ 0 :=
    ne_zero_of_mem_sigmaV (fun s hs => (hlevel.2.2.2.2.2.2.2.2.2.2.2.2.1 s hs).1)
      (fun s hs => (hlevel.2.2.2.2.2.2.2.2.2.2.2.2.2 s hs).1)
  obtain ⟨RV, hloc, u, wV, hst, htay, hcoef⟩ :=
    T5QFLevelState.exists_isQFState hlev.hasPropertyM
      (hH.2 S G hG V Φ roots b π ω πV num den hlevel hlev) hsig
  exact ⟨G, hG, V, Φ, roots, b, t, π, ω, πV, num, den, hlevel, RV, hloc, u, wV, hst, htay, hcoef⟩

/-- **Lemma 9.100.5 in Setting (H), in rank one** (Volume 9 of the handbook). Under the hypotheses of `qfChartChoices_of_settingH`, let `Ω` be algebraic over `F`, let the restriction of `W` to `F` have dimension 1, and let the residue field of `F` be `k`. Then `T5CPTwoPrime.LemmaQFChoices` holds. -/
theorem lemmaQFChoices_of_settingH [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    {V : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (B : IntermediateField k F) {t : F} (htr : Transcendental B t)
    (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    (hH : QFSettingH k W B t) : LemmaQFChoices k F W :=
  lemmaQFChoices_of_ringKrullDim hW hV hres (qfChartChoices_of_settingH B htr hadj hsmall hH)

/-- **`QFChartChoicesOne` fails if `F` is algebraic over `k`.** As for `QFChartChoices` (`T5QFLevelState.not_qfChartChoices_of_isAlgebraic`), a level asks for an element `ω` of a field `G ∈ Ext(F)` that is transcendental over a subfield `V ⊇ k` of `G` (`T5QFLevelState.not_transcendental_of_isAlgebraic`). -/
theorem not_qfChartChoicesOne_of_isAlgebraic [Algebra.IsAlgebraic k F] (W : ValuationSubring Ω) :
    ¬ T5QFTaylorCoeff.QFChartChoicesOne k F W := by
  intro h
  obtain ⟨G, hG, V, _Φ, _roots, _b, _t₁, _π, ω, _πV, _num, _den, hlev, _⟩ := h ∅ (by simp)
  exact T5QFLevelState.not_transcendental_of_isAlgebraic hG.1 V ω hlev.2.2.2.2.2.2.1

end SettingH

/-! ### The facts of a pair `(E_j, t_i)` for each `m ≥ 1` -/

section Facts

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω}

/-- **The facts of a pair `(E_j, t_i)`** (Volume 9, Lemma 9.98.5, part 2, of the handbook). This is `T5SupportedModification.IsLevelPair.facts` for each `m ≥ 1`. M(`E_j`) holds (Target T4), `t_i` is transcendental over `E_j`, `F = E_j(t_i)`, and `E_j` has nonzero elements of arbitrarily small value. -/
theorem levelPair_facts (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} (hm : 0 < m)
    {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    {E : IntermediateField k F} {t : F} (hE : T5SupportedModification.IsLevelPair x t₁ t₂ E t) :
    HasPropertyM k (V.comap (algebraMap E F)) ∧ Transcendental E t ∧ adjoin E {t} = ⊤ ∧
      ∀ y : Ω, y ≠ 0 → ∃ c : E, c ≠ 0 ∧
        W.valuation (algebraMap F Ω (c : F)) < W.valuation y := by
  set i₀ : Fin m := ⟨0, hm⟩
  -- An element of `K₀ ⊆ E` of value less than `1`.
  have hx0 : x i₀ ≠ 0 := hd.1.1 i₀
  have hval : V.valuation (x i₀) ≠ 1 := by
    intro h1
    have hn := hd.1.2 (Pi.single i₀ 1) (by
      rw [Fintype.prod_eq_single i₀ (fun i hi => by rw [Pi.single_eq_of_ne hi, zpow_zero]),
        Pi.single_eq_same, zpow_one]
      exact h1)
    have := congrFun hn i₀
    simp at this
  have hsmall : ∀ E' : IntermediateField k F, x i₀ ∈ E' →
      ∀ y : Ω, y ≠ 0 → ∃ c : E', c ≠ 0 ∧
        W.valuation (algebraMap F Ω (c : F)) < W.valuation y := by
    intro E' hxE' y hy
    have hV' : ringKrullDim (W.comap (algebraMap F Ω)) = 1 := by rw [hW]; exact hV
    obtain ⟨e, heE, he0, he⟩ : ∃ e : F, e ∈ E' ∧ e ≠ 0 ∧ W.valuation (algebraMap F Ω e) < 1 := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · exact ⟨x i₀, hxE', hx0,
          (T5SupportedModification.valuation_lt_one_iff_of_comap hW _).1 hlt⟩
      · refine ⟨(x i₀)⁻¹, inv_mem hxE', inv_ne_zero hx0,
          (T5SupportedModification.valuation_lt_one_iff_of_comap hW _).1 ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_comap_eq rfl hV' he hy
    refine ⟨⟨e, heE⟩ ^ n, pow_ne_zero _ (fun h => he0 (congrArg Subtype.val h)), ?_⟩
    rw [IntermediateField.coe_pow, map_pow, map_pow]
    exact hn
  have hxmem : ∀ z : F, x i₀ ∈ adjoin k (insert z (Set.range x)) := fun z =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i₀, rfl⟩)
  rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- The pair `(E_2, t_1)`.
    have himm :
        IsImmediateOver V (adjoin k (Set.range x)) (adjoin k (insert t₂ (Set.range x))) := by
      refine ⟨fun z _ => ?_, fun z _ hz => ?_⟩
      · obtain ⟨c₁, hc₁, h₁⟩ := hd.2.2.2.1.1 z (IntermediateField.mem_top)
        obtain ⟨c, hc, h⟩ := hd.2.1.1 c₁ hc₁
        exact ⟨c, hc, h₁.trans h⟩
      · obtain ⟨c₁, hc₁, h₁⟩ := hd.2.2.2.1.2 z (IntermediateField.mem_top) hz
        have hc₁1 : V.valuation c₁ = 1 := by
          rw [← hz, show c₁ = z - (z - c₁) by ring]
          exact Valuation.map_sub_eq_of_lt_left _ (by rwa [hz])
        obtain ⟨c, hc, h⟩ := hd.2.1.2 c₁ hc₁ hc₁1
        refine ⟨c, hc, ?_⟩
        rw [show z - c = (z - c₁) + (c₁ - c) by ring]
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h₁ h)
    refine ⟨T4Final.rationalFieldM_holds p hp k F V hk hV m x t₂ hm hd.1
      (T5Bridge.transcendental_adjoin_range hk hd) himm,
      T5Bridge.transcendental_swap hk hd, ?_, hsmall _ (hxmem t₂)⟩
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.union_singleton, Set.insert_comm]
    exact hd.2.2.2.2.2.2
  · -- The pair `(E_1, t_2)`.
    exact ⟨T4Final.rationalFieldM_holds p hp k F V hk hV m x t₁ hm hd.1 hd.2.2.1 hd.2.1,
      hd.2.2.2.2.1, T5Bridge.adjoin_eq_top hd, hsmall _ (hxmem t₁)⟩

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **The residue field of `F` is `k`** (Volume 9, Lemma 9.1.2, part 2, of the handbook). For the data of T5-R, each `z ∈ F` with `w(z) = 1` has `c ∈ k` with `w(z - c) < 1`. This is the hypothesis `hres` of `T5QFChartSplit.lemmaQFChoices_of_ringKrullDim`. -/
theorem hres_of_isRationalSecondLevel [Algebra k Ω] [IsScalarTower k F Ω]
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V) {m : ℕ}
    {x : Fin m → F} {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) :
    ∀ z : F, W.valuation (algebraMap F Ω z) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω z - algebraMap k Ω c) < 1 := by
  intro z hz
  have hz1 : V.valuation z = 1 := (T1DescentAssembly.valuation_eq_one_iff_of_comap_eq hW z).2 hz
  have hzV : z ∈ V := (V.valuation_le_one_iff z).1 hz1.le
  obtain ⟨c, hc⟩ := T5KindOne.exists_valuation_sub_lt_of_isImmediateOver hk hd.1
    (T5ExchangeBase.isImmediateOver_trans hd.2.1 hd.2.2.2.1) z hzV
  refine ⟨c, ?_⟩
  have h := (T5SupportedModification.valuation_lt_one_iff_of_comap hW _).1 hc
  rwa [map_sub, ← IsScalarTower.algebraMap_apply] at h

end Facts

/-! ### The QF chain on the data of T5-R -/

section Chain

/-- **The QF chain on the data of T5-R** (Volume 9 of the handbook: Lemma 9.100.5 with Construction 9.96.9 and Theorem 9.100.12; leaf R-L9100). For each field of the data of T5-R in the class `T5CPTwoPrime.krasnerClassGeTwo` there is a pair `(E_j, t_i)` of the data (`T5SupportedModification.IsLevelPair`) with the open parts of Setting (H) (`QFSettingH`). In the handbook this is the pair of the Krasner order: `t_i` is Krasner approximable over `E_j`. This is a definition of a proposition, not an axiom. By `T5QFChain.not_qfSettingH_of_level` it fails on each pair with a level of degree at least 2, which the Krasner pair of the handbook has. The corrected forms are `T5QFChain.QFChainSettingHOne` and `T5QFChain.QFChainChoices`. -/
def QFChainSettingH (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        krasnerClassGeTwo k F Ω V W m x t₁ t₂ →
          ∃ (E : IntermediateField k F) (t : F),
            T5SupportedModification.IsLevelPair x t₁ t₂ E t ∧ QFSettingH k W E t

variable {p : ℕ}

/-- **The inputs of Corollary 9.100.17 from the QF chain** (Volume 9 of the handbook: Lemma 9.100.5, Theorem 9.87.5 and the claim after Setting 9.85.11). `QFChainSettingH`, `CompletionNormal` and `CompletionKrullDim` give `T5TheoremB.CorollaryInputsQF`. The state of `F` comes from M(`E_j`) (`T5DenseTower.exists_isState_of_transcendental`), `IsolationCriterion` from `T5CompletionFlatness.isolationCriterion_of_completionNormal`, and `LemmaQFChoices` from `lemmaQFChoices_of_settingH`. -/
theorem corollaryInputsQF_of_settingH (hQF : QFChainSettingH.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hdim : T5CompletionFlatness.CompletionKrullDim.{u}) : T5TheoremB.CorollaryInputsQF.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
  obtain ⟨E, t, hE, hH⟩ := hQF hp k F Ω V W hW hk hV m x t₁ t₂ hd hK
  have hm : 0 < m := by
    have := hK.1
    omega
  obtain ⟨hME, htr, hadj, hsmall⟩ := levelPair_facts hp hW hk hV hm hd hE
  refine ⟨?_, T5CompletionFlatness.isolationCriterion_of_completionNormal (h5 k) hdim hdim W,
    lemmaQFChoices_of_settingH hW hV (hres_of_isRationalSecondLevel hW hk hd) E htr hadj hsmall
      hH⟩
  subst hW
  exact exists_isState_of_transcendental E htr hadj hME.1 hsmall

/-- **`CorollaryInputs` from the QF chain** (Volume 9, Corollary 9.100.17, of the handbook). -/
theorem corollaryInputs_of_settingH (hQF : QFChainSettingH.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hdim : T5CompletionFlatness.CompletionKrullDim.{u}) : CorollaryInputs.{u} p :=
  T5TheoremB.corollaryInputs_of_qf (corollaryInputsQF_of_settingH hQF h5 hdim)

end Chain

/-! ### The split of (N2-disc) -/

section RBi

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **Krasner approximable in one order** (Volume 9, Definition 9.69.1 and Corollary 9.107.5, of the handbook). The element `t₁` is Krasner approximable over `k(x, t₂)`, or `t₂` is Krasner approximable over `k(x, t₁)`. This is the second part of `T5CPTwoPrime.krasnerClassGeTwo`. Its negation is the class NK2. -/
def IsKrasnerInOneOrder (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₂ (Set.range x)))
      (algebraMap F Ω t₁) ∨
    IsKrasnerApproximable W.valuation (adjoin k (algebraMap F Ω '' insert t₁ (Set.range x)))
      (algebraMap F Ω t₂)

variable (k) in
/-- **The class `R_bi`** (Volume 9, Definition 9.101.1, part 2, Corollary 9.105.53, part 3, and Corollary 9.107.5, of the handbook). The fields of (O1-bi, disc) that are Krasner approximable in neither order. In the handbook `R_bi` lies in (O1-bi, disc), and the fields of (O1-bi, disc) outside `R_bi` are Krasner approximable in one order. -/
def IsClassRBi (p : ℕ) (V : ValuationSubring F) (W : ValuationSubring Ω) {m : ℕ}
    (x : Fin m → F) (t₁ t₂ : F) : Prop :=
  IsClassOOneBiDisc k p V W x t₁ t₂ ∧ ¬ IsKrasnerInOneOrder k W x t₁ t₂

end RBi

section Statements

/-- **M on the Krasner part of (O1-bi, disc)** (Volume 9, Corollary 9.100.17, of the handbook; leaf R-CP2). M(`F`) holds for each field `F` of (O1-bi, disc) that is Krasner approximable in one order. This is a definition of a proposition, not an axiom. `classONTwoDiscKrasner_of_corollaryInputs` proves it from `T5CPTwoPrime.CorollaryInputs`. -/
def ClassONTwoDiscKrasner (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassOOneBiDisc k p V W x t₁ t₂ →
        IsKrasnerInOneOrder k W x t₁ t₂ → HasPropertyM k V

/-- **M on `R_bi`** (Volume 9, Corollary 9.105.53, part 2, of the handbook; leaf R-CP3). M(`F`) holds for each field `F` of `R_bi` (`IsClassRBi`): the fields of (O1-bi, disc) that are Krasner approximable in neither order. By Corollary 9.105.53, part 2, M on (O) holds if and only if (O2) is empty and M holds on `R_bi`. This is a definition of a proposition, not an axiom. It is open. -/
def ClassORBiM (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsClassRBi k p V W x t₁ t₂ → HasPropertyM k V

variable {p : ℕ}

/-- **The split of (N2-disc)** (Volume 9, Corollary 9.105.53, parts 2 and 3, of the handbook). M on (O1-bi, disc) holds if and only if M holds on its Krasner part and on `R_bi`. -/
theorem classONTwoDisc_iff :
    ClassONTwoDisc.{u} p ↔ ClassONTwoDiscKrasner.{u} p ∧ ClassORBiM.{u} p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO _
      exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO
    · intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
      exact h hp k F Ω V W hW hk hV m x t₁ t₂ hO.1
  · rintro ⟨hK, hR⟩ hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO
    by_cases h : IsKrasnerInOneOrder k W x t₁ t₂
    · exact hK hp k F Ω V W hW hk hV m x t₁ t₂ hO h
    · exact hR hp k F Ω V W hW hk hV m x t₁ t₂ ⟨hO, h⟩

/-- **The Krasner part of (N2-disc) from Corollary 9.100.17** (Volume 9 of the handbook; leaf R-CP2). `T5CPTwoPrime.CorollaryInputs` gives M on each field of (O1-bi, disc) that is Krasner approximable in one order. The field is in `T5CPTwoPrime.krasnerClassGeTwo`, because `λ₂ < ∞` gives `m ≥ 2` (Theorem 9.2.4, part 1). -/
theorem classONTwoDiscKrasner_of_corollaryInputs (h : CorollaryInputs.{u} p) :
    ClassONTwoDiscKrasner.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hO hKr
  have hd : IsRationalSecondLevel k V x t₁ t₂ := hO.1.1.1
  have hm : 2 ≤ m := T5LambdaTwoInfinite.two_le_of_hasFiniteDistance_second hk hV
    ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.2⟩ hd.2.2.2.2.2.1
  exact propertyMKrasner_of_inputs h hp k F Ω V W hW hk hV m x t₁ t₂ hd (And.intro hm hKr)

/-- **(N2-disc) from Corollary 9.100.17 and M on `R_bi`** (Volume 9, Corollary 9.105.53, part 2, of the handbook). -/
theorem classONTwoDisc_of_corollaryInputs (h : CorollaryInputs.{u} p) (hR : ClassORBiM.{u} p) :
    ClassONTwoDisc.{u} p :=
  classONTwoDisc_iff.2 ⟨classONTwoDiscKrasner_of_corollaryInputs h, hR⟩

/-- **Corollary 9.105.53, part 2, in Lean form** (Volume 9 of the handbook). Let `T5CPTwoPrime.CorollaryInputs` hold (R-CP2). Then M on the data of T5-R holds if and only if (O2) is empty (R-CP1), (N1) holds (R-CP3.1) and M holds on `R_bi` (R-CP3). The handbook proves (N1) in Corollary 9.105.51, part 4. Lean has no proof of it, so it stays in this statement. -/
theorem propertyMSecondLevel_iff_classORBiM (h : CorollaryInputs.{u} p) :
    PropertyMSecondLevel.{u} p ↔
      ClassOTwoEmpty.{u} p ∧ T5TauAlgebraic.ClassONOneCl.{u} p ∧ ClassORBiM.{u} p := by
  rw [T5Unconditional.propertyMSecondLevel_iff, classONTwoDisc_iff]
  exact ⟨fun ⟨h2, h1, _, hR⟩ => ⟨h2, h1, hR⟩,
    fun ⟨h2, h1, hR⟩ => ⟨h2, h1, classONTwoDiscKrasner_of_corollaryInputs h, hR⟩⟩

/-- **Target T5 from the leaves of the proof tree** (Volume 9 of the handbook: Corollary 9.105.53, part 2, Corollary 9.100.17, Theorem 9.87.5, Theorem 9.51.2 and Corollary 9.99.15). The hypotheses are the leaves that Lean does not prove:

* `hO2`: (O2) is empty (`T5ClassO.ClassOTwoEmpty`, leaf R-CP1).
* `hN1`: (N1) (`T5TauAlgebraic.ClassONOneCl`, leaf R-CP3.1, proved in the handbook by Corollary 9.105.51, part 4, not in Lean).
* `hR`: M on `R_bi` (`ClassORBiM`, leaf R-CP3).
* `hQF`: the QF chain (`QFChainSettingH`, leaf R-L9100).
* `h5` and `hdim`: the completion statements `T5CompletionFlatness.CompletionNormal` and `T5CompletionFlatness.CompletionKrullDim` (EGA IV 7.8.3, Matsumura 15.1, used by Theorem 9.87.5 in R-L9100).
* `hCC`: the completion coordinate (`T5ClosureCoordinate.CompletionCoordinateIn`, leaf T5-HR.2).
* `hS`: (SEP) on cell 2 (`T5TermSepHR.SeparableCellTwo`, leaf HR-SEP2).
* `h₂`: (SEP-NG) at `τ = 2` (`T5SepNG.SeparableNoGoodPairTauTwo`, leaf HR-NG2).
* `h₁`: (SEP-NG) at `τ = 1` (`T5SepNG.SeparableNoGoodPairTauOne`, leaf HR-NG1).

The leaf R-CP2 is not a hypothesis: Corollary 9.100.17 gives it from the QF chain (`classONTwoDisc_of_corollaryInputs`). The hypothesis `hQF` fails in the situation of the handbook (`T5QFChain.not_qfSettingH_of_level`); `T5QFChain.targetT5_of_qfChainChoices` is this theorem with the corrected leaf `T5QFChain.QFChainChoices`. -/
theorem targetT5_of_classORBiM (hO2 : ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hR : ClassORBiM.{u} p)
    (hQF : QFChainSettingH.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hdim : T5CompletionFlatness.CompletionKrullDim.{u})
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : T5SepNG.SeparableNoGoodPairTauTwo.{u} p)
    (h₁ : T5SepNG.SeparableNoGoodPairTauOne.{u} p) :
    PropertyMSecondLevel.{u} p ∧ T5SepNG.HenselianRationalTargetT5.{u} p :=
  T5ClosureCoordinate.targetT5_of_sep_of_completion hO2 hN1
    (classONTwoDisc_of_corollaryInputs (corollaryInputs_of_settingH hQF h5 hdim) hR) hCC hS h₂ h₁

end Statements

end T5RSplit

end Singularity
