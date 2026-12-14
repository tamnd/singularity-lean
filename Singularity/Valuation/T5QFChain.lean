/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5QThree
import Singularity.Valuation.T5KrasnerTower

/-!
# The QF chain behind Lemma 9.100.5, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It studies the named statement `T5RSplit.QFChainSettingH`, the leaf R-L9100 of the top theorems `T5RSplit.targetT5_of_classORBiM` and `T5QThree.targetT5_of_classORBiM'`, and it replaces it by a statement that matches what the handbook proves.

## `QFSettingH` asks too much

The second part of `T5RSplit.QFSettingH` asks for the charts of every level `V` of `IsQFLevel` with `IsLevel`, and for every `π`. The coefficients of `Ψ_π = ∏ (X - π/(β - β'))` must then lie in a ring `R_V` that is dominated by the valuation, so each `π/(β - β')` is integral over the valuation ring and has value at least `0`. In additive notation this is `v(π) ≥ v(β - β')` for each pair of distinct roots. The handbook gets this bound from its choice of `π` in Construction 9.96.9, Step 3: `max(λ, κ) ≤ v(π) < v(t - b)`, with `κ` the bound of Lemma 9.96.6, part 2. But `IsQFLevel` asks only `v(π) < v(t - b)` (the condition `w(ω) < 1`), and `π ∈ B` may have small value. So `QFSettingH` fails as soon as one level has an element `b` with a second conjugate over `F` (`not_qfSettingH_of_level`). By `T5KrasnerTower.exists_level_of_mem`, this happens whenever M holds on the fields `B(β)` (`T5KrasnerTower.LevelsHavePropertyM`, Theorem 4.1.1) and some `β ∈ F^h` that is algebraic over `B` does not lie in `F` (`not_qfSettingH_of_levelsHavePropertyM`).

On the data of T5-R in the Krasner class, the pair `(E_j, t_i)` of the handbook has such elements: `t_i` is Krasner approximable over `E_j`, the distance of `t_i` from `E_j` is finite, and the elements `b_n` of the Krasner tower that approach `t_i` cannot all lie in `F`. So `QFChainSettingH` can hold only in the cases where no such element exists, and the top theorems that take it as a hypothesis are not a reduction of Target T5 to statements that the handbook proves. Lean does not yet prove that the Krasner class is not empty, so the file does not prove `¬ QFChainSettingH`. It proves the failure for each pair `(B, t)` with such an element.

## The statement that the handbook proves

The handbook does not chart every level and every `π`. Construction 9.96.9 and Lemma 9.100.5 build one level with one `π` (Step 3: `v(π) ≥ κ`), one state `R_V` and one element `d` (Remark 9.100.6). The statement `QFSettingHOne` is this form: for each finite set `S ⊆ F^×` there are a level with the bound `v(π) ≥ κ` (`T5KrasnerTower.IsQFLevelKappa`) and `IsLevel`, and for this level a state (`IsQFState`) with the Taylor data for one `d` (`T5QFTaylorCoeff.QFTaylorChoiceOne`) and the coefficients (`QFCoeffChoice`). The chain statement `QFChainSettingHOne` asks for it on one pair `(E_j, t_i)` of the data of T5-R in the Krasner class. The weaker statement `QFChainChoices` asks only for `T5QFTaylorCoeff.QFChartChoicesOne` on these data, which is all that the proof of `T5CPTwoPrime.CorollaryInputs` uses (`qfChainChoices_of_settingHOne`).

From `QFChainChoices` the file proves `T5TheoremB.CorollaryInputsQF` and `T5CPTwoPrime.CorollaryInputs` (`corollaryInputs_of_qfChainChoices`), and the two top theorems with `QFChainChoices` in place of `QFChainSettingH` (`targetT5_of_qfChainChoices`, `targetT5_of_qfChainChoices'`). The state of `F` comes from the pair `(E_2, t_1)` (`T5RSplit.levelPair_facts`).

## Main definitions

* `QFSettingHOne`: the level, the state, the Taylor data and the coefficients of Construction 9.96.9 and Lemma 9.100.5, for one level and one `π`.
* `QFChainSettingHOne`: `QFSettingHOne` on one pair `(E_j, t_i)` of the data of T5-R in the Krasner class.
* `QFChainChoices`: `QFChartChoicesOne` on the data of T5-R in the Krasner class.

## Main results

* `not_qfSettingH_of_level`, `not_qfSettingH_of_levelsHavePropertyM`: `QFSettingH` fails if a level has an element with a second conjugate.
* `qfChartChoicesOne_of_settingHOne`, `qfChainChoices_of_settingHOne`: the handbook form gives the weaker form.
* `lemmaQFChoices_of_qfChartChoicesOne`: `LemmaQFChoices` from `QFChartChoicesOne` in rank one.
* `corollaryInputsQF_of_qfChainChoices`, `corollaryInputs_of_qfChainChoices`: the inputs of Corollary 9.100.17.
* `targetT5_of_qfChainChoices`, `targetT5_of_qfChainChoices'`: the top theorems with `QFChainChoices` in place of `QFChainSettingH`.

## What stays open

`QFChainChoices` itself, the leaf R-L9100 in its corrected form. The level part follows from a Krasner tower with (R3) and the density of the values of `B` (`T5KrasnerTower.exists_isQFLevelKappa`), and the tower follows from `T5KrasnerTower.HasKrasnerApproxKappa` and `T5KrasnerTower.LevelsHavePropertyM`. The rest needs the outside inputs of Lemma 9.100.5: the coordinate of Theorem 4.1.2 and Theorem 4.6.15, part 1 (with [Kuh10, Thm 1.1] and [Kap42, Thm 3]), the regularity of the charts ([Mat, Thm 14.2 and Thm 20.3], through Remark 4.6.17), Lemma 4.5.1, Lemma 3.52.1, part 1, and fact (a) of Section 9.96, and for `QFCoeffChoice` the unique extension (R2) of Definition 9.96.1, which gives Lemma 9.96.6, part 3.

## References

* The handbook, Volume 9: Section 9.96 (Definition 9.96.1, Lemma 9.96.6, Construction 9.96.9), Section 9.100 (Lemmas 9.100.3, 9.100.4 and 9.100.5, Remark 9.100.6, Theorem 9.100.12, Corollary 9.100.17) and Theorem 4.1.1.
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5QFChain

open T5DescentStates T5DenseTower T5ChartSolves T5QFChartSplit T5QFLevelState T5KrasnerTower
  T5KrasnerChartParts T5QFTaylorCoeff T5CPTwoPrime T5ClassO T5RSplit T5QThree

/-! ### `QFSettingH` fails on a level with a second conjugate -/

section Failure

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω}

omit [Algebra k Ω] [IsScalarTower k F Ω] in
/-- An element of `B` of value above the values of two nonzero elements of `Ω`, if `B` has nonzero elements of arbitrarily small value. -/
theorem exists_valuation_gt {B : IntermediateField k F}
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    {a₁ a₂ : Ω} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) :
    ∃ π : B, π ≠ 0 ∧ W.valuation a₁ < W.valuation (algebraMap F Ω π) ∧
      W.valuation a₂ < W.valuation (algebraMap F Ω π) := by
  -- the element of larger value
  obtain ⟨a, ha, h₁, h₂⟩ : ∃ a : Ω, a ≠ 0 ∧ W.valuation a₁ ≤ W.valuation a ∧
      W.valuation a₂ ≤ W.valuation a := by
    rcases le_total (W.valuation a₁) (W.valuation a₂) with h | h
    · exact ⟨a₂, ha₂, h, le_rfl⟩
    · exact ⟨a₁, ha₁, le_rfl, h⟩
  obtain ⟨c, hc0, hc⟩ := hsmall a⁻¹ (inv_ne_zero ha)
  have hcF : algebraMap F Ω (c : F) ≠ 0 :=
    (_root_.map_ne_zero _).2 fun h => hc0 (Subtype.ext h)
  have hva : 0 < W.valuation a := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha)
  have hvc : 0 < W.valuation (algebraMap F Ω (c : F)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hcF)
  have hlt : W.valuation a < W.valuation (algebraMap F Ω (c⁻¹ : B)) := by
    rw [IntermediateField.coe_inv, map_inv₀, map_inv₀]
    rw [map_inv₀] at hc
    exact (lt_inv_comm₀ hvc hva).1 hc
  exact ⟨c⁻¹, inv_ne_zero hc0, h₁.trans_lt hlt, h₂.trans_lt hlt⟩

/-- **`QFSettingH` fails on a level with a second conjugate.** Let `Ω` be algebraically closed, let `B` have nonzero elements of arbitrarily small value, let `V` be a level of `G ∈ Ext(F)` (`T5DenseTower.IsLevel`), and let `b ∈ V` generate `V` over `F`. If the minimal polynomial of `b` over `F` has a root `β' ≠ b`, then `T5RSplit.QFSettingH` fails.

The proof takes `π ∈ B` with `v(π) < v(t - b)` and `v(π) < v(b - β')` in additive notation, and `ω = (t - b)/π`, with `S = ∅`. This is a level of `IsQFLevel`. M(`V`) and the charts of `QFSettingH` give a state `R_V ⊆ V` with `QFCoeffChoice`. The coefficients of `Ψ_π` then lie in the valuation ring, so the root `π/(b - β')` of the monic polynomial `Ψ_π` is integral over it and has value at least `0`. This contradicts `v(π) < v(b - β')`. -/
theorem not_qfSettingH_of_level [IsAlgClosed Ω] {B : IntermediateField k F} {t : F}
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    {G : IntermediateField F Ω} (hG : G ∈ henselExt F W) {V : IntermediateField k G}
    (hlev : IsLevel W B t G V) {b : V}
    (hbF : ∀ z : V, (z : G) ∈ IntermediateField.adjoin F {(b : G)}) {β' : Ω}
    (hβ' : aeval β' (minpoly F ((b : G) : Ω)) = 0) (hne : β' ≠ ((b : G) : Ω)) :
    ¬ QFSettingH k W B t := by
  intro hH
  classical
  set ψ : B →+* Ω := (algebraMap F Ω).comp (algebraMap B F) with hψ
  set T := algebraMap F Ω t with hT
  set yb : Ω := ((b : G) : Ω) with hyb
  -- `t ≠ b`, because `t` is transcendental over `V`
  have htb : T - yb ≠ 0 := by
    intro h
    apply hlev.transcendental
    have htG : algebraMap F G t = algebraMap V G b := by
      apply (algebraMap G Ω).injective
      rw [← IsScalarTower.algebraMap_apply]
      exact sub_eq_zero.1 h
    rw [htG]
    exact isAlgebraic_algebraMap b
  have hbβ : yb - β' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_valuation_gt hsmall htb hbβ
  change W.valuation (T - yb) < W.valuation (ψ π) at hπ1
  change W.valuation (yb - β') < W.valuation (ψ π) at hπ2
  have hψπ : ψ π ≠ 0 := (_root_.map_ne_zero _).mpr (by exact_mod_cast hπ0)
  have hvπ0 : W.valuation (ψ π) ≠ 0 := (W.valuation.ne_zero_iff).mpr hψπ
  set φ := levelMap hlev.map_mem with hφ
  have hφπ : φ π ≠ 0 := by
    intro h
    apply hψπ
    have : algebraMap G Ω (algebraMap V G (φ π)) = ψ π := rfl
    rw [← this, h, map_zero, map_zero]
  have hπG : algebraMap V G (φ π) ≠ 0 := (_root_.map_ne_zero _).mpr hφπ
  -- The element `ω = (t - b) / π`.
  set ω : G := (algebraMap F G t - algebraMap V G b) / algebraMap V G (φ π) with hω
  have hlin : aeval ω (C b + C (φ π) * X) = algebraMap F G t := by
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, hω]
    field_simp
    ring
  have hw : (W.comap (algebraMap G Ω)).valuation ω < 1 := by
    rw [valuation_comap_lt_one_iff, hω, map_div₀, map_sub, Valuation.map_div]
    change W.valuation (T - yb) / W.valuation (ψ π) < 1
    rw [div_lt_iff₀ (zero_lt_iff.mpr hvπ0), one_mul]
    exact hπ1
  have htrω : Transcendental V ω := by
    have h := hlev.transcendental
    rw [← hlin] at h
    exact (transcendental_aeval_iff.1 h).1
  have hgen : ∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q := by
    intro z
    have hz : z ∈ IntermediateField.adjoin V {algebraMap F G t} := by
      rw [hlev.adjoin_eq]
      exact IntermediateField.mem_top
    obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff _ _).1 hz
    exact ⟨r.comp (C b + C (φ π) * X), q.comp (C b + C (φ π) * X), by
      rw [aeval_comp, aeval_comp, hlin]⟩
  have hbV : ∀ z : V, ∃ H : F[X], (z : G) = aeval (b : G) H := by
    have := hG.1
    have hbi : IsIntegral F (b : G) := IsIntegral.of_finite F _
    intro z
    have hz := hbF z
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hbi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨H, hH⟩ := hz
    exact ⟨H, hH.symm⟩
  -- The polynomial `Φ`, and `β'` is one of its roots.
  obtain ⟨Φ, roots, hmon, hirr, hmap, hroot⟩ := exists_minpoly_of_mem_henselExt hG (b : G)
  have hΦ : Φ = minpoly F yb := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ hmon
    rw [aeval_def, ← eval_map, hmap, eval_prod]
    exact Finset.prod_eq_zero hroot (by rw [eval_sub, eval_X, eval_C, sub_self])
  have hβ'r : β' ∈ roots := by
    rw [← hΦ, aeval_def, ← eval_map, hmap, eval_prod, Finset.prod_eq_zero_iff] at hβ'
    obtain ⟨β, hβ, h0⟩ := hβ'
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at h0
    rw [h0]
    exact hβ
  have hπF : (π : F) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have hlevel : IsQFLevel W ∅ V Φ roots b t π ω (φ π) (fun _ => 0) (fun _ => 0) := by
    refine ⟨hmon, hirr, hmap, hroot, hπF, ?_, htrω, hgen, hw, hbV, rfl, ?_, ?_, ?_⟩
    · show algebraMap F G t = algebraMap V G b + algebraMap V G (φ π) * ω
      rw [← hlin, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    · simp
    · simp
    · simp
  -- The state of `QFSettingH` and the coefficients of `Ψ_π`.
  obtain ⟨RV, _, u, wV, hst, -, ϖ, -, hΨ, -, -⟩ :=
    exists_isQFState (sigV := ∅) hlev.hasPropertyM
      (hH.2 ∅ G hG V Φ roots b π ω (φ π) (fun _ => 0) (fun _ => 0) hlevel hlev) (by simp)
  have hdom : ∀ r : RV, (((r : V) : G) : Ω) ∈ W := fun r => hst.1.2.2.2.1 r
  have hcoef : ∀ n, (psiPoly roots (ψ π)).coeff n ∈ W := by
    intro n
    obtain ⟨x, ⟨r, hr⟩, hx⟩ := hΨ n
    change algebraMap F Ω x = (psiPoly roots (ψ π)).coeff n at hx
    rw [← hx, IsScalarTower.algebraMap_apply F G Ω, ← hr]
    exact hdom r
  have hlift : psiPoly roots (ψ π) ∈ lifts (algebraMap W Ω) :=
    (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoef n⟩, rfl⟩
  have hint := isIntegral_shift_of_mem_lifts hlift hroot (Finset.mem_erase.2 ⟨hne, hβ'r⟩)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hmem : ψ π / (yb - β') ∈ W := by
    rw [← hz]
    exact z.2
  rw [← W.valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hbβ))] at hmem
  exact absurd hπ2 (not_lt.2 hmem)

/-- **`QFSettingH` fails if `F^h` has an element algebraic over `B` outside `F`.** Let `Ω` be algebraically closed, let `t ∈ F` be transcendental over `B` with `F = B(t)`, let `B` have nonzero elements of arbitrarily small value, and let M hold on the fields `B(β)` (`T5KrasnerTower.LevelsHavePropertyM`, Theorem 4.1.1). If some `β ∈ F^h` is algebraic over `B` and does not lie in `F`, then `T5RSplit.QFSettingH` fails. The level is `B(β)` (`T5KrasnerTower.exists_level_of_mem`), and the minimal polynomial of `β` over `F` has a second root, because it is separable and not of degree `1`. -/
theorem not_qfSettingH_of_levelsHavePropertyM [IsAlgClosed Ω] {B : IntermediateField k F} {t : F}
    (htr : Transcendental B t) (hadj : IntermediateField.adjoin B {t} = ⊤)
    (hsmall : ∀ y : Ω, y ≠ 0 → ∃ π : B, π ≠ 0 ∧
      W.valuation (algebraMap F Ω π) < W.valuation y)
    (hM : LevelsHavePropertyM k W B) {β : Ω} (hβh : β ∈ henselizationOver (F := F) W)
    (hβ : IsAlgebraic B β) (hβF : β ∉ Set.range (algebraMap F Ω)) :
    ¬ QFSettingH k W B t := by
  classical
  obtain ⟨G, hG, V, hlev, b, hbF, hb⟩ := exists_level_of_mem htr hadj hβh hβ (hM β hβh hβ)
  obtain ⟨Φ, roots, hmon, hirr, hmap, hroot⟩ := exists_minpoly_of_mem_henselExt hG (b : G)
  obtain ⟨β', hβ'r, hne⟩ : ∃ β' ∈ roots, β' ≠ ((b : G) : Ω) := by
    by_contra hcon
    push Not at hcon
    have hroots : roots = {((b : G) : Ω)} := Finset.eq_singleton_iff_unique_mem.2 ⟨hroot, hcon⟩
    apply hβF
    refine ⟨-Φ.coeff 0, ?_⟩
    have h0 := congrArg (fun q : Polynomial Ω => q.coeff 0) hmap
    simp only [hroots, Finset.prod_singleton, coeff_map, coeff_sub, coeff_X_zero, coeff_C_zero,
      zero_sub] at h0
    rw [map_neg, h0, neg_neg, ← hb]
    rfl
  exact not_qfSettingH_of_level hsmall hG hlev hbF
    (aeval_minpoly_of_mem_roots hmon hirr hmap hroot hβ'r) hne

end Failure

/-! ### The form that the handbook proves -/

section One

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

variable (k) in
/-- **The QF chart of Construction 9.96.9 and Lemma 9.100.5, for one level** (Volume 9 of the handbook; leaf R-L9100 in its corrected form). For each finite set `S ⊆ F^×` there are a field `G ∈ Ext(F)`, a level `V` of `G` (`T5DenseTower.IsLevel`) with an element `b` and an element `π` with the bound `v(π) ≥ κ` (`T5KrasnerTower.IsQFLevelKappa`, with `t₁ = t`), and for this level a state `R_V` (`IsQFState`) with the Taylor data for one element `d` (`T5QFTaylorCoeff.QFTaylorChoiceOne`) and the coefficients (`QFCoeffChoice`). In the handbook the level is a level `V_n` of the Krasner tower of Theorem 9.100.12, `π` is chosen in Step 3 of Construction 9.96.9, and `R_V`, `d` and the chart come from Lemma 9.100.5 and Remark 9.100.6. Unlike `T5RSplit.QFSettingH`, this asks for one level and one `π`, not for all of them (`not_qfSettingH_of_level`). This is a definition of a proposition, not an axiom. It is open in Lean. -/
def QFSettingHOne (W : ValuationSubring Ω) (B : IntermediateField k F) (t : F) : Prop :=
  ∀ S : Finset F, (∀ s ∈ S, s ≠ 0) →
    ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (Φ : F[X]) (roots : Finset Ω) (b : V)
      (π : F) (ω : G) (πV : V) (num den : F → V[X]),
      IsQFLevelKappa W S V Φ roots b t π ω πV num den ∧ IsLevel W B t G V ∧
      ∃ (RV : Subalgebra k V) (_ : IsLocalRing RV) (u : Finset RV) (wV : RV),
        IsQFState W RV u wV (sigmaV S num den b πV) ∧ QFTaylorChoiceOne W RV u wV ∧
        QFCoeffChoice RV roots π

variable {W : ValuationSubring Ω}

/-- **`QFSettingHOne` gives `QFChartChoicesOne`.** Forget the bound `v(π) ≥ κ` and `IsLevel`, and take `t₁ = t`. -/
theorem qfChartChoicesOne_of_settingHOne {B : IntermediateField k F} {t : F}
    (h : QFSettingHOne k W B t) : QFChartChoicesOne k F W := by
  intro S hS
  obtain ⟨G, hG, V, Φ, roots, b, π, ω, πV, num, den, hlev, -, RV, hloc, u, wV, hst, htay,
    hcoef⟩ := h S hS
  exact ⟨G, hG, V, Φ, roots, b, t, π, ω, πV, num, den, hlev.1, RV, hloc, u, wV, hst, htay, hcoef⟩

/-- **`LemmaQFChoices` from `QFChartChoicesOne` in rank one** (Volume 9 of the handbook: Construction 9.96.9 and Lemma 9.100.5). Let `Ω` be algebraically closed and algebraic over `F`, let the restriction of `W` to `F` have dimension 1, and let the residue field of `F` be `k`. Then `QFChartChoicesOne` gives `T5CPTwoPrime.LemmaQFChoices` (`T5QFTaylorCoeff.qfChartCore_of_qfChartChoicesOne_of_ringKrullDim`). -/
theorem lemmaQFChoices_of_qfChartChoicesOne [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    {V : ValuationSubring F} (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    (hres : ∀ x : F, W.valuation (algebraMap F Ω x) = 1 →
      ∃ c : k, W.valuation (algebraMap F Ω x - algebraMap k Ω c) < 1)
    (h : QFChartChoicesOne k F W) : LemmaQFChoices k F W :=
  T5QFChartCore.lemmaQFChoices_of_qfChartCore
    (qfChartCore_of_qfChartChoicesOne_of_ringKrullDim hW hV hres h)

end One

/-! ### The corrected QF chain on the data of T5-R -/

section Chain

/-- **The QF chain on the data of T5-R, in the form of the handbook** (Volume 9 of the handbook: Lemma 9.100.5 with Construction 9.96.9 and Theorem 9.100.12; leaf R-L9100 in its corrected form). For each field of the data of T5-R in the class `T5CPTwoPrime.krasnerClassGeTwo` there is a pair `(E_j, t_i)` of the data (`T5SupportedModification.IsLevelPair`) with `QFSettingHOne`. This is `T5RSplit.QFChainSettingH` with `QFSettingHOne` in place of `T5RSplit.QFSettingH`. This is a definition of a proposition, not an axiom. It is open in Lean. -/
def QFChainSettingHOne (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        krasnerClassGeTwo k F Ω V W m x t₁ t₂ →
          ∃ (E : IntermediateField k F) (t : F),
            T5SupportedModification.IsLevelPair x t₁ t₂ E t ∧ QFSettingHOne k W E t

/-- **The QF chain on the data of T5-R, as the proof of Corollary 9.100.17 uses it** (Volume 9 of the handbook: Lemma 9.100.5 with Construction 9.96.9; leaf R-L9100 in its corrected form). For each field of the data of T5-R in the class `T5CPTwoPrime.krasnerClassGeTwo`, the choices of `QFChartCore` with one element `d` hold (`T5QFTaylorCoeff.QFChartChoicesOne`). It follows from `QFChainSettingHOne` (`qfChainChoices_of_settingHOne`). This is a definition of a proposition, not an axiom. It is open in Lean. -/
def QFChainChoices (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        krasnerClassGeTwo k F Ω V W m x t₁ t₂ → QFChartChoicesOne k F W

variable {p : ℕ}

/-- **The handbook form of the QF chain gives the weaker form** (`qfChartChoicesOne_of_settingHOne`). -/
theorem qfChainChoices_of_settingHOne (h : QFChainSettingHOne.{u} p) : QFChainChoices.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
  obtain ⟨E, t, -, hH⟩ := h hp k F Ω V W hW hk hV m x t₁ t₂ hd hK
  exact qfChartChoicesOne_of_settingHOne hH

/-- **The inputs of Corollary 9.100.17 from the corrected QF chain** (Volume 9 of the handbook: Lemma 9.100.5, Theorem 9.87.5 and the claim after Setting 9.85.11). `QFChainChoices`, `CompletionNormal` and `CompletionKrullDim` give `T5TheoremB.CorollaryInputsQF`. The state of `F` comes from the pair `(E_2, t_1)`: M(`E_2`) holds (`T5RSplit.levelPair_facts`), and `T5DenseTower.exists_isState_of_transcendental` lifts its state to `F = E_2(t_1)`. `IsolationCriterion` comes from `T5CompletionFlatness.isolationCriterion_of_completionNormal`, and `LemmaQFChoices` from `lemmaQFChoices_of_qfChartChoicesOne`. -/
theorem corollaryInputsQF_of_qfChainChoices (hQF : QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hdim : T5CompletionFlatness.CompletionKrullDim.{u}) : T5TheoremB.CorollaryInputsQF.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hK
  have hQ := hQF hp k F Ω V W hW hk hV m x t₁ t₂ hd hK
  have hm : 0 < m := by
    have := hK.1
    omega
  obtain ⟨hME, htr, hadj, hsmall⟩ := levelPair_facts hp hW hk hV hm hd
    (E := IntermediateField.adjoin k (insert t₂ (Set.range x))) (t := t₁) (Or.inl ⟨rfl, rfl⟩)
  refine ⟨?_, T5CompletionFlatness.isolationCriterion_of_completionNormal (h5 k) hdim hdim W,
    lemmaQFChoices_of_qfChartChoicesOne hW hV (hres_of_isRationalSecondLevel hW hk hd) hQ⟩
  subst hW
  exact exists_isState_of_transcendental _ htr hadj hME.1 hsmall

/-- **`CorollaryInputs` from the corrected QF chain** (Volume 9, Corollary 9.100.17, of the handbook). -/
theorem corollaryInputs_of_qfChainChoices (hQF : QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hdim : T5CompletionFlatness.CompletionKrullDim.{u}) : CorollaryInputs.{u} p :=
  T5TheoremB.corollaryInputs_of_qf (corollaryInputsQF_of_qfChainChoices hQF h5 hdim)

end Chain

/-! ### The top theorems with the corrected QF chain -/

section Top

variable {p : ℕ}

/-- **Target T5 from the leaves of the proof tree, with the corrected QF chain** (Volume 9 of the handbook: Corollary 9.105.53, part 2, Corollary 9.100.17, Theorem 9.87.5, Theorem 9.51.2 and Corollary 9.99.15). This is `T5RSplit.targetT5_of_classORBiM` with `QFChainChoices` in place of `T5RSplit.QFChainSettingH`, which fails on each pair `(B, t)` with a level of degree at least `2` (`not_qfSettingH_of_level`). The other hypotheses are the same. This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_qfChainChoices (hO2 : ClassOTwoEmpty.{u} p)
    (hN1 : T5TauAlgebraic.ClassONOneCl.{u} p) (hR : ClassORBiM.{u} p)
    (hQF : QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hdim : T5CompletionFlatness.CompletionKrullDim.{u})
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : T5SepNG.SeparableNoGoodPairTauTwo.{u} p)
    (h₁ : T5SepNG.SeparableNoGoodPairTauOne.{u} p) :
    PropertyMSecondLevel.{u} p ∧ T5SepNG.HenselianRationalTargetT5.{u} p :=
  T5ClosureCoordinate.targetT5_of_sep_of_completion hO2 hN1
    (classONTwoDisc_of_corollaryInputs (corollaryInputs_of_qfChainChoices hQF h5 hdim) hR) hCC hS
    h₂ h₁

/-- **Target T5 from the leaves of the proof tree, with no (N1) and the corrected QF chain** (Volume 9 of the handbook: Corollary 9.105.53, part 2, Corollary 9.105.51, part 4, Corollary 9.100.17, Theorem 9.87.5, Theorem 9.51.2, Corollary 9.99.15 and Theorem 9.112.9). This is `T5QThree.targetT5_of_classORBiM'` with `QFChainChoices` in place of `T5RSplit.QFChainSettingH`. The hypotheses are the leaves that Lean does not prove:

* `hO2`: (O2) is empty (`T5ClassO.ClassOTwoEmpty`, leaf R-CP1).
* `hQ3`: Q3 is empty (`T5QThree.ClassQThreeEmpty`, Corollary 9.105.51, part 2, from Theorem 9.105.50).
* `hR`: M on `R_bi` (`T5RSplit.ClassORBiM`, leaf R-CP3).
* `hQF`: the corrected QF chain (`QFChainChoices`, leaf R-L9100).
* `h5`: the completion statement `T5CompletionFlatness.CompletionNormal` (EGA IV 7.8.3, used by Theorem 9.87.5 in R-L9100).
* `hCC`: the completion coordinate (`T5ClosureCoordinate.CompletionCoordinateIn`, leaf T5-HR.2).
* `hS`: (SEP) on cell 2 (`T5TermSepHR.SeparableCellTwo`, leaf HR-SEP2).
* `h₂`: (SEP-NG) at `τ = 2` (`T5SepNG.SeparableNoGoodPairTauTwo`, leaf HR-NG2).

This is not a proof of Target T5: the hypotheses are not proved. -/
theorem targetT5_of_qfChainChoices' (hO2 : ClassOTwoEmpty.{u} p) (hQ3 : ClassQThreeEmpty.{u} p)
    (hR : ClassORBiM.{u} p) (hQF : QFChainChoices.{u} p)
    (h5 : ∀ (k : Type u) [Field k], T5CompletionFlatness.CompletionNormal.{u, u} k)
    (hCC : T5ClosureCoordinate.CompletionCoordinateIn.{u} p)
    (hS : T5TermSepHR.SeparableCellTwo.{u} p) (h₂ : T5SepNG.SeparableNoGoodPairTauTwo.{u} p) :
    PropertyMSecondLevel.{u} p ∧ T5SepNG.HenselianRationalTargetT5.{u} p :=
  have hCI := corollaryInputs_of_qfChainChoices hQF h5 T5CompletionKrullDim.completionKrullDim
  targetT5_of_qfChainChoices hO2 (classONOneCl_of_classQThreeEmpty hCI hQ3) hR hQF h5
    T5CompletionKrullDim.completionKrullDim hCC hS h₂
    (T5PerfectDensity.separableNoGoodPairTauOne_holds p)

end Top

end T5QFChain

end Singularity
