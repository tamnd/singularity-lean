/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.DependentDefectImmediate
import Singularity.Monomialization.Valuation.PerfectHullExample

/-!
# A dependent Artin-Schreier defect extension, step 4

Example 16.1.5 of Volume 10 of the handbook, step 4. Let `E_0`, `H = k((u^{ℤ[1/p]}))` and `s` be as in `OneVariable/DependentDefectExample.lean`, with `s^p = u^{-1} + us`. Put `λ = u^{1/(p - 1)}`, so `λ^{p - 1} = u` and `λ^p = uλ`, put `F = E_0^h(λ)` and `ϑ = s/λ`. Then:

* `ϑ^p - ϑ = u^{-2}λ^{-1} ∈ F` (`kuhlmannTheta_pow_sub`, `kuhlmannTheta_pow_sub_mem`).
* `F` is henselian, as an algebraic extension of the henselian field `E_0^h` (`isHenselianIn_kuhlmannF`, `isHenselian_kuhlmannF`).
* `[F : E_0^h] ≤ p - 1`, since `λ` is a root of `X^{p - 1} - u` (`finrank_kuhlmannF_le`). So `ϑ ∉ F`: otherwise `s = ϑλ ∈ F`, and `p = [E_0^h(s) : E_0^h] ≤ [F : E_0^h] ≤ p - 1` (`kuhlmannTheta_notMem`).
* `F(ϑ)/F` is immediate (`isImmediate_adjoin_kuhlmannTheta`): `F(ϑ)` lies in the Hahn field `k((t^G))` for `G = ℤ[1/p] + ℤ/(p - 1)`, and every `g ∈ G` is the order of an element `cλ^n` of `F` with `c ∈ E_0`.

So `F(ϑ)/F` is an Artin-Schreier defect extension (`isArtinSchreierDefect_kuhlmannTheta`) of degree `p` and defect `p` (`finrank_adjoin_kuhlmannTheta`, `defect_adjoin_kuhlmannTheta`).

## Main definitions

* `kuhlmannLambda κ p`: the element `λ = u^{1/(p - 1)}` of `Ω`.
* `kuhlmannTheta κ p`: the Artin-Schreier generator `ϑ = s/λ`.
* `kuhlmannF k κ p`: the field `F = E_0^h(λ)`.
* `kuhlmannGroupF p`: the group `ℤ[1/p] + ℤ/(p - 1)`.

## Main results

* `isArtinSchreierDefect_kuhlmannTheta`: Example 16.1.5, step 4: `F(ϑ)/F` is an Artin-Schreier defect extension.
* `finrank_adjoin_kuhlmannTheta` and `defect_adjoin_kuhlmannTheta`: `[F(ϑ) : F] = p`, and the defect is `p`.

## Choices

The book gets `[F(ϑ) : F] = p` from the degrees of `F(s)/E_0^h`, and the defect `p` from the multiplicativity of the defect in the towers `E_0^h ⊆ F ⊆ F(s)` and `E_0^h ⊆ E_0^h(s) ⊆ F(s)`. Here `ϑ ∉ F` by a degree bound, `[F(ϑ) : F] = p` follows since `ϑ^p - ϑ ∈ F` (`isArtinSchreierDefect_iff`), and `F(ϑ)/F` is immediate by the Hahn field criterion of `OneVariable/DependentDefectImmediate.lean`, so its defect is `[F(ϑ) : F]/(e f) = p`. This avoids the tower formula for the defect. As there, `Ω` is algebraically closed, the value group of `E_0` is fact 2 of Example 16.1.2 (`valueGroup_kuhlmannBase`), and the degree `[E_0^h(s) : E_0^h] = p` uses fact 4 (`kuhlmannBaseDefect`).

## What is not proved

The equality `[F : E_0^h] = p - 1` and the tameness of `F/E_0^h`; only the bound `[F : E_0^h] ≤ p - 1` is used. Step 5, the dependence, is in `OneVariable/DependentDefectDependence.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint KuhlmannBase

section Lambda

variable (κ : Type u) [Field κ] (p : ℕ)

/-- Example 16.1.5, step 4: the element `λ = u^{1/(p - 1)}` of `Ω`, with `u = t`. -/
noncomputable def kuhlmannLambda : HahnSeries ℝ κ :=
  single ((p : ℝ) - 1)⁻¹ 1

variable {κ p}

theorem kuhlmannLambda_ne_zero : kuhlmannLambda κ p ≠ 0 :=
  single_ne_zero one_ne_zero

/-- `λ^n = u^{n/(p - 1)}` for an integer `n`. -/
theorem kuhlmannLambda_zpow (n : ℤ) :
    kuhlmannLambda κ p ^ n = single ((n : ℝ) * ((p : ℝ) - 1)⁻¹) 1 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, kuhlmannLambda, single_pow, one_pow, nsmul_eq_mul,
      Int.cast_natCast]
  | negSucc m =>
    have h : -(((m + 1 : ℕ) : ℝ) * ((p : ℝ) - 1)⁻¹) =
        ((Int.negSucc m : ℤ) : ℝ) * ((p : ℝ) - 1)⁻¹ := by
      rw [Int.cast_negSucc]
      push_cast
      ring
    rw [zpow_negSucc, kuhlmannLambda, single_pow, one_pow, HahnSeries.inv_single, inv_one,
      nsmul_eq_mul, h]

variable [hp : Fact p.Prime]

variable (κ p) in
/-- Example 16.1.5, step 4: the Artin-Schreier generator `ϑ = s/λ`. -/
noncomputable def kuhlmannTheta : HahnSeries ℝ κ :=
  kuhlmannS κ p * (kuhlmannLambda κ p)⁻¹

variable (p) in
/-- The group `ℤ[1/p] + ℤ/(p - 1)`, the value group of `F = E_0^h(λ)`. -/
noncomputable def kuhlmannGroupF : AddSubgroup ℝ :=
  zInvP p ⊔ AddSubgroup.zmultiples ((p : ℝ) - 1)⁻¹

/-- `s = ϑλ`. -/
theorem kuhlmannTheta_mul : kuhlmannTheta κ p * kuhlmannLambda κ p = kuhlmannS κ p := by
  rw [kuhlmannTheta, inv_mul_cancel_right₀ kuhlmannLambda_ne_zero]

/-- `λ^{p - 1} = u`. -/
theorem kuhlmannLambda_pow_sub_one : kuhlmannLambda κ p ^ (p - 1) = single 1 1 := by
  have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
  have h0 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.out.one_lt.ne')
  rw [kuhlmannLambda, single_pow, one_pow, nsmul_eq_mul, h1, mul_inv_cancel₀ h0]

/-- `λ^p = uλ`. -/
theorem kuhlmannLambda_pow : kuhlmannLambda κ p ^ p = single 1 1 * kuhlmannLambda κ p := by
  rw [← kuhlmannLambda_pow_sub_one (κ := κ) (p := p), ← pow_succ, Nat.sub_add_cancel hp.out.one_le]

/-- **Example 16.1.5, step 4, the Artin-Schreier equation.** From `s^p = u^{-1} + us` and `λ^p = uλ`, the element `ϑ = s/λ` has `ϑ^p - ϑ = u^{-2}λ^{-1}`. -/
theorem kuhlmannTheta_pow_sub [CharP κ p] :
    kuhlmannTheta κ p ^ p - kuhlmannTheta κ p =
      (single 1 1 * single 1 1 * kuhlmannLambda κ p)⁻¹ := by
  have hu : single (1 : ℝ) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hl : kuhlmannLambda κ p ≠ 0 := kuhlmannLambda_ne_zero
  rw [kuhlmannTheta, mul_pow, inv_pow, kuhlmannS_pow, kuhlmannLambda_pow]
  field_simp
  ring

end Lambda

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Examples/KuhlmannBase.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

section Field

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  [hp : Fact p.Prime] [CharP k p] [PerfectRing k p]

variable (k κ p) in
/-- Example 16.1.5, step 4: the field `F = E_0^h(λ)`, as a subfield of `Ω`. -/
noncomputable def kuhlmannF : IntermediateField k (HahnSeries ℝ κ) :=
  (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p))
    {kuhlmannLambda κ p}).restrictScalars k

/-- `E_0^h ⊆ F`. -/
theorem henselizationIn_le_kuhlmannF :
    henselizationIn (kuhlmannBase k κ p) ≤ kuhlmannF k κ p := fun x hx =>
  (IntermediateField.mem_restrictScalars k).2
    (IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : henselizationIn (kuhlmannBase k κ p)))

/-- `λ ∈ F`. -/
theorem kuhlmannLambda_mem_kuhlmannF : kuhlmannLambda κ p ∈ kuhlmannF k κ p :=
  (IntermediateField.mem_restrictScalars k).2
    (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))

/-- `u ∈ F`. -/
theorem single_one_mem_kuhlmannF : single (1 : ℝ) (1 : κ) ∈ kuhlmannF k κ p :=
  henselizationIn_le_kuhlmannF (le_henselizationIn _ single_one_mem_kuhlmannBase)

/-- `λ` is a root of the monic polynomial `X^{p - 1} - u` over `E_0^h`. -/
theorem exists_monic_aeval_kuhlmannLambda :
    ∃ f : (henselizationIn (kuhlmannBase k κ p))[X], f.Monic ∧ f.natDegree = p - 1 ∧
      aeval (kuhlmannLambda κ p) f = 0 := by
  have hu : single (1 : ℝ) (1 : κ) ∈ henselizationIn (kuhlmannBase k κ p) :=
    le_henselizationIn _ single_one_mem_kuhlmannBase
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  refine ⟨X ^ (p - 1) - Polynomial.C ⟨_, hu⟩, monic_X_pow_sub_C _ hp1, natDegree_X_pow_sub_C, ?_⟩
  rw [map_sub, map_pow, aeval_X, aeval_C, kuhlmannLambda_pow_sub_one, sub_eq_zero]
  rfl

/-- `λ` is integral over `E_0^h`. -/
theorem isIntegral_kuhlmannLambda :
    IsIntegral (henselizationIn (kuhlmannBase k κ p)) (kuhlmannLambda κ p) := by
  obtain ⟨f, hf, -, hf0⟩ := exists_monic_aeval_kuhlmannLambda (k := k) (κ := κ) (p := p)
  exact ⟨f, hf, hf0⟩

/-- **Example 16.1.5, step 4, the degree of `F`.** `[F : E_0^h] ≤ p - 1`, since `λ` is a root of `X^{p - 1} - u`. -/
theorem finrank_kuhlmannF_le :
    Module.finrank (henselizationIn (kuhlmannBase k κ p))
      (IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {kuhlmannLambda κ p}) ≤
        p - 1 := by
  obtain ⟨f, hf, hfd, hf0⟩ := exists_monic_aeval_kuhlmannLambda (k := k) (κ := κ) (p := p)
  rw [IntermediateField.adjoin.finrank isIntegral_kuhlmannLambda, ← hfd]
  exact natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hf.ne_zero hf0)

/-- Every element of `F` is algebraic over `E_0^h`. -/
theorem isAlgebraic_of_mem_kuhlmannF {x : HahnSeries ℝ κ} (hx : x ∈ kuhlmannF k κ p) :
    IsAlgebraic (henselizationIn (kuhlmannBase k κ p)) x := by
  set F' := IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {kuhlmannLambda κ p}
  have : Algebra.IsAlgebraic (henselizationIn (kuhlmannBase k κ p)) F' :=
    IntermediateField.isAlgebraic_adjoin_simple isIntegral_kuhlmannLambda
  exact (isAlgebraic_algHom_iff F'.val Subtype.val_injective).2
    (Algebra.IsAlgebraic.isAlgebraic (⟨x, (IntermediateField.mem_restrictScalars k).1 hx⟩ : F'))

/-- **Example 16.1.5, step 4.** For `Ω` algebraically closed, `F = E_0^h(λ)` is henselian: it is algebraic over the henselian field `E_0^h` (Proposition 13.3.2 (H2)). -/
theorem isHenselianIn_kuhlmannF [IsAlgClosed (HahnSeries ℝ κ)] :
    IsHenselianIn absVal (kuhlmannF k κ p) :=
  isHenselianIn_of_isAlgebraic (isHenselianIn_henselizationIn _) henselizationIn_le_kuhlmannF
    fun _ hx => isAlgebraic_of_mem_kuhlmannF hx

/-- `F` is henselian in the sense of Definition 4.5.1. -/
theorem isHenselian_kuhlmannF [IsAlgClosed (HahnSeries ℝ κ)] :
    IsHenselian (absVal.valuationSubring.comap
      (algebraMap (kuhlmannF k κ p) (HahnSeries ℝ κ))) := by
  have : HenselianLocalRing (absVal.valuationSubring.comap
      (algebraMap (kuhlmannF k κ p) (HahnSeries ℝ κ))) := isHenselianIn_kuhlmannF
  exact isHenselian_of_henselianLocalRing (E := kuhlmannF k κ p) absVal.valuationSubring

/-- **Example 16.1.5, step 4.** `ϑ^p - ϑ = u^{-2}λ^{-1}` lies in `F`. -/
theorem kuhlmannTheta_pow_sub_mem [CharP κ p] :
    kuhlmannTheta κ p ^ p - kuhlmannTheta κ p ∈ kuhlmannF k κ p := by
  rw [kuhlmannTheta_pow_sub]
  exact inv_mem (mul_mem (mul_mem single_one_mem_kuhlmannF single_one_mem_kuhlmannF)
    kuhlmannLambda_mem_kuhlmannF)

/-- **Example 16.1.5, step 4, `ϑ ∉ F`.** For `Ω` algebraically closed: if `ϑ ∈ F`, then `s = ϑλ ∈ F`, and `p = [E_0^h(s) : E_0^h] ≤ [F : E_0^h] ≤ p - 1`. -/
theorem kuhlmannTheta_notMem [IsAlgClosed (HahnSeries ℝ κ)] [CharP κ p] :
    kuhlmannTheta κ p ∉ kuhlmannF k κ p := by
  intro h
  set F' := IntermediateField.adjoin (henselizationIn (kuhlmannBase k κ p)) {kuhlmannLambda κ p}
  have hs : kuhlmannS κ p ∈ F' := by
    rw [← kuhlmannTheta_mul]
    exact mul_mem ((IntermediateField.mem_restrictScalars k).1 h)
      ((IntermediateField.mem_restrictScalars k).1 kuhlmannLambda_mem_kuhlmannF)
  have : FiniteDimensional (henselizationIn (kuhlmannBase k κ p)) F' :=
    IntermediateField.adjoin.finiteDimensional isIntegral_kuhlmannLambda
  have hle := IntermediateField.finrank_le_of_le_right
    (IntermediateField.adjoin_simple_le_iff.2 hs)
  rw [finrank_adjoin_kuhlmannS] at hle
  have h2 : Module.finrank (henselizationIn (kuhlmannBase k κ p)) F' ≤ p - 1 :=
    finrank_kuhlmannF_le
  have := hp.out.one_lt
  omega

omit hp [CharP k p] [PerfectRing k p] in
/-- The Hahn field `k((t^G))` grows with `G`. -/
theorem hahnField_mono {G G' : AddSubgroup ℝ} (h : G ≤ G') :
    hahnField k κ G ≤ hahnField k κ G' := fun _ hz =>
  mem_hahnField_iff.2 fun γ hγ => (mem_hahnField_iff.1 hz γ hγ).imp_left fun hg => h hg

omit hp [CharP k p] [PerfectRing k p] in
/-- `u^g ∈ k((t^G))` for `g ∈ G`. -/
theorem single_mem_hahnField {G : AddSubgroup ℝ} {g : ℝ} (hg : g ∈ G) :
    single g (1 : κ) ∈ hahnField k κ G := by
  refine mem_hahnField_iff.2 fun γ hγ => ?_
  by_cases h : γ = g
  · subst h
    exact ⟨hg, 1, by rw [map_one, coeff_single_same]⟩
  · rw [coeff_single_of_ne h] at hγ
    exact absurd rfl hγ

/-- `F ⊆ k((t^G))` for `G = ℤ[1/p] + ℤ/(p - 1)`. -/
theorem kuhlmannF_le_hahnField [IsAlgClosed (HahnSeries ℝ κ)] :
    kuhlmannF k κ p ≤ hahnField k κ (kuhlmannGroupF p) := fun _ hx =>
  mem_hahnField_of_mem_adjoin
    (henselizationIn_kuhlmannBase_le_hahnField.trans (hahnField_mono le_sup_left))
    (single_mem_hahnField (le_sup_right (a := zInvP p) (AddSubgroup.mem_zmultiples _)))
    ((IntermediateField.mem_restrictScalars k).1 hx)

omit [CharP k p] [PerfectRing k p] in
/-- `ϑ ∈ k((t^G))` for `G = ℤ[1/p] + ℤ/(p - 1)`. -/
theorem kuhlmannTheta_mem_hahnField :
    kuhlmannTheta κ p ∈ hahnField k κ (kuhlmannGroupF p) :=
  mul_mem (hahnField_mono le_sup_left (mem_hahnField_zInvP_iff.2 kuhlmannS_mem_kuhlmannH))
    (inv_mem (single_mem_hahnField (le_sup_right (a := zInvP p) (AddSubgroup.mem_zmultiples _))))

/-- For `Ω` algebraically closed, every `g ∈ ℤ[1/p] + ℤ/(p - 1)` is the order of a non-zero element `cλ^n` of `F`, with `c ∈ E_0`, by fact 2 of Example 16.1.2. -/
theorem exists_mem_kuhlmannF_order_eq [IsAlgClosed (HahnSeries ℝ κ)] {g : ℝ}
    (hg : g ∈ kuhlmannGroupF p) : ∃ c ∈ kuhlmannF k κ p, c ≠ 0 ∧ c.order = g := by
  obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hg
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
  obtain ⟨c, hc, hc0, hco⟩ := exists_mem_kuhlmannBase_order_eq (k := k) (κ := κ) hy
  have hl : kuhlmannLambda κ p ^ n ≠ 0 := zpow_ne_zero n kuhlmannLambda_ne_zero
  refine ⟨c * kuhlmannLambda κ p ^ n,
    mul_mem (henselizationIn_le_kuhlmannF (le_henselizationIn _ hc))
      (zpow_mem kuhlmannLambda_mem_kuhlmannF n), mul_ne_zero hc0 hl, ?_⟩
  rw [HahnSeries.order_mul hc0 hl, kuhlmannLambda_zpow, order_single one_ne_zero, hco,
    zsmul_eq_mul]

/-- **Example 16.1.5, step 4, immediacy.** Let `Ω` be algebraically closed. Then `F(ϑ)/F` is immediate: `F(ϑ)` lies in `k((t^G))` for `G = ℤ[1/p] + ℤ/(p - 1)`, and every element of `G` is the order of an element of `F`. -/
theorem isImmediate_adjoin_kuhlmannTheta [IsAlgClosed (HahnSeries ℝ κ)] :
    IsImmediate (kuhlmannF k κ p) (absVal.valuationSubring.comap
      (IntermediateField.adjoin (kuhlmannF k κ p) {kuhlmannTheta κ p}).val.toRingHom) :=
  isImmediate_of_forall_mem_hahnField
    (fun _ hy => mem_hahnField_of_mem_adjoin kuhlmannF_le_hahnField kuhlmannTheta_mem_hahnField hy)
    fun _ hg => exists_mem_kuhlmannF_order_eq hg

/-- **Example 16.1.5, step 4.** Let `Ω` be algebraically closed. Then `F(ϑ)/F` is an Artin-Schreier defect extension, for `F = E_0^h(λ)` and `ϑ = s/λ`. -/
theorem isArtinSchreierDefect_kuhlmannTheta [IsAlgClosed (HahnSeries ℝ κ)] [CharP κ p] :
    IsArtinSchreierDefect p (kuhlmannF k κ p) (kuhlmannTheta κ p) :=
  ⟨isHenselian_kuhlmannF, kuhlmannTheta_notMem, kuhlmannTheta_pow_sub_mem,
    isImmediate_adjoin_kuhlmannTheta⟩

/-- **Example 16.1.5, step 4, the degree.** Under the hypotheses of `isArtinSchreierDefect_kuhlmannTheta`, `[F(ϑ) : F] = p`. -/
theorem finrank_adjoin_kuhlmannTheta [IsAlgClosed (HahnSeries ℝ κ)] [CharP κ p] :
    Module.finrank (kuhlmannF k κ p)
      (IntermediateField.adjoin (kuhlmannF k κ p) {kuhlmannTheta κ p}) = p := by
  have : CharP (kuhlmannF k κ p) p :=
    charP_of_injective_algebraMap (algebraMap k (kuhlmannF k κ p)).injective p
  exact (isArtinSchreierDefect_iff.1
    (isArtinSchreierDefect_kuhlmannTheta (k := k) (κ := κ))).finrank_adjoin

/-- **Example 16.1.5, step 4, the defect.** Under the hypotheses of `isArtinSchreierDefect_kuhlmannTheta`, the defect of `F(ϑ)/F` is `p`: the extension is immediate of degree `p`. -/
theorem defect_adjoin_kuhlmannTheta [IsAlgClosed (HahnSeries ℝ κ)] [CharP κ p] :
    defect (kuhlmannF k κ p) (absVal.valuationSubring.comap
      (IntermediateField.adjoin (kuhlmannF k κ p) {kuhlmannTheta κ p}).val.toRingHom) = p := by
  have h := isImmediate_adjoin_kuhlmannTheta (k := k) (κ := κ) (p := p)
  rw [defect, h.1, h.2, finrank_adjoin_kuhlmannTheta]
  simp

end Field

end Singularity.Monomialization
