/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5SettingHAttained
import Singularity.Valuation.T5RegimeAMembers
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.DecompositionField
import Singularity.Valuation.DegreePTowers

/-!
# Setting H: the algebraic maximality of `h(K₀)` and Lemma 9.35.19, part 1

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Level 9, the henselian rationality T5-HR, on the line of box A4. It proves the two named propositions `HK0AlgMaximal` and `InterAlgOverK0` of `Singularity.T5SettingHAttained` in Setting H. With them, Lemma 9.35.19, part 1 (`N₁ ∩ B₂ = h(K₀)`) holds without named propositions.

## Main results

* **Algebraic elements.** `exists_coeffs_iff_isAlgebraic` links the form `∃ f ∈ coeffs L, f ≠ 0 ∧ f(y) = 0` to `IsAlgebraic`. `isAlg_trans` is the transitivity of algebraic elements for subfields of `Ω`.
* **The transcendence degree step.** `isAlg_of_cleared`: let `A ≤ N`, `y ∈ N`, and let `t` be transcendental over `N`. If `Φ(t, y) = 0` for some `Φ ≠ 0` in `A[X][Y]`, then `y` is algebraic over `A`. `isAlg_of_mem_inf`: if each element of `B` is algebraic over `A(t)`, then each element of `N ∩ B` is algebraic over `A`.
* **`InterAlgOverK0`.** `isAlg_K0_of_mem_hK0`: each element of `h(K₀)` is algebraic over `K₀`. `interAlgOverK0`: in Setting H, let `h(K₀) ≤ N₁`, let `t₂` be transcendental over `N₁`, and let each element of `B₂` be algebraic over `h(K₀)(t₂)`. Then `InterAlgOverK0 S N₁ B₂` holds.
* **The transport of Hensel's lemma.** `henselianLocalRing_of_isHenselian`: the image in `Ω` of a henselian subfield of the Hahn field (in the sense of `Singularity.T5RegimeANonempty.IsHenselian`) has a henselian valuation ring.
* **`HK0AlgMaximal`.** `hK0AlgMaximal`: in Setting H with a finite basis of `Γ` over `ℤ`, each `y ∈ H` algebraic over `K₀` lies in `h(K₀)`. The proof uses fact (M1) of Section 3.55 in the form `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`: the henselization `h` of `k(x ^ b_1, ..., x ^ b_r)` in `Ω` is algebraically maximal. Then `h ≤ h(K₀)`, and `h(y)` is immediate over `h` because `h(y) ≤ H`.
* **Lemma 9.35.19, part 1.** `inf_eq_hK0_of_basis`: `N₁ ∩ B₂ = h(K₀)` without named propositions.

## The choices

* `HK0AlgMaximal` is false for some `Γ` that is not finitely generated. For `Γ = ℚ`, the series `y = ∑_{i ≥ 1} x ^ (-1 / p ^ i)` lies in `H` and `y ^ p - y = x ^ (-1)`. So `y` is algebraic over `K₀`. But the support of `y` has an infinite number of points below `0`, and each element of `h(K₀)` lies in the closure of `K₀`, where the support is finite below each bound. So `y ∉ h(K₀)`. The handbook has `K₀ = k(x_1, ..., x_m)`, so `Γ` is finitely generated, and the statement has a basis `bΓ : Module.Basis (Fin r) ℤ Γ`.
* The valuation ring of `ν` in `Ω` is a valuation subring `W` with `W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a` (`exists_valuationSubring`).
* The constants are `k → Ω`, `c ↦ emb (C c)`. With this algebra, `h(K₀)` contains the henselization of `k(x ^ b)` for the valuation ring `W`.

## What is not proved

* Target T5 is not proved. No box of issue #678 is closed by this file.
* `NineTermConverse` of `Singularity.T5SettingHAttained` (Lemma 9.35.19, part 6) is not proved in this file. The handbook gets it from Lang, Algebra, Chapter VIII, Theorem 4.12 (a regular extension is linearly disjoint from each free extension), which is not in Mathlib. `Singularity.T5RegularDisjoint` proves the special case that the proof uses, and so proves `NineTermConverse` in Setting H when each element of `B₂` is separable over `h(K₀)(t₂)` (`nineTermConverse_settingH`).

## References

* The handbook, Volume 9, Section 9.35 (Lemma 9.35.19), Section 3.55 (fact (M1)) and Section 3.60 (Setting H).
* S. Lang, Algebra, revised third edition, Springer, 2002, Chapter VIII, Theorem 4.12.
* The plan of Target T5 (issue #678).
-/

open Polynomial

namespace Singularity

namespace T5SettingHAlgMax

open T5DominantCounterexample T5SettingH T5SettingHAttained T1DescentAssembly

/-! ### Algebraic elements -/

section Algebraic

variable {Ω : Type*} [Field Ω]

/-- The form `∃ f ∈ coeffs L, f ≠ 0 ∧ f(y) = 0` is `IsAlgebraic F y` for a field `F` with image `L` in `Ω`. -/
theorem exists_coeffs_iff_isAlgebraic {F : Type*} [Field F] [Algebra F Ω] {L : Subfield Ω}
    (hL : ∀ x, x ∈ L ↔ x ∈ Set.range (algebraMap F Ω)) {y : Ω} :
    (∃ f ∈ coeffs L, f ≠ 0 ∧ f.eval y = 0) ↔ IsAlgebraic F y := by
  constructor
  · rintro ⟨f, hf, hf0, hfy⟩
    obtain ⟨q, rfl⟩ :=
      (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun n => (hL _).1 (mem_coeffs.1 hf n))
    refine ⟨q, fun h => hf0 (by rw [h, Polynomial.map_zero]), ?_⟩
    rwa [← eval_map_algebraMap]
  · rintro ⟨q, hq0, hqy⟩
    refine ⟨q.map (algebraMap F Ω), mem_coeffs.2 fun n => ?_,
      (Polynomial.map_ne_zero_iff (algebraMap F Ω).injective).2 hq0, ?_⟩
    · rw [coeff_map]
      exact (hL _).2 ⟨_, rfl⟩
    · rwa [eval_map_algebraMap]

theorem mem_iff_mem_range (A : Subfield Ω) (x : Ω) : x ∈ A ↔ x ∈ Set.range (algebraMap A Ω) :=
  ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩

/-- **The transitivity of algebraic elements.** Let `A ≤ B`, and let each element of `B` be algebraic over `A`. Then each element algebraic over `B` is algebraic over `A`. -/
theorem isAlg_trans {A B : Subfield Ω} (hAB : A ≤ B)
    (hB : ∀ b ∈ B, ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval b = 0) {y : Ω}
    (hy : ∃ f ∈ coeffs B, f ≠ 0 ∧ f.eval y = 0) : ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval y = 0 := by
  let B' : IntermediateField A Ω := B.toIntermediateField fun a => hAB a.2
  have hB' : ∀ x, x ∈ B ↔ x ∈ Set.range (algebraMap B' Ω) :=
    fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩
  have : Algebra.IsAlgebraic A B' := ⟨fun b => IntermediateField.isAlgebraic_iff.2
    ((exists_coeffs_iff_isAlgebraic (mem_iff_mem_range A)).1 (hB b b.2))⟩
  exact (exists_coeffs_iff_isAlgebraic (mem_iff_mem_range A)).2
    (((exists_coeffs_iff_isAlgebraic hB').1 hy).restrictScalars A)

/-- **The exchange step.** Let `A ≤ N`, `y ∈ N`, and let `t` be transcendental over `N`. Let `Φ ∈ A[X][Y]` be nonzero with `Φ(t, y) = 0`. Then `y` is algebraic over `A`. If `y` were transcendental over `A`, then `∑ Φ_e(X) y ^ e` would be a nonzero polynomial over `N` with root `t`. -/
theorem isAlg_of_cleared {A N : Subfield Ω} (hAN : A ≤ N) {t y : Ω} (hy : y ∈ N)
    (ht : ¬ ∃ f ∈ coeffs N, f ≠ 0 ∧ f.eval t = 0) {Φ : Polynomial (Polynomial Ω)}
    (hΦ : ∀ i, Φ.coeff i ∈ coeffs A) (hΦ0 : Φ ≠ 0)
    (hΦy : (Φ.map (evalRingHom t)).eval y = 0) : ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval y = 0 := by
  classical
  by_contra hyA
  set Ψ : Polynomial Ω := Φ.sum fun e a => a * C (y ^ e) with hΨ
  set P : ℕ → Polynomial Ω := fun j => Φ.sum fun e a => C (a.coeff j) * X ^ e with hP
  have hΨt : Ψ.eval t = 0 := by
    rw [← hΦy, eval_map, eval₂_eq_sum, hΨ, Polynomial.sum_def, Polynomial.sum_def,
      eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eval_mul, eval_C, coe_evalRingHom]
  have hcoeff : ∀ j, Ψ.coeff j = (P j).eval y := by
    intro j
    simp only [hΨ, hP, Polynomial.sum_def]
    rw [finsetSum_coeff, eval_finsetSum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [coeff_mul_C, eval_mul, eval_C, eval_pow, eval_X]
  have hPA : ∀ j, P j ∈ coeffs A := fun j =>
    sum_mem fun e _ => mul_mem (C_mem_coeffs (mem_coeffs.1 (hΦ e) j)) (pow_mem (X_mem_coeffs A) e)
  obtain ⟨e₀, he₀⟩ : ∃ e, Φ.coeff e ≠ 0 := by
    by_contra h
    push Not at h
    exact hΦ0 (Polynomial.ext fun e => by rw [h e, coeff_zero])
  obtain ⟨j, hj⟩ : ∃ j, (Φ.coeff e₀).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact he₀ (Polynomial.ext fun j => by rw [h j, coeff_zero])
  have hP0 : P j ≠ 0 := by
    intro h
    have h' := congrArg (fun q => q.coeff e₀) h
    simp only [hP, Polynomial.sum_def, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero,
      Finset.sum_ite_eq, mem_support_iff.2 he₀, ite_true] at h'
    exact hj h'
  refine ht ⟨Ψ, mem_coeffs.2 fun n => ?_, fun h => hyA ⟨P j, hPA j, hP0, ?_⟩, hΨt⟩
  · rw [hcoeff]
    exact eval_mem_of_mem_coeffs (coeffs_mono hAN (hPA n)) hy
  · rw [← hcoeff, h, coeff_zero]

/-- **The transcendence degree step of Lemma 9.35.19, part 1.** Let `A ≤ N`, let `t` be transcendental over `N`, and let each element of `B` be algebraic over `A(t)`. Then each element of `N ∩ B` is algebraic over `A`. -/
theorem isAlg_of_mem_inf {A N B : Subfield Ω} (hAN : A ≤ N) {t : Ω}
    (ht : ¬ ∃ f ∈ coeffs N, f ≠ 0 ∧ f.eval t = 0)
    (hB : ∀ y ∈ B, ∃ f ∈ coeffs (Subfield.closure ((A : Set Ω) ∪ {t})), f ≠ 0 ∧ f.eval y = 0) :
    ∀ y ∈ N ⊓ B, ∃ f ∈ coeffs A, f ≠ 0 ∧ f.eval y = 0 := by
  intro y hy
  obtain ⟨Φ, hΦ, hΦ0, hΦy⟩ := exists_cleared (hB y hy.2)
  exact isAlg_of_cleared hAN hy.1 ht hΦ (fun h => hΦ0 (by rw [h, Polynomial.map_zero])) hΦy

end Algebraic

/-! ### Monomials in the Hahn field -/

section Hahn

variable {k : Type*} [Field k]

theorem single_add_one (a b : ℝ) :
    HahnSeries.single (a + b) (1 : k) = HahnSeries.single a 1 * HahnSeries.single b 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

theorem single_neg_one (a : ℝ) :
    HahnSeries.single (-a) (1 : k) = (HahnSeries.single a 1)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (by
    rw [HahnSeries.single_mul_single, mul_one, add_neg_cancel, HahnSeries.single_zero_one])).symm

theorem single_zpow (a : ℝ) (n : ℤ) :
    HahnSeries.single a (1 : k) ^ n = HahnSeries.single (n • a) 1 := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.single_pow, one_pow, natCast_zsmul]
  | negSucc m => rw [zpow_negSucc, HahnSeries.single_pow, one_pow, negSucc_zsmul, single_neg_one]

theorem prod_single {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, HahnSeries.single (g i) (1 : k) = HahnSeries.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, HahnSeries.single_zero_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, single_add_one]

end Hahn

/-! ### The valuation ring of `ν` -/

section ValuationRing

variable {Ω : Type*} [Field Ω] {ν : AddValuation Ω (WithTop ℝ)} {W : ValuationSubring Ω}

/-- The valuation ring of `ν`: a valuation subring `W` of `Ω` with the order of `ν`. -/
theorem exists_valuationSubring (ν : AddValuation Ω (WithTop ℝ)) :
    ∃ W : ValuationSubring Ω, ∀ a b, W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a :=
  ⟨(AddValuation.toValuation ν).valuationSubring, fun a b => by
    rw [← (Valuation.isEquiv_valuation_valuationSubring _).le_iff_le,
      AddValuation.toValuation_apply, AddValuation.toValuation_apply, Multiplicative.ofAdd_le,
      OrderDual.toDual_le_toDual]⟩

variable (hW : ∀ a b, W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a)
include hW

theorem mem_iff_nonneg (x : Ω) : x ∈ W ↔ 0 ≤ ν x := by
  rw [← W.valuation_le_one_iff, ← map_one W.valuation, hW, AddValuation.map_one]

theorem valuation_lt_one_iff_pos (x : Ω) : W.valuation x < 1 ↔ 0 < ν x := by
  rw [← map_one W.valuation, ← not_le, hW, AddValuation.map_one, not_le]

theorem valuation_eq_one_iff_zero (x : Ω) : W.valuation x = 1 ↔ ν x = 0 := by
  rw [← map_one W.valuation, le_antisymm_iff, hW, hW, AddValuation.map_one, ← le_antisymm_iff,
    eq_comm]

theorem valuation_lt_iff (a b : Ω) : W.valuation a < W.valuation b ↔ ν b < ν a := by
  rw [← not_le, hW, not_le]

theorem valuation_eq_iff (a b : Ω) : W.valuation a = W.valuation b ↔ ν a = ν b := by
  rw [le_antisymm_iff, hW, hW, ← le_antisymm_iff, eq_comm]

/-- **The value group of `W` is archimedean**, since the values of `ν` are real numbers. -/
theorem mulArchimedean_valueGroup : MulArchimedean W.ValueGroupˣ := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
    intro e z he hz
    rw [valuation_lt_one_iff_pos hW] at he
    have hz' : ν z ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hz'
    rcases eq_or_ne (ν e) ⊤ with htop | htop
    · refine ⟨1, ?_⟩
      rw [← map_pow, valuation_lt_iff hW, AddValuation.map_pow, htop, one_smul]
      exact WithTop.lt_top_iff_ne_top.2 hz'
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 htop
      have hr0 : 0 < r := by
        rw [← hr] at he
        exact_mod_cast he
      obtain ⟨n, hn⟩ := Archimedean.arch s hr0
      refine ⟨n + 1, ?_⟩
      rw [← map_pow, valuation_lt_iff hW, AddValuation.map_pow, ← hr, ← hs, ← WithTop.coe_nsmul,
        WithTop.coe_lt_coe, succ_nsmul]
      linarith
  have : MulArchimedean W.ValueGroup := by
    refine ⟨fun g h hh => ?_⟩
    rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, zero_le⟩
    have hh0 : h ≠ 0 := ne_of_gt (zero_lt_one.trans hh)
    obtain ⟨a, ha⟩ := W.valuation_surjective h⁻¹
    obtain ⟨b, hb⟩ := W.valuation_surjective g⁻¹
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, inv_eq_zero] at hb
      exact hg hb
    have ha1 : W.valuation a < 1 := by
      rw [ha]
      exact inv_lt_one_of_one_lt₀ hh
    obtain ⟨n, hn⟩ := harch a b ha1 hb0
    refine ⟨n, ?_⟩
    rw [ha, hb, inv_pow] at hn
    exact (inv_lt_inv₀ (zero_lt_iff.2 (pow_ne_zero n hh0)) (zero_lt_iff.2 hg)).1 hn |>.le
  infer_instance

end ValuationRing

/-! ### The transport of Hensel's lemma -/

section Transport

variable {k : Type*} [Field k] {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω]
  {ν : AddValuation Ω (WithTop ℝ)}

/-- **The transport of Hensel's lemma.** In Setting H, let `L` be a henselian subfield of the Hahn field in the sense of `Singularity.T5RegimeANonempty.IsHenselian`, and let `E → Ω` have image `emb(L)`. Then the valuation ring `W ∩ E` is a henselian local ring. -/
theorem henselianLocalRing_of_isHenselian (S : SettingH k Γ Ω ν) {W : ValuationSubring Ω}
    (hW : ∀ a b, W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a)
    {L : Subfield (HahnSeries ℝ k)} (hL : T5RegimeANonempty.IsHenselian L)
    {E : Type*} [Field E] [Algebra E Ω] (hE : ∀ x : E, ∃ h ∈ L, S.emb h = algebraMap E Ω x)
    (hE' : ∀ h ∈ L, ∃ x : E, algebraMap E Ω x = S.emb h) :
    HenselianLocalRing (W.comap (algebraMap E Ω)) := by
  classical
  set R := W.comap (algebraMap E Ω) with hR
  set ψ : R →+* Ω := (algebraMap E Ω).comp (algebraMap R E) with hψ
  have hψinj : Function.Injective ψ := fun a b h => Subtype.ext ((algebraMap E Ω).injective h)
  have hrange : ∀ a : R, ∃ h ∈ L, S.emb h = ψ a := fun a => hE _
  have hφ : ∀ a, (hrange a).choose ∈ L ∧ S.emb (hrange a).choose = ψ a :=
    fun a => (hrange a).choose_spec
  let φ : R →+* HahnSeries ℝ k :=
    { toFun := fun a => (hrange a).choose
      map_one' := S.emb.injective (by rw [(hφ 1).2, map_one, map_one])
      map_mul' := fun a b => S.emb.injective (by
        rw [(hφ _).2, map_mul, map_mul, (hφ a).2, (hφ b).2])
      map_zero' := S.emb.injective (by rw [(hφ 0).2, map_zero, map_zero])
      map_add' := fun a b => S.emb.injective (by
        rw [(hφ _).2, map_add, map_add, (hφ a).2, (hφ b).2]) }
  have hφe : ∀ a, S.emb (φ a) = ψ a := fun a => (hφ a).2
  have hφL : ∀ a, φ a ∈ L := fun a => (hφ a).1
  have hφinj : Function.Injective φ := fun a b h => hψinj (by rw [← hφe, ← hφe, h])
  have hval : ∀ a, ν (ψ a) = (φ a).orderTop := fun a => by rw [← hφe, S.val_emb]
  have hnonneg : ∀ a : R, 0 ≤ (φ a).orderTop := fun a => by
    rw [← hval]
    exact (mem_iff_nonneg hW _).1 a.2
  have hlt : ∀ a : R, a ∈ IsLocalRing.maximalIdeal R ↔ 0 < (φ a).orderTop := fun a => by
    rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff,
      show algebraMap E Ω (a : E) = ψ a from rfl, valuation_lt_one_iff_pos hW, hval]
  have hunit : ∀ a : R, IsUnit a ↔ (φ a).orderTop = 0 := fun a => by
    rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff,
      show algebraMap E Ω (a : E) = ψ a from rfl, valuation_eq_one_iff_zero hW, hval]
  refine { (inferInstance : IsLocalRing R) with is_henselian := ?_ }
  intro g hg a₀ h₁ h₂
  have hev : ∀ (P : R[X]) (a : R), (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
    rw [eval_map, eval₂_at_apply]
  obtain ⟨b, hbL, hb0, hba⟩ := hL (g.map φ) (hg.map φ)
    (fun i => ⟨by rw [coeff_map]; exact hφL _, by rw [coeff_map]; exact hnonneg _⟩) (φ a₀)
    (hφL a₀) (hnonneg a₀) (by rw [hev]; exact (hlt _).1 h₁)
    (by rw [derivative_map, hev]; exact (hunit _).1 h₂)
  have hbnn : 0 ≤ b.orderTop := by
    have h := HahnSeries.min_orderTop_le_orderTop_add (x := b - φ a₀) (y := φ a₀)
    rw [sub_add_cancel] at h
    exact le_trans (le_min hba.le (hnonneg a₀)) h
  obtain ⟨x, hx⟩ := hE' b hbL
  have hxW : algebraMap E Ω x ∈ W := by
    rw [hx, mem_iff_nonneg hW, S.val_emb]
    exact hbnn
  let b' : R := ⟨x, hxW⟩
  have hφb : φ b' = b := S.emb.injective (by rw [hφe]; exact hx)
  refine ⟨b', ?_, ?_⟩
  · show g.eval b' = 0
    refine hφinj ?_
    rw [map_zero, ← hev, hφb]
    exact hb0
  · rw [hlt, map_sub, hφb]
    exact hba

end Transport

/-! ### Fact (M1) in Setting H -/

section AlgMax

variable {k : Type*} [Field k] {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω]
  {ν : AddValuation Ω (WithTop ℝ)}

/-- The monomials `x ^ b_i` in `Ω` for a basis `b` of `Γ`. -/
noncomputable def monoY (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ) :
    Fin r → Ω :=
  fun i => S.emb (HahnSeries.single ((bΓ i : Γ) : ℝ) 1)

theorem laurentMonomial_monoY (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ)
    (a : Fin r → ℤ) :
    laurentMonomial (monoY S bΓ) a = S.emb (HahnSeries.single ((∑ i, a i • bΓ i : Γ) : ℝ) 1) := by
  have hc : ((∑ i, a i • bΓ i : Γ) : ℝ) = ∑ i, a i • ((bΓ i : Γ) : ℝ) := by
    push_cast
    rfl
  rw [laurentMonomial, hc, ← prod_single, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← single_zpow, map_zpow₀]
  rfl

variable [Algebra k Ω]

/-- Each monomial `x ^ g` with `g ∈ Γ` lies in `k(x ^ b)`. -/
theorem emb_single_mem_adjoin (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ)
    (γ : Γ) :
    S.emb (HahnSeries.single (γ : ℝ) 1) ∈ IntermediateField.adjoin k (Set.range (monoY S bΓ)) := by
  set K' := IntermediateField.adjoin k (Set.range (monoY S bΓ))
  let G : AddSubgroup Γ :=
    { carrier := {γ | S.emb (HahnSeries.single ((γ : Γ) : ℝ) (1 : k)) ∈ K'}
      zero_mem' := by
        show S.emb (HahnSeries.single ((0 : Γ) : ℝ) (1 : k)) ∈ K'
        rw [ZeroMemClass.coe_zero, HahnSeries.single_zero_one, map_one]
        exact one_mem _
      add_mem' := by
        intro a b ha hb
        show S.emb (HahnSeries.single ((a + b : Γ) : ℝ) (1 : k)) ∈ K'
        rw [AddMemClass.coe_add, single_add_one, map_mul]
        exact mul_mem ha hb
      neg_mem' := by
        intro a ha
        show S.emb (HahnSeries.single ((-a : Γ) : ℝ) (1 : k)) ∈ K'
        rw [NegMemClass.coe_neg, single_neg_one, map_inv₀]
        exact inv_mem ha }
  have hb : ∀ i, bΓ i ∈ G := fun i =>
    IntermediateField.subset_adjoin k (Set.range (monoY S bΓ)) ⟨i, rfl⟩
  have hγ : γ ∈ G := by
    rw [← bΓ.sum_repr γ]
    exact sum_mem fun i _ => zsmul_mem (hb i) _
  exact hγ

/-- `K₀ ≤ k(x ^ b)`. -/
theorem K0_le_adjoin (S : SettingH k Γ Ω ν)
    (halg : ∀ c : k, algebraMap k Ω c = S.emb (HahnSeries.C c)) {r : ℕ}
    (bΓ : Module.Basis (Fin r) ℤ Γ) :
    S.K0 ≤ (IntermediateField.adjoin k (Set.range (monoY S bΓ))).toSubfield := by
  show (T5TestTwoHahn.KD k Γ).map S.emb ≤ _
  rw [Subfield.map_le_iff_le_comap, T5TestTwoHahn.KD, Subfield.closure_le]
  rintro _ (⟨c, rfl⟩ | ⟨g, hg, rfl⟩)
  · show S.emb (HahnSeries.C c) ∈ IntermediateField.adjoin k (Set.range (monoY S bΓ))
    rw [← halg]
    exact IntermediateField.algebraMap_mem _ c
  · exact emb_single_mem_adjoin S bΓ ⟨g, hg⟩

/-- **The henselization of `k(x ^ b)` lies in each henselian image.** Let `L ⊇ K₀` be a henselian subfield of the Hahn field. Then the henselization of `k(x ^ b)` in `Ω` for `W` lies in `emb(L)`. -/
theorem exists_mem_of_mem_henselization [IsAlgClosed Ω] (S : SettingH k Γ Ω ν)
    (halg : ∀ c : k, algebraMap k Ω c = S.emb (HahnSeries.C c)) {r : ℕ}
    (bΓ : Module.Basis (Fin r) ℤ Γ)
    {W : ValuationSubring Ω} (hW : ∀ a b, W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a)
    {L : Subfield (HahnSeries ℝ k)} (hL : T5RegimeANonempty.IsHenselian L)
    (hKL : T5TestTwoHahn.KD k Γ ≤ L) :
    ∀ x ∈ henselization W.valuation (IntermediateField.adjoin k (Set.range (monoY S bΓ))),
      ∃ h ∈ L, S.emb h = x := by
  let EL : IntermediateField k Ω := (L.map S.emb).toIntermediateField fun c => by
    rw [halg]
    exact Subfield.mem_map.2 ⟨_, hKL (T5TestTwoHahn.C_mem_KD c), rfl⟩
  have hhens : IsHenselianIn W.valuation EL := by
    unfold IsHenselianIn
    rw [ValuationSubring.valuationSubring_valuation]
    exact henselianLocalRing_of_isHenselian S hW hL (E := EL) (fun x => Subfield.mem_map.1 x.2)
      fun h hh => ⟨⟨S.emb h, Subfield.mem_map.2 ⟨h, hh, rfl⟩⟩, rfl⟩
  have hK'E : IntermediateField.adjoin k (Set.range (monoY S bΓ)) ≤ EL := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact Subfield.mem_map.2 ⟨_, hKL (T5TestTwoHahn.single_one_mem_KD (bΓ i).2), rfl⟩
  exact fun x hx => Subfield.mem_map.1
    ((isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn EL hhens hK'E hx)

/-- **The henselization of `k(x ^ b)` lies in `h(K₀)`.** -/
theorem henselization_le_hK0 [IsAlgClosed Ω] (S : SettingH k Γ Ω ν)
    (halg : ∀ c : k, algebraMap k Ω c = S.emb (HahnSeries.C c)) {r : ℕ}
    (bΓ : Module.Basis (Fin r) ℤ Γ)
    {W : ValuationSubring Ω} (hW : ∀ a b, W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a) :
    ∀ x ∈ henselization W.valuation (IntermediateField.adjoin k (Set.range (monoY S bΓ))),
      x ∈ S.hK0 := by
  intro x hx
  obtain ⟨h, -, rfl⟩ := exists_mem_of_mem_henselization S halg bΓ hW
    (T5RegimeAMembers.isHenselian_sepSubfield _) (T5RegimeAMembers.le_sepSubfield _) x hx
  refine Subfield.mem_map.2 ⟨h, ?_, rfl⟩
  rw [T5RegimeANonempty.henselization, Subfield.mem_sInf]
  intro L hL
  obtain ⟨h', hh', he⟩ := exists_mem_of_mem_henselization S halg bΓ hW hL.2 hL.1 _ hx
  rwa [S.emb.injective he] at hh'

/-- **Fact (M1) in Setting H.** Each `z ∈ H` algebraic over `K₀` lies in the henselization of `k(x ^ b)` in `Ω`. This henselization is algebraically maximal (`Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`), and `h(z)` is immediate over it, since `h(z) ≤ H`. -/
theorem mem_henselization_of_isAlg (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
    [IsAlgClosed Ω] (S : SettingH k Γ Ω ν)
    (halg : ∀ c : k, algebraMap k Ω c = S.emb (HahnSeries.C c)) {r : ℕ}
    (bΓ : Module.Basis (Fin r) ℤ Γ)
    {W : ValuationSubring Ω} (hW : ∀ a b, W.valuation a ≤ W.valuation b ↔ ν b ≤ ν a) {z : Ω}
    (hz : z ∈ S.H) (hzalg : ∃ f ∈ coeffs S.K0, f ≠ 0 ∧ f.eval z = 0) :
    z ∈ henselization W.valuation (IntermediateField.adjoin k (Set.range (monoY S bΓ))) := by
  set y := monoY S bΓ with hy
  set K' := IntermediateField.adjoin k (Set.range y) with hK'
  set Hs := henselization W.valuation K' with hHs
  have : MulArchimedean W.ValueGroupˣ := mulArchimedean_valueGroup hW
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc => by
    rw [halg, valuation_eq_one_iff_zero hW, S.val_emb, HahnSeries.C_apply,
      HahnSeries.orderTop_single hc]
    rfl
  have hy0 : ∀ i, y i ≠ 0 := fun i => by
    rw [hy, monoY, Ne, map_eq_zero_iff _ S.emb.injective]
    exact HahnSeries.single_ne_zero one_ne_zero
  have hind : HasFreeValues W y := by
    intro a ha
    rw [hy, laurentMonomial_monoY, valuation_eq_one_iff_zero hW, S.val_emb,
      HahnSeries.orderTop_single one_ne_zero, WithTop.coe_eq_zero] at ha
    have h0 : ∑ i, a i • bΓ i = 0 := Subtype.ext ha
    exact funext (Fintype.linearIndependent_iff.1 bΓ.linearIndependent a h0)
  have hindy : AlgebraicIndependent k y :=
    algebraicIndependent_of_valuation_laurentMonomial W hy0 hk hind
  have hmax : IsAlgebraicallyMaximalIn Hs W.valuation :=
    isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hindy hind
  have hK'Hs : K' ≤ Hs := (isHenselizationIn_henselization W.valuation K').le
  have hK0Hs : S.K0 ≤ Hs.toSubfield := fun x hx => hK'Hs (K0_le_adjoin S halg bΓ hx)
  have hHsH : ∀ x ∈ Hs, x ∈ S.H := fun x hx => hK0_le_H S (henselization_le_hK0 S halg bΓ hW x hx)
  let H' : IntermediateField Hs Ω := S.H.toIntermediateField fun x => hHsH _ x.2
  set E := IntermediateField.adjoin Hs {z} with hE
  have hEH : E ≤ H' := IntermediateField.adjoin_simple_le_iff.2 hz
  have hzalg' : IsAlgebraic Hs z := (exists_coeffs_iff_isAlgebraic
    (L := Hs.toSubfield) fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩).1
    (let ⟨f, hf, hf0, hfz⟩ := hzalg; ⟨f, coeffs_mono hK0Hs hf, hf0, hfz⟩)
  have : FiniteDimensional Hs E := IntermediateField.adjoin.finiteDimensional hzalg'.isIntegral
  have hEalg : Algebra.IsAlgebraic Hs E := Algebra.IsAlgebraic.of_finite Hs E
  have himm : IsImmediateIn W.valuation E := by
    refine ⟨fun x hxE _ => ?_, fun x hxE hx1 => ?_⟩
    · obtain ⟨b, hb, hbx⟩ := exists_val_eq_of_le_H S hK0Hs le_rfl x (hEH hxE)
      exact ⟨⟨b, hb⟩, (valuation_eq_iff hW _ _).2 hbx.symm⟩
    · obtain ⟨h, -, rfl⟩ := Subfield.mem_map.1 (hEH hxE)
      rw [valuation_eq_one_iff_zero hW, S.val_emb] at hx1
      refine ⟨⟨algebraMap k Ω (h.coeff 0), Hs.algebraMap_mem _⟩, ?_⟩
      show W.valuation (S.emb h - algebraMap k Ω (h.coeff 0)) < 1
      rw [halg, ← map_sub, valuation_lt_one_iff_pos hW, S.val_emb]
      exact T5TestTwoHahn.orderTop_sub_C_pos hx1.symm.le
  have hbot := hmax E hEalg himm
  have hzE : z ∈ E := IntermediateField.mem_adjoin_simple_self Hs z
  rw [hbot, IntermediateField.mem_bot] at hzE
  obtain ⟨c, hc⟩ := hzE
  rw [← hc]
  exact c.2

end AlgMax

/-! ### The two named propositions of Lemma 9.35.19, part 1 -/

section Part1

variable {k : Type*} [Field k] {Γ : AddSubgroup ℝ} {Ω : Type*} [Field Ω]
  {ν : AddValuation Ω (WithTop ℝ)}

/-- **The algebraic maximality of `h(K₀)` in `H`** (Lemma 9.35.19, part 1, from fact (M1) of Section 3.55). Let `k` be algebraically closed of characteristic `p`, let `Ω` be algebraically closed, and let `Γ` have a finite basis over `ℤ`. Then each element of `H` that is algebraic over `K₀` lies in `h(K₀)`. This is the named proposition `HK0AlgMaximal`. -/
theorem hK0AlgMaximal (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k] [IsAlgClosed Ω]
    (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ) : HK0AlgMaximal S := by
  let _ : Algebra k Ω := (S.emb.comp HahnSeries.C).toAlgebra
  obtain ⟨W, hW⟩ := exists_valuationSubring ν
  intro z hz hzalg
  exact henselization_le_hK0 S (fun _ => rfl) bΓ hW z
    (mem_henselization_of_isAlg p S (fun _ => rfl) bΓ hW hz hzalg)

/-- **Each element of `h(K₀)` is algebraic over `K₀`.** The henselization lies in the separable closure of `K₀` (`Singularity.T5RegimeAMembers.henselization_le_sepSubfield`). -/
theorem isAlg_K0_of_mem_hK0 (S : SettingH k Γ Ω ν) :
    ∀ y ∈ S.hK0, ∃ f ∈ coeffs S.K0, f ≠ 0 ∧ f.eval y = 0 := by
  rintro _ ⟨h, hh, rfl⟩
  have hsep : IsSeparable (T5TestTwoHahn.KD k Γ) h := T5RegimeAMembers.mem_sepSubfield.1
    (T5RegimeAMembers.henselization_le_sepSubfield _ hh)
  obtain ⟨q, hq0, hqh⟩ := hsep.isIntegral.isAlgebraic
  have hq : q.eval₂ (T5TestTwoHahn.KD k Γ).subtype h = 0 := by
    rw [← hqh, aeval_def]
    rfl
  refine ⟨q.map (S.emb.comp (T5TestTwoHahn.KD k Γ).subtype), mem_coeffs.2 fun n => ?_,
    (Polynomial.map_ne_zero_iff (S.emb.comp (T5TestTwoHahn.KD k Γ).subtype).injective).2 hq0, ?_⟩
  · rw [coeff_map]
    exact Subfield.mem_map.2 ⟨_, (q.coeff n).2, rfl⟩
  · rw [eval_map, ← hom_eval₂, hq, map_zero]

/-- **The transcendence degree step of Lemma 9.35.19, part 1.** In Setting H, let `h(K₀) ≤ N₁`, let `t₂` be transcendental over `N₁`, and let each element of `B₂` be algebraic over `h(K₀)(t₂)`, as for `B₂ = h(K₀(t₂))`. Then each element of `N₁ ∩ B₂` is algebraic over `K₀`. This is the named proposition `InterAlgOverK0`. -/
theorem interAlgOverK0 (S : SettingH k Γ Ω ν) {N₁ B₂ : Subfield Ω} {t₂ : Ω} (hCN : S.hK0 ≤ N₁)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    (hB₂ : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0) :
    InterAlgOverK0 S N₁ B₂ := fun y hy =>
  isAlg_trans S.K0_le_hK0 (isAlg_K0_of_mem_hK0 S) (isAlg_of_mem_inf hCN hT₂ hB₂ y hy)

/-- **Lemma 9.35.19, part 1: `N₁ ∩ B₂ = h(K₀)`.** In Setting H with a finite basis of `Γ`, let `h(K₀) ≤ N₁ ≤ H` and `h(K₀) ≤ B₂`, let `t₂` be transcendental over `N₁`, and let each element of `B₂` be algebraic over `h(K₀)(t₂)`. Then `N₁ ∩ B₂ = h(K₀)`. This is `Singularity.T5SettingHAttained.inf_eq_hK0` without the named propositions. -/
theorem inf_eq_hK0_of_basis (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k] [IsAlgClosed Ω]
    (S : SettingH k Γ Ω ν) {r : ℕ} (bΓ : Module.Basis (Fin r) ℤ Γ) {N₁ B₂ : Subfield Ω} {t₂ : Ω}
    (hN₁H : N₁ ≤ S.H) (hCN : S.hK0 ≤ N₁) (hCB : S.hK0 ≤ B₂)
    (hT₂ : ¬ ∃ f ∈ coeffs N₁, f ≠ 0 ∧ f.eval t₂ = 0)
    (hB₂ : ∀ y ∈ B₂, ∃ f ∈ coeffs (Subfield.closure ((S.hK0 : Set Ω) ∪ {t₂})), f ≠ 0 ∧
      f.eval y = 0) :
    N₁ ⊓ B₂ = S.hK0 :=
  inf_eq_hK0 S (hK0AlgMaximal p S bΓ) (interAlgOverK0 S hCN hT₂ hB₂) hN₁H hCN hCB

end Part1

end T5SettingHAlgMax

end Singularity

