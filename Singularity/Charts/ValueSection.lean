/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# A section of the valuation

Step 3 of the proof of Theorem 5.2.5(a) in Volume 10 of the handbook. Let `L` be an algebraically closed field with a real valuation `w`, and let `Γ ⊆ ℝ` be its value group, written additively: the numbers `-log w(x)` for `x ≠ 0`. There is a group homomorphism `s : Γ → L^×` with `w(s(γ)) = e^{-γ}`.

## Main definitions

* `Charts.logValue w`: the homomorphism `x ↦ -log w(x)` from `L^×` to `ℝ`.
* `Charts.valueGroup w`: its image, the additive value group `Γ ⊆ ℝ` of `w`.

## Main results

* `Charts.exists_valueSection`: Step 3, a section `s : Γ → L^×` of the valuation.
* `Charts.div_mem_valueGroup`: the value group is divisible.

## The proof

The book chooses elements whose values form a `ℚ`-basis of `Γ` and compatible systems of roots of them. Here the section comes from the injectivity of divisible groups instead. The kernel `U` of `x ↦ -log w(x)` is the group of units of value `1`. It is divisible: an `n`-th root of an element of value `1` has value `1`. A divisible abelian group is an injective `ℤ`-module (Baer's criterion, `Module.Baer.of_divisible`), so the identity of `U` extends to a retraction `r : L^× → U`. The homomorphism `x ↦ x r(x)^{-1}` is trivial on `U`, so it factors through `L^× / U ≅ Γ`, and this is `s`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

namespace Charts

variable {L : Type*} [Field L] (w : Valuation L ℝ≥0)

/-- The homomorphism `x ↦ -log w(x)` from the multiplicative group `L^×`, written additively, to `ℝ`. -/
noncomputable def logValue : Additive Lˣ →+ ℝ :=
  AddMonoidHom.mk' (fun x => -Real.log (w (x.toMul : L))) fun x y => by
    rw [toMul_add, Units.val_mul, map_mul, NNReal.coe_mul,
      Real.log_mul (NNReal.coe_ne_zero.2 (w.ne_zero_iff.2 x.toMul.ne_zero))
        (NNReal.coe_ne_zero.2 (w.ne_zero_iff.2 y.toMul.ne_zero)), neg_add]

/-- The additive value group `Γ ⊆ ℝ` of `w`: the numbers `-log w(x)` for `x ≠ 0`. -/
noncomputable def valueGroup : AddSubgroup ℝ :=
  (logValue w).range

/-- The value of a unit `x` is `e^{-γ}` with `γ = -log w(x)`. -/
theorem valuation_eq_exp_logValue (x : Lˣ) :
    (w (x : L) : ℝ) = Real.exp (-logValue w (Additive.ofMul x)) := by
  simp only [logValue, AddMonoidHom.mk'_apply, toMul_ofMul, neg_neg]
  exact (Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 (w.ne_zero_iff.2 x.ne_zero)))).symm

/-- The value of a nonzero element `x` is `e^{-γ}` for some `γ` in the value group. -/
theorem exists_mem_valueGroup {x : L} (hx : x ≠ 0) :
    ∃ γ ∈ valueGroup w, (w x : ℝ) = Real.exp (-γ) :=
  ⟨_, ⟨Additive.ofMul (Units.mk0 x hx), rfl⟩, valuation_eq_exp_logValue w (Units.mk0 x hx)⟩

variable [IsAlgClosed L]

/-- An `n`-th root, `n ≥ 1`, of a unit of value `1` has value `1`: the kernel of `logValue` is divisible. -/
theorem exists_nsmul_eq_of_mem_ker {n : ℕ} (hn : n ≠ 0) (x : Additive Lˣ)
    (hx : x ∈ (logValue w).ker) : ∃ y ∈ (logValue w).ker, n • y = x := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : L) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact x.toMul.ne_zero hz.symm
  have hy : n • Additive.ofMul (Units.mk0 z hz0) = x := by
    apply Additive.toMul.injective
    ext
    simp [hz]
  refine ⟨_, ?_, hy⟩
  rw [AddMonoidHom.mem_ker] at hx ⊢
  rw [← hy, map_nsmul] at hx
  exact (smul_eq_zero.1 hx).resolve_left (Nat.cast_ne_zero.2 hn)

/-- The value group of an algebraically closed field is divisible: `γ / n ∈ Γ` for `γ ∈ Γ` and `n ≥ 1`. -/
theorem div_mem_valueGroup {γ : ℝ} (hγ : γ ∈ valueGroup w) {n : ℕ} (hn : n ≠ 0) :
    γ / n ∈ valueGroup w := by
  obtain ⟨x, rfl⟩ := hγ
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : L) (Nat.pos_of_ne_zero hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn] at hz
    exact x.toMul.ne_zero hz.symm
  refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
  have hy : n • Additive.ofMul (Units.mk0 z hz0) = x := by
    apply Additive.toMul.injective
    ext
    simp [hz]
  rw [← hy, map_nsmul, nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]

/-- **Theorem 5.2.5(a), Step 3**, a section of the valuation. If `L` is algebraically closed, there is a group homomorphism `s` from the value group `Γ` of `w`, written multiplicatively, to `L^×` with `w(s(γ)) = e^{-γ}` for all `γ ∈ Γ`. -/
theorem exists_valueSection :
    ∃ s : Multiplicative (valueGroup w) →* Lˣ,
      ∀ γ, (w (s γ : L) : ℝ) = Real.exp (-((Multiplicative.toAdd γ : valueGroup w) : ℝ)) := by
  set U := (logValue w).ker
  let : DivisibleBy U ℕ := divisibleByOfSMulRightSurj U ℕ fun {n} hn x => by
    obtain ⟨y, hy, hyx⟩ := exists_nsmul_eq_of_mem_ker w hn x x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  let : DivisibleBy U ℤ := AddGroup.divisibleByIntOfDivisibleByNat U
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible U).extension_property_addMonoidHom U.subtype
    Subtype.val_injective (AddMonoidHom.id U)
  set t : Additive Lˣ →+ Additive Lˣ := AddMonoidHom.id _ - U.subtype.comp r
  have htU : U ≤ t.ker := fun u hu => by
    have h : r u = ⟨u, hu⟩ := DFunLike.congr_fun hr ⟨u, hu⟩
    rw [AddMonoidHom.mem_ker]
    simp [t, h]
  set s₀ : valueGroup w →+ Additive Lˣ := (QuotientAddGroup.lift U t htU).comp
    (QuotientAddGroup.quotientKerEquivRange (logValue w)).symm.toAddMonoidHom
  have hs₀ : ∀ γ, logValue w (s₀ γ) = γ := by
    intro γ
    obtain ⟨q, rfl⟩ := (QuotientAddGroup.quotientKerEquivRange (logValue w)).surjective γ
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      have hrx : logValue w (r x : Additive Lˣ) = 0 := (r x).2
      change logValue w (QuotientAddGroup.lift U t htU
        ((QuotientAddGroup.quotientKerEquivRange (logValue w)).symm
          ((QuotientAddGroup.quotientKerEquivRange (logValue w)) x))) = _
      rw [AddEquiv.symm_apply_apply, QuotientAddGroup.lift_mk]
      simp only [t, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
        AddSubgroup.coe_subtype, map_sub, hrx, sub_zero]
      rfl
  refine ⟨AddMonoidHom.toMultiplicativeLeft s₀, fun γ => ?_⟩
  rw [valuation_eq_exp_logValue]
  exact congrArg (fun a : ℝ => Real.exp (-a)) (hs₀ (Multiplicative.toAdd γ))

end Charts

end Singularity
