/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOneInvariants
import Singularity.Flows.Known.FrobeniusDefect
import Singularity.Monomialization.Valuation.AbhyankarLocal

/-!
# The Frobenius number of the corank one point

This file proves `e'(v) = 1` of Example 19.2.8 of Volume 10 for the corank one point of `Singularity.Flows.CorankOne`.

Let `k` have characteristic `p`, let `ℓ_0 < ℓ_1 < ⋯` be primes different from `p`, and let `G = ∑_m (1/ℓ_m)ℤ`. The value group of the corank one point `v` of `K = k(x)(y)` is `G` (`Singularity.CorankOne.values_eq`). The number `e'(v)` is the dimension of `G/pG` over `𝔽_p`. Write `1 = a ℓ_m + b p`. Then `1/ℓ_m = a + p (b/ℓ_m)`, so every element of `G` is an integer modulo `pG`, and `G/pG` is spanned by the class of `1`. Every element of `G` is `n/d` with `d` prime to `p`, so `1 ∉ pG`, and the class of `1` is not zero. Hence `e'(v) = 1`.

## Main definitions

* `Singularity.CorankOne.pointValuation`: the valuation `|·|` of `Ω` restricted to `K`.

## Main results

* `Singularity.CorankOne.exists_int_add_mul_mem`: every element of `G` is an integer plus an element of `pG`.
* `Singularity.CorankOne.natCast_mul_ne_one`: `1 ∉ pG`.
* `Singularity.CorankOne.finrank_modN_eq_one`: a group embedded in `ℝ` with image `G` has `dim_{𝔽_p} Γ/pΓ = 1`.
* `Singularity.CorankOne.frobeniusValueNumber_eq_one`: Example 19.2.8, `e'(v) = 1`.
-/

open Polynomial HahnSeries
open scoped NNReal
open Singularity.Charts

namespace Singularity

namespace CorankOne

section ModP

variable {ℓ : ℕ → ℕ} (hprime : ∀ m, (ℓ m).Prime) {p : ℕ} [hp : Fact p.Prime]
  (hpℓ : ∀ m, ¬ p ∣ ℓ m)
include hprime hpℓ

/-- Example 19.2.8: every `g ∈ G` is an integer modulo `pG`. For `1/ℓ_m` write `1 = a ℓ_m + b p`, so `1/ℓ_m = a + p (b/ℓ_m)`. -/
theorem exists_int_add_mul_mem {g : ℝ} (hg : g ∈ valueGroup ℓ) :
    ∃ c : ℤ, ∃ h ∈ valueGroup ℓ, g = c + p * h := by
  induction hg using AddSubgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨m, rfl⟩ := hx
    have hcop : Nat.Coprime (ℓ m) p :=
      Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (hpℓ m))
    have hbez : ((ℓ m : ℤ) * Int.gcdA (ℓ m) p + p * Int.gcdB (ℓ m) p : ℤ) = 1 := by
      rw [← Int.gcd_eq_gcd_ab, Int.gcd_natCast_natCast, hcop.gcd_eq_one, Nat.cast_one]
    have hR : (ℓ m : ℝ) * Int.gcdA (ℓ m) p + p * Int.gcdB (ℓ m) p = 1 := by exact_mod_cast hbez
    have h0 : (ℓ m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hprime m).ne_zero
    refine ⟨Int.gcdA (ℓ m) p, Int.gcdB (ℓ m) p • ((ℓ m : ℝ))⁻¹,
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self m)) _, ?_⟩
    calc ((ℓ m : ℝ))⁻¹ = ((ℓ m : ℝ) * Int.gcdA (ℓ m) p + p * Int.gcdB (ℓ m) p) * (ℓ m : ℝ)⁻¹ := by
          rw [hR, one_mul]
      _ = _ := by
          rw [zsmul_eq_mul, add_mul, mul_comm (ℓ m : ℝ), mul_assoc, mul_inv_cancel₀ h0, mul_one,
            mul_assoc]
  | zero => exact ⟨0, 0, (valueGroup ℓ).zero_mem, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨c₁, h₁, hh₁, rfl⟩ := h₁
    obtain ⟨c₂, h₂, hh₂, rfl⟩ := h₂
    exact ⟨c₁ + c₂, h₁ + h₂, (valueGroup ℓ).add_mem hh₁ hh₂, by push_cast; ring⟩
  | neg _ _ h =>
    obtain ⟨c, h, hh, rfl⟩ := h
    exact ⟨-c, -h, (valueGroup ℓ).neg_mem hh, by push_cast; ring⟩

/-- Example 19.2.8: `1 ∉ pG`. Every element of `G` is `n/d` with `d` prime to `p`. -/
theorem natCast_mul_ne_one {h : ℝ} (hh : h ∈ valueGroup ℓ) : (p : ℝ) * h ≠ 1 := by
  have key : ∃ d : ℕ, ¬ p ∣ d ∧ ∃ n : ℤ, d * h = n := by
    induction hh using AddSubgroup.closure_induction with
    | mem _ hx =>
      obtain ⟨m, rfl⟩ := hx
      exact ⟨ℓ m, hpℓ m, 1, by
        rw [Int.cast_one, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hprime m).ne_zero)]⟩
    | zero => exact ⟨1, hp.out.not_dvd_one, 0, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨d₁, hd₁, n₁, hn₁⟩ := h₁
      obtain ⟨d₂, hd₂, n₂, hn₂⟩ := h₂
      refine ⟨d₁ * d₂, fun h => (hp.out.dvd_mul.1 h).elim hd₁ hd₂, d₂ * n₁ + d₁ * n₂, ?_⟩
      push_cast
      rw [← hn₁, ← hn₂]
      ring
    | neg _ _ h =>
      obtain ⟨d, hd, n, hn⟩ := h
      exact ⟨d, hd, -n, by push_cast; rw [← hn]; ring⟩
  obtain ⟨d, hd, n, hn⟩ := key
  intro h1
  refine hd (Int.natCast_dvd_natCast.1 ⟨n, ?_⟩)
  have : (d : ℝ) = p * n := by
    rw [← hn]
    linear_combination -(d : ℝ) * h1
  exact_mod_cast this

/-- Example 19.2.8: a group `Γ` with an embedding `f : Γ → ℝ` onto `G` has `dim_{𝔽_p} Γ/pΓ = 1`, with basis the class of `f⁻¹(1)`. -/
theorem finrank_modN_eq_one {A : Type*} [AddCommGroup A] (f : A →+ ℝ)
    (hf : Function.Injective f) (hr : ∀ r, r ∈ valueGroup ℓ ↔ ∃ a, f a = r) :
    Module.finrank (ZMod p) (ModN A p) = 1 := by
  obtain ⟨a₁, ha₁⟩ := (hr 1).1 (one_mem_valueGroup hprime)
  have hne : ModN.mkQ p a₁ ≠ 0 := by
    intro h
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    have := congrArg f hb
    rw [LinearMap.lsmul_apply, map_zsmul, ha₁, zsmul_eq_mul, Int.cast_natCast] at this
    exact natCast_mul_ne_one hprime hpℓ ((hr _).2 ⟨b, rfl⟩) this
  have hspan : Submodule.span (ZMod p) {ModN.mkQ p a₁} = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨c, h, hh, hc⟩ := exists_int_add_mul_mem hprime hpℓ ((hr _).2 ⟨a, rfl⟩)
    obtain ⟨b, rfl⟩ := (hr h).1 hh
    have hab : a = c • a₁ + (p : ℤ) • b := hf (by
      rw [map_add, map_zsmul, map_zsmul, ha₁, hc, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring)
    have hb : ModN.mkQ p ((p : ℤ) • b) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨b, by simp⟩
    change ModN.mkQ p a ∈ _
    rw [hab, map_add, hb, add_zero, map_zsmul]
    exact zsmul_mem (Submodule.mem_span_singleton_self _) c
  rw [← finrank_top, ← hspan, finrank_span_singleton hne]

end ModP

section Valuation

variable {κ : Type*} [Field κ] {k : Type*} [Field k] [Algebra k κ] {ℓ : ℕ → ℕ}
  (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)

variable (κ k) in
/-- The valuation `v` of the corank one point of Example 19.2.8: the absolute value `|·|` of `Ω` restricted to `K = k(x)(y)`. -/
noncomputable def pointValuation : Valuation (RatFunc (RatFunc k)) ℝ≥0 :=
  (absVal (κ := κ)).comap (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
    fun _ hP => eval₂_ne_zero hℓ hprime hP)

/-- For `g ≠ 0`, `-log v(g)` is the order of `g` in `Ω`. -/
theorem neg_log_valuation {g : RatFunc (RatFunc k)} (hg : g ≠ 0) :
    -Real.log (pointValuation κ k hℓ hprime g) =
      (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
        (fun _ hP => eval₂_ne_zero hℓ hprime hP) g).order := by
  rw [pointValuation, Valuation.comap_apply, absVal_of_ne_zero ((_root_.map_ne_zero _).2 hg),
    Real.coe_toNNReal _ (Real.exp_pos _).le, Real.log_exp, neg_neg]

variable [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP k p] (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 19.2.8, `e'(v) = 1`: the value group `Γ_v ≅ G` has `dim_{𝔽_p} Γ_v/pΓ_v = 1`. The map `γ ↦ -log γ` embeds `Γ_v` in `ℝ` with image `G` (`Singularity.CorankOne.values_eq`). -/
theorem frobeniusValueNumber_eq_one :
    frobeniusValueNumber p (pointValuation κ k hℓ hprime).valuationSubring = 1 := by
  set v := pointValuation κ k hℓ hprime
  obtain ⟨e⟩ := Monomialization.nonempty_mulEquiv_valueGroup_valuationSubring v
  have hpos : ∀ u : (v : RatFunc (RatFunc k) →*₀ ℝ≥0).valueGroup, (0 : ℝ) < ((u : ℝ≥0ˣ) : ℝ≥0) :=
    fun u => NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero _))
  let f : Additive v.valuationSubring.ValueGroupˣ →+ ℝ :=
    { toFun := fun a => -Real.log ((e a.toMul : ℝ≥0ˣ) : ℝ≥0)
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [toMul_add, map_mul, Subgroup.coe_mul, Units.val_mul, NNReal.coe_mul]
        rw [Real.log_mul (hpos _).ne' (hpos _).ne', neg_add] }
  have hval : ∀ u : (v : RatFunc (RatFunc k) →*₀ ℝ≥0).valueGroup,
      ∃ g ≠ 0, v g = ((u : ℝ≥0ˣ) : ℝ≥0) := by
    intro u
    obtain ⟨⟨g, hg⟩, h0⟩ := (MonoidWithZeroHom.valueGroup_eq_range
      (v : RatFunc (RatFunc k) →*₀ ℝ≥0)).subset ⟨u, u.2, rfl⟩
    exact ⟨g, fun h => h0 (by rw [← hg, h]; exact map_zero _), hg⟩
  refine finrank_modN_eq_one hprime
    (fun m h => hchar m ((CharP.cast_eq_zero_iff k p (ℓ m)).2 h)) f ?_ fun r => ?_
  · intro a b h
    exact e.injective (Subtype.ext (Units.ext (NNReal.coe_injective
      (Real.log_injOn_pos (hpos _) (hpos _) (neg_inj.1 h)))))
  · rw [← values_eq (κ := κ) hℓ hprime hchar]
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨u, hu, hgu⟩ := (MonoidWithZeroHom.valueGroup_eq_range
        (v : RatFunc (RatFunc k) →*₀ ℝ≥0)).superset
        ⟨⟨g, rfl⟩, (v.ne_zero_iff.2 hg : _)⟩
      refine ⟨Additive.ofMul (e.symm ⟨u, hu⟩), ?_⟩
      change -Real.log (((e (e.symm ⟨u, hu⟩)) : ℝ≥0ˣ) : ℝ≥0) = _
      rw [e.apply_symm_apply, ← neg_log_valuation hℓ hprime hg]
      exact congrArg (fun z : ℝ≥0 => -Real.log z) hgu
    · rintro ⟨a, rfl⟩
      obtain ⟨g, hg, hgu⟩ := hval (e a.toMul)
      exact ⟨g, hg, by rw [← neg_log_valuation hℓ hprime hg]; exact congrArg (fun z : ℝ≥0 => -Real.log z) hgu⟩

end Valuation

end CorankOne

end Singularity
