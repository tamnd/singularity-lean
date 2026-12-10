/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnModel
import Singularity.Flows.CorankOneInvariants
import Singularity.Flows.FrobeniusExtension
import Singularity.Monomialization.Valuation.AbhyankarLocal
import Singularity.Scheme.Dimension

/-!
# The Frobenius number and defect of the corank one point

This file proves `e'(v) = 1`, `δ(v) = 1`, `[K : K^p] = p^{2 + pdeg k}` and `d(K / K^p) = p` of Example 19.2.8 of Volume 10 for the corank one point of `Singularity.Flows.CorankOne`.

Let `k` have characteristic `p`, let `ℓ_0 < ℓ_1 < ⋯` be primes different from `p`, and let `G = ∑_m (1/ℓ_m)ℤ`. The value group of the corank one point `v` of `K = k(x)(y)` is `G` (`Singularity.CorankOne.values_eq`). The number `e'(v)` is the dimension of `G/pG` over `𝔽_p`. Write `1 = a ℓ_m + b p`. Then `1/ℓ_m = a + p (b/ℓ_m)`, so every element of `G` is an integer modulo `pG`, and `G/pG` is spanned by the class of `1`. Every element of `G` is `n/d` with `d` prime to `p`, so `1 ∉ pG`, and the class of `1` is not zero. Hence `e'(v) = 1`.

An element of `K` of valuation at most `1` has residue in `k`, since its leading coefficient lies in `k` (`Singularity.CorankOne.leadingCoeff_ev_mem`). So the residue field `κ_v` is `k`, and `pdeg κ_v = pdeg k`. Since `trdeg_k K = 2`, the Frobenius defect is `δ(v) = 2 + pdeg k - 1 - pdeg k = 1`. For `k` F-finite, `K` is essentially of finite type over `k`, so `pdeg K = 2 + pdeg k` by Theorem 3.2.4(c), and Proposition 19.2.4(b) (`Singularity.defect_frobenius`) gives the defect `p^{δ(v)} = p` of `K / K^p`.

## Main definitions

* `Singularity.CorankOne.pointValuation`: the valuation `|·|` of `Ω` restricted to `K`.
* `Singularity.CorankOne.constHom`: the constants `k` in the valuation ring `V` of `v`.

## Main results

* `Singularity.CorankOne.exists_int_add_mul_mem`: every element of `G` is an integer plus an element of `pG`.
* `Singularity.CorankOne.natCast_mul_ne_one`: `1 ∉ pG`.
* `Singularity.CorankOne.finrank_modN_eq_one`: a group embedded in `ℝ` with image `G` has `dim_{𝔽_p} Γ/pΓ = 1`.
* `Singularity.CorankOne.exists_addMonoidHom_valueGroup`: Example 19.2.8, the value group `Γ_v` embeds in `ℝ` with image `G`.
* `Singularity.CorankOne.frobeniusValueNumber_eq_one`: Example 19.2.8, `e'(v) = 1`.
* `Singularity.CorankOne.bijective_residue_constHom`: the residue field of `v` is `k`.
* `Singularity.CorankOne.pDegree_residueField`: `pdeg κ_v = pdeg k`.
* `Singularity.CorankOne.trdeg_ratFunc_ratFunc`: `trdeg_k k(x)(y) = 2`.
* `Singularity.CorankOne.frobeniusDefect_eq_one`: Example 19.2.8, `δ(v) = 1`.
* `Singularity.CorankOne.essFiniteType_ratFunc_ratFunc`: `k(x)(y)` is essentially of finite type over `k`.
* `Singularity.CorankOne.finrank_frobenius_fieldRange_eq`: Example 19.2.8, `[K : K^p] = p^{2 + pdeg k}`.
* `Singularity.CorankOne.defect_frobenius_eq`: Example 19.2.8, `d(K / K^p) = p`.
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

variable [IsAlgClosed κ] (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 19.2.8, `Γ_v ≅ G`: the map `γ ↦ -log γ` embeds the value group `Γ_v` in `ℝ` with image `G` (`Singularity.CorankOne.values_eq`). -/
theorem exists_addMonoidHom_valueGroup :
    ∃ f : Additive (pointValuation κ k hℓ hprime).valuationSubring.ValueGroupˣ →+ ℝ,
      Function.Injective f ∧ ∀ r, r ∈ valueGroup ℓ ↔ ∃ a, f a = r := by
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
  refine ⟨f, fun a b h => ?_, fun r => ?_⟩
  · exact e.injective (Subtype.ext (Units.ext (NNReal.coe_injective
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

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Example 19.2.8, `e'(v) = 1`: the value group `Γ_v ≅ G` has `dim_{𝔽_p} Γ_v/pΓ_v = 1`. The map `γ ↦ -log γ` embeds `Γ_v` in `ℝ` with image `G` (`Singularity.CorankOne.exists_addMonoidHom_valueGroup`). -/
theorem frobeniusValueNumber_eq_one :
    frobeniusValueNumber p (pointValuation κ k hℓ hprime).valuationSubring = 1 := by
  obtain ⟨f, hf, hr⟩ := exists_addMonoidHom_valueGroup (κ := κ) hℓ hprime hchar
  exact finrank_modN_eq_one hprime
    (fun m h => hchar m ((CharP.cast_eq_zero_iff k p (ℓ m)).2 h)) f hf hr

end Valuation

section Defect

variable {κ : Type*} [Field κ] {k : Type*} [Field k] [Algebra k κ] {ℓ : ℕ → ℕ}
  (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)

/-- A constant `a ∈ k` of `K` is the constant series `a` of `Ω`. -/
theorem ev_const (a : k) :
    RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP)
      (algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) a)) = HahnSeries.C (algebraMap k κ a) := by
  rw [RatFuncTranslation.ev_algebraMap_self, embed_algebraMap, HahnSeries.C_apply]

variable (κ k) in
/-- The constants `k → V` of the valuation ring `V` of `v`. -/
noncomputable def constHom : k →+* (pointValuation κ k hℓ hprime).valuationSubring :=
  ((algebraMap (RatFunc k) (RatFunc (RatFunc k))).comp (algebraMap k (RatFunc k))).codRestrict
    _ fun a => (congrArg absVal (ev_const hℓ hprime a)).trans_le (absVal_C_le_one _)

/-- Example 19.2.8, `κ_v ⊆ k`: an element `g` of `K` with `v(g) ≤ 1` has residue in `k`. -/
theorem residue_ev_mem {g : RatFunc (RatFunc k)} (hg : pointValuation κ k hℓ hprime g ≤ 1) :
    residue (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP) g) ∈ (algebraMap k κ).fieldRange := by
  set f := RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
    (fun _ hP => eval₂_ne_zero hℓ hprime hP) g
  rcases hg.lt_or_eq with h | h
  · rw [(residue_eq_zero_iff (f := f) hg).2 h]
    exact Subfield.zero_mem _
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact zero_ne_one h
  have hf0 : f ≠ 0 := (_root_.map_ne_zero _).2 hg0
  have hord : f.order = 0 := by
    have h1 : absVal f = absVal (1 : HahnSeries ℝ κ) := by rw [map_one]; exact h
    rw [absVal_eq_iff, ← order_eq_orderTop_of_ne_zero hf0, orderTop_one] at h1
    exact_mod_cast h1
  have h2 : f.leadingCoeff ∈ (algebraMap k κ).fieldRange := leadingCoeff_ev_mem (κ := κ) hℓ hprime hg0
  rw [leadingCoeff_eq, hord] at h2
  exact h2

/-- Example 19.2.8, `κ_v = k`: the constants map `k` onto the residue field of `v`. -/
theorem bijective_residue_constHom :
    Function.Bijective ((IsLocalRing.residue _).comp (constHom κ k hℓ hprime)) := by
  refine ⟨RingHom.injective _, fun r => ?_⟩
  obtain ⟨g, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨a, ha⟩ := residue_ev_mem hℓ hprime g.2
  refine ⟨a, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one]
  change absVal (RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
      (fun _ hP => eval₂_ne_zero hℓ hprime hP)
      (algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) a) - (g : RatFunc (RatFunc k)))) < 1
  rw [map_sub, ev_const hℓ hprime]
  have hle : absVal (HahnSeries.C (algebraMap k κ a) - RatFuncTranslation.ev (embed (k := k) κ)
      (tail κ (expo_strictMono hℓ hprime) 0) (fun _ hP => eval₂_ne_zero hℓ hprime hP) g) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le (absVal_C_le_one _) g.2)
  refine (residue_eq_zero_iff hle).1 ?_
  show (HahnSeries.C (algebraMap k κ a) - _).coeff 0 = 0
  rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same, ha]
  exact sub_self _

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- Example 19.2.8: `pdeg κ_v = pdeg k`, since the residue field of `v` is `k`. -/
theorem pDegree_residueField :
    pDegree (IsLocalRing.ResidueField (pointValuation κ k hℓ hprime).valuationSubring) p =
      pDegree k p := by
  let := ((IsLocalRing.residue _).comp (constHom κ k hℓ hprime)).toAlgebra
  have hb := bijective_residue_constHom (κ := κ) (k := k) hℓ hprime
  have : CharP (IsLocalRing.ResidueField (pointValuation κ k hℓ hprime).valuationSubring) p :=
    charP_of_injective_algebraMap hb.1 p
  have : FiniteDimensional k
      (IsLocalRing.ResidueField (pointValuation κ k hℓ hprime).valuationSubring) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (Algebra.linearMap k _) hb)
  exact pDegree_eq_of_finite

variable (k) in
/-- `trdeg_k k(x)(y) = 2`. -/
theorem trdeg_ratFunc_ratFunc : Algebra.trdeg k (RatFunc (RatFunc k)) = 2 := by
  have : FaithfulSMul k (RatFunc k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k _).injective
  have : FaithfulSMul (RatFunc k) (RatFunc (RatFunc k)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (RatFunc k) (RatFunc (RatFunc k))).injective
  rw [← trdeg_add_eq k (RatFunc k) (A := RatFunc (RatFunc k)),
    trdeg_eq_of_isFractionRing k k[X] (RatFunc k),
    trdeg_eq_of_isFractionRing (RatFunc k) (RatFunc k)[X] (RatFunc (RatFunc k)),
    Polynomial.trdeg_of_isDomain, Polynomial.trdeg_of_isDomain, one_add_one_eq_two]

variable (k) in
/-- `k(x)(y)` is essentially of finite type over `k`: `k(x)` is a localization of `k[x]`, and `k(x)(y)` is a localization of `k(x)[y]`. -/
theorem essFiniteType_ratFunc_ratFunc : Algebra.EssFiniteType k (RatFunc (RatFunc k)) := by
  have : Algebra.EssFiniteType k[X] (RatFunc k) :=
    .of_isLocalization (RatFunc k) (nonZeroDivisors k[X])
  have : Algebra.EssFiniteType (RatFunc k)[X] (RatFunc (RatFunc k)) :=
    .of_isLocalization (RatFunc (RatFunc k)) (nonZeroDivisors (RatFunc k)[X])
  have : Algebra.EssFiniteType k (RatFunc k) := .comp k k[X] (RatFunc k)
  have : Algebra.EssFiniteType (RatFunc k) (RatFunc (RatFunc k)) :=
    .comp (RatFunc k) (RatFunc k)[X] (RatFunc (RatFunc k))
  exact .comp k (RatFunc k) (RatFunc (RatFunc k))

omit [Fact p.Prime] in
/-- `k(x)(y)` has characteristic `p`. -/
instance charP_ratFunc_ratFunc : CharP (RatFunc (RatFunc k)) p :=
  charP_of_injective_algebraMap (algebraMap k (RatFunc (RatFunc k))).injective p

/-- Example 19.2.8, `[K : K^p] = p^{2 + pdeg k}` for `k` F-finite: `pdeg K = trdeg_k K + pdeg k` by Theorem 3.2.4(c). -/
theorem finrank_frobenius_fieldRange_eq (hk : IsFFiniteField k p) :
    Module.finrank (frobenius (RatFunc (RatFunc k)) p).fieldRange (RatFunc (RatFunc k)) =
      p ^ (2 + (pDegree k p).toNat) := by
  have := essFiniteType_ratFunc_ratFunc k
  obtain ⟨d, hd⟩ : ∃ d : ℕ, pDegree k p = d :=
    ⟨_, (ENat.natCast_toNat (pDegree_lt_top_iff.2 hk).ne).symm⟩
  rw [finrank_frobenius_fieldRange p (isFFiniteField_of_essFiniteType hk), pDegree_eq_trdeg_add hk,
    trdeg_ratFunc_ratFunc, hd, Cardinal.toNat_ofNat, ENat.toNat_natCast]
  rfl

variable [IsAlgClosed κ] (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 19.2.8, `δ(v) = 1`: `δ(v) = trdeg_k K + pdeg k - e'(v) - pdeg κ_v = 2 + pdeg k - 1 - pdeg k`. -/
theorem frobeniusDefect_eq_one :
    frobeniusDefect p k (pointValuation κ k hℓ hprime).valuationSubring = 1 := by
  rw [frobeniusDefect, frobeniusValueNumber_eq_one (κ := κ) hℓ hprime hchar,
    trdeg_ratFunc_ratFunc, pDegree_residueField (κ := κ) (k := k) hℓ hprime, Cardinal.toNat_ofNat]
  push_cast
  ring

/-- Example 19.2.8, the defect of `K / K^p` for `k` F-finite: `d(K / K^p) = p^{δ(v)} = p` (Proposition 19.2.4(b)). Here `[K : K^p] = p^{2 + pdeg k}`, the value group gives `e = p` and the residue field `κ_v = k` gives `f = p^{pdeg k}`. -/
theorem defect_frobenius_eq (hk : IsFFiniteField k p) :
    Monomialization.defect (frobenius (RatFunc (RatFunc k)) p).fieldRange
      (pointValuation κ k hℓ hprime).valuationSubring = p := by
  have := essFiniteType_ratFunc_ratFunc k
  let := ((IsLocalRing.residue _).comp (constHom κ k hℓ hprime)).toAlgebra
  have : CharP (IsLocalRing.ResidueField (pointValuation κ k hℓ hprime).valuationSubring) p :=
    charP_of_injective_algebraMap (bijective_residue_constHom (κ := κ) (k := k) hℓ hprime).1 p
  have hκ : IsFFiniteField
      (IsLocalRing.ResidueField (pointValuation κ k hℓ hprime).valuationSubring) p := by
    rw [← pDegree_lt_top_iff, pDegree_residueField (κ := κ) (k := k) hℓ hprime]
    exact pDegree_lt_top_iff.2 hk
  have : Module.Finite (ZMod p)
      (ModN (Additive (pointValuation κ k hℓ hprime).valuationSubring.ValueGroupˣ) p) :=
    Module.finite_of_finrank_pos (by
      change 0 < frobeniusValueNumber p _
      rw [frobeniusValueNumber_eq_one (κ := κ) hℓ hprime hchar]
      exact one_pos)
  rw [defect_frobenius p hk _ hκ, frobeniusDefect_eq_one hℓ hprime hchar, zpow_one]

end Defect

end CorankOne

end Singularity
