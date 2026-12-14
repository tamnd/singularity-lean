/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.IsometricEmbedding
import Singularity.Flows.ArcPoint
import Singularity.Flows.CorankOneFrobenius
import Singularity.Monomialization.Main.FFinite

/-!
# The corank one point is thick

This file proves Example 18.4.8 of Volume 10: over an F-finite field `k` of characteristic `p`, the corank one point `v` of `K = k(x)(y)` of Example 18.3.9 is absolutely thick, and it is not an Abhyankar valuation.

Let `B_k` be a `p`-basis of `k`. Then `B = B_k ∪ {x, y}` is a `p`-basis of `K` (`Singularity.CorankOne.isPBasis_pointBasis`), with dual derivations `∂_b` for `b ∈ B_k`, `∂_x` and `∂_y`. By Proposition 18.4.4 (`Singularity.Monomialization.isAbsolutelyThick_tfae`) it is enough to bound each of them. The point `y ↦ ∑_m x^{q_m}` embeds `K` into the Hahn field `k((x^ℝ))` (`Singularity.CorankOne.pointEmbed`), and `v` is the absolute value of this field restricted to `K` (`Singularity.CorankOne.pointValuation_apply`).

* `∂_y` is the first coefficient of the translation along `y`, so `|∂_y g| ≤ |x|⁻¹ |g|` by Step 3 of Example 18.3.9 (`Singularity.CorankOne.pointValuation_pBasisPartial_y_le`).
* For `b ∈ B_k`, the derivation `∂_b` of `k` acts on the coefficients of a Hahn series (`Singularity.CorankOne.coeffwise`). This is a derivation of the Hahn field that agrees with `∂_b` on `B`, so it extends `∂_b` by the uniqueness in Theorem 3.3.4(a) (`Singularity.CorankOne.addMonoidHom_eq_of_leibniz`). It does not enlarge supports, so `|∂_b g| ≤ |g|`.
* The Euler operator `E(∑_r a_r x^r) = ∑_r \bar r a_r x^r` is defined on the series with exponents in `ℤ_(p)` (`Singularity.CorankOne.euler`), which contain `K`. It is a derivation there, it does not enlarge supports, and it agrees with `x ∂_x + E(y) ∂_y` on `B`. So `|x| |∂_x g| ≤ max(|g|, |E(y)| |∂_y g|)`, which bounds `∂_x`. With `|x| = e^{-1}` and `|E(y)| ≤ |y| = e^{-q_0}`, this is `|∂_x g| ≤ e^{1 + 1/ℓ_0} |g|`, the book's constant `e^{1 + 1/ℓ_1}` (the sequence starts at `ℓ_0` here).

The point `v` is not Abhyankar. Its value group embeds in `ℝ` with image `G = ∑_m (1/ℓ_m)ℤ ⊆ ℚ` (`Singularity.CorankOne.exists_addMonoidHom_valueGroup`), so `rr(v) = 1`, and its residue field is `k`, so `s(v) = 0`. Since `trdeg_k K = 2`, `cork(v) = 1`.

## Main definitions

* `Singularity.CorankOne.coeffwise`: an additive map applied to each coefficient of a Hahn series.
* `Singularity.CorankOne.unitDenom`: the group `ℤ_(p) ⊆ ℚ` of fractions whose denominator is nonzero in `k`.
* `Singularity.CorankOne.euler`: the Euler operator `∑_r a_r x^r ↦ ∑_r \bar r a_r x^r`.
* `Singularity.CorankOne.pointEmbed`: the embedding of `K` in `k((x^ℝ))` given by the corank one point.
* `Singularity.CorankOne.pointBasis`: the `p`-basis `B_k ∪ {x, y}` of `K`.
* `Singularity.CorankOne.pointZariskiRiemann`: the point `v` of the Zariski-Riemann space `ZR(K/k)`.

## Main results

* `Singularity.CorankOne.addMonoidHom_eq_of_leibniz`: two additive maps with the Leibniz rule along a ring map that agree on a finite `p`-basis are equal (Theorem 3.3.4(a)).
* `Singularity.CorankOne.coeffwise_mul`: a coefficientwise map with the Leibniz rule is a derivation.
* `Singularity.CorankOne.pointValuation_apply`: `v(g)` is the absolute value of the image of `g` in `k((x^ℝ))`.
* `Singularity.CorankOne.pointValuation_pBasisPartial_y_le`: Example 18.4.8, `|∂_y g| ≤ |x|⁻¹ |g|`.
* `Singularity.CorankOne.pointValuation_pBasisPartial_const_le`: Example 18.4.8, `|∂_b g| ≤ |g|` for `b ∈ B_k`.
* `Singularity.CorankOne.pointValuation_pBasisPartial_x_le`: Example 18.4.8, `∂_x` is bounded.
* `Singularity.CorankOne.pointValuation_pBasisPartial_x_le_exp`: Example 18.4.8, `|∂_x g| ≤ e^{1 + 1/ℓ_0} |g|`.
* `Singularity.CorankOne.isAbsolutelyThick_pointValuation`: Example 18.4.8, the corank one point is absolutely thick over every F-finite field `k`.
* `Singularity.CorankOne.rank_int_le_one_of_injective`: a group embedded in `ℝ` with values in `ℚ` has rank at most `1` over `ℤ`.
* `Singularity.CorankOne.valuationRationalRank_pointValuation`: Example 18.3.9, `rr(v) = 1`.
* `Singularity.CorankOne.valuationResidueTrdeg_pointZariskiRiemann`: Example 18.3.9, `s(v) = 0`.
* `Singularity.CorankOne.valuationCorank_pointZariskiRiemann`: Example 18.3.9, `cork(v) = 1`.
* `Singularity.CorankOne.not_isAbhyankarValuation_pointZariskiRiemann`: Example 18.4.8, the corank one point is not an Abhyankar valuation (Definition 4.3.1).
-/

open Polynomial HahnSeries NNReal Singularity.Algebra

universe u

namespace Singularity

section PBasis

variable {K : Type*} [Field K] {k : Type*} [Field k] [Algebra k K] {p : ℕ} [CharP K p] [NeZero p]
  {B : Finset K} (hB : IsPBasis k p B)

open Classical in
/-- The dual derivation `∂_b` of a `p`-basis `B` on an element `c ∈ B`. -/
theorem pBasisPartial_apply_mem {b c : K} (hb : b ∈ B) (hc : c ∈ B) :
    pBasisPartial hB ⟨b, hb⟩ c = if c = b then 1 else 0 := by
  by_cases h : c = b
  · subst h
    rw [ite_eq_left rfl]
    exact pBasisPartial_apply_self hB ⟨c, hb⟩
  · rw [ite_eq_right h]
    exact pBasisPartial_apply_of_ne hB (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) fun h' =>
      h (congrArg Subtype.val h')

end PBasis

namespace CorankOne

open Charts

/-- Theorem 3.3.4(a): two additive maps `F₁, F₂ : K → M` with the Leibniz rule along a ring map `φ : K → M` that agree on a finite `p`-basis `B` of `K` are equal. They are derivations of `K` into the `K`-module `M`. -/
theorem addMonoidHom_eq_of_leibniz {K M : Type*} [Field K] [CommRing M] {p : ℕ} [Fact p.Prime]
    [CharP K p]
    [CharP M p] [Algebra (ZMod p) K] (φ : K →+* M) {B : Finset K} (hB : IsPBasis (ZMod p) p B)
    {F₁ F₂ : K →+ M} (h₁ : ∀ a b, F₁ (a * b) = φ a * F₁ b + φ b * F₁ a)
    (h₂ : ∀ a b, F₂ (a * b) = φ a * F₂ b + φ b * F₂ a) (h : ∀ b ∈ B, F₁ b = F₂ b) : F₁ = F₂ := by
  let _ : Module (ZMod p) M := (ZMod.algebra M p).toModule
  let _ : Algebra K M := φ.toAlgebra
  let D₁ : Derivation (ZMod p) K M := Derivation.mk' (F₁.toZModLinearMap p) h₁
  let D₂ : Derivation (ZMod p) K M := Derivation.mk' (F₂.toZModLinearMap p) h₂
  have hD : D₁ = D₂ := derivation_ext_pBasis hB h
  ext x
  exact congrArg (fun D : Derivation (ZMod p) K M => D x) hD

/-- A derivation of `K` satisfies the Leibniz rule along the identity. -/
theorem derivation_leibniz {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (D : Derivation R K K) (a b : K) :
    (D : K →ₗ[R] K).toAddMonoidHom (a * b) =
      RingHom.id K a * (D : K →ₗ[R] K).toAddMonoidHom b +
        RingHom.id K b * (D : K →ₗ[R] K).toAddMonoidHom a := by
  show D (a * b) = a * D b + b * D a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

section Coeffwise

variable {R : Type*} [CommRing R]

/-- The additive map `∑_r a_r x^r ↦ ∑_r φ_r(a_r) x^r` of `R((x^ℝ))`, for additive maps `φ_r` of `R`. -/
noncomputable def coeffwise (φ : ℝ → R →+ R) : HahnSeries ℝ R →+ HahnSeries ℝ R where
  toFun f :=
    { coeff := fun r => φ r (f.coeff r)
      isPWO_support' := f.isPWO_support.mono fun r hr => by
        rw [Function.mem_support] at hr
        rw [mem_support]
        intro h0
        rw [h0, map_zero] at hr
        exact hr rfl }
  map_zero' := by
    ext r
    exact map_zero (φ r)
  map_add' f g := by
    ext r
    exact map_add (φ r) (f.coeff r) (g.coeff r)

theorem coeff_coeffwise (φ : ℝ → R →+ R) (f : HahnSeries ℝ R) (r : ℝ) :
    (coeffwise φ f).coeff r = φ r (f.coeff r) :=
  rfl

theorem coeffwise_single (φ : ℝ → R →+ R) (r : ℝ) (a : R) :
    coeffwise φ (single r a) = single r (φ r a) := by
  ext s
  rw [coeff_coeffwise]
  by_cases h : s = r
  · subst h
    rw [coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero]

/-- A coefficientwise map does not enlarge supports. -/
theorem support_coeffwise_subset (φ : ℝ → R →+ R) (f : HahnSeries ℝ R) :
    (coeffwise φ f).support ⊆ f.support := fun r hr => by
  rw [mem_support] at hr ⊢
  intro h0
  rw [coeff_coeffwise, h0, map_zero] at hr
  exact hr rfl

/-- A coefficientwise map does not increase the absolute value. -/
theorem absVal_coeffwise_le {k : Type*} [Field k] (φ : ℝ → k →+ k) (f : HahnSeries ℝ k) :
    absVal (coeffwise φ f) ≤ absVal f :=
  absVal_le_iff.2 (le_orderTop_iff_forall.2 fun j hj => by
    rw [coeff_coeffwise, coeff_eq_zero_of_lt_orderTop hj, map_zero])

/-- Example 18.4.8: a coefficientwise map with the Leibniz rule `φ_{i+j}(ab) = φ_i(a) b + a φ_j(b)` on exponents in `G` is a derivation on the series with exponents in `G`. The coefficient of `x^r` in a product is a finite sum over `i + j = r`. -/
theorem coeffwise_mul {φ : ℝ → R →+ R} {G : Set ℝ}
    (hφ : ∀ i ∈ G, ∀ j ∈ G, ∀ a b, φ (i + j) (a * b) = φ i a * b + a * φ j b)
    {f g : HahnSeries ℝ R} (hf : f.support ⊆ G) (hg : g.support ⊆ G) :
    coeffwise φ (f * g) = coeffwise φ f * g + f * coeffwise φ g := by
  ext r
  rw [HahnSeries.coeff_add, coeff_coeffwise, coeff_mul_left' f.isPWO_support (support_coeffwise_subset φ f),
    coeff_mul_right' g.isPWO_support (support_coeffwise_subset φ g), ← Finset.sum_add_distrib,
    HahnSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  obtain ⟨hi, hj, hr⟩ := Finset.mem_antidiagonal.1 hij
  rw [← hr, coeff_coeffwise, coeff_coeffwise]
  exact hφ _ (hf hi) _ (hg hj) _ _

/-- A derivation `δ` of `R` applied to the coefficients is a derivation of `R((x^ℝ))`. -/
theorem coeffwise_mul_of_leibniz (δ : R →+ R) (hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (f g : HahnSeries ℝ R) :
    coeffwise (fun _ => δ) (f * g) = coeffwise (fun _ => δ) f * g + f * coeffwise (fun _ => δ) g :=
  coeffwise_mul (G := Set.univ) (fun _ _ _ _ a b => hδ a b) (Set.subset_univ _)
    (Set.subset_univ _)

end Coeffwise

section Support

variable {k : Type*} [Field k]

/-- A series `f` of `k((x^ℝ))` with exponents in `G`, as a series with exponents in `G`. -/
def restrictSupport (G : AddSubgroup ℝ) (f : HahnSeries ℝ k) : HahnSeries G k where
  coeff r := f.coeff r
  isPWO_support' := Set.partiallyWellOrderedOn_iff_exists_lt.2 fun s hs =>
    f.isPWO_support.exists_lt (f := fun n => (s n : ℝ)) fun n => hs n

/-- The embedding `k((x^G)) → k((x^ℝ))`. -/
noncomputable def subgroupEmbed (G : AddSubgroup ℝ) : HahnSeries G k →+* HahnSeries ℝ k :=
  embDomainRingHom G.subtype Subtype.val_injective fun _ _ => Iff.rfl

theorem subgroupEmbed_restrictSupport {G : AddSubgroup ℝ} {f : HahnSeries ℝ k}
    (hf : f.support ⊆ G) : subgroupEmbed G (restrictSupport G f) = f := by
  ext r
  by_cases hr : r ∈ G
  · exact embDomain_coeff (f := ⟨⟨G.subtype, Subtype.val_injective⟩, Iff.rfl⟩)
      (x := restrictSupport G f) (a := ⟨r, hr⟩)
  · have h1 : r ∉ (subgroupEmbed G (restrictSupport G f)).support := fun h => by
      obtain ⟨s, -, rfl⟩ := support_embDomain_subset h
      exact hr s.2
    have h2 : r ∉ f.support := fun h => hr (hf h)
    rw [mem_support, not_not] at h1 h2
    rw [h1, h2]

variable (k) in
/-- The series of `k((x^ℝ))` with exponents in a subgroup `G` form a subfield. -/
def supportSubfield (G : AddSubgroup ℝ) : Subfield (HahnSeries ℝ k) where
  carrier := {f | f.support ⊆ G}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, HahnSeries.support_zero]
    exact Set.empty_subset _
  one_mem' := by
    rw [Set.mem_ofPred_eq, support_one, Set.singleton_subset_iff]
    exact G.zero_mem
  add_mem' := fun {f g} hf hg => (support_add_subset f g).trans (Set.union_subset hf hg)
  neg_mem' := fun {f} hf => by
    rw [Set.mem_ofPred_eq, HahnSeries.support_neg]
    exact hf
  mul_mem' := fun {f g} hf hg r hr => by
    obtain ⟨s, hs, t, ht, rfl⟩ := support_mul_subset hr
    exact G.add_mem (hf hs) (hg ht)
  inv_mem' := fun f hf r hr => by
    rw [Set.mem_ofPred_eq] at hf
    rw [← subgroupEmbed_restrictSupport hf, ← map_inv₀] at hr
    obtain ⟨s, -, rfl⟩ := support_embDomain_subset hr
    exact s.2

end Support

section Euler

variable (k : Type*) [Field k]

/-- The group `ℤ_(p) ⊆ ℚ ⊆ ℝ` of fractions `a/b` with `b` nonzero in `k`. -/
def unitDenom : AddSubgroup ℝ where
  carrier := {r | ∃ (a : ℤ) (b : ℕ), (b : k) ≠ 0 ∧ r = a / b}
  zero_mem' := ⟨0, 1, by rw [Nat.cast_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hb (by rw [h, Nat.cast_zero])
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hd (by rw [h, Nat.cast_zero])
    refine ⟨a * d + c * b, b * d, by rw [Nat.cast_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [div_add_div _ _ hb' hd']
    push_cast
    ring
  neg_mem' := by
    rintro _ ⟨a, b, hb, rfl⟩
    exact ⟨-a, b, hb, by push_cast; ring⟩

variable {k}

/-- The reduction `ℤ_(p) → k` is well defined. -/
theorem intCast_div_eq_of_eq {a a' : ℤ} {b b' : ℕ} (hb : (b : k) ≠ 0) (hb' : (b' : k) ≠ 0)
    (h : (a : ℝ) / b = a' / b') : (a : k) / b = a' / b' := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hb (by rw [h, Nat.cast_zero])
  have hb'R : (b' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hb' (by rw [h, Nat.cast_zero])
  rw [div_eq_div_iff hbR hb'R] at h
  have hZ : a * b' = a' * b := by exact_mod_cast h
  rw [div_eq_div_iff hb hb']
  have := congrArg (Int.cast : ℤ → k) hZ
  push_cast at this
  exact this

open Classical in
variable (k) in
/-- The weight `\bar r ∈ k` of the Euler operator: the reduction of `r ∈ ℤ_(p)`, and `0` off `ℤ_(p)`. -/
noncomputable def eulerWeight (r : ℝ) : k :=
  if h : ∃ (a : ℤ) (b : ℕ), (b : k) ≠ 0 ∧ r = a / b then
    (h.choose : k) / (h.choose_spec.choose : k)
  else 0

theorem eulerWeight_eq {r : ℝ} {a : ℤ} {b : ℕ} (hb : (b : k) ≠ 0) (hr : r = a / b) :
    eulerWeight k r = a / b := by
  have h : ∃ (a : ℤ) (b : ℕ), (b : k) ≠ 0 ∧ r = a / b := ⟨a, b, hb, hr⟩
  rw [eulerWeight, dite_eq_left h]
  exact intCast_div_eq_of_eq h.choose_spec.choose_spec.1 hb
    (h.choose_spec.choose_spec.2.symm.trans hr)

theorem eulerWeight_add {r s : ℝ} (hr : r ∈ unitDenom k) (hs : s ∈ unitDenom k) :
    eulerWeight k (r + s) = eulerWeight k r + eulerWeight k s := by
  obtain ⟨a, b, hb, rfl⟩ := hr
  obtain ⟨c, d, hd, rfl⟩ := hs
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hb (by rw [h, Nat.cast_zero])
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun h => hd (by rw [h, Nat.cast_zero])
  rw [eulerWeight_eq hb rfl, eulerWeight_eq hd rfl,
    eulerWeight_eq (a := a * d + c * b) (b := b * d) (by rw [Nat.cast_mul]; exact mul_ne_zero hb hd)
      (by rw [div_add_div _ _ hb' hd']; push_cast; ring), div_add_div _ _ hb hd]
  push_cast
  ring

theorem eulerWeight_zero : eulerWeight k 0 = 0 := by
  rw [eulerWeight_eq (a := 0) (b := 1) (by rw [Nat.cast_one]; exact one_ne_zero) (by simp)]
  simp

theorem eulerWeight_one : eulerWeight k 1 = 1 := by
  rw [eulerWeight_eq (a := 1) (b := 1) (by rw [Nat.cast_one]; exact one_ne_zero) (by simp)]
  simp

/-- The exponents `1/ℓ_m` lie in `ℤ_(p)` when `ℓ_m ≠ 0` in `k`. -/
theorem valueGroup_le_unitDenom {ℓ : ℕ → ℕ} (hchar : ∀ m, (ℓ m : k) ≠ 0) :
    valueGroup ℓ ≤ unitDenom k :=
  (AddSubgroup.closure_le _).2 fun _ ⟨m, hm⟩ => ⟨1, ℓ m, hchar m, by rw [← hm]; simp⟩

variable (k) in
/-- The Euler operator `E(∑_r a_r x^r) = ∑_r \bar r a_r x^r` of Example 17.2.6(3). -/
noncomputable def euler : HahnSeries ℝ k →+ HahnSeries ℝ k :=
  coeffwise fun r => AddMonoidHom.mulLeft (eulerWeight k r)

theorem euler_single (r : ℝ) (a : k) : euler k (single r a) = single r (eulerWeight k r * a) :=
  coeffwise_single _ r a

/-- The Euler operator is a derivation on the series with exponents in `ℤ_(p)`. -/
theorem euler_mul {f g : HahnSeries ℝ k} (hf : f.support ⊆ unitDenom k)
    (hg : g.support ⊆ unitDenom k) : euler k (f * g) = euler k f * g + f * euler k g :=
  coeffwise_mul (G := unitDenom k) (fun i hi j hj a b => by
    show eulerWeight k (i + j) * (a * b) = eulerWeight k i * a * b + a * (eulerWeight k j * b)
    rw [eulerWeight_add hi hj]
    ring) hf hg

theorem absVal_euler_le (f : HahnSeries ℝ k) : absVal (euler k f) ≤ absVal f :=
  absVal_coeffwise_le _ f

end Euler

section Embedding

variable {k : Type*} [Field k] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)

variable (k) in
/-- The embedding of `K = k(x)(y)` in `k((x^ℝ))` given by the corank one point `y = ∑_m x^{q_m}`. -/
noncomputable def pointEmbed : RatFunc (RatFunc k) →+* HahnSeries ℝ k :=
  RatFuncTranslation.ev (embed (k := k) k) (tail k (expo_strictMono hℓ hprime) 0)
    fun _ hP => eval₂_ne_zero hℓ hprime hP

theorem pointEmbed_algebraMap (P : (RatFunc k)[X]) :
    pointEmbed k hℓ hprime (algebraMap _ _ P) =
      eval₂ (embed (k := k) k) (tail k (expo_strictMono hℓ hprime) 0) P :=
  RatFuncTranslation.ev_algebraMap (embed (k := k) k) (tail k (expo_strictMono hℓ hprime) 0)
    (fun _ hP => eval₂_ne_zero hℓ hprime hP) P

theorem pointEmbed_const (a : k) :
    pointEmbed k hℓ hprime (algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) a)) = single 0 a := by
  rw [pointEmbed, RatFuncTranslation.ev_algebraMap_self, embed_algebraMap]
  rfl

theorem pointEmbed_x :
    pointEmbed k hℓ hprime (algebraMap (RatFunc k) _ RatFunc.X) = single 1 1 := by
  rw [pointEmbed, RatFuncTranslation.ev_algebraMap_self, embed_X]

theorem pointEmbed_y :
    pointEmbed k hℓ hprime RatFunc.X = tail k (expo_strictMono hℓ hprime) 0 := by
  rw [← RatFunc.algebraMap_X, pointEmbed_algebraMap, eval₂_X]

/-- The image of `K` has exponents in `ℤ_(p)`. -/
theorem support_pointEmbed (hchar : ∀ m, (ℓ m : k) ≠ 0) (g : RatFunc (RatFunc k)) :
    (pointEmbed k hℓ hprime g).support ⊆ unitDenom k := by
  have h := ev_mem_closure (κ := k) (k := k) hℓ hprime g
  have h2 : pointEmbed k hℓ hprime g ∈ supportSubfield k (valueGroup ℓ) :=
    Subfield.closure_le.2 (fun f hf => hf.1) h
  exact fun r hr => valueGroup_le_unitDenom hchar (h2 hr)

end Embedding

section Transport

variable {κ k : Type u} [Field κ] [Field k] [Algebra k κ]

omit [Algebra k κ] in
theorem mapCoeff_single (ι : k →+* κ) (r : ℝ) (a : k) :
    mapCoeff ι (single r a) = single r (ι a) := by
  ext s
  rw [coeff_mapCoeff]
  by_cases h : s = r
  · subst h
    rw [coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne h, coeff_single_of_ne h, map_zero]

theorem mapCoeff_comp_embed :
    (mapCoeff (algebraMap k κ)).comp (embed (k := k) k) = embed κ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors k[X])
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · have hC : algebraMap k[X] (RatFunc k) (C a) = algebraMap k (RatFunc k) a := by
      rw [IsScalarTower.algebraMap_apply k k[X] (RatFunc k), Polynomial.algebraMap_eq]
    simp only [RingHom.comp_apply]
    rw [hC, embed_algebraMap, embed_algebraMap, mapCoeff_single]
    rfl
  · simp only [RingHom.comp_apply]
    rw [RatFunc.algebraMap_X, embed_X, embed_X, mapCoeff_single, map_one]

theorem mapCoeff_tail {q : ℕ → ℝ} (hq : StrictMono q) (N : ℕ) :
    mapCoeff (algebraMap k κ) (tail k hq N) = tail κ hq N := by
  classical
  ext r
  rw [coeff_mapCoeff, coeff_tail, coeff_tail, Set.indicator_apply, Set.indicator_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

variable {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)

theorem mapCoeff_comp_pointEmbed :
    (mapCoeff (algebraMap k κ)).comp (pointEmbed k hℓ hprime) =
      RatFuncTranslation.ev (embed (k := k) κ) (tail κ (expo_strictMono hℓ hprime) 0)
        fun _ hP => eval₂_ne_zero hℓ hprime hP := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (RatFunc k)[X])
    (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · simp only [RingHom.comp_apply]
    rw [pointEmbed_algebraMap, RatFuncTranslation.ev_algebraMap, eval₂_C, eval₂_C,
      ← mapCoeff_comp_embed (κ := κ)]
    rfl
  · simp only [RingHom.comp_apply]
    rw [pointEmbed_algebraMap, RatFuncTranslation.ev_algebraMap, eval₂_X, eval₂_X, mapCoeff_tail]

/-- The corank one point `v(g) = |g(y)|` of Example 18.3.9 is the absolute value of the image of `g` in `k((x^ℝ))`: the coefficients of `g(y)` lie in `k`. -/
theorem pointValuation_apply (g : RatFunc (RatFunc k)) :
    pointValuation κ k hℓ hprime g = absVal (pointEmbed k hℓ hprime g) := by
  rw [pointValuation, Valuation.comap_apply, ← mapCoeff_comp_pointEmbed, RingHom.comp_apply,
    absVal_mapCoeff]

end Transport

section Basis

variable {k : Type*} [Field k]

/-- The constants of `F(Y)` are not `Y`. -/
theorem algebraMap_ne_X {F : Type*} [Field F] (a : F) : algebraMap F (RatFunc F) a ≠ RatFunc.X :=
  fun h => by
    have h' := congrArg RatFuncTranslation.derivY h
    rw [RatFuncTranslation.derivY_algebraMap, ← RatFunc.algebraMap_X,
      RatFuncTranslation.derivY_X] at h'
    exact zero_ne_one h'

open Classical in
/-- The `p`-basis `B_k ∪ {x, y}` of `K = k(x)(y)` for a `p`-basis `B_k` of `k`. -/
noncomputable def pointBasis (Bk : Finset k) : Finset (RatFunc (RatFunc k)) :=
  (Bk.image (algebraMap k (RatFunc k)) ∪ {RatFunc.X}).image
    (algebraMap (RatFunc k) (RatFunc (RatFunc k))) ∪ {RatFunc.X}

open Classical in
/-- Theorem 3.2.4(a), twice: `B_k ∪ {x, y}` is a `p`-basis of `K = k(x)(y)`. -/
theorem isPBasis_pointBasis {p : ℕ} [Fact p.Prime] [CharP k p] {Bk : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p Bk) :
    IsPBasis (⊥ : Subfield (RatFunc (RatFunc k))) p (pointBasis Bk) := by
  have : CharP (RatFunc k) p := charP_of_injective_algebraMap (algebraMap k (RatFunc k)).injective p
  exact RatFuncTranslation.isPBasis_image_union_X (RatFuncTranslation.isPBasis_image_union_X hB)

variable {Bk : Finset k}

theorem const_mem_pointBasis {a : k} (ha : a ∈ Bk) :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap k (RatFunc k) a) ∈ pointBasis Bk := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)))

theorem x_mem_pointBasis :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) RatFunc.X ∈ pointBasis Bk := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_union_right _ (Finset.mem_singleton_self _)))

theorem y_mem_pointBasis : (RatFunc.X : RatFunc (RatFunc k)) ∈ pointBasis Bk := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

theorem pointBasis_cases {b : RatFunc (RatFunc k)} (hb : b ∈ pointBasis Bk) :
    (∃ a ∈ Bk, b = algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) a)) ∨
      b = algebraMap (RatFunc k) _ RatFunc.X ∨ b = RatFunc.X := by
  classical
  rw [pointBasis, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hb
  rcases hb with ⟨c, hc, rfl⟩ | rfl
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hc
    rcases hc with ⟨a, ha, rfl⟩ | rfl
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem const_ne_x (a : k) :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap k (RatFunc k) a) ≠
      algebraMap (RatFunc k) _ RatFunc.X :=
  fun h => algebraMap_ne_X a ((algebraMap (RatFunc k) (RatFunc (RatFunc k))).injective h)

theorem const_ne_y (a : k) :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap k (RatFunc k) a) ≠ RatFunc.X :=
  algebraMap_ne_X _

theorem x_ne_y :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) RatFunc.X ≠ RatFunc.X :=
  algebraMap_ne_X _

theorem const_inj {a a' : k} :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap k (RatFunc k) a) =
      algebraMap (RatFunc k) _ (algebraMap k (RatFunc k) a') ↔ a = a' :=
  ((algebraMap (RatFunc k) (RatFunc (RatFunc k))).injective.comp
    (algebraMap k (RatFunc k)).injective).eq_iff

end Basis

section Partials

variable {k : Type u} [Field k] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)
  {p : ℕ} [Fact p.Prime] [NeZero p] [CharP k p] [Algebra (ZMod p) k]
  [Algebra (ZMod p) (RatFunc (RatFunc k))] {Bk : Finset k} (hBk : IsPBasis (ZMod p) p Bk)
  (hB : IsPBasis (ZMod p) p (pointBasis Bk))

omit [Algebra (ZMod p) k] in
/-- Example 18.4.8: `∂_y` is the derivation `θ_1` of `F(Y)` over `F = k(x)`. Both kill `B_k ∪ {x}` and send `y` to `1`. -/
theorem pBasisPartial_y (g : RatFunc (RatFunc k)) :
    pBasisPartial hB ⟨RatFunc.X, y_mem_pointBasis⟩ g = RatFuncTranslation.derivY g := by
  have hF : (pBasisPartial hB ⟨RatFunc.X, y_mem_pointBasis⟩ :
        RatFunc (RatFunc k) →ₗ[ZMod p] RatFunc (RatFunc k)).toAddMonoidHom =
      (RatFuncTranslation.derivY (F := RatFunc k) :
        RatFunc (RatFunc k) →ₗ[RatFunc k] RatFunc (RatFunc k)).toAddMonoidHom := by
    refine addMonoidHom_eq_of_leibniz (RingHom.id _) hB
      (derivation_leibniz (pBasisPartial hB ⟨RatFunc.X, y_mem_pointBasis⟩))
      (derivation_leibniz (RatFuncTranslation.derivY (F := RatFunc k))) fun b hb => ?_
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe,
      Derivation.coeFn_coe, pBasisPartial_apply_mem hB y_mem_pointBasis hb]
    rcases pointBasis_cases hb with ⟨a, -, rfl⟩ | rfl | rfl
    · rw [ite_eq_right (const_ne_y a), RatFuncTranslation.derivY_algebraMap]
    · rw [ite_eq_right x_ne_y, RatFuncTranslation.derivY_algebraMap]
    · rw [ite_eq_left rfl, ← RatFunc.algebraMap_X, RatFuncTranslation.derivY_X]
  have := DFunLike.congr_fun hF g
  rwa [LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe,
    Derivation.coeFn_coe] at this

omit [Algebra (ZMod p) k] in
/-- Example 18.4.8, `∂_y`: by Step 3 of Example 18.3.9, `|∂_y g| = |θ_1 g| ≤ |x|⁻¹ |g|`. -/
theorem pointValuation_pBasisPartial_y_le (κ : Type*) [Field κ] [IsAlgClosed κ] [Algebra k κ]
    (g : RatFunc (RatFunc k)) :
    pointValuation κ k hℓ hprime (pBasisPartial hB ⟨RatFunc.X, y_mem_pointBasis⟩ g) ≤
      (absVal (single (1 : ℝ) (1 : κ)))⁻¹ * pointValuation κ k hℓ hprime g := by
  rw [pBasisPartial_y]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [le_inv_mul_iff₀' (absVal_single_pos 1)]
  have h := RatFuncTranslation.translation_lt (v := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0))
    (fun _ hP => eval₂_ne_zero hℓ hprime hP) (fun _ hP _ hα => absVal_x_lt hℓ hprime hP hα) hg
    one_pos
  rw [pow_one, ← RatFuncTranslation.derivY_apply] at h
  exact h.le

/-- Example 18.4.8, `∂_b` for `b ∈ B_k`: on the image of `K` in `k((x^ℝ))`, `∂_b` acts on the coefficients. Both sides satisfy the Leibniz rule along the embedding and agree on `B_k ∪ {x, y}`. -/
theorem pointEmbed_pBasisPartial_const {a₀ : k} (ha₀ : a₀ ∈ Bk) (g : RatFunc (RatFunc k)) :
    pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ g) =
      coeffwise (fun _ => (pBasisPartial hBk ⟨a₀, ha₀⟩ : k →ₗ[ZMod p] k).toAddMonoidHom)
        (pointEmbed k hℓ hprime g) := by
  classical
  have : CharP (HahnSeries ℝ k) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective p
  set δ := (pBasisPartial hBk ⟨a₀, ha₀⟩ : k →ₗ[ZMod p] k).toAddMonoidHom
  have hδ : ∀ a b, δ (a * b) = δ a * b + a * δ b := fun a b => by
    show pBasisPartial hBk ⟨a₀, ha₀⟩ (a * b) =
      pBasisPartial hBk ⟨a₀, ha₀⟩ a * b + a * pBasisPartial hBk ⟨a₀, ha₀⟩ b
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hF : (pointEmbed k hℓ hprime : RatFunc (RatFunc k) →+ HahnSeries ℝ k).comp
        (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ :
          RatFunc (RatFunc k) →ₗ[ZMod p] RatFunc (RatFunc k)).toAddMonoidHom =
      (coeffwise fun _ => δ).comp (pointEmbed k hℓ hprime : RatFunc (RatFunc k) →+ _) := by
    refine addMonoidHom_eq_of_leibniz (pointEmbed k hℓ hprime) hB (fun a b => ?_) (fun a b => ?_)
      fun b hb => ?_
    · show pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ (a * b)) =
        pointEmbed k hℓ hprime a * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ b) +
          pointEmbed k hℓ hprime b * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ a)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    · show coeffwise (fun _ => δ) (pointEmbed k hℓ hprime (a * b)) =
        pointEmbed k hℓ hprime a * coeffwise (fun _ => δ) (pointEmbed k hℓ hprime b) +
          pointEmbed k hℓ hprime b * coeffwise (fun _ => δ) (pointEmbed k hℓ hprime a)
      rw [map_mul, coeffwise_mul_of_leibniz δ hδ]
      ring
    · show pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ b) =
        coeffwise (fun _ => δ) (pointEmbed k hℓ hprime b)
      rw [pBasisPartial_apply_mem hB (const_mem_pointBasis ha₀) hb]
      rcases pointBasis_cases hb with ⟨a, ha, rfl⟩ | rfl | rfl
      · rw [pointEmbed_const, coeffwise_single]
        show _ = single 0 (pBasisPartial hBk ⟨a₀, ha₀⟩ a)
        rw [pBasisPartial_apply_mem hBk ha₀ ha]
        by_cases h : a = a₀
        · rw [ite_eq_left (const_inj.2 h), ite_eq_left h, map_one, single_zero_one]
        · rw [ite_eq_right (mt const_inj.1 h), ite_eq_right h, map_zero, single_eq_zero]
      · rw [ite_eq_right (const_ne_x a₀).symm, map_zero, pointEmbed_x, coeffwise_single]
        show 0 = single 1 (pBasisPartial hBk ⟨a₀, ha₀⟩ 1)
        rw [Derivation.map_one_eq_zero, single_eq_zero]
      · rw [ite_eq_right (const_ne_y a₀).symm, map_zero, pointEmbed_y]
        ext r
        rw [coeff_coeffwise, coeff_tail, Set.indicator_apply, HahnSeries.coeff_zero]
        split_ifs
        · exact ((pBasisPartial hBk ⟨a₀, ha₀⟩).map_one_eq_zero).symm
        · exact (map_zero δ).symm
  have := DFunLike.congr_fun hF g
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_ofClass,
    LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe] at this
  exact this

include hBk in
/-- Example 18.4.8, `∂_b` for `b ∈ B_k`: `|∂_b g| ≤ |g|`. -/
theorem pointValuation_pBasisPartial_const_le (κ : Type u) [Field κ] [Algebra k κ] {a₀ : k}
    (ha₀ : a₀ ∈ Bk) (g : RatFunc (RatFunc k)) :
    pointValuation κ k hℓ hprime (pBasisPartial hB ⟨_, const_mem_pointBasis ha₀⟩ g) ≤
      pointValuation κ k hℓ hprime g := by
  rw [pointValuation_apply, pointValuation_apply, pointEmbed_pBasisPartial_const hℓ hprime hBk hB ha₀]
  exact absVal_coeffwise_le _ _

omit [Algebra (ZMod p) k] in
/-- Example 18.4.8, the Euler identity `x ∂_x + E(y) ∂_y = E` on the image of `K` in `k((x^ℝ))`. Both sides satisfy the Leibniz rule along the embedding and agree on `B_k ∪ {x, y}`. -/
theorem pointEmbed_pBasisPartial_x (hchar : ∀ m, (ℓ m : k) ≠ 0) (g : RatFunc (RatFunc k)) :
    single 1 1 * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ g) +
        euler k (tail k (expo_strictMono hℓ hprime) 0) *
          pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, y_mem_pointBasis⟩ g) =
      euler k (pointEmbed k hℓ hprime g) := by
  have : CharP (HahnSeries ℝ k) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective p
  refine DFunLike.congr_fun (addMonoidHom_eq_of_leibniz (pointEmbed k hℓ hprime) hB
    (F₁ := (AddMonoidHom.mulLeft (single 1 1)).comp
        ((pointEmbed k hℓ hprime : RatFunc (RatFunc k) →+ _).comp
          (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ :
            RatFunc (RatFunc k) →ₗ[ZMod p] RatFunc (RatFunc k)).toAddMonoidHom) +
      (AddMonoidHom.mulLeft (euler k (tail k (expo_strictMono hℓ hprime) 0))).comp
        ((pointEmbed k hℓ hprime : RatFunc (RatFunc k) →+ _).comp
          (pBasisPartial hB ⟨_, y_mem_pointBasis⟩ :
            RatFunc (RatFunc k) →ₗ[ZMod p] RatFunc (RatFunc k)).toAddMonoidHom))
    (F₂ := (euler k).comp (pointEmbed k hℓ hprime : RatFunc (RatFunc k) →+ _))
    (fun a b => ?_) (fun a b => ?_) fun b hb => ?_) g
  · show single 1 1 * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ (a * b)) +
        euler k (tail k (expo_strictMono hℓ hprime) 0) *
          pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, y_mem_pointBasis⟩ (a * b)) =
      pointEmbed k hℓ hprime a *
          (single 1 1 * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ b) +
            euler k (tail k (expo_strictMono hℓ hprime) 0) *
              pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, y_mem_pointBasis⟩ b)) +
        pointEmbed k hℓ hprime b *
          (single 1 1 * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ a) +
            euler k (tail k (expo_strictMono hℓ hprime) 0) *
              pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, y_mem_pointBasis⟩ a))
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring
  · show euler k (pointEmbed k hℓ hprime (a * b)) =
      pointEmbed k hℓ hprime a * euler k (pointEmbed k hℓ hprime b) +
        pointEmbed k hℓ hprime b * euler k (pointEmbed k hℓ hprime a)
    rw [map_mul, euler_mul (support_pointEmbed hℓ hprime hchar a)
      (support_pointEmbed hℓ hprime hchar b)]
    ring
  · show single 1 1 * pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ b) +
        euler k (tail k (expo_strictMono hℓ hprime) 0) *
          pointEmbed k hℓ hprime (pBasisPartial hB ⟨_, y_mem_pointBasis⟩ b) =
      euler k (pointEmbed k hℓ hprime b)
    rw [pBasisPartial_apply_mem hB x_mem_pointBasis hb,
      pBasisPartial_apply_mem hB y_mem_pointBasis hb]
    rcases pointBasis_cases hb with ⟨a, -, rfl⟩ | rfl | rfl
    · rw [ite_eq_right (const_ne_x a), ite_eq_right (const_ne_y a), map_zero, mul_zero, mul_zero, add_zero,
        pointEmbed_const, euler_single, eulerWeight_zero, zero_mul, single_eq_zero]
    · rw [ite_eq_left rfl, ite_eq_right x_ne_y, map_one (pointEmbed k hℓ hprime),
        map_zero (pointEmbed k hℓ hprime), mul_one, mul_zero, add_zero, pointEmbed_x,
        euler_single, eulerWeight_one, one_mul]
    · rw [ite_eq_right x_ne_y.symm, ite_eq_left rfl, map_one (pointEmbed k hℓ hprime),
        map_zero (pointEmbed k hℓ hprime), mul_one, mul_zero, zero_add,
        pointEmbed_y]

omit [Algebra (ZMod p) k] in
/-- Example 18.4.8, `∂_x`: `|x| |∂_x g| = |E(g) - E(y) ∂_y g| ≤ max(|g|, |E(y)| |∂_y g|)`, so `∂_x` is bounded. -/
theorem pointValuation_pBasisPartial_x_le (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ]
    (hchar : ∀ m, (ℓ m : k) ≠ 0) (g : RatFunc (RatFunc k)) :
    pointValuation κ k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ g) ≤
      ((absVal (single (1 : ℝ) (1 : k)))⁻¹ *
        max 1 (absVal (euler k (tail k (expo_strictMono hℓ hprime) 0)) *
          (absVal (single (1 : ℝ) (1 : κ)))⁻¹)) * pointValuation κ k hℓ hprime g := by
  have hy := pointValuation_pBasisPartial_y_le hℓ hprime hB κ g
  have h := eq_sub_of_add_eq (pointEmbed_pBasisPartial_x hℓ hprime hB hchar g)
  rw [pointValuation_apply, pointValuation_apply] at hy
  rw [pointValuation_apply, pointValuation_apply, mul_assoc, le_inv_mul_iff₀ (absVal_single_pos 1),
    ← map_mul, h]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (absVal_euler_le _).trans (le_mul_of_one_le_left' (le_max_left _ _))
  · rw [map_mul]
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

omit [Algebra (ZMod p) k] in
/-- Example 18.4.8, `∂_x` with the book's constant: `|∂_x g| ≤ e^{1 + 1/ℓ_1} |g|`, where the book's `ℓ_1` is `ℓ 0` here. Since `|x| = e^{-1}` and `|E(y)| ≤ |y| = e^{-q_0}` with `q_0 = 1 - 1/ℓ_0`, the constant of `Singularity.CorankOne.pointValuation_pBasisPartial_x_le` is at most `e · max(1, e^{-q_0} e) = e · e^{1/ℓ_0}`. -/
theorem pointValuation_pBasisPartial_x_le_exp (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ]
    (hchar : ∀ m, (ℓ m : k) ≠ 0) (g : RatFunc (RatFunc k)) :
    pointValuation κ k hℓ hprime (pBasisPartial hB ⟨_, x_mem_pointBasis⟩ g) ≤
      (Real.exp (1 + (ℓ 0 : ℝ)⁻¹)).toNNReal * pointValuation κ k hℓ hprime g := by
  have hx : ∀ (F : Type u) [Field F],
      (absVal (single (1 : ℝ) (1 : F)))⁻¹ = (Real.exp 1).toNNReal := fun F _ => by
    rw [absVal_of_ne_zero (single_ne_zero one_ne_zero), order_single one_ne_zero,
      ← Real.toNNReal_inv, ← Real.exp_neg, neg_neg]
  have hy : absVal (euler k (tail k (expo_strictMono hℓ hprime) 0)) ≤
      (Real.exp (-expo ℓ 0)).toNNReal :=
    (absVal_euler_le _).trans_eq (by rw [absVal_of_ne_zero (tail_ne_zero _ 0), order_tail])
  refine (pointValuation_pBasisPartial_x_le hℓ hprime hB κ hchar g).trans
    (mul_le_mul' ?_ le_rfl)
  rw [hx k, hx κ, Real.exp_add, Real.toNNReal_mul (Real.exp_pos 1).le]
  refine mul_le_mul' le_rfl (max_le ?_ ?_)
  · rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal (Real.one_le_exp (by positivity))
  · refine (mul_le_mul' hy le_rfl).trans_eq ?_
    rw [← Real.toNNReal_mul (Real.exp_pos _).le, ← Real.exp_add, expo]
    congr 2
    ring

end Partials

/-- **Example 18.4.8.** Let `k` be an F-finite field of characteristic `p`, let `ℓ_0 < ℓ_1 < ⋯` be primes that are nonzero in `k`, and let `κ ⊇ k` be algebraically closed. The corank one point `v` of `K = k(x)(y)` of Example 18.3.9 is absolutely thick: the dual derivations of the `p`-basis `B_k ∪ {x, y}` are bounded, so `v` is thick by Proposition 18.4.4. -/
theorem isAbsolutelyThick_pointValuation {κ k : Type u} [Field κ] [IsAlgClosed κ] [Field k]
    [Algebra k κ] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ)
    (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0) (hk : IsFFiniteField k p) :
    IsAbsolutelyThick (pointValuation κ k hℓ hprime) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨Bk, hBk⟩ := isFFiniteField_iff_hasPBasis.1 hk
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let _ : Algebra (ZMod p) (RatFunc (RatFunc k)) := ZMod.algebra _ p
  have hBk' : IsPBasis (ZMod p) p Bk :=
    (isPBasis_congr ((pSubring_eq_frobenius_range (k := ZMod p)).trans (pSubring_bot p).symm)
      Bk).2 hBk
  have hB : IsPBasis (ZMod p) p (pointBasis Bk) :=
    (isPBasis_congr ((pSubring_eq_frobenius_range (k := ZMod p)).trans (pSubring_bot p).symm)
      _).2 (isPBasis_pointBasis hBk)
  refine ((Monomialization.isAbsolutelyThick_tfae hB _).out 1 2).2 fun b => ?_
  obtain ⟨b, hb⟩ := b
  rcases pointBasis_cases hb with ⟨a, ha, rfl⟩ | rfl | rfl
  · exact ⟨1, fun g => (pointValuation_pBasisPartial_const_le hℓ hprime hBk' hB κ ha g).trans_eq
      (one_mul _).symm⟩
  · exact ⟨_, pointValuation_pBasisPartial_x_le hℓ hprime hB κ hchar⟩
  · exact ⟨_, pointValuation_pBasisPartial_y_le hℓ hprime hB κ⟩

section Abhyankar

/-- A group `A` with an injective map `f : A → ℝ` with values in `ℚ` has rank at most `1` over `ℤ`. For `f a = q` and `f b = r`, the integers `r.num q.den` and `q.num r.den` give `(r.num q.den) a = (q.num r.den) b`, so two elements are never independent. -/
theorem rank_int_le_one_of_injective {A : Type*} [AddCommGroup A] (f : A →+ ℝ)
    (hf : Function.Injective f) (hq : ∀ a, ∃ q : ℚ, f a = q) : Module.rank ℤ A ≤ 1 := by
  classical
  refine (rank_le (n := 1) fun s hs => ?_).trans_eq Nat.cast_one
  by_contra h
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 h)
  have hli : LinearIndependent ℤ ![a, b] := by
    have h2 := hs.comp ![⟨a, ha⟩, ⟨b, hb⟩] fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [Subtype.ext_iff, eq_comm]
    convert h2 using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨q, hqa⟩ := hq a
  obtain ⟨r, hrb⟩ := hq b
  have hq' : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hr' : (r : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
  have hqd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have hrd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  obtain ⟨h1, -⟩ := LinearIndependent.pair_iff.1 hli (r.num * q.den) (-(q.num * r.den)) (hf (by
    rw [map_add, map_zsmul, map_zsmul, hqa, hrb, map_zero, zsmul_eq_mul, zsmul_eq_mul, hq', hr']
    push_cast
    field_simp
    ring))
  have hr0 : r = 0 := Rat.num_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right
    (Int.natCast_ne_zero.2 q.den_nz))
  refine hli.ne_zero 1 (hf ?_)
  show f b = f 0
  rw [hrb, hr0, Rat.cast_zero, map_zero]

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {k : Type*} [Field k] [Algebra k κ] {ℓ : ℕ → ℕ}
  (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime)

variable (κ k) in
/-- The corank one point `v` as a point of the Zariski-Riemann space `ZR(K/k)`: its valuation ring contains the constants `k`. -/
noncomputable def pointZariskiRiemann : ZariskiRiemann k (RatFunc (RatFunc k)) :=
  ZariskiRiemann.mk (pointValuation κ k hℓ hprime).valuationSubring fun a => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc (RatFunc k))]
    exact (constHom κ k hℓ hprime a).2

omit [IsAlgClosed κ] in
/-- Example 18.3.9, `s(v) = 0`: the residue field of `v` is `k` (`Singularity.CorankOne.bijective_residue_constHom`), which has transcendence degree `0` over `k`. -/
theorem valuationResidueTrdeg_pointZariskiRiemann :
    Monomialization.valuationResidueTrdeg (pointZariskiRiemann κ k hℓ hprime) = 0 := by
  let _ : Algebra k (pointZariskiRiemann κ k hℓ hprime).toValuationSubring :=
    RingHom.toAlgebra (constHom κ k hℓ hprime)
  have : IsScalarTower k (pointZariskiRiemann κ k hℓ hprime).toValuationSubring
      (RatFunc (RatFunc k)) :=
    IsScalarTower.of_algebraMap_eq fun a =>
      IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc (RatFunc k)) a
  rw [Monomialization.valuationResidueTrdeg_eq, trdeg_eq_zero_iff]
  refine ⟨fun r => ?_⟩
  obtain ⟨a, rfl⟩ := (bijective_residue_constHom (κ := κ) (k := k) hℓ hprime).2 r
  exact isAlgebraic_algebraMap a

variable (hchar : ∀ m, (ℓ m : k) ≠ 0)
include hchar

/-- Example 18.3.9, `rr(v) = 1`: the value group `Γ_v ≅ G = ∑_m (1/ℓ_m)ℤ` (`Singularity.CorankOne.exists_addMonoidHom_valueGroup`) is a nonzero subgroup of `ℚ`. -/
theorem valuationRationalRank_pointValuation :
    Monomialization.valuationRationalRank (pointValuation κ k hℓ hprime).valuationSubring = 1 := by
  obtain ⟨f, hf, hr⟩ := exists_addMonoidHom_valueGroup (κ := κ) hℓ hprime hchar
  rw [Monomialization.valuationRationalRank, (TensorProduct.isBaseChange ℤ _ ℚ).rank_eq]
  refine le_antisymm (rank_int_le_one_of_injective f hf fun a => ?_) ?_
  · obtain ⟨x, y, -, hxy⟩ := valueGroup_le_unitDenom hchar ((hr _).2 ⟨a, rfl⟩)
    exact ⟨x / y, by rw [hxy]; push_cast; rfl⟩
  · obtain ⟨a₁, ha₁⟩ := (hr 1).1 (one_mem_valueGroup hprime)
    have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ _ a₁) := fun m n hmn => by
      have h := congrArg f hmn
      rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_zsmul, map_zsmul,
        ha₁, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one] at h
      exact_mod_cast h
    have h := LinearMap.lift_rank_le_of_injective _ hinj
    rwa [Module.rank_self, Cardinal.lift_one, Cardinal.lift_uzero] at h

/-- Example 18.3.9, `cork(v) = 1`: `cork(v) = trdeg_k K - rr(v) - s(v) = 2 - 1 - 0`. -/
theorem valuationCorank_pointZariskiRiemann :
    Monomialization.valuationCorank (pointZariskiRiemann κ k hℓ hprime) = 1 := by
  rw [Monomialization.valuationCorank, trdeg_ratFunc_ratFunc,
    valuationResidueTrdeg_pointZariskiRiemann]
  erw [valuationRationalRank_pointValuation hℓ hprime hchar]
  simp

/-- **Example 18.4.8, the corank one point is not Abhyankar.** For primes `ℓ_0 < ℓ_1 < ⋯` that are nonzero in `k`, the corank one point `v` of `K = k(x)(y)` has `cork(v) = 1`, so it is not an Abhyankar valuation (Definition 4.3.1). -/
theorem not_isAbhyankarValuation_pointZariskiRiemann :
    ¬ Monomialization.IsAbhyankarValuation (pointZariskiRiemann κ k hℓ hprime) := by
  rw [Monomialization.IsAbhyankarValuation, valuationCorank_pointZariskiRiemann hℓ hprime hchar]
  exact one_ne_zero

end Abhyankar

end CorankOne

end Singularity
