/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ChangeOfValueBasis

/-!
# The extension of a valued automorphism from `N₂` to `Ω`

This file is a step to Target T5 of the milestone S13 (issue #678), for the named statement `Singularity.T5ChangeOfValueBasis.ValuedBasisShift` (Theorem 9.118.9, part 2, of the handbook, Volume 9). It proves the last step of that proof: a valued automorphism of the henselian field `N₂` extends to a valued automorphism of `Ω`.

* `valuationSubring_eq_of_isAlgebraic`: let `E ⊆ Ω` be a field such that `W ∩ E` is henselian, and let `Ω` be algebraically closed and algebraic over `E`. Then `W` is the only valuation ring of `Ω` above `W ∩ E`. For `a ∈ Ω`, a power `b = a^(q^n)` is separable over `E`. The splitting field `L` of the minimal polynomial of `b` is finite and Galois over `E`, and over `L` the uniqueness is `Singularity.valuationSubring_eq_of_henselian`.
* `valuation_apply_eq_of_comap_eq`: let `σ` be a ring endomorphism of `Ω` with `σ⁻¹(W) = W` that keeps the values of the elements of `E`. If `Ω` is algebraic over `E`, then `σ` keeps all values. A power `a^n` has the value of an element `c` of `E`, so `a^n = c u` with `w(u) = 1`, and `w(σ u) = 1`.
* `exists_algEquiv_extend`: let `N` be henselian with `Ω` algebraic over `N`, and let `f : N → Ω` be a valued embedding over `k` with image `N`. Then there is a valued automorphism `σ` of `Ω` over `k` with `σ(N) = N` that extends `f`. The field `Ω` is an algebraic closure of `N`, so `f` extends to `σ` (`IsAlgClosure.equivOfEquiv`). The valuation ring `σ⁻¹(W)` lies over `W ∩ N`, so it is `W`.

## References

* Volume 9, Theorem 9.118.9 of the handbook, the extension of the automorphism of `N₂` to `Ω`.
-/

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T5ValuedShift

/-! ### The uniqueness of the valuation over a henselian field -/

section Uniqueness

variable {E Ω : Type*} [Field E] [Field Ω] [Algebra E Ω]

/-- A power `a ^ n` with `n ≠ 0` lies in a valuation ring if and only if `a` lies in it. -/
theorem pow_mem_iff (W : ValuationSubring Ω) {a : Ω} {n : ℕ} (hn : n ≠ 0) :
    a ^ n ∈ W ↔ a ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hn

/-- The valuation ring of `L ⊆ Ω` above `E` is the valuation ring of `Ω` above `E`. -/
theorem comap_comap_algebraMap (L : IntermediateField E Ω) (U : ValuationSubring Ω) :
    (U.comap (algebraMap L Ω)).comap (algebraMap E L) = U.comap (algebraMap E Ω) := by
  rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]

/-- **The valuation is unique over a henselian field** (Volume 9, Theorem 9.118.9 of the handbook, the extension to `Ω`). Let `Ω` be algebraically closed and algebraic over `E`, and let `W ∩ E` be henselian. If `W'` is a valuation ring of `Ω` with `W' ∩ E = W ∩ E`, then `W' = W`. -/
theorem valuationSubring_eq_of_isAlgebraic [IsAlgClosed Ω] [Algebra.IsAlgebraic E Ω]
    (W W' : ValuationSubring Ω) [HenselianLocalRing (W.comap (algebraMap E Ω))]
    (h : W'.comap (algebraMap E Ω) = W.comap (algebraMap E Ω)) : W' = W := by
  classical
  ext a
  obtain ⟨q, hq⟩ := ExpChar.exists E
  have hai : IsIntegral E a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  obtain ⟨g, hgs, n, hgn⟩ := (minpoly.irreducible hai).hasSeparableContraction q
  set b := a ^ q ^ n with hb
  have hgb : aeval b g = 0 := by rw [hb, ← expand_aeval, hgn, minpoly.aeval]
  have hbi : IsIntegral E b := isAlgebraic_iff_isIntegral.1 ⟨g, hgs.ne_zero, hgb⟩
  have hbs : IsSeparable E b := hgs.of_dvd (minpoly.dvd E b hgb)
  set L := adjoin E ((minpoly E b).rootSet Ω) with hL
  have : (minpoly E b).IsSplittingField E L :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional E L := IsSplittingField.finiteDimensional L (minpoly E b)
  have : IsGalois E L := IsGalois.of_separable_splitting_field (p := minpoly E b) hbs
  have hbL : b ∈ L :=
    subset_adjoin E _ ((mem_rootSet_of_ne (minpoly.ne_zero hbi)).2 (minpoly.aeval E b))
  have : HenselianLocalRing ((W.comap (algebraMap L Ω)).comap (algebraMap E L)) := by
    rw [comap_comap_algebraMap]
    infer_instance
  have key := valuationSubring_eq_of_henselian (K := E) (L := L) (W.comap (algebraMap L Ω))
    (W'.comap (algebraMap L Ω)) (by rw [comap_comap_algebraMap, comap_comap_algebraMap, h])
  have hbW : b ∈ W' ↔ b ∈ W := by
    exact SetLike.ext_iff.1 key ⟨b, hbL⟩
  have hqn : q ^ n ≠ 0 := (expChar_pow_pos E q n).ne'
  rw [← pow_mem_iff W' hqn, ← pow_mem_iff W hqn]
  exact hbW

end Uniqueness

/-! ### Valued endomorphisms -/

section Valued

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- An element `x ≠ 0` with `w(x) ≤ 1` and `w(x⁻¹) ≤ 1` has the value 1. -/
theorem valuation_eq_one_of_mem (W : ValuationSubring Ω) {x : Ω} (hx : x ≠ 0) (h1 : x ∈ W)
    (h2 : x⁻¹ ∈ W) : W.valuation x = 1 := by
  rw [← W.valuation_le_one_iff] at h1 h2
  rw [map_inv₀] at h2
  have hx0 : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine le_antisymm h1 ?_
  have h3 := mul_le_mul_of_nonneg_left h2 (zero_le (a := W.valuation x))
  rwa [mul_inv_cancel₀ hx0, mul_one] at h3

/-- **A ring endomorphism with `σ⁻¹(W) = W` keeps the values** (Volume 9, Theorem 9.118.9 of the handbook, the extension to `Ω`). Let `Ω` be algebraic over `N`, and let `σ` be a ring endomorphism of `Ω` with `σ⁻¹(W) = W` that keeps the values of the elements of `N`. Then `w(σ a) = w(a)` for each `a ∈ Ω`. -/
theorem valuation_apply_eq_of_comap_eq (W : ValuationSubring Ω) (N : IntermediateField k Ω)
    [Algebra.IsAlgebraic N Ω] (σ : Ω →+* Ω) (hσW : W.comap σ = W)
    (hσN : ∀ b ∈ N, W.valuation (σ b) = W.valuation b) (a : Ω) :
    W.valuation (σ a) = W.valuation a := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
  obtain ⟨n, hn, c, hc⟩ := exists_pow_valuation_eq_algebraMap (K := N) (w := W.valuation) ha
    (Algebra.IsAlgebraic.isAlgebraic a)
  have hc0 : (c : Ω) ≠ 0 := by
    intro h0
    change W.valuation (a ^ n) = W.valuation (c : Ω) at hc
    rw [h0, map_zero, Valuation.zero_iff] at hc
    exact ha (pow_eq_zero_iff hn.ne' |>.1 hc)
  change W.valuation (a ^ n) = W.valuation (c : Ω) at hc
  set u := a ^ n / c with hu
  have hu0 : u ≠ 0 := div_ne_zero (pow_ne_zero n ha) hc0
  have hu1 : W.valuation u = 1 := by
    rw [hu, map_div₀, hc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  have hmem : ∀ z : Ω, z ∈ W → σ z ∈ W := fun z hz => by
    rw [← hσW] at hz
    exact ValuationSubring.mem_comap.1 hz
  have hσu : W.valuation (σ u) = 1 := by
    refine valuation_eq_one_of_mem W ((map_ne_zero σ).2 hu0) (hmem u ?_) ?_
    · rw [← W.valuation_le_one_iff, hu1]
    · rw [← map_inv₀]
      refine hmem _ ?_
      rw [← W.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have e : a ^ n = u * c := by rw [hu, div_mul_cancel₀ _ hc0]
  have key : W.valuation (σ a) ^ n = W.valuation a ^ n := by
    rw [← map_pow, ← map_pow, ← map_pow, e, map_mul, map_mul, hσu, one_mul, hσN c c.2, ← e, hc]
  exact pow_left_injective hn.ne' key

end Valued

/-! ### The extension to `Ω` -/

section Extension

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]

/-- **A valued automorphism of a henselian `N` extends to `Ω`** (Volume 9, Theorem 9.118.9 of the handbook, the extension of the automorphism of `N₂` to `Ω`). Let `N` be henselian for `W`, let `Ω` be algebraic over `N`, and let `f : N → Ω` be a `k`-embedding that keeps the values, with image `N`. Then there is an automorphism `σ` of `Ω` over `k` that keeps the values, maps `N` onto `N`, and extends `f`. -/
theorem exists_algEquiv_extend (W : ValuationSubring Ω) (N : IntermediateField k Ω)
    [Algebra.IsAlgebraic N Ω] (hN : IsHenselianIn W.valuation N) (f : N →ₐ[k] Ω)
    (hf : ∀ b : N, W.valuation (f b) = W.valuation (b : Ω)) (hrange : f.fieldRange = N) :
    ∃ σ : Ω ≃ₐ[k] Ω, (∀ a, W.valuation (σ a) = W.valuation a) ∧
      N.map (σ : Ω →ₐ[k] Ω) = N ∧ ∀ b : N, σ b = f b := by
  have hmem : ∀ b : N, f b ∈ N := fun b => hrange.le (AlgHom.mem_fieldRange.2 ⟨b, rfl⟩)
  let g : N →+* N := (f : N →+* Ω).codRestrict N hmem
  have hg : ∀ b : N, (g b : Ω) = f b := fun _ => rfl
  have hgbij : Function.Bijective g := by
    refine ⟨g.injective, fun c => ?_⟩
    have hc : (c : Ω) ∈ f.fieldRange := hrange.ge c.2
    obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨b, Subtype.ext hb⟩
  let e : N ≃+* N := RingEquiv.ofBijective g hgbij
  have : IsAlgClosure N Ω := ⟨inferInstance, inferInstance⟩
  let τ : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω e
  have key : ∀ b : N, τ (b : Ω) = f b := fun b => by
    have h1 : (b : Ω) = algebraMap N Ω b := rfl
    rw [h1, IsAlgClosure.equivOfEquiv_algebraMap]
    rfl
  let σ : Ω ≃ₐ[k] Ω :=
    { τ with
      commutes' := fun c => by
        have := key (algebraMap k N c)
        simp only [IntermediateField.coe_algebraMap_apply, AlgHom.commutes] at this
        exact this }
  have hσ : ∀ b : N, σ b = f b := key
  have : HenselianLocalRing (W.comap (algebraMap N Ω)) := by
    have h := hN
    unfold IsHenselianIn at h
    rwa [ValuationSubring.valuationSubring_valuation] at h
  have hcomap : (W.comap (σ : Ω →+* Ω)).comap (algebraMap N Ω) = W.comap (algebraMap N Ω) := by
    ext b
    simp only [ValuationSubring.mem_comap]
    change σ (b : Ω) ∈ W ↔ (b : Ω) ∈ W
    rw [hσ, ← W.valuation_le_one_iff, ← W.valuation_le_one_iff, hf]
  have hW := valuationSubring_eq_of_isAlgebraic (E := N) W _ hcomap
  have hval : ∀ a, W.valuation (σ a) = W.valuation a :=
    valuation_apply_eq_of_comap_eq W N (σ : Ω →+* Ω) hW (fun b hb => by
      have := hσ ⟨b, hb⟩
      change W.valuation (σ b) = W.valuation b
      rw [this, hf])
  refine ⟨σ, hval, le_antisymm ?_ ?_, hσ⟩
  · rintro _ ⟨b, hb, rfl⟩
    have := hσ ⟨b, hb⟩
    change σ b ∈ N
    rw [this]
    exact hmem _
  · intro c hc
    have hc' : c ∈ f.fieldRange := hrange.ge hc
    obtain ⟨b, rfl⟩ := AlgHom.mem_fieldRange.1 hc'
    exact ⟨b, b.2, hσ b⟩

end Extension

end T5ValuedShift

end Singularity
