/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3SplitCriterion
import Singularity.Valuation.T3FiniteConstants
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Perturbation and finiteness

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain B, module 5 of the route C plan. It proves the tools of [Tem3, Section 6.3] in the field form of Section 2.5 of the route C report: the perturbation lemma [Tem3, Lemma 6.3.2], the almost orthogonal bases [BGR, Proposition 2.6.1/3], the degrees under a perturbation [Tem3, Lemma 6.3.3], and the finiteness [Tem3, Corollary 6.3.4]. The handbook text is Volume 9, Section 7.13, Lemmas 7.13.26, 7.13.27 and 7.13.28.

The fields are subfields of one algebraically closed complete valued field `Ω` with values in `ℝ≥0`. The values are multiplicative: the condition `dist(z, F^a) ≥ ρ` of the handbook is `r ≤ v (z - γ)` for each `γ` algebraic over `F`, and the condition `ν(φ x - x) ≥ ν(x) + ε` is `v (φ x - x) ≤ e v x` with `e < 1`. For subfields `A ≤ L` of `Ω`, the degree `[L : A]` is `Module.finrank A (Subfield.extendScalars hAL)`.

## Main results

* `Singularity.T3OrthogonalPerturb.exists_isometry_of_lt_dist`: [Tem3, Lemma 6.3.2] on `F(z)` (Lemma 7.13.27, Lemma 1.14 of the report). If `r ≤ v (z - γ)` for each `γ` algebraic over `F`, `r > 0`, and `v (z' - z) ≤ e r` with `e < 1`, then there is an isomorphism `φ : F(z) → F(z')` over `F` with `φ z = z'`, `v (φ x) = v x` and `v (φ x - x) ≤ e v x`.
* `Singularity.T3OrthogonalPerturb.exists_near_of_lt_dist`: the same lemma on the closures, in the form of an approximation. Each `a` in the closure of `F(z)` has `b` in the closure of `F(z')` with `v (b - a) ≤ e v a`.
* `Singularity.T3OrthogonalPerturb.isClosed_submodule`: Lemma 7.13.26, part 2. A subspace of finite dimension over a closed subfield is closed.
* `Singularity.T3OrthogonalPerturb.exists_orthogonal_basis`: Lemma 7.13.26, part 1, which is [BGR, Proposition 2.6.1/3] (Lemma 1.15 of the report). For `l > 1`, each finite family has a linearly independent family with the same span and with `v (c i y i) ≤ l v (∑ j, c j y j)`.
* `Singularity.T3OrthogonalPerturb.finrank_le_of_near` and `finrank_eq_of_near`: [Tem3, Lemma 6.3.3] (Lemma 7.13.28, Lemma 1.16 of the report). Closed subfields `A` and `B` of `L` that are near to each other give the same degree `[L : A] = [L : B]`.
* `Singularity.T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist`: Lemmas 7.13.27 and 7.13.28 together. If `v (z' - z) < r ≤ dist(z, F^a)`, then `L` has the same degree over the closures of `F(z)` and of `F(z')`.
* `Singularity.T3OrthogonalPerturb.finiteDimensional_over_closure_adjoin`: [Tem3, Corollary 6.3.4] (Corollary 1.17 of the report). If `L` has a finite degree over the closure of `k(y)`, and `x` has a positive distance to `k^a` with the closure of `k(x)` in `L`, then `L` has a finite degree over the closure of `k(x)`.

## The proof

For Lemma 6.3.2, the relation `v (x' - x) ≤ e v x` is stable under products and inverses (`near_mul`, `near_inv`). A polynomial `P` over `F` factors over the roots in `Ω`, and each root `γ` is algebraic over `F`, so `v (P z' - P z) ≤ e v (P z)` (`near_aeval`). So `z'` is transcendental over `F`, and the map `R(z) ↦ R(z')` of Mathlib (`RatFunc.algEquivOfTranscendental`) is the isomorphism. For the closures, an element `a` of the closure of `F(z)` has `c ∈ F(z)` with `v (c - a) < e v a`, and `φ c` is the approximation.

For the almost orthogonal bases, the proof is by induction on the length of the family, with the constant `√l` at each step. A vector `w` outside the closed span `S` has a positive distance `s` to `S`, and we choose `u ∈ S` with `v (w - u) < √l s`. Then `w - u` is almost orthogonal to `S`.

For Lemma 6.3.3, take an almost orthogonal basis `y` of `L` over `A` with a constant `l` such that `l e < 1`. For `ω = ∑ c i y i`, choose `b i ∈ B` near `c i`. Then `ω - ∑ b i y i` is in `L` and its value is at most `l e v ω`. An iteration shows that `ω` is a limit of elements of the span `V` of `y` over `B`. The span `V` is closed, so `L ≤ V`.

For Corollary 6.3.4, the element `x` is integral over `K = cl k(y)`, so `x₁ = x ^ p ^ n` is separable over `K` for some `n`. The finite constants of `T3FiniteConstants.exists_finite_constants` give `β`, separable over `K₀ = k(y)`, such that `K₀(β)` is dense in `L₁ = K(x₁)`. The distance from `x₁` to `k^a` is at least `s ^ p ^ n`, so an element `x' ∈ K₀(β)` near `x₁` has the same distance and is transcendental over `k`. The element `x'` is algebraic over `k(y)`, so by the exchange property `y` is algebraic over `k(x')`, and so is `β`. So `M = k(x')(y, β)` has a finite degree over `k(x')`. A basis of `M` spans a closed subspace over `cl k(x')` that contains the closure `L₁` of `K₀(β)`. So `L₁` has a finite degree over `cl k(x')`, and by Lemma 6.3.3 also over `cl k(x₁)`. The tower `cl k(x₁) ≤ L₁ ≤ L` and the inclusion `cl k(x₁) ≤ cl k(x)` give the claim.

## The scope

* The isometry of Lemma 7.13.27 is constructed on `F(z)` (`exists_isometry_of_lt_dist`). On the closures, the file gives the approximation `exists_near_of_lt_dist` and not the isomorphism of the closures. The approximation is the only property of the isomorphism that the proof of Lemma 7.13.28 uses.
* Lemma 7.13.28 is stated with two hypotheses of nearness, one in each direction (`finrank_eq_of_near`), and not with an isomorphism `φ : A → B`.
* Corollary 6.3.4 is proved without the conditions that `k` is closed and that `y` has a positive distance to `k^a`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The route C report, Part 1, Section 2.5: Lemmas 1.14, 1.15 and 1.16 and Corollary 1.17.
* [Tem3] M. Temkin, Stable modification of relative curves, J. Algebraic Geom. 19 (2010), arXiv:0707.3953, Section 6.3: Lemmas 6.3.2 and 6.3.3 and Corollary 6.3.4.
* [BGR] S. Bosch, U. Güntzer and R. Remmert, Non-Archimedean analysis, Springer, 1984, Proposition 2.6.1/3.
* The handbook, Volume 9, Section 7.13: Lemmas 7.13.26, 7.13.27 and 7.13.28.
-/

open scoped NNReal Polynomial Topology

open Polynomial IntermediateField Module

namespace Singularity

namespace T3OrthogonalPerturb

open T3QuotedInputs T3PDegreeAtMostM

/-! ### Near elements -/

section Near

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] {e : ℝ≥0}

/-- **Near elements have the same value.** If `v (x' - x) ≤ e v x` with `e < 1`, then `v x' = v x`. -/
theorem valuation_eq_of_near (he : e < 1) {x x' : Ω}
    (h : Valued.v (x' - x) ≤ e * Valued.v x) : Valued.v x' = Valued.v x := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | h0
  · have h1 : Valued.v (x' - x) = 0 := le_antisymm (by simpa [h0] using h) zero_le
    rw [(Valuation.zero_iff _).1 h0, sub_zero] at h1
    rw [h1, h0]
  · have hlt : Valued.v (x' - x) < Valued.v x :=
      h.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) he)
    have := Valuation.map_add_eq_of_lt_left Valued.v hlt
    simpa using this

/-- **Products of near elements are near.** The relation `v (x' - x) ≤ e v x` is stable under products. -/
theorem near_mul (he : e < 1) {x x' y y' : Ω} (hx : Valued.v (x' - x) ≤ e * Valued.v x)
    (hy : Valued.v (y' - y) ≤ e * Valued.v y) :
    Valued.v (x' * y' - x * y) ≤ e * Valued.v (x * y) := by
  have hx' := valuation_eq_of_near he hx
  have h : x' * y' - x * y = x' * (y' - y) + (x' - x) * y := by ring
  rw [h, map_mul]
  apply Valuation.map_add_le
  · rw [map_mul, hx']
    calc Valued.v x * Valued.v (y' - y) ≤ Valued.v x * (e * Valued.v y) := by gcongr
      _ = e * (Valued.v x * Valued.v y) := by ring
  · rw [map_mul]
    calc Valued.v (x' - x) * Valued.v y ≤ e * Valued.v x * Valued.v y := by gcongr
      _ = e * (Valued.v x * Valued.v y) := by ring

/-- **Inverses of near elements are near.** The relation `v (x' - x) ≤ e v x` is stable under inverses. -/
theorem near_inv (he : e < 1) {x x' : Ω} (hx : Valued.v (x' - x) ≤ e * Valued.v x) :
    Valued.v (x'⁻¹ - x⁻¹) ≤ e * Valued.v x⁻¹ := by
  have hx' := valuation_eq_of_near he hx
  rcases eq_or_ne x 0 with rfl | h0
  · have : x' = 0 := by rw [map_zero, Valuation.zero_iff] at hx'; exact hx'
    simp [this]
  · have h0' : x' ≠ 0 := by
      intro h
      rw [h, map_zero, eq_comm, Valuation.zero_iff] at hx'
      exact h0 hx'
    have h : x'⁻¹ - x⁻¹ = (x' - x) * (-(x'⁻¹ * x⁻¹)) := by field_simp; ring
    have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).2 h0
    rw [h, map_mul, Valuation.map_neg, map_mul, map_inv₀, map_inv₀, hx']
    calc Valued.v (x' - x) * ((Valued.v x)⁻¹ * (Valued.v x)⁻¹)
        ≤ e * Valued.v x * ((Valued.v x)⁻¹ * (Valued.v x)⁻¹) := by gcongr
      _ = e * (Valued.v x)⁻¹ := by
        rw [mul_assoc, ← mul_assoc (Valued.v x), mul_inv_cancel₀ hv, one_mul]

/-- **Finite products of near elements are near.** -/
theorem near_multiset_prod (he : e < 1) {ι : Type*} (s : Multiset ι) (f f' : ι → Ω)
    (h : ∀ i ∈ s, Valued.v (f' i - f i) ≤ e * Valued.v (f i)) :
    Valued.v ((s.map f').prod - (s.map f).prod) ≤ e * Valued.v (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact near_mul he (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

/-- **A near subfield has a value that is not trivial.** If each `a ∈ A` has `b ∈ B` with `v (b - a) ≤ e v a`, `e < 1`, and `A` has an element with a value other than `0` and `1`, then `B` also has such an element. -/
theorem exists_ne_of_near {A B : Subfield Ω} (he : e < 1)
    (hnear : ∀ a ∈ A, ∃ b ∈ B, Valued.v (b - a) ≤ e * Valued.v a)
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) :
    ∃ b ∈ B, Valued.v b ≠ 0 ∧ Valued.v b ≠ 1 := by
  obtain ⟨a, ha, ha0, ha1⟩ := hAv
  obtain ⟨b, hb, hba⟩ := hnear a ha
  rw [← valuation_eq_of_near he hba] at ha0 ha1
  exact ⟨b, hb, ha0, ha1⟩

variable [IsAlgClosed Ω]

/-- **The values of a polynomial at near points** (Volume 9, Lemma 7.13.27, the step with the roots, which is [Tem3, Lemma 6.3.2]). Let `F` be a subfield of `Ω`, and let `v (z' - z) ≤ e v (z - γ)` for each `γ` algebraic over `F`, with `e < 1`. Then `v (P z' - P z) ≤ e v (P z)` for each `P ∈ F[X]`. The proof factors `P` over the roots in `Ω`. -/
theorem near_aeval (he : e < 1) {F : Subfield Ω} {z z' : Ω}
    (hz : ∀ γ : Ω, IsAlgebraic F γ → Valued.v (z' - z) ≤ e * Valued.v (z - γ)) (P : F[X]) :
    Valued.v (aeval z' P - aeval z P) ≤ e * Valued.v (aeval z P) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  set Q := P.map (algebraMap F Ω) with hQ
  have hev : ∀ w : Ω, aeval w P = Q.leadingCoeff * (Q.roots.map (w - ·)).prod := fun w => by
    rw [aeval_def, ← eval_map, (IsAlgClosed.splits Q).eval_eq_prod_roots]
  rw [hev z, hev z']
  refine near_mul he (by simp) (near_multiset_prod he _ _ _ fun α hα => ?_)
  have halg : IsAlgebraic F α := ⟨P, hP, by
    rw [hQ, mem_roots_map_of_injective (algebraMap F Ω).injective hP] at hα
    rwa [aeval_def]⟩
  have := hz α halg
  simpa using this

end Near

/-! ### The isometry of [Tem3, Lemma 6.3.2] -/

section Isometry

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] {e : ℝ≥0}

/-- **A point at a positive distance is transcendental.** If `r > 0` and `r ≤ v (z - γ)` for each `γ` algebraic over `F`, then `z` is transcendental over `F`. -/
theorem transcendental_of_le_dist {F : Subfield Ω} {z : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) : Transcendental F z := fun h => by
  have := hz z h
  rw [sub_self, map_zero] at this
  exact absurd this (not_le.2 hr)

/-- **The distance is kept under a small perturbation** (Volume 9, Lemma 7.13.27, the claim `dist(z', F^a) = ρ`). If `r ≤ v (z - γ)` for each `γ` algebraic over `F` and `v (z' - z) ≤ e r` with `e < 1`, then `r ≤ v (z' - γ)` for each such `γ`. -/
theorem le_dist_of_near (he : e < 1) {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0}
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ))
    (hzz : Valued.v (z' - z) ≤ e * r) : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z' - γ) := by
  intro γ hγ
  have h1 : Valued.v ((z' - γ) - (z - γ)) ≤ e * Valued.v (z - γ) := by
    rw [sub_sub_sub_cancel_right]
    exact hzz.trans (by gcongr; exact hz γ hγ)
  rw [valuation_eq_of_near he h1]
  exact hz γ hγ

/-- **The isometry of [Tem3, Lemma 6.3.2] on `F(z)`** (Volume 9, Lemma 7.13.27). Let `F` be a subfield of `Ω`, let `r > 0` with `r ≤ v (z - γ)` for each `γ` algebraic over `F`, and let `v (z' - z) ≤ e r` with `e < 1`. Then there is an isomorphism `φ : F(z) → F(z')` over `F` with `φ z = z'`, `v (φ x) = v x` and `v (φ x - x) ≤ e v x` for each `x`. In additive notation `ρ = -log r` is a lower bound for `dist(z, F^a)` and `ν(φ x - x) ≥ ν(x) + ε` with `ε = -log e`. -/
theorem exists_isometry_of_lt_dist {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (he : e < 1)
    (hzz : Valued.v (z' - z) ≤ e * r) :
    ∃ φ : F⟮z⟯ ≃ₐ[F] F⟮z'⟯, (φ (AdjoinSimple.gen F z) : Ω) = z' ∧
      ∀ x : F⟮z⟯, Valued.v (φ x : Ω) = Valued.v (x : Ω) ∧
        Valued.v ((φ x : Ω) - x) ≤ e * Valued.v (x : Ω) := by
  have hT := transcendental_of_le_dist hr hz
  have hT' := transcendental_of_le_dist hr (le_dist_of_near he hz hzz)
  have hnear : ∀ γ : Ω, IsAlgebraic F γ → Valued.v (z' - z) ≤ e * Valued.v (z - γ) :=
    fun γ hγ => hzz.trans (by gcongr; exact hz γ hγ)
  refine ⟨(RatFunc.algEquivOfTranscendental z hT).symm.trans
    (RatFunc.algEquivOfTranscendental z' hT'), by simp, fun x => ?_⟩
  set u := (RatFunc.algEquivOfTranscendental z hT).symm x with hu
  have hx : (x : Ω) = aeval z u.num / aeval z u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply z hT u, hu, AlgEquiv.apply_symm_apply]
  have hφ : ((((RatFunc.algEquivOfTranscendental z hT).symm.trans
      (RatFunc.algEquivOfTranscendental z' hT')) x : F⟮z'⟯) : Ω) =
      aeval z' u.num / aeval z' u.denom := by
    rw [← RatFunc.algEquivOfTranscendental_apply z' hT' u]
    rfl
  have hb : Valued.v (aeval z' u.num / aeval z' u.denom - aeval z u.num / aeval z u.denom) ≤
      e * Valued.v (aeval z u.num / aeval z u.denom) := by
    simp only [div_eq_mul_inv]
    exact near_mul he (near_aeval he hnear _) (near_inv he (near_aeval he hnear _))
  rw [hφ, hx]
  exact ⟨valuation_eq_of_near he hb, hb⟩

/-- **The field `F(z)` as a set.** For a subfield `F` of `Ω`, the field `F⟮z⟯` is the subfield of `Ω` that `F` and `z` generate. -/
theorem coe_adjoin_simple (F : Subfield Ω) (z : Ω) :
    ((F⟮z⟯ : IntermediateField F Ω) : Set Ω) = Subfield.closure (insert z (F : Set Ω)) := by
  rw [← IntermediateField.coe_toSubfield, adjoin_toSubfield]
  congr 2
  ext w
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_insert_iff,
    SetLike.mem_coe]
  constructor
  · rintro (⟨a, rfl⟩ | rfl)
    · exact Or.inr a.2
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr rfl
    · exact Or.inl ⟨⟨w, h⟩, rfl⟩

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The approximation on the closures** (Volume 9, Lemma 7.13.27, the extension to the closures, which is [Tem3, Lemma 6.3.2]). Under the hypotheses of `exists_isometry_of_lt_dist`, each `a` in the closure of `F(z)` has an element `b` in the closure of `F(z')` with `v (b - a) ≤ e v a`. This is the form of the isometry on the closures that Lemma 7.13.28 uses. -/
theorem exists_near_of_lt_dist {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (he : e < 1)
    (hzz : Valued.v (z' - z) ≤ e * r) :
    ∀ a ∈ adjoinClosure F z, ∃ b ∈ adjoinClosure F z', Valued.v (b - a) ≤ e * Valued.v a := by
  obtain ⟨φ, -, hφ⟩ := exists_isometry_of_lt_dist hr hz he hzz
  intro a ha
  rcases eq_or_ne (e * Valued.v a) 0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with he0 | ha0
    · have hzz' : z' = z := by
        rw [he0, zero_mul] at hzz
        exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hzz zero_le))
      subst hzz'
      exact ⟨a, ha, by simp⟩
    · exact ⟨0, zero_mem _, by simp [(Valuation.zero_iff _).1 ha0]⟩
  · have hpos : 0 < e * Valued.v a := pos_iff_ne_zero.2 h0
    have ha' : a ∈ closure (Subfield.closure (insert z (F : Set Ω)) : Set Ω) := ha
    obtain ⟨c, hc, hac⟩ := mem_closure_iff_valuation.1 ha' _ hpos
    rw [← coe_adjoin_simple] at hc
    obtain ⟨-, hn⟩ := hφ ⟨c, hc⟩
    have hmem : ((φ ⟨c, hc⟩ : F⟮z'⟯) : Ω) ∈ Subfield.closure (insert z' (F : Set Ω)) := by
      rw [← SetLike.mem_coe, ← coe_adjoin_simple]
      exact (φ ⟨c, hc⟩).2
    refine ⟨φ ⟨c, hc⟩, Subfield.le_topologicalClosure _ hmem, ?_⟩
    have hca : Valued.v (c - a) ≤ e * Valued.v a := by
      rw [Valuation.map_sub_swap]
      exact hac.le
    have hvc : Valued.v c = Valued.v a := valuation_eq_of_near he hca
    have hsplit : (φ ⟨c, hc⟩ : Ω) - a = ((φ ⟨c, hc⟩ : Ω) - c) + (c - a) := by ring
    rw [hsplit]
    exact Valuation.map_add_le _ (hn.trans (by rw [hvc])) hca

end Isometry

/-! ### Subspaces of finite dimension and almost orthogonal bases -/

section Orthogonal

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- The scalar product of a subfield on `Ω` is the product in `Ω`. -/
theorem subfield_smul_eq (A : Subfield Ω) (c : A) (y : Ω) : c • y = (c : Ω) * y := rfl

/-- **A span over a smaller field.** If `A ≤ B`, then the span of `s` over `A` is in the span of `s` over `B`. -/
theorem mem_span_of_le {A B : Subfield Ω} (hAB : A ≤ B) {s : Set Ω} {ω : Ω}
    (h : ω ∈ Submodule.span A s) : ω ∈ Submodule.span B s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, hAB a.2⟩ : B) hx

/-- **A span in a field.** If `A ≤ L` and `s ⊆ L`, then the span of `s` over `A` is in `L`. -/
theorem mem_of_mem_span {A L : Subfield Ω} (hAL : A ≤ L) {s : Set Ω} (hs : s ⊆ L) {ω : Ω}
    (h : ω ∈ Submodule.span A s) : ω ∈ L := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hs hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem (hAL a.2) hx

/-- **A finite spanning family gives a finite degree.** If `B ≤ L` and each element of `L` is in the span over `B` of a finite family `y`, then `L` has a finite degree over `B`, at most the number of elements of `y`. The degree `[L : B]` is `Module.finrank B (Subfield.extendScalars hBL)`. -/
theorem finiteDimensional_of_subset_span {B L : Subfield Ω} (hBL : B ≤ L) {ι : Type*} [Fintype ι]
    (y : ι → Ω) (h : ∀ ω ∈ L, ω ∈ Submodule.span B (Set.range y)) :
    FiniteDimensional B (Subfield.extendScalars hBL) ∧
      finrank B (Subfield.extendScalars hBL) ≤ Fintype.card ι := by
  set V := Submodule.span B (Set.range y)
  let f : Subfield.extendScalars hBL →ₗ[B] V :=
    { toFun := fun ω => ⟨ω, h ω ω.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun t : V => (t : Ω)) hab)
  haveI : FiniteDimensional B V := FiniteDimensional.span_of_finite B (Set.finite_range y)
  exact ⟨FiniteDimensional.of_injective f hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans (finrank_range_le_card y)⟩

/-- **A finite degree gives a finite spanning family.** If `E` has a finite degree over `A`, then a family `x` of `finrank A E` elements of `E` spans `E` over `A`. -/
theorem exists_span_of_finiteDimensional {A : Subfield Ω} (E : IntermediateField A Ω)
    [FiniteDimensional A E] :
    ∃ x : Fin (finrank A E) → Ω, (∀ i, x i ∈ E) ∧
      ∀ ω ∈ E, ω ∈ Submodule.span A (Set.range x) := by
  let b := Module.finBasis A E
  refine ⟨fun i => (b i : Ω), fun i => (b i).2, fun ω hω => ?_⟩
  have h1 : (⟨ω, hω⟩ : E) ∈ Submodule.span A (Set.range b) := by rw [b.span_eq]; trivial
  have h2 := Submodule.mem_map_of_mem (f := E.val.toLinearMap) h1
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2

/-- **A larger base field.** If `A ≤ B ≤ L` and `L` has a finite degree over `A`, then `L` has a finite degree over `B`. -/
theorem finiteDimensional_of_le {A B L : Subfield Ω} (hAB : A ≤ B) (hAL : A ≤ L) (hBL : B ≤ L)
    [FiniteDimensional A (Subfield.extendScalars hAL)] :
    FiniteDimensional B (Subfield.extendScalars hBL) := by
  obtain ⟨x, -, hx⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hAL)
  exact (finiteDimensional_of_subset_span hBL x fun ω hω => mem_span_of_le hAB (hx ω hω)).1

/-- **The tower of finite degrees.** If `A ≤ B ≤ L`, `B` has a finite degree over `A` and `L` has a finite degree over `B`, then `L` has a finite degree over `A`. -/
theorem finiteDimensional_trans {A B L : Subfield Ω} (hAB : A ≤ B) (hBL : B ≤ L)
    [FiniteDimensional A (Subfield.extendScalars hAB)]
    [FiniteDimensional B (Subfield.extendScalars hBL)] :
    FiniteDimensional A (Subfield.extendScalars (hAB.trans hBL)) := by
  obtain ⟨x, -, hx⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hAB)
  obtain ⟨y, -, hy⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hBL)
  refine (finiteDimensional_of_subset_span (hAB.trans hBL) (fun ij : _ × _ => x ij.1 * y ij.2)
    fun ω hω => ?_).1
  have key : ∀ b ∈ B, ∀ j, b * y j ∈
      Submodule.span A (Set.range fun ij : _ × _ => x ij.1 * y ij.2) := by
    intro b hb j
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hx b hb)
    rw [← hd, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (hy ω hω)
  rw [← hc]
  exact Submodule.sum_mem _ fun j _ => key _ (c j).2 j

variable [CompleteSpace Ω]

/-- **Subspaces of finite dimension are closed** (Volume 9, Lemma 7.13.26, part 2, the fact (O6) of the route C report). Let `A` be a closed subfield of `Ω` with a valuation that is not trivial. Then each subspace of `Ω` of finite dimension over `A` is closed. The proof is the proof of `T3CompletionDegree.isClosed_submodule`. -/
theorem isClosed_submodule {A : Subfield Ω} (hA : IsClosed (A : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) (V : Submodule A Ω)
    [FiniteDimensional A V] : IsClosed (V : Set Ω) := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation Ω ℝ≥0)
  let : NormedField Ω := Valued.toNormedField Ω ℝ≥0
  obtain ⟨a, ha, ha0, ha1⟩ := hAv
  let : NontriviallyNormedField A := by
    refine NontriviallyNormedField.ofNormNeOne ⟨⟨a, ha⟩, ?_, ?_⟩
    · intro h
      have h' : a = 0 := congrArg Subtype.val h
      exact ha0 (by rw [h', map_zero])
    · show ‖a‖ ≠ 1
      exact fun h => ha1 (Valued.toNormedField.norm_eq_one_iff.1 h)
  have : CompleteSpace A := hA.completeSpace_coe
  exact V.closed_of_finiteDimensional

/-- **Almost orthogonal bases** (Volume 9, Lemma 7.13.26, part 1, which is [BGR, Proposition 2.6.1/3]). Let `A` be a closed subfield of `Ω` with a valuation that is not trivial, and let `l > 1`. Each finite family `x` in `Ω` has a family `y`, linearly independent over `A`, with the same span over `A`, such that `v (c i * y i) ≤ l v (∑ j, c j * y j)` for all coefficients `c j ∈ A`. In the notation of the handbook `t = 1 / l`. -/
theorem exists_orthogonal_basis {A : Subfield Ω} (hA : IsClosed (A : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) :
    ∀ {n : ℕ} {l : ℝ≥0}, 1 < l → ∀ x : Fin n → Ω, ∃ (m : ℕ) (y : Fin m → Ω),
      Submodule.span A (Set.range y) = Submodule.span A (Set.range x) ∧
      LinearIndependent A y ∧
      ∀ (c : Fin m → A) (i : Fin m),
        Valued.v ((c i : Ω) * y i) ≤ l * Valued.v (∑ j, (c j : Ω) * y j) := by
  intro n
  induction n with
  | zero =>
    intro l _ x
    refine ⟨0, Fin.elim0, ?_, linearIndependent_empty_type, fun c i => i.elim0⟩
    simp [Set.range_eq_empty]
  | succ n ih =>
    intro l hl x
    set l₁ := NNReal.sqrt l with hl₁def
    have hl₁ : 1 < l₁ := by
      rw [hl₁def, ← NNReal.sqrt_one]
      exact NNReal.sqrt_lt_sqrt.2 hl
    have hl₁l : l₁ * l₁ = l := NNReal.mul_self_sqrt l
    have hl₁le : l₁ ≤ l := by
      calc l₁ = l₁ * 1 := (mul_one _).symm
        _ ≤ l₁ * l₁ := by gcongr
        _ = l := hl₁l
    obtain ⟨m, y', hspan, hli, horth⟩ := ih hl₁ (Fin.init x)
    set S := Submodule.span A (Set.range y') with hS
    set w := x (Fin.last n) with hw
    have hrx : Set.range x = insert w (Set.range (Fin.init x)) := by
      have := Fin.range_snoc (Fin.init x) (x (Fin.last n))
      rwa [Fin.snoc_init_self] at this
    have hspanx : Submodule.span A (Set.range x) = Submodule.span A {w} ⊔ S := by
      rw [hrx, Submodule.span_insert, hspan]
    by_cases hwS : w ∈ S
    · refine ⟨m, y', ?_, hli, fun c i => (horth c i).trans (by gcongr)⟩
      rw [hspanx, sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hwS)]
    · haveI : FiniteDimensional A S := FiniteDimensional.span_of_finite A (Set.finite_range y')
      have hSc : IsClosed (S : Set Ω) := isClosed_submodule hA hAv S
      have hwc : w ∉ closure (S : Set Ω) := by rwa [hSc.closure_eq]
      rw [mem_closure_iff_valuation] at hwc
      push_neg at hwc
      obtain ⟨ε, hε, hεS⟩ := hwc
      set s := ⨅ u : S, Valued.v (w - u) with hsdef
      have hs : ε ≤ s := le_ciInf fun u => hεS u u.2
      have hspos : 0 < s := hε.trans_le hs
      obtain ⟨u, hu⟩ : ∃ u : S, Valued.v (w - u) < l₁ * s :=
        exists_lt_of_ciInf_lt (lt_mul_of_one_lt_left hspos hl₁)
      have hfar : ∀ t ∈ S, Valued.v (w - u) ≤ l₁ * Valued.v ((w - u) + t) := by
        intro t ht
        have h1 : s ≤ Valued.v (w - ((u : Ω) - t)) :=
          ciInf_le (OrderBot.bddBelow _) (⟨(u : Ω) - t, S.sub_mem u.2 ht⟩ : S)
        calc Valued.v (w - u) ≤ l₁ * s := hu.le
          _ ≤ l₁ * Valued.v (w - ((u : Ω) - t)) := by gcongr
          _ = l₁ * Valued.v ((w - u) + t) := by ring_nf
      have hwu : w - u ∉ S := fun h => hwS (by simpa using S.add_mem h u.2)
      refine ⟨m + 1, Fin.snoc y' (w - u), ?_, ?_, fun c i => ?_⟩
      · rw [Fin.range_snoc, Submodule.span_insert, hspanx]
        apply le_antisymm
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self w))
            (Submodule.mem_sup_right u.2)
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have h5 : (w - u) + (u : Ω) ∈ Submodule.span A {w - u} ⊔ S :=
            Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
              (Submodule.mem_sup_right u.2)
          rwa [sub_add_cancel] at h5
      · exact linearIndependent_finSnoc.2 ⟨hli, hwu⟩
      · set U := ∑ j : Fin m, (c (Fin.castSucc j) : Ω) * y' j with hU
        have hUS : U ∈ S := Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ (c (Fin.castSucc j)) (Submodule.subset_span ⟨j, rfl⟩)
        have hX : ∑ j, (c j : Ω) * (Fin.snoc y' (w - u) : Fin (m + 1) → Ω) j =
            U + (c (Fin.last m) : Ω) * (w - u) := by
          rw [Fin.sum_univ_castSucc]
          simp [hU]
        rw [hX]
        have hlast : Valued.v ((c (Fin.last m) : Ω) * (w - u)) ≤
            l₁ * Valued.v (U + (c (Fin.last m) : Ω) * (w - u)) := by
          rcases eq_or_ne (c (Fin.last m)) 0 with h0 | h0
          · simp [h0]
          · have hc0 : (c (Fin.last m) : Ω) ≠ 0 := fun h => h0 (Subtype.ext h)
            have hmem : (c (Fin.last m) : Ω)⁻¹ * U ∈ S :=
              Submodule.smul_mem _ (c (Fin.last m))⁻¹ hUS
            have h2 := hfar _ hmem
            have h3 : U + (c (Fin.last m) : Ω) * (w - u) =
                (c (Fin.last m) : Ω) * ((w - u) + (c (Fin.last m) : Ω)⁻¹ * U) := by
              field_simp
              ring
            rw [h3, map_mul, map_mul]
            calc Valued.v (c (Fin.last m) : Ω) * Valued.v (w - u)
                ≤ Valued.v (c (Fin.last m) : Ω) *
                    (l₁ * Valued.v ((w - u) + (c (Fin.last m) : Ω)⁻¹ * U)) := by gcongr
              _ = l₁ * (Valued.v (c (Fin.last m) : Ω) *
                    Valued.v ((w - u) + (c (Fin.last m) : Ω)⁻¹ * U)) := by ring
        have hUle : Valued.v U ≤ l₁ * Valued.v (U + (c (Fin.last m) : Ω) * (w - u)) := by
          have h4 : U = (U + (c (Fin.last m) : Ω) * (w - u)) +
              (-((c (Fin.last m) : Ω) * (w - u))) := by ring
          conv_lhs => rw [h4]
          refine Valuation.map_add_le _ ?_ (by rw [Valuation.map_neg]; exact hlast)
          exact le_mul_of_one_le_left zero_le hl₁.le
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last]
          exact hlast.trans (by gcongr)
        · simp only [Fin.snoc_castSucc]
          calc Valued.v ((c (Fin.castSucc j) : Ω) * y' j) ≤ l₁ * Valued.v U :=
                horth (fun j => c (Fin.castSucc j)) j
            _ ≤ l₁ * (l₁ * Valued.v (U + (c (Fin.last m) : Ω) * (w - u))) := by gcongr
            _ = l * Valued.v (U + (c (Fin.last m) : Ω) * (w - u)) := by
              rw [← mul_assoc, hl₁l]

/-- **The degree over a near subfield is not larger** (Volume 9, Lemma 7.13.28, one inequality, which is [Tem3, Lemma 6.3.3]). Let `A, B ≤ L` be closed subfields of `Ω`, and let `A` have a valuation that is not trivial. Let each `a ∈ A` have `b ∈ B` with `v (b - a) ≤ e v a`, with `e < 1`. If `[L : A]` is finite, then `[L : B]` is finite and `[L : B] ≤ [L : A]`. The proof takes an almost orthogonal basis `y` of `L` over `A` with constant `l`, `l e < 1` (Lemma 7.13.26), and shows by iteration that each element of `L` is a limit of elements of the span of `y` over `B`. This span is closed. -/
theorem finrank_le_of_near {A B L : Subfield Ω} (hAL : A ≤ L) (hBL : B ≤ L)
    (hA : IsClosed (A : Set Ω)) (hB : IsClosed (B : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    [FiniteDimensional A (Subfield.extendScalars hAL)] {e : ℝ≥0} (he : e < 1)
    (hnear : ∀ a ∈ A, ∃ b ∈ B, Valued.v (b - a) ≤ e * Valued.v a) :
    FiniteDimensional B (Subfield.extendScalars hBL) ∧
      finrank B (Subfield.extendScalars hBL) ≤ finrank A (Subfield.extendScalars hAL) := by
  obtain ⟨x, hxL, hx⟩ := exists_span_of_finiteDimensional (Subfield.extendScalars hAL)
  obtain ⟨l, hl, hle⟩ := T3SplitCriterion.exists_one_lt_mul_lt he
  obtain ⟨m, y, hspan, hli, horth⟩ := exists_orthogonal_basis hA hAv hl x
  have hm : m ≤ finrank A (Subfield.extendScalars hAL) := by
    have h1 := finrank_span_eq_card hli
    rw [hspan, Fintype.card_fin] at h1
    have h2 := finrank_range_le_card (R := A) x
    rw [Fintype.card_fin] at h2
    calc m = finrank A (Submodule.span A (Set.range x)) := h1.symm
      _ ≤ _ := h2
  have hyA : ∀ ω ∈ L, ω ∈ Submodule.span A (Set.range y) := fun ω hω => hspan ▸ hx ω hω
  have hyL : ∀ i, y i ∈ L := fun i => mem_of_mem_span hAL (Set.range_subset_iff.2 fun j => hxL j)
    (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hBv := exists_ne_of_near he hnear hAv
  set V := Submodule.span B (Set.range y) with hV
  haveI : FiniteDimensional B V := FiniteDimensional.span_of_finite B (Set.finite_range y)
  have hVc : IsClosed (V : Set Ω) := isClosed_submodule hB hBv V
  have hstep : ∀ ω ∈ L, ∃ ω' ∈ V, ω - ω' ∈ L ∧ Valued.v (ω - ω') ≤ l * e * Valued.v ω := by
    intro ω hω
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 (hyA ω hω)
    choose b hbB hb using fun i => hnear (c i) (c i).2
    have hmemL : ∑ i, (⟨b i, hbB i⟩ : B) • y i ∈ L :=
      sum_mem fun i _ => mul_mem (hBL (hbB i)) (hyL i)
    refine ⟨∑ i, (⟨b i, hbB i⟩ : B) • y i,
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩),
      sub_mem hω hmemL, ?_⟩
    have hdiff : ω - ∑ i, (⟨b i, hbB i⟩ : B) • y i = ∑ i, ((c i : Ω) - b i) * y i := by
      rw [← hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (c i : Ω) * y i - b i * y i = ((c i : Ω) - b i) * y i
      ring
    rw [hdiff, ← hc]
    apply Valuation.map_sum_le
    intro i _
    have h1 := hb i
    rw [Valuation.map_sub_swap] at h1
    calc Valued.v (((c i : Ω) - b i) * y i) = Valued.v ((c i : Ω) - b i) * Valued.v (y i) :=
          map_mul _ _ _
      _ ≤ e * Valued.v (c i : Ω) * Valued.v (y i) := by gcongr
      _ = e * Valued.v ((c i : Ω) * y i) := by rw [map_mul, mul_assoc]
      _ ≤ e * (l * Valued.v (∑ j, (c j : Ω) * y j)) := by gcongr; exact horth c i
      _ = l * e * Valued.v (∑ j, c j • y j) := by
        show _ = l * e * Valued.v (∑ j, (c j : Ω) * y j)
        ring
  have hiter : ∀ ω ∈ L, ∀ j : ℕ, ∃ u ∈ V, ω - u ∈ L ∧
      Valued.v (ω - u) ≤ (l * e) ^ j * Valued.v ω := by
    intro ω hω j
    induction j with
    | zero => exact ⟨0, zero_mem _, by simpa using hω, by simp⟩
    | succ j ih =>
      obtain ⟨u, huV, huL, hu⟩ := ih
      obtain ⟨u', hu'V, hu'L, hu'⟩ := hstep _ huL
      refine ⟨u + u', add_mem huV hu'V, by rw [← sub_sub]; exact hu'L, ?_⟩
      rw [← sub_sub]
      calc Valued.v (ω - u - u') ≤ l * e * Valued.v (ω - u) := hu'
        _ ≤ l * e * ((l * e) ^ j * Valued.v ω) := by gcongr
        _ = (l * e) ^ (j + 1) * Valued.v ω := by ring
  have hmemV : ∀ ω ∈ L, ω ∈ V := by
    intro ω hω
    rcases eq_or_ne (Valued.v ω) 0 with h0 | h0
    · rw [(Valuation.zero_iff _).1 h0]
      exact zero_mem _
    have hω' : ω ∈ closure (V : Set Ω) := by
      rw [mem_closure_iff_valuation]
      intro ε hε
      obtain ⟨j, hj⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 h0)) hle
      obtain ⟨u, huV, -, hu⟩ := hiter ω hω j
      refine ⟨u, huV, hu.trans_lt ?_⟩
      calc (l * e) ^ j * Valued.v ω < ε / Valued.v ω * Valued.v ω :=
            mul_lt_mul_of_pos_right hj (pos_iff_ne_zero.2 h0)
        _ = ε := div_mul_cancel₀ _ h0
    rw [hVc.closure_eq] at hω'
    exact hω'
  obtain ⟨hfd, hcard⟩ := finiteDimensional_of_subset_span hBL y hmemV
  rw [Fintype.card_fin] at hcard
  exact ⟨hfd, hcard.trans hm⟩

/-- **Near subfields give the same degree** (Volume 9, Lemma 7.13.28, which is [Tem3, Lemma 6.3.3], Lemma 1.16 of the route C report). Let `A, B ≤ L` be closed subfields of `Ω`, and let `A` have a valuation that is not trivial. Let each `a ∈ A` have `b ∈ B` with `v (b - a) ≤ e v a`, and let each `b ∈ B` have `a ∈ A` with `v (a - b) ≤ e v b`, with `e < 1`. If `[L : A]` is finite, then `[L : B]` is finite and `[L : B] = [L : A]`. An isometric isomorphism `φ : A → B` with `v (φ a - a) ≤ e v a`, as in the handbook, gives the two hypotheses of nearness. -/
theorem finrank_eq_of_near {A B L : Subfield Ω} (hAL : A ≤ L) (hBL : B ≤ L)
    (hA : IsClosed (A : Set Ω)) (hB : IsClosed (B : Set Ω))
    (hAv : ∃ a ∈ A, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    [FiniteDimensional A (Subfield.extendScalars hAL)] {e : ℝ≥0} (he : e < 1)
    (hAB : ∀ a ∈ A, ∃ b ∈ B, Valued.v (b - a) ≤ e * Valued.v a)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, Valued.v (a - b) ≤ e * Valued.v b) :
    FiniteDimensional B (Subfield.extendScalars hBL) ∧
      finrank B (Subfield.extendScalars hBL) = finrank A (Subfield.extendScalars hAL) := by
  obtain ⟨hfd, h1⟩ := finrank_le_of_near hAL hBL hA hB hAv he hAB
  haveI := hfd
  obtain ⟨-, h2⟩ := finrank_le_of_near hBL hAL hB hA (exists_ne_of_near he hAB hAv) he hBA
  exact ⟨hfd, le_antisymm h1 h2⟩

end Orthogonal

/-! ### The degree over the closure of `k(x)`: [Tem3, Corollary 6.3.4] -/

section Corollary

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]

/-- **The distance is kept under a perturbation that is smaller than the distance.** If `r ≤ v (z - γ)` for each `γ` algebraic over `F` and `v (z' - z) < r`, then `r ≤ v (z' - γ)` for each such `γ`. -/
theorem le_dist_of_lt {F : Subfield Ω} {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (hzz : Valued.v (z' - z) < r) :
    ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z' - γ) :=
  le_dist_of_near ((div_lt_one hr).2 hzz) hz (div_mul_cancel₀ _ hr.ne').ge

/-- **The degree over the closure of `F(z)` is kept under a small perturbation** (Volume 9, Lemmas 7.13.27 and 7.13.28 together, which is the step of [Tem3, Corollary 6.3.4] with `x'`). Let `F` be a subfield of `Ω` with a valuation that is not trivial, let `r > 0` with `r ≤ v (z - γ)` for each `γ` algebraic over `F`, and let `v (z' - z) < r`. Let `L` contain the closures of `F(z)` and of `F(z')`. If `[L : cl F(z)]` is finite, then `[L : cl F(z')]` is finite and the two degrees are equal. -/
theorem finrank_adjoinClosure_eq_of_lt_dist {F L : Subfield Ω}
    (hFv : ∃ a ∈ F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) {z z' : Ω} {r : ℝ≥0} (hr : 0 < r)
    (hz : ∀ γ : Ω, IsAlgebraic F γ → r ≤ Valued.v (z - γ)) (hzz : Valued.v (z' - z) < r)
    (hzL : adjoinClosure F z ≤ L) (hz'L : adjoinClosure F z' ≤ L)
    [FiniteDimensional (adjoinClosure F z) (Subfield.extendScalars hzL)] :
    FiniteDimensional (adjoinClosure F z') (Subfield.extendScalars hz'L) ∧
      finrank (adjoinClosure F z') (Subfield.extendScalars hz'L) =
        finrank (adjoinClosure F z) (Subfield.extendScalars hzL) := by
  have he : Valued.v (z' - z) / r < 1 := (div_lt_one hr).2 hzz
  have hzz' : Valued.v (z' - z) ≤ Valued.v (z' - z) / r * r := (div_mul_cancel₀ _ hr.ne').ge
  have hz' := le_dist_of_near he hz hzz'
  have hzz'' : Valued.v (z - z') ≤ Valued.v (z' - z) / r * r := by
    rw [Valuation.map_sub_swap]
    exact hzz'
  obtain ⟨a, ha, ha0, ha1⟩ := hFv
  exact finrank_eq_of_near hzL hz'L (isClosed_adjoinClosure _ _) (isClosed_adjoinClosure _ _)
    ⟨a, le_adjoinClosure _ _ ha, ha0, ha1⟩ he (exists_near_of_lt_dist hr hz he hzz')
    (exists_near_of_lt_dist hr hz' he hzz'')

/-- **Algebraic elements along a ring map.** If `f : R → S` is injective and compatible with the maps to `Ω`, then each element of `Ω` that is algebraic over `R` is algebraic over `S`. -/
theorem isAlgebraic_of_ringHom {R S : Type*} [CommRing R] [CommRing S] [Algebra R Ω]
    [Algebra S Ω] (f : R →+* S) (hf : Function.Injective f)
    (hfΩ : ∀ a, algebraMap S Ω (f a) = algebraMap R Ω a) {β : Ω} (h : IsAlgebraic R β) :
    IsAlgebraic S β := by
  obtain ⟨P, hP, hPβ⟩ := h
  refine ⟨P.map f, (Polynomial.map_ne_zero_iff hf).2 hP, ?_⟩
  have hcomp : (algebraMap S Ω).comp f = algebraMap R Ω := RingHom.ext hfΩ
  rw [aeval_def, eval₂_map, hcomp, ← aeval_def]
  exact hPβ

/-- **Algebraic elements over a larger subfield.** If `R ≤ S` and `β` is algebraic over `R`, then `β` is algebraic over `S`. -/
theorem isAlgebraic_of_le {R S : Subfield Ω} (h : R ≤ S) {β : Ω} (hβ : IsAlgebraic R β) :
    IsAlgebraic S β :=
  isAlgebraic_of_ringHom (Subfield.inclusion h)
    (fun a b hab => Subtype.ext (congrArg (fun t : S => (t : Ω)) hab)) (fun _ => rfl) hβ

/-- **An intermediate field and its subfield.** An element of `Ω` is algebraic over `E` if and only if it is algebraic over the subfield `E.toSubfield`. -/
theorem isAlgebraic_toSubfield_iff {K : Type*} [Field K] [Algebra K Ω]
    (E : IntermediateField K Ω) {β : Ω} : IsAlgebraic E.toSubfield β ↔ IsAlgebraic E β :=
  ⟨isAlgebraic_of_ringHom (R := E.toSubfield) (S := E)
      { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
      (fun a b hab => Subtype.ext (congrArg (fun t : E => (t : Ω)) hab)) (fun _ => rfl),
    isAlgebraic_of_ringHom (R := E) (S := E.toSubfield)
      { toFun := fun a => ⟨a, a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
      (fun a b hab => Subtype.ext (congrArg (fun t : E.toSubfield => (t : Ω)) hab))
      (fun _ => rfl)⟩

/-- **The exchange of two transcendental elements.** Let `x'` be transcendental over `k` and algebraic over `k(y)`. Then `y` is algebraic over `k(x')`. This is the exchange property of algebraic independence. -/
theorem isAlgebraic_of_exchange {k : Subfield Ω} {x' y : Ω} (hx' : Transcendental k x')
    (h : IsAlgebraic k⟮y⟯ x') : IsAlgebraic k⟮x'⟯ y := by
  by_contra hy
  have h1 : AlgebraicIndepOn k id {x'} :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun i : ({x'} : Set Ω) => id (i : Ω))
      (⟨x', Set.mem_singleton x'⟩ : ({x'} : Set Ω))).2 hx'
  have hyx : y ∉ ({x'} : Set Ω) := by
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    rw [hmem] at hy
    exact hy (by simpa using isAlgebraic_algebraMap (R := k⟮x'⟯) (A := Ω) (AdjoinSimple.gen k x'))
  have h2 : AlgebraicIndepOn k id (insert y {x'}) := by
    refine (AlgebraicIndepOn.insert_iff hyx).2 ⟨h1, ?_⟩
    rw [Set.image_id]
    exact IntermediateField.transcendental_adjoin_iff.1 hy
  have hxy : x' ∉ ({y} : Set Ω) := fun hmem =>
    hyx (Set.mem_singleton_iff.2 (Set.mem_singleton_iff.1 hmem).symm)
  rw [Set.pair_comm] at h2
  have h3 := ((AlgebraicIndepOn.insert_iff hxy).1 h2).2
  rw [Set.image_id] at h3
  exact h3 (IntermediateField.isAlgebraic_adjoin_iff.1 h)

/-- **Finiteness over the closure of `k(x)`** (route C report, Corollary 1.17, which is [Tem3, Corollary 6.3.4]). Volume 9, Section 7.13, does not prove this statement, and its assembly does not use it. The proof of Theorem A in the route C report uses it. Let `Ω` be algebraically closed and complete, of characteristic `p`, and let `k` be a subfield with a valuation that is not trivial. Let `L` be a subfield of `Ω` that contains the closure of `k(y)` and has a finite degree over it. Let `x` be an element with `s ≤ v (x - γ)` for each `γ` algebraic over `k`, with `s > 0`, and let `L` contain the closure of `k(x)`. Then `L` has a finite degree over the closure of `k(x)`.

The handbook also asks that `k` is closed and that `y` has a positive distance to `k^a`. The proof below does not use these two conditions. -/
theorem finiteDimensional_over_closure_adjoin (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]
    {k L : Subfield Ω} (hkv : ∃ a ∈ k, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) {y x : Ω}
    (hyL : adjoinClosure k y ≤ L)
    [FiniteDimensional (adjoinClosure k y) (Subfield.extendScalars hyL)]
    (hxL : adjoinClosure k x ≤ L) {s : ℝ≥0} (hs : 0 < s)
    (hx : ∀ γ : Ω, IsAlgebraic k γ → s ≤ Valued.v (x - γ)) :
    FiniteDimensional (adjoinClosure k x) (Subfield.extendScalars hxL) := by
  classical
  set Kc := adjoinClosure k y with hKc
  set K₀ := Subfield.closure (insert y (k : Set Ω)) with hK₀
  have hkKc : k ≤ Kc := le_adjoinClosure k y
  have hKcv : ∃ a ∈ Kc, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
    obtain ⟨a, ha, h⟩ := hkv
    exact ⟨a, hkKc ha, h⟩
  -- Step 1: a power `x₁` of `x` is separable over `Kc`.
  have hxLm : x ∈ L := hxL (mem_adjoinClosure k x)
  have hint : IsIntegral Kc x :=
    (IsIntegral.of_finite Kc (⟨x, hxLm⟩ : Subfield.extendScalars hyL)).algebraMap
  haveI : CharP Kc p := Subfield.charP Kc p
  obtain ⟨n, g, hg, hgn⟩ :=
    exists_separable_of_irreducible p (minpoly.irreducible hint) hp.out.ne_zero
  set x₁ := x ^ p ^ n with hx₁
  have hgx : aeval x₁ g = 0 := by
    have := minpoly.aeval Kc x
    rwa [← hgn, expand_aeval] at this
  have hsep : IsSeparable Kc x₁ := hg.of_dvd (minpoly.dvd Kc x₁ hgx)
  -- Step 2: a field `K₀(β)` that is dense in `L₁ = Kc(x₁)`.
  have hK₀Kc : K₀ ≤ Kc := Subfield.le_topologicalClosure _
  obtain ⟨β, hβ, -, hcl⟩ := T3FiniteConstants.exists_finite_constants hK₀Kc
    (isClosed_adjoinClosure k y) hKcv (fun _ h => h) hsep
  set L₁ : Subfield Ω := (Kc⟮x₁⟯).toSubfield with hL₁
  have hL₁c : (L₁ : Set Ω) = closure (K₀⟮β⟯ : Set Ω) := hcl.symm
  have hL₁closed : IsClosed (L₁ : Set Ω) := by
    rw [hL₁c]
    exact isClosed_closure
  have hx₁L₁ : x₁ ∈ L₁ := mem_adjoin_simple_self Kc x₁
  have hKcL₁ : Kc ≤ L₁ := fun a ha => (Kc⟮x₁⟯).algebraMap_mem ⟨a, ha⟩
  have hkL₁ : k ≤ L₁ := hkKc.trans hKcL₁
  have hL₁L : L₁ ≤ L := by
    intro a ha
    have ha' : a ∈ ((Kc⟮x₁⟯ : IntermediateField Kc Ω) : Set Ω) := ha
    rw [coe_adjoin_simple] at ha'
    exact Subfield.closure_le.2 (Set.insert_subset (pow_mem hxLm _) fun b hb => hyL hb) ha'
  -- Step 3: the distance from `x₁` to `k^a` is at least `s ^ p ^ n`.
  have hpn : 0 < p ^ n := pow_pos hp.out.pos n
  have hx₁d : ∀ γ : Ω, IsAlgebraic k γ → s ^ p ^ n ≤ Valued.v (x₁ - γ) := by
    intro γ hγ
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq γ hpn
    have hδa : IsAlgebraic k δ := IsAlgebraic.of_pow hpn (by rw [hδ]; exact hγ)
    rw [hx₁, ← hδ, ← sub_pow_char_pow (p := p), map_pow]
    gcongr
    exact hx δ hδa
  have hs₁ : 0 < s ^ p ^ n := pow_pos hs _
  -- Step 4: an element `x'` of `K₀(β)` near `x₁`.
  have hx₁cl : x₁ ∈ closure (K₀⟮β⟯ : Set Ω) := by
    rw [← hL₁c]
    exact hx₁L₁
  obtain ⟨x', hx'β, hx'lt⟩ := mem_closure_iff_valuation.1 hx₁cl _ hs₁
  have hx'd : ∀ γ : Ω, IsAlgebraic k γ → s ^ p ^ n ≤ Valued.v (x' - γ) :=
    le_dist_of_lt hs₁ hx₁d (by rw [Valuation.map_sub_swap]; exact hx'lt)
  have hx'T : Transcendental k x' := transcendental_of_le_dist hs₁ hx'd
  -- Step 5: `y` and `β` are algebraic over `F₁ = k(x')`.
  have hβint : IsIntegral K₀ β := hβ.isIntegral
  have hx'alg : IsAlgebraic K₀ x' := by
    haveI := isAlgebraic_adjoin_simple hβint
    exact IntermediateField.isAlgebraic_iff.1
      (Algebra.IsAlgebraic.isAlgebraic (R := K₀) (⟨x', hx'β⟩ : K₀⟮β⟯))
  have hK₀y : K₀ ≤ (k⟮y⟯).toSubfield := by
    intro a ha
    show a ∈ ((k⟮y⟯ : IntermediateField k Ω) : Set Ω)
    rw [coe_adjoin_simple]
    exact ha
  have hyalg : IsAlgebraic k⟮x'⟯ y :=
    isAlgebraic_of_exchange hx'T ((isAlgebraic_toSubfield_iff _).1 (isAlgebraic_of_le hK₀y hx'alg))
  set F₁ : Subfield Ω := (k⟮x'⟯).toSubfield with hF₁
  have hyF₁ : IsAlgebraic F₁ y := (isAlgebraic_toSubfield_iff _).2 hyalg
  have hkF₁ : k ≤ F₁ := fun a ha => (k⟮x'⟯).algebraMap_mem ⟨a, ha⟩
  have hK₀E : K₀ ≤ (F₁⟮y⟯).toSubfield := Subfield.closure_le.2
    (Set.insert_subset (mem_adjoin_simple_self F₁ y) fun a ha => (F₁⟮y⟯).algebraMap_mem ⟨a, hkF₁ ha⟩)
  have hβE : IsAlgebraic F₁⟮y⟯ β :=
    (isAlgebraic_toSubfield_iff _).1 (isAlgebraic_of_le hK₀E hβint.isAlgebraic)
  haveI : Algebra.IsAlgebraic F₁ F₁⟮y⟯ := isAlgebraic_adjoin_simple hyF₁.isIntegral
  have hβF₁ : IsAlgebraic F₁ β := IsAlgebraic.restrictScalars F₁ hβE
  -- Step 6: `L₁` has a finite degree over the closure of `k(x')`.
  set M := IntermediateField.adjoin F₁ ({y, β} : Set Ω) with hM
  haveI : FiniteDimensional F₁ M := IntermediateField.finiteDimensional_adjoin (by
    intro z hz
    rcases hz with rfl | rfl
    · exact hyF₁.isIntegral
    · exact hβF₁.isIntegral)
  have hkM : ∀ a ∈ k, a ∈ M := fun a ha => M.algebraMap_mem ⟨a, hkF₁ ha⟩
  have hK₀M : ∀ a ∈ K₀, a ∈ M := fun a ha =>
    (Subfield.closure_le (t := M.toSubfield)).2
      (Set.insert_subset (subset_adjoin F₁ _ (by simp)) hkM) ha
  have hβK₀M : (K₀⟮β⟯ : Set Ω) ⊆ M := by
    rw [coe_adjoin_simple]
    exact (Subfield.closure_le (t := M.toSubfield)).2
      (Set.insert_subset (subset_adjoin F₁ _ (by simp)) hK₀M)
  set B := adjoinClosure k x' with hB
  have hF₁B : F₁ ≤ B := by
    intro a ha
    have ha' : a ∈ ((k⟮x'⟯ : IntermediateField k Ω) : Set Ω) := ha
    rw [coe_adjoin_simple] at ha'
    exact Subfield.le_topologicalClosure _ ha'
  have hBv : ∃ a ∈ B, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 := by
    obtain ⟨a, ha, h⟩ := hkv
    exact ⟨a, le_adjoinClosure k x' ha, h⟩
  obtain ⟨w, -, hw⟩ := exists_span_of_finiteDimensional M
  haveI : FiniteDimensional B (Submodule.span B (Set.range w)) :=
    FiniteDimensional.span_of_finite B (Set.finite_range w)
  have hVc := isClosed_submodule (isClosed_adjoinClosure k x') hBv (Submodule.span B (Set.range w))
  have hL₁V : ∀ ω ∈ L₁, ω ∈ Submodule.span B (Set.range w) := by
    intro ω hω
    have h1 : ω ∈ closure (K₀⟮β⟯ : Set Ω) := by
      rw [← hL₁c]
      exact hω
    have h2 : closure (K₀⟮β⟯ : Set Ω) ⊆ (Submodule.span B (Set.range w) : Set Ω) := by
      rw [← hVc.closure_eq]
      exact closure_mono fun z hz => mem_span_of_le hF₁B (hw z (hβK₀M hz))
    exact h2 h1
  have hx'L₁ : x' ∈ L₁ := by
    show x' ∈ (L₁ : Set Ω)
    rw [hL₁c]
    exact subset_closure hx'β
  have hBL₁ : B ≤ L₁ := adjoinClosure_le hkL₁ hx'L₁ hL₁closed
  haveI : FiniteDimensional B (Subfield.extendScalars hBL₁) :=
    (finiteDimensional_of_subset_span hBL₁ w hL₁V).1
  -- Step 7: the perturbation from `x'` to `x₁`, the tower, and the passage from `x₁` to `x`.
  have hx₁L₁' : adjoinClosure k x₁ ≤ L₁ := adjoinClosure_le hkL₁ hx₁L₁ hL₁closed
  obtain ⟨hfd₁, -⟩ := finrank_adjoinClosure_eq_of_lt_dist hkv hs₁ hx'd hx'lt hBL₁ hx₁L₁'
  haveI := hfd₁
  haveI : FiniteDimensional L₁ (Subfield.extendScalars hL₁L) :=
    finiteDimensional_of_le hKcL₁ hyL hL₁L
  haveI := finiteDimensional_trans hx₁L₁' hL₁L
  have hx₁x : adjoinClosure k x₁ ≤ adjoinClosure k x :=
    adjoinClosure_le (le_adjoinClosure k x) (pow_mem (mem_adjoinClosure k x) _)
      (isClosed_adjoinClosure k x)
  exact finiteDimensional_of_le hx₁x (hx₁L₁'.trans hL₁L) hxL

end Corollary

end T3OrthogonalPerturb

end Singularity
