/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.BaseBound
import Singularity.Flows.Proof.Wound.SeparableClosureLift

/-!
# Woundness along a ring map that keeps a `p`-basis

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), on the end
level of Route E. Let `φ : k₀ → k₁` be a ring map of fields of characteristic `p`, carrying a finite
absolute `p`-basis `u` of `k₀` into a finite absolute `p`-basis `φ ∘ u ⊔ b` of `k₁`. If `J` is a
wound set of polynomials of bounded total degree over `k₀`, then its image `φ J` is wound over
`k₁`.

## Main results

* `Singularity.Wound.Stabilizes.map_eq_of_boundedTotalDegree`: a lower unitriangular matrix that
  stabilizes the span of a set of bounded total degree carries that span onto itself.
* `Singularity.Wound.exists_one_lt_absVal_eval₂_inv`: a nonconstant unitriangular curve with
  constant term `1` has an entry of absolute value above `1` at `t⁻¹`.
* `Singularity.Wound.IsWound.map_of_isAbsolutePBasis`: woundness passes along `φ`.

## The proof

Let `K` be the separable closure of `k₁` and `E = K((t^ℝ))`. The images of `φ ∘ u ⊔ b` in `K`
form an absolute `p`-basis, since `K` is separable over `k₁`, and their constants form an
orthonormal `p`-basis of `E`. Let `γ` be a lower unitriangular curve over `K[X]` with constant
term `1` that stabilizes the span of `φ J`. Its value `τ` at `t⁻¹` is a lower unitriangular
matrix over `E` that carries the span of `J` onto itself, along the composite `k₀ → E`. The bound
on wound transporters (`Singularity.Wound.unitriangularNormLeOneOfWound`) gives `|τ| ≤ 1`. A
nonconstant entry of `γ` with leading power `X^n` gives an entry of `τ` with a term `t^(-n)`, of
absolute value above `1`. So `γ = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

namespace Wound

universe u

variable {m : ℕ}

/-- A lower unitriangular matrix that stabilizes the span of a set of bounded total degree
carries that span onto itself. -/
theorem Stabilizes.map_eq_of_boundedTotalDegree {κ L : Type*} [Field κ] [Field L] {φ : κ →+* L}
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J)
    {g : Matrix (Fin m) (Fin m) L} (hg : IsLowerUnitriangular g) (hs : Stabilizes φ J g) :
    (spanMap φ J).map (linearSubst g).toLinearMap = spanMap φ J := by
  obtain ⟨s, hspan⟩ := hJ.span_fg
  have hinv : Stabilizes φ J g⁻¹ := (stabilizes_congr_span hspan).mp
    (Stabilizes.inv_of_finite s.finite_toSet hg ((stabilizes_congr_span hspan).mpr hs))
  refine le_antisymm ?_ fun G hG => ?_
  · rintro _ ⟨G, hG, rfl⟩
    exact hs G hG
  · exact Submodule.mem_map.2 ⟨_, hinv G hG, hg.linearSubst_apply_inv G⟩

/-- Stabilizing the span of an image `φ J` is stabilizing the span of `J` along the composite. -/
theorem stabilizes_image_map {κ R S : Type*} [CommRing κ] [CommRing R] [CommRing S]
    (φ : κ →+* R) (f : R →+* S) (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) S) :
    Stabilizes f (MvPolynomial.map φ '' J) g ↔ Stabilizes (f.comp φ) J g := by
  simp only [Stabilizes, spanMap, Set.image_image, MvPolynomial.map_map]

/-- The coefficient of `t^(-n)` in the value of a polynomial at `t⁻¹` is its coefficient of
`X^n`. -/
theorem coeff_eval₂_single_neg_one {κ : Type*} [Field κ] (f : Polynomial κ) (n : ℕ) :
    (f.eval₂ HahnSeries.C (HahnSeries.single (-1 : ℝ) (1 : κ))).coeff (-(n : ℝ)) =
      f.coeff n := by
  classical
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [Polynomial.eval₂_add, HahnSeries.coeff_add, hf, hg, Polynomial.coeff_add]
  | monomial k c =>
    rw [Polynomial.eval₂_monomial, HahnSeries.single_pow, one_pow, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases h : k = n
    · subst h
      simp
    · have h' : -(n : ℝ) ≠ k • (-1 : ℝ) := by
        rw [nsmul_eq_mul, mul_neg_one, ne_eq, neg_inj, Nat.cast_inj]
        exact Ne.symm h
      simp [h, h', Ne.symm h]

/-- **A nonconstant curve is large at `t⁻¹`.** If a matrix `γ` over `κ[X]` has constant term `1`
and `γ ≠ 1`, then some entry of `γ` has absolute value above `1` at `t⁻¹`. -/
theorem exists_one_lt_absVal_eval₂_inv {κ : Type*} [Field κ]
    {γ : Matrix (Fin m) (Fin m) (Polynomial κ)} (h0 : γ.map Polynomial.constantCoeff = 1)
    (hγ : γ ≠ 1) :
    ∃ a l, 1 < Charts.absVal ((γ a l).eval₂ HahnSeries.C (HahnSeries.single (-1 : ℝ) (1 : κ))) := by
  classical
  obtain ⟨a, l, hal⟩ : ∃ a l, γ a l ≠ (1 : Matrix (Fin m) (Fin m) (Polynomial κ)) a l := by
    by_contra! h
    exact hγ (Matrix.ext h)
  obtain ⟨n, hn, hc⟩ : ∃ n, n ≠ 0 ∧ (γ a l).coeff n ≠ 0 := by
    by_contra! h
    apply hal
    have hc0 : (γ a l).coeff 0 = (1 : Matrix (Fin m) (Fin m) κ) a l := by
      have := congrFun (congrFun h0 a) l
      rwa [Matrix.map_apply, Polynomial.constantCoeff_apply] at this
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hc0]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    · rw [h k hk]
      simp only [Matrix.one_apply]
      split_ifs <;> simp [Polynomial.coeff_one, hk]
  refine ⟨a, l, lt_of_not_ge fun hle => ?_⟩
  have hle' : Charts.absVal ((γ a l).eval₂ HahnSeries.C (HahnSeries.single (-1 : ℝ) (1 : κ))) ≤
      Charts.absVal (1 : HahnSeries ℝ κ) := by
    rwa [Valuation.map_one]
  rw [Charts.absVal_le_iff, HahnSeries.orderTop_one] at hle'
  have h1 := HahnSeries.orderTop_le_of_coeff_ne_zero (g := -(n : ℝ))
    (x := (γ a l).eval₂ HahnSeries.C (HahnSeries.single (-1 : ℝ) (1 : κ)))
    (by rwa [coeff_eval₂_single_neg_one])
  have h2 : ((-(n : ℝ) : ℝ) : WithTop ℝ) < 0 := by
    exact_mod_cast neg_neg_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  exact (not_le.2 h2) (hle'.trans h1)

variable {p : ℕ} [Fact p.Prime]

/-- **Woundness along a ring map that keeps a `p`-basis.** Let `u` be a finite absolute
`p`-basis of `k₀` and `φ : k₀ → k₁` a ring map with `φ ∘ u ⊔ b` a finite absolute `p`-basis of
`k₁`. If `J` is wound over `k₀` and of bounded total degree, then `φ J` is wound over `k₁`. -/
theorem IsWound.map_of_isAbsolutePBasis {k₀ k₁ : Type u} [Field k₀] [CharP k₀ p] [Field k₁]
    [CharP k₁ p] (φ : k₀ →+* k₁) {j e : ℕ} {u : Fin j → k₀} (hu : IsAbsolutePBasis p u)
    {b : Fin e → k₁} (hub : IsAbsolutePBasis p (Sum.elim (φ ∘ u) b))
    {J : Set (MvPolynomial (Fin m) k₀)} (hJ : BoundedTotalDegree J) (hW : IsWound J) :
    IsWound (MvPolynomial.map φ '' J) := by
  classical
  let K := SeparableClosure k₁
  let E := HahnSeries ℝ K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k₁ K).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  intro γ hγ hs h0
  by_contra hne
  obtain ⟨a, l, hal⟩ := exists_one_lt_absVal_eval₂_inv h0 hne
  let ev : Polynomial K →+* E :=
    Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℝ) 1)
  let ψ : k₀ →+* E := (algebraMap K E).comp ((algebraMap k₁ K).comp φ)
  have hψ : (ev.comp (Polynomial.C.comp (algebraMap k₁ K))).comp φ = ψ := by
    ext x
    simp [ev, ψ, E, algebraMap_hahnSeries_apply]
  have hτs : Stabilizes ψ J (γ.map ev) := by
    have := hs.map ev
    rwa [stabilizes_image_map, hψ] at this
  have hspan := Stabilizes.map_eq_of_boundedTotalDegree hJ (hγ.map ev) hτs
  have hone : ∀ x : k₀, x ≠ 0 → Charts.absVal (ψ x) = 1 ∧ Charts.absVal (ψ x) = 1 := by
    intro x hx
    have h : Charts.absVal (ψ x) = 1 := by
      simp only [ψ, RingHom.comp_apply, E, algebraMap_hahnSeries_apply]
      exact Charts.absVal_C ((map_ne_zero _).2 ((map_ne_zero φ).2 hx))
    exact ⟨h, h⟩
  have hK : IsAbsolutePBasis p (algebraMap k₁ K ∘ Sum.elim (φ ∘ u) b) :=
    hub.algebraMap_of_isSeparable
  have ho : IsOrthonormalPBasis p (Charts.absVal (κ := K))
      (Sum.elim (fun s => ψ (u s)) (algebraMap K E ∘ algebraMap k₁ K ∘ b)) := by
    convert (isOrthonormalPBasis_algebraMap (hK.comp_equiv finSumFinEquiv.symm)).comp_equiv
      finSumFinEquiv using 1
    funext s
    rcases s with s | s <;> simp [ψ] <;> rfl
  have hle := unitriangularNormLeOneOfWound (p := p) k₀ j m u J hu hJ hW E Charts.absVal
    exists_absVal_eq_forall_root ψ ψ e _ hone ho (γ.map ev) (hγ.map ev) hspan a l
  exact (not_le.2 hal) hle

end Wound

end Singularity
