/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.MonomialOrder
import Singularity.Control.Gauss

/-!
# The Gauss point is a multiplicative seminorm

This file proves Proposition 9.2.2(1) of Volume 10 of the handbook. Let `R` be a noetherian ring, `v` a multiplicative seminorm on `R` bounded by `1`, and `τ : R → R[[N]]` a ring map in finitely many variables whose constant term is the identity. Then the Gauss value `|f|_η = sup_α v(∂^(α) f)` is a maximum, and `f ↦ |f|_η` is a multiplicative seminorm on `R` bounded by `1`, with `v ≤ η`: the Gauss point `η`.

The maximum exists because the coefficients of `τ f` generate a finitely generated ideal, so finitely many of them generate it. For multiplicativity, order the multi-indices by a monomial order, take the least `α₀` and `β₀` where `f` and `g` reach their Gauss values, and look at the coefficient of `N^(α₀ + β₀)` in `τ(f g) = τ(f) τ(g)`: one term has value `|f|_η |g|_η` and every other term is smaller.

## Main definitions

* `taylorGaussSeminorm v τ hv hτ`: the Gauss point `η` of Definition 9.2.1, as a multiplicative seminorm on `R`.

## Main results

* `exists_coeff_eq_gaussValue`: the supremum in Definition 9.2.1 is a maximum.
* `gaussValue_mul`: `|f g|_η = |f|_η |g|_η`.
* `taylorGaussSeminorm_le_one`, `le_taylorGaussSeminorm`: `v ≤ η ≤ 1`.
* `seminormIdeal_taylorGaussSeminorm`: `|J|_η = |Tc(J)|_v`.
* `taylorControls_iff_taylorGaussSeminorm`: Proposition 9.2.4 for the Gauss point.
* `controls_iff_gaussIdealValue`: Proposition 9.2.4 at a point of the link.
* `norm_le_gaussIdealValue`: Proposition 9.2.2(4) at a point of the link.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

universe u

namespace Singularity

variable {R : Type*} [CommRing R] {σ : Type*} {v : MulRingSeminorm R}
  {τ : R →+* MvPowerSeries σ R}

/-- Proposition 9.2.2(1): over a noetherian ring the supremum defining `|f|_η` is attained. -/
theorem exists_coeff_eq_gaussValue [IsNoetherianRing R] (hv : ∀ f, v f ≤ 1) (f : R) :
    ∃ n, v (coeff n (τ f)) = gaussValue v τ f := by
  classical
  set s : Set R := Set.range fun n => coeff n (τ f)
  obtain ⟨s', hs's, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp
    (IsNoetherian.noetherian (Submodule.span R s))
  have hmem : ∀ m, coeff m (τ f) ∈ Ideal.span (s' : Set R) := fun m => by
    have h : coeff m (τ f) ∈ Submodule.span R s := Submodule.subset_span ⟨m, rfl⟩
    rwa [hspan] at h
  rcases s'.eq_empty_or_nonempty with h | hne
  · have hall : ∀ m, coeff m (τ f) = 0 := fun m => by
      have := hmem m
      rwa [h, Finset.coe_empty, Ideal.span_empty, Ideal.mem_bot] at this
    exact ⟨0, by simp [gaussValue, hall]⟩
  · obtain ⟨g, hg, hmax⟩ := s'.exists_max_image v hne
    obtain ⟨n, hn⟩ := hs's hg
    refine ⟨n, le_antisymm (coeff_le_gaussValue hv f n)
      (Real.iSup_le (fun m => ?_) (apply_nonneg v _))⟩
    refine (le_seminormIdeal hv (hmem m)).trans ?_
    rw [seminormIdeal_span_eq_iSup hv]
    exact Real.iSup_le (fun x => (hmax x x.2).trans_eq (by rw [← hn])) (apply_nonneg v _)

/-- The Gauss value is submultiplicative. -/
theorem gaussValue_mul_le (hv : ∀ f, v f ≤ 1) (f g : R) :
    gaussValue v τ (f * g) ≤ gaussValue v τ f * gaussValue v τ g := by
  classical
  have h0 := mul_nonneg (gaussValue_nonneg (v := v) (τ := τ) f)
    (gaussValue_nonneg (v := v) (τ := τ) g)
  refine Real.iSup_le (fun n => ?_) h0
  rw [map_mul, coeff_mul]
  refine seminorm_sum_le hv _ _ h0 fun p _ => ?_
  rw [map_mul]
  exact mul_le_mul (coeff_le_gaussValue hv f p.1) (coeff_le_gaussValue hv g p.2)
    (apply_nonneg v _) (gaussValue_nonneg f)

/-- A least multi-index, for a monomial order, at which the Gauss value of `f` is reached. -/
private theorem exists_least (m : MonomialOrder σ) [IsNoetherianRing R] (hv : ∀ f, v f ≤ 1)
    (f : R) : ∃ i, v (coeff i (τ f)) = gaussValue v τ f ∧
      ∀ j, m.toSyn j < m.toSyn i → v (coeff j (τ f)) < gaussValue v τ f := by
  set A : Set m.syn := {a | v (coeff (m.toSyn.symm a) (τ f)) = gaussValue v τ f}
  obtain ⟨i, hi⟩ := exists_coeff_eq_gaussValue (τ := τ) hv f
  obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min A ⟨m.toSyn i, by simpa [A] using hi⟩
  refine ⟨m.toSyn.symm a, ha, fun j hj => lt_of_le_of_ne (coeff_le_gaussValue hv f j) ?_⟩
  intro hj'
  refine hmin (m.toSyn j) (by simpa [A] using hj') ?_
  simpa using hj

/-- Proposition 9.2.2(1), the Gauss lemma for log Taylor maps: `|f g|_η = |f|_η |g|_η`. -/
theorem gaussValue_mul [IsNoetherianRing R] [Finite σ] (hv : ∀ f, v f ≤ 1) (f g : R) :
    gaussValue v τ (f * g) = gaussValue v τ f * gaussValue v τ g := by
  classical
  refine le_antisymm (gaussValue_mul_le hv f g) ?_
  rcases (gaussValue_nonneg (v := v) (τ := τ) f).eq_or_lt with hf | hf
  · rw [← hf, zero_mul]; exact gaussValue_nonneg _
  rcases (gaussValue_nonneg (v := v) (τ := τ) g).eq_or_lt with hg | hg
  · rw [← hg, mul_zero]; exact gaussValue_nonneg _
  let _ : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨i₀, hi₀, hi⟩ := exists_least m hv f (τ := τ)
  obtain ⟨j₀, hj₀, hj⟩ := exists_least m hv g (τ := τ)
  set c := gaussValue v τ f * gaussValue v τ g
  have hc : 0 < c := mul_pos hf hg
  have hrest : ∀ p ∈ (Finset.antidiagonal (i₀ + j₀)).erase (i₀, j₀),
      v (coeff p.1 (τ f) * coeff p.2 (τ g)) < c := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp hp
    have hsum : p.1 + p.2 = i₀ + j₀ := Finset.mem_antidiagonal.mp hp
    rw [map_mul]
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn i₀) with h1 | h1 | h1
    · calc v (coeff p.1 (τ f)) * v (coeff p.2 (τ g))
          ≤ v (coeff p.1 (τ f)) * gaussValue v τ g :=
            mul_le_mul_of_nonneg_left (coeff_le_gaussValue hv g p.2) (apply_nonneg v _)
        _ < c := mul_lt_mul_of_pos_right (hi p.1 h1) hg
    · have e1 : p.1 = i₀ := m.toSyn.injective h1
      have e2 : p.2 = j₀ := by rw [e1] at hsum; exact add_left_cancel hsum
      exact absurd (Prod.ext e1 e2) hne
    · have h2 : m.toSyn p.2 < m.toSyn j₀ := by
        by_contra h2
        have := add_lt_add_of_lt_of_le h1 (not_lt.mp h2)
        rw [← map_add, ← map_add, hsum] at this
        exact lt_irrefl _ this
      calc v (coeff p.1 (τ f)) * v (coeff p.2 (τ g))
          ≤ gaussValue v τ f * v (coeff p.2 (τ g)) :=
            mul_le_mul_of_nonneg_right (coeff_le_gaussValue hv f p.1) (apply_nonneg v _)
        _ < c := mul_lt_mul_of_pos_left (hj p.2 h2) hf
  have hmem : (i₀, j₀) ∈ Finset.antidiagonal (i₀ + j₀) := Finset.mem_antidiagonal.mpr rfl
  have key : v (coeff (i₀ + j₀) (τ (f * g))) = c := by
    rw [map_mul, coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    rw [seminorm_add_eq_of_lt hv]
    · rw [map_mul, hi₀, hj₀]
    · rw [map_mul, hi₀, hj₀]
      exact seminorm_sum_lt hv _ _ hc hrest
  rw [← key]
  exact coeff_le_gaussValue hv _ _

variable [IsNoetherianRing R] [Finite σ]

variable (v τ) in
/-- The Gauss point `η` of Definition 9.2.1, as a multiplicative seminorm on `R` (Proposition 9.2.2(1)): `|f|_η = max_α v(∂^(α) f)`. -/
noncomputable def taylorGaussSeminorm (hv : ∀ f, v f ≤ 1) (hτ : ∀ f, constantCoeff (τ f) = f) :
    MulRingSeminorm R where
  toFun := gaussValue v τ
  map_zero' := by simp [gaussValue]
  add_le' f g := (gaussValue_add_le_max hv f g).trans
    (max_le_add_of_nonneg (gaussValue_nonneg f) (gaussValue_nonneg g))
  neg' f := by simp [gaussValue, map_neg_eq_map]
  map_one' := le_antisymm (gaussValue_le_one hv 1) (by simpa using le_gaussValue hv hτ 1)
  map_mul' := gaussValue_mul hv

variable (hv : ∀ f, v f ≤ 1) (hτ : ∀ f, constantCoeff (τ f) = f)

theorem taylorGaussSeminorm_apply (f : R) :
    taylorGaussSeminorm v τ hv hτ f = gaussValue v τ f := rfl

/-- Proposition 9.2.2(1): `η ≤ 1`. -/
theorem taylorGaussSeminorm_le_one (f : R) : taylorGaussSeminorm v τ hv hτ f ≤ 1 :=
  gaussValue_le_one hv f

/-- Proposition 9.2.2(1): `v ≤ η`. -/
theorem le_taylorGaussSeminorm (f : R) : v f ≤ taylorGaussSeminorm v τ hv hτ f :=
  le_gaussValue hv hτ f

/-- Proposition 9.2.2(4): `|J|_η = |Tc(J)|_v`. -/
theorem seminormIdeal_taylorGaussSeminorm (J : Ideal R) :
    seminormIdeal (taylorGaussSeminorm v τ hv hτ) J = seminormIdeal v (taylorCoeffIdeal τ J) :=
  gaussIdealValue_eq hv J

/-- Proposition 9.2.2(4): `|J|_v ≤ |J|_η`. -/
theorem seminormIdeal_le_taylorGaussSeminorm (J : Ideal R) :
    seminormIdeal v J ≤ seminormIdeal (taylorGaussSeminorm v τ hv hτ) J :=
  seminormIdeal_le_gaussIdealValue hv hτ J

/-- Proposition 9.2.4: `|Tc(J)|_v ≤ |J|_v` if and only if `|J|_η = |J|_v`. -/
theorem taylorControls_iff_taylorGaussSeminorm (J : Ideal R) :
    TaylorControls v τ J ↔ seminormIdeal (taylorGaussSeminorm v τ hv hτ) J = seminormIdeal v J :=
  taylorControls_iff_gaussIdealValue hv hτ J

section Scheme

open AlgebraicGeometry

variable {p : ℕ} {X Y : Scheme.{u}}

/-- Proposition 9.2.4 at a point of the link: `f` controls `J` at `w` exactly when, at some point `w'` over `w` with a log chart, a lift of a `p`-basis and a log Taylor map `τ`, the ideal `J` has the same value at `w'` and at the Gauss point of `τ`. -/
theorem controls_iff_gaussIdealValue (f : Y ⟶ X) (π J : X.IdealSheafData) (w : BethPoint X) :
    Controls p f π J w ↔ ∃ w' : BethPoint Y, w'.LiesOver f w ∧
      ∃ (C : LogChart (Y.presheaf.stalk w'.centre) (pullbackIdealAt f π w'.centre))
        (s : ℕ) (b : Fin s → Y.presheaf.stalk w'.centre),
        (∃ _ : ExpChar (IsLocalRing.ResidueField (Y.presheaf.stalk w'.centre)) p,
          IsAbsolutePBasis p (fun m => IsLocalRing.residue _ (b m))) ∧
        ∃ τ, IsLogTaylorMap C b τ ∧
          gaussIdealValue w'.seminorm τ (pullbackIdealAt f J w'.centre) =
            w'.norm (pullbackIdealAt f J w'.centre) := by
  refine exists_congr fun w' => and_congr_right fun _ => exists_congr fun C =>
    exists_congr fun s => exists_congr fun b => and_congr_right fun _ =>
      exists_congr fun τ => ?_
  exact ⟨fun ⟨hτ, h⟩ => ⟨hτ, (taylorControls_iff_gaussIdealValue w'.le_one
      hτ.constantCoeff_eq _).mp h⟩,
    fun ⟨hτ, h⟩ => ⟨hτ, (taylorControls_iff_gaussIdealValue w'.le_one
      hτ.constantCoeff_eq _).mpr h⟩⟩

/-- Proposition 9.2.2(4) at a point of the link: `|J|_w' ≤ |J|_η` for the Gauss point of a log Taylor map at the centre of `w'`. -/
theorem norm_le_gaussIdealValue (w' : BethPoint Y) {π : Ideal (Y.presheaf.stalk w'.centre)}
    {C : LogChart (Y.presheaf.stalk w'.centre) π} {s : ℕ} {b : Fin s → Y.presheaf.stalk w'.centre}
    {τ} (hτ : IsLogTaylorMap C b τ) (J : Ideal (Y.presheaf.stalk w'.centre)) :
    w'.norm J ≤ gaussIdealValue w'.seminorm τ J :=
  seminormIdeal_le_gaussIdealValue w'.le_one hτ.constantCoeff_eq J

end Scheme

end Singularity
