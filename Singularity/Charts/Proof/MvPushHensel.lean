/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CoordinateBall
import Singularity.Charts.Proof.MvPush
import Singularity.Charts.Proof.PushHenselization

/-!
# The push along a coordinate ball keeps the henselization

The device A tuple of Statement P (item PC.9 of #1432; item T4 of the device A tuple) moves `L`
by the push `Q_X : L → Ω` of a coordinate ball `q` along a Gauss tuple `X` (`Charts.mvPush`).
Let `(ξ, θ, P)` be an étale coordinate model of `L` (`Charts.IsEtaleCoordModel`) and let the
subalgebra `R` of the push contain `k[ξ, θ]`. Then `L(X)` and `Q_X(L)(X)` have the same
henselization (`Charts.IsCoordinateBall.henselization_mvPush_eq`).

**The coordinates.** The ball moves `ξ_i` to `ξ_i + λ_i X_i`, so `Q_X(ξ_i) = ξ_i + λ_i X_i`
(`Charts.IsCoordinateBall.mvPush_coord`). It lies in `L(X)`. Conversely `ξ_i = Q_X(ξ_i) - X_i`
when `λ_i = 1` and `ξ_i = Q_X(ξ_i) / (1 + X_i)` when `λ_i = ξ_i`, so `ξ_i` lies in `Q_X(L)(X)`.

**The primitive element.** `Q_X(θ)` is a root of the image of `P` under `ξ ↦ Q_X(ξ)`, whose
coefficients lie in `L(X)^h ∩ 𝒪`, and the derivative there is a unit since `Q_X` moves the
elements of `k[ξ, θ]` by at most `m < 1`. As `|Q_X(θ) - θ| < 1`, the Hensel property puts
`Q_X(θ)` into `L(X)^h`. In the other direction `θ` is a root of `P(ξ, Y)` near `Q_X(θ)`, so it
lies in `Q_X(L)(X)^h`. Each field is inside the henselization of the other.

## Main results

* `Charts.IsCoordinateBall.mvPush_coord`: `Q_X(ξ_i) = ξ_i + λ_i X_i`.
* `Charts.IsCoordinateBall.coord_mem_adjoinTuple_mvPush`: `ξ_i ∈ Q_X(L)(X)`.
* `Charts.IsCoordinateBall.mvPush_fieldRange_le_henselizationField`: `Q_X(L) ⊆ L(X)^h`.
* `Charts.IsCoordinateBall.le_henselizationField_mvPush`: `L ⊆ Q_X(L)(X)^h`.
* `Charts.IsCoordinateBall.henselization_mvPush_eq`: `L(X)^h = Q_X(L)(X)^h`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L} {X : Fin d → HahnSeries ℝ κ}

/-- The realization of the ball at a coordinate: `Σ_e coeff_e q(ξ_i) X^e = ξ_i + λ_i X_i`. -/
theorem IsCoordinateBall.mvRealize_coord (hq : IsCoordinateBall ξ ε q) (i : Fin d) :
    mvRealize q X (ξ i) = (ξ i : HahnSeries ℝ κ) + (coordScale ξ ε i : HahnSeries ℝ κ) * X i := by
  classical
  have hne : (0 : Fin d →₀ ℕ) ≠ Finsupp.single i 1 :=
    (Finsupp.single_ne_zero.2 one_ne_zero).symm
  have hz : ∀ e ∉ ({0, Finsupp.single i 1} : Finset (Fin d →₀ ℕ)),
      mvRealizeTerm q X (ξ i) e = 0 := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    rw [mvRealizeTerm, hq.coeff_map_coord, ite_eq_right he.1, ite_eq_right he.2, mul_zero,
      add_zero, ZeroMemClass.coe_zero, zero_mul]
  have hs : IsSmall (mvRealizeTerm q X (ξ i)) := fun η hη =>
    (Finset.finite_toSet {0, Finsupp.single i 1}).subset fun e he => by
      by_contra h
      have he' : η ≤ absVal (mvRealizeTerm q X (ξ i) e) := he
      rw [hz e h, map_zero] at he'
      exact hη.not_ge he'
  rw [mvRealize_eq hs, hs.hsum_eq_sum hz, Finset.sum_pair hne, mvRealizeTerm_zero,
    hq.constantCoeff_eq, mvRealizeTerm, hq.coeff_map_coord, ite_eq_right hne.symm,
    ite_eq_left rfl, zero_add, mul_one,
    Finsupp.prod_single_index (h := fun i n => X i ^ n) (pow_zero _), pow_one]

/-- `1 + X_i ≠ 0` when `|X_i| < 1`. -/
theorem one_add_ne_zero_of_absVal_lt_one {x : HahnSeries ℝ κ} (hx : absVal x < 1) : 1 + x ≠ 0 := by
  intro h
  rw [show x = -1 by linear_combination h, Valuation.map_neg, map_one] at hx
  exact lt_irrefl _ hx

variable {R : Subalgebra k L} {m : ℝ≥0} {r : Fin d → ℝ≥0}
  (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (q f) : L) : HahnSeries ℝ κ) ≤ 1)
  [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)

/-- The push of a coordinate in `R`: `Q_X(ξ_i) = ξ_i + λ_i X_i`. -/
theorem IsCoordinateBall.mvPush_coord (hq : IsCoordinateBall ξ ε q) {i : Fin d} (hi : ξ i ∈ R) :
    mvPush q hR hm hX hr (ξ i) =
      (ξ i : HahnSeries ℝ κ) + (coordScale ξ ε i : HahnSeries ℝ κ) * X i := by
  rw [mvPush_eq_realize hR hm hX hr hi, hq.mvRealize_coord]

/-- **The inverse push of a coordinate.** `ξ_i ∈ Q_X(L)(X)`: `ξ_i = Q_X(ξ_i) - X_i` when
`λ_i = 1`, and `ξ_i = Q_X(ξ_i) / (1 + X_i)` when `λ_i = ξ_i`. -/
theorem IsCoordinateBall.coord_mem_adjoinTuple_mvPush (hq : IsCoordinateBall ξ ε q) {i : Fin d}
    (hi : ξ i ∈ R) :
    (ξ i : HahnSeries ℝ κ) ∈ adjoinTuple (mvPush q hR hm hX hr).fieldRange X := by
  set E := adjoinTuple (mvPush q hR hm hX hr).fieldRange X
  have hQ : mvPush q hR hm hX hr (ξ i) ∈ E :=
    le_adjoinTuple _ _ (AlgHom.mem_fieldRange.2 ⟨ξ i, rfl⟩)
  have hXE : X i ∈ E := mem_adjoinTuple _ X i
  have h := hq.mvPush_coord hR hm hX hr hi
  rw [coordScale] at h
  split_ifs at h
  · have h1 : 1 + X i ≠ 0 :=
      one_add_ne_zero_of_absVal_lt_one ((hX.absVal_le_of_le hr i).trans_lt hm)
    have h2 : (ξ i : HahnSeries ℝ κ) = mvPush q hR hm hX hr (ξ i) / (1 + X i) := by
      rw [h, eq_div_iff h1]
      ring
    rw [h2]
    exact div_mem hQ (add_mem (one_mem _) hXE)
  · have h2 : (ξ i : HahnSeries ℝ κ) = mvPush q hR hm hX hr (ξ i) - X i := by
      rw [h, OneMemClass.coe_one, one_mul, add_sub_cancel_right]
    rw [h2]
    exact sub_mem hQ hXE

variable {θ : HahnSeries ℝ κ} {P : Polynomial (MvPolynomial (Fin d) k)}

/-- The push maps an element of `R` of absolute value at most `1` to one of absolute value at
most `1`, as it moves it by at most `m < 1`. -/
theorem IsCoordinateBall.absVal_mvPush_le_one (hq : IsCoordinateBall ξ ε q) {f : L}
    (hf : f ∈ R) (h1 : absVal (f : HahnSeries ℝ κ) ≤ 1) :
    absVal (mvPush q hR hm hX hr f) ≤ 1 :=
  calc absVal (mvPush q hR hm hX hr f) =
        absVal ((mvPush q hR hm hX hr f - (f : HahnSeries ℝ κ)) + (f : HahnSeries ℝ κ)) := by
          rw [sub_add_cancel]
    _ ≤ max (absVal (mvPush q hR hm hX hr f - (f : HahnSeries ℝ κ)))
          (absVal (f : HahnSeries ℝ κ)) :=
      Valuation.map_add _ _ _
    _ ≤ 1 := max_le ((absVal_mvPush_sub_le hR hm hX hr hq.constantCoeff_eq hf).trans hm.le) h1

/-- **The first inclusion.** `Q_X(L) ⊆ L(X)^h`: `Q_X(ξ_i) = ξ_i + λ_i X_i` lies in `L(X)`, and
`Q_X(θ)` is a Hensel root over `L(X)^h ∩ 𝒪` of the image of `P`, near `θ`. -/
theorem IsCoordinateBall.mvPush_fieldRange_le_henselizationField (hq : IsCoordinateBall ξ ε q)
    (hξθP : IsEtaleCoordModel ξ θ P)
    (hAR : ∀ a : L, (a : HahnSeries ℝ κ) ∈
      Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ))) → a ∈ R) :
    (mvPush q hR hm hX hr).fieldRange ≤ henselizationField (adjoinTuple L X) := by
  classical
  obtain ⟨hmon, hL, -, hξ1, hθ1, hP, hP'⟩ := hξθP
  set Q := mvPush q hR hm hX hr with hQ
  set E := adjoinTuple L X
  set A := Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ)))
  have hEh : E ≤ henselizationField E := le_henselizationField E
  have hS := isHenselClosed_henselization_integer E
  have hθL : θ ∈ L := by
    rw [hL]
    exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  set θ' : L := ⟨θ, hθL⟩
  have hξR : ∀ j, ξ j ∈ R := fun j =>
    hAR _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  have hθR : θ' ∈ R := hAR _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  -- `Q(ξ_j) = ξ_j + λ_j X_j` lies in `L(X)`.
  have hξE : ∀ j, Q (ξ j) ∈ E := fun j => by
    rw [hQ, hq.mvPush_coord hR hm hX hr (hξR j)]
    exact add_mem (le_adjoinTuple L X (ξ j).2)
      (mul_mem (le_adjoinTuple L X (coordScale ξ ε j).2) (mem_adjoinTuple L X j))
  -- `Q(θ)` is a Hensel root over `L(X)^h ∩ 𝒪`, near `θ`.
  have hval : ∀ (G : Polynomial (MvPolynomial (Fin d) k)) (x : L),
      G.eval₂ (MvPolynomial.aeval fun j => Q (ξ j)).toRingHom (Q x) =
        Q (G.eval₂ (MvPolynomial.aeval ξ).toRingHom x) := fun G => eval₂_aeval_map Q G ξ
  have hPL : P.eval₂ (MvPolynomial.aeval ξ).toRingHom θ' = 0 := by
    apply Subtype.val_injective
    exact (eval₂_aeval_map L.val P ξ θ').symm.trans hP
  have hP'L : absVal ((P.derivative.eval₂ (MvPolynomial.aeval ξ).toRingHom θ' : L) :
      HahnSeries ℝ κ) = 1 := by
    rw [← hP']
    exact congrArg absVal (eval₂_aeval_map L.val P.derivative ξ θ').symm
  have hP'R : P.derivative.eval₂ (MvPolynomial.aeval ξ).toRingHom θ' ∈ R := by
    refine hAR _ ?_
    convert eval₂_mem_adjoin P.derivative (fun i => (ξ i : HahnSeries ℝ κ)) θ using 1
    exact (eval₂_aeval_map L.val P.derivative ξ θ').symm
  have hθQ : Q θ' ∈ henselizationField E := by
    refine (Subring.mem_inf.1 (hS.2 (P.map (MvPolynomial.aeval fun j => Q (ξ j)).toRingHom)
      (hmon.map _) (fun i => ?_) (Q θ') ?_ ?_ ⟨θ, ?_, ?_⟩)).1
    · rw [Polynomial.coeff_map]
      exact aeval_mem_henselizationField_integer (fun j => hEh (hξE j))
        (fun j => hq.absVal_mvPush_le_one hR hm hX hr (hξR j) (hξ1 j)) _
    · rw [Polynomial.eval_map, hval, hPL, map_zero]
    · rw [Polynomial.derivative_map, Polynomial.eval_map, hval, ← hP'L]
      refine absVal_eq_of_absVal_sub_lt ?_
      rw [hP'L]
      exact (absVal_mvPush_sub_le hR hm hX hr hq.constantCoeff_eq hP'R).trans_lt hm
    · exact Subring.mem_inf.2 ⟨hEh (le_adjoinTuple L X hθL),
        (Valuation.mem_integer_iff _ _).2 hθ1⟩
    · exact (absVal_mvPush_sub_le hR hm hX hr hq.constantCoeff_eq hθR).trans_lt hm
  -- The generators of `L` go into `L(X)^h`.
  intro x hx
  obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hx
  have hsub : insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ)) ⊆
      (L : Set (HahnSeries ℝ κ)) := by
    rintro _ (rfl | ⟨j, rfl⟩)
    exacts [hθL, (ξ j).2]
  refine map_mem_of_mem_adjoin hsub Q (fun z hz => ?_) y (hL ▸ y.2)
  rcases hz with rfl | ⟨j, rfl⟩
  · exact hθQ
  · exact hEh (hξE j)

/-- **The second inclusion.** `L ⊆ Q_X(L)(X)^h`: each `ξ_i` lies in `Q_X(L)(X)`, and `θ` is a
Hensel root of `P(ξ, Y)` over `Q_X(L)(X)^h ∩ 𝒪`, near `Q_X(θ)`. -/
theorem IsCoordinateBall.le_henselizationField_mvPush (hq : IsCoordinateBall ξ ε q)
    (hξθP : IsEtaleCoordModel ξ θ P)
    (hAR : ∀ a : L, (a : HahnSeries ℝ κ) ∈
      Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ))) → a ∈ R) :
    L ≤ henselizationField (adjoinTuple (mvPush q hR hm hX hr).fieldRange X) := by
  classical
  obtain ⟨hmon, hL, -, hξ1, hθ1, hP, hP'⟩ := hξθP
  set Q := mvPush q hR hm hX hr
  set E := adjoinTuple Q.fieldRange X
  have hEh : E ≤ henselizationField E := le_henselizationField E
  have hS := isHenselClosed_henselization_integer E
  have hθL : θ ∈ L := by
    rw [hL]
    exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hθR : (⟨θ, hθL⟩ : L) ∈ R := hAR _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hξE : ∀ j, (ξ j : HahnSeries ℝ κ) ∈ E := fun j =>
    hq.coord_mem_adjoinTuple_mvPush hR hm hX hr
      (hAR _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
  have hQE : Q ⟨θ, hθL⟩ ∈ E := le_adjoinTuple _ _ (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
  -- `θ` is a Hensel root over `Q(L)(X)^h ∩ 𝒪`, near `Q(θ)`.
  have hθE : θ ∈ henselizationField E := by
    refine (Subring.mem_inf.1 (hS.2
      (P.map (MvPolynomial.aeval fun j => (ξ j : HahnSeries ℝ κ)).toRingHom)
      (hmon.map _) (fun i => ?_) θ ?_ ?_ ⟨Q ⟨θ, hθL⟩, ?_, ?_⟩)).1
    · rw [Polynomial.coeff_map]
      exact aeval_mem_henselizationField_integer (fun j => hEh (hξE j)) hξ1 _
    · rw [Polynomial.eval_map]
      exact hP
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      exact hP'
    · exact Subring.mem_inf.2 ⟨hEh hQE, (Valuation.mem_integer_iff _ _).2
        (hq.absVal_mvPush_le_one hR hm hX hr hθR hθ1)⟩
    · rw [Valuation.map_sub_swap]
      exact (absVal_mvPush_sub_le hR hm hX hr hq.constantCoeff_eq hθR).trans_lt hm
  intro x hx
  rw [hL] at hx
  refine (IntermediateField.adjoin_le_iff.2 ?_ : _ ≤ henselizationField E) hx
  rintro _ (rfl | ⟨j, rfl⟩)
  · exact hθE
  · exact hEh (hξE j)

/-- **The push keeps the henselization.** For an étale coordinate model `(ξ, θ, P)` of `L` with
`k[ξ, θ] ⊆ R`, `L(X)^h = Q_X(L)(X)^h`. -/
theorem IsCoordinateBall.henselization_mvPush_eq (hq : IsCoordinateBall ξ ε q)
    (hξθP : IsEtaleCoordModel ξ θ P)
    (hAR : ∀ a : L, (a : HahnSeries ℝ κ) ∈
      Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ))) → a ∈ R) :
    henselization (adjoinTuple L X) =
      henselization (adjoinTuple (mvPush q hR hm hX hr).fieldRange X) :=
  henselization_adjoinTuple_eq_of_le (hq.le_henselizationField_mvPush hR hm hX hr hξθP hAR)
    (hq.mvPush_fieldRange_le_henselizationField hR hm hX hr hξθP hAR)

end Singularity.Charts
