/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.AdjunctionChart
import Singularity.Monomialization.Chart.Regular
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# The centre of the chart of toric adjunction

Proposition 13.2.3(c) of Volume 10 of the handbook, the choice of `θ = h(ζ)` in Step 4 of the proof. Let `R = R_B` be the local ring of a model `B` with `|b| ≤ 1` on `B`, and let `κ_R ⊆ κ` be its residue field, the image of the residue map. If `|ζ| ≤ 1` and the residue `ζ̄` is algebraic over `κ_R`, lift the minimal polynomial of `ζ̄` over `κ_R` to a monic polynomial `h` over `R`. Then `|h(ζ)| < 1`, and every polynomial `ψ` over `R` with `|ψ(ζ)| < 1` is a multiple of `h` modulo the maximal ideal of `R`, coefficient by coefficient.

For the chart `C' = adjChart C U B (h(ζ)) W'` with `ζ = (U, x)^ν`, the residue `ζ̄` is algebraic over the residues of `W` when `l(U)` has the residue transcendence degree of `l` (Proposition 13.2.3(b)), so this gives (C1) for `C'`: the maximal ideal of `R_{C'}` is `(x', h(ζ), y)`.

## Main definitions

* `residueFieldIn hA`: the residue field `κ_R` of `R = R_B`, the image of the residue map in `κ`.
* `residueHomIn hA`: the residue map `R → κ_R`.

## Main results

* `residue_aeval`: the residue of `ψ(ζ)` is `ψ̄(ζ̄)`.
* `absVal_aeval_lt_one_iff`: `|ψ(ζ)| < 1` if and only if `ψ̄(ζ̄) = 0`.
* `exists_monic_isInCoordIdeal_lift`: the monic lift `h` of the minimal polynomial of `ζ̄`.
* `exists_adjChart_maximalIdeal`: (C1) for the chart of toric adjunction with `θ = h(ζ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Lift

variable {A : Subalgebra k (HahnSeries ℝ κ)} (hA : ∀ a ∈ A, absVal a ≤ 1)
include hA

/-- `|ψ(ζ)| ≤ 1` for a polynomial `ψ` over `R_B` when `|ζ| ≤ 1`. -/
theorem absVal_aeval_le_one_localRing {ζ : HahnSeries ℝ κ} (hζ : absVal ζ ≤ 1)
    (ψ : Polynomial (localRing A)) : absVal (Polynomial.aeval ζ ψ) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine absVal.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (absVal_le_one_of_mem_localRing hA (ψ.coeff i).2) (pow_le_one' hζ i)

/-- The residue of `ψ(ζ)` is `ψ̄(ζ̄)`, for a polynomial `ψ` over `R_B` and `|ζ| ≤ 1`. -/
theorem residue_aeval {ζ : HahnSeries ℝ κ} (hζ : absVal ζ ≤ 1) (ψ : Polynomial (localRing A)) :
    residue (Polynomial.aeval ζ ψ) = ψ.eval₂ (residueHom hA).toRingHom (residue ζ) := by
  induction ψ using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, residue_add, hp, hq, Polynomial.eval₂_add]
  | monomial n c =>
    have hn : absVal (ζ ^ n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one' hζ n
    rw [Polynomial.aeval_monomial, Polynomial.eval₂_monomial]
    show residue ((c : HahnSeries ℝ κ) * ζ ^ n) = _
    rw [residue_mul (absVal_le_one_of_mem_localRing hA c.2) hn, residue_pow hζ]
    rfl

/-- `|ψ(ζ)| < 1` if and only if `ψ̄(ζ̄) = 0`, for a polynomial `ψ` over `R_B` and `|ζ| ≤ 1`. -/
theorem absVal_aeval_lt_one_iff {ζ : HahnSeries ℝ κ} (hζ : absVal ζ ≤ 1)
    (ψ : Polynomial (localRing A)) :
    absVal (Polynomial.aeval ζ ψ) < 1 ↔ ψ.eval₂ (residueHom hA).toRingHom (residue ζ) = 0 := by
  rw [← residue_aeval hA hζ]
  exact ⟨residue_eq_zero_of_absVal_lt_one, fun h => lt_of_le_of_ne
    (absVal_aeval_le_one_localRing hA hζ ψ) fun h1 => residue_ne_zero_of_absVal_eq_one h1 h⟩

/-- An element `f` of `R_B` with nonzero residue has `|f| = 1`. -/
theorem absVal_eq_one_of_residueHom_ne_zero {f : localRing A} (hf : residueHom hA f ≠ 0) :
    absVal (f : HahnSeries ℝ κ) = 1 :=
  le_antisymm (absVal_le_one_of_mem_localRing hA f.2)
    (not_lt.1 fun h => hf ((residueHom_eq_zero_iff hA).2 h))

/-- The residue field `κ_R ⊆ κ` of `R = R_B`, the image of the residue map, a field because each `f ∈ R` with `|f| = 1` has `f^{-1} ∈ R`. -/
noncomputable def residueFieldIn : IntermediateField k κ :=
  (residueHom hA).range.toIntermediateField fun x hx => by
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hx
    by_cases h0 : residueHom hA f = 0
    · rw [h0, inv_zero]
      exact zero_mem _
    · have h1 := absVal_eq_one_of_residueHom_ne_zero hA h0
      have hf0 : (f : HahnSeries ℝ κ) ≠ 0 := fun h => by simp [h] at h1
      refine (AlgHom.mem_range _).2 ⟨⟨(f : HahnSeries ℝ κ)⁻¹, inv_mem_localRing f.2 h1⟩, ?_⟩
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul]
      have hmul : (⟨(f : HahnSeries ℝ κ)⁻¹, inv_mem_localRing f.2 h1⟩ * f : localRing A) = 1 :=
        Subtype.ext (inv_mul_cancel₀ hf0)
      rw [hmul, map_one]

/-- The residue map `R_B → κ_R` onto the residue field. -/
noncomputable def residueHomIn : localRing A →+* residueFieldIn hA :=
  (residueHom hA).toRingHom.codRestrict (residueFieldIn hA) fun f =>
    (residueHom hA).mem_range_self f

theorem residueHomIn_surjective : Function.Surjective (residueHomIn hA) := by
  intro x
  obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 x.2
  exact ⟨f, Subtype.ext hf⟩

theorem residueHomIn_eq_zero_iff {f : localRing A} :
    residueHomIn hA f = 0 ↔ absVal (f : HahnSeries ℝ κ) < 1 := by
  rw [← residueHom_eq_zero_iff hA]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- Step 4 of the proof of Proposition 13.2.3, the choice of `h`: let `|ζ| ≤ 1`, and let some polynomial `p` over `R_B` with a coefficient of absolute value `1` have `|p(ζ)| < 1`, so that `ζ̄` is algebraic over the residue field `κ_R`. A monic lift `h` over `R_B` of the minimal polynomial of `ζ̄` over `κ_R` has `|h(ζ)| < 1`, and every `ψ` over `R_B` with `|ψ(ζ)| < 1` is congruent to a multiple of `h` modulo the maximal ideal of `R_B`, coefficient by coefficient. -/
theorem exists_monic_isInCoordIdeal_lift {ζ : HahnSeries ℝ κ} (hζ : absVal ζ ≤ 1)
    (halg : ∃ p : Polynomial (localRing A), (∃ i, absVal (p.coeff i : HahnSeries ℝ κ) = 1) ∧
      absVal (Polynomial.aeval ζ p) < 1) :
    ∃ h : Polynomial (localRing A), h.Monic ∧
      h.map (residueHomIn hA) = minpoly (residueFieldIn hA) (residue ζ) ∧
      absVal (Polynomial.aeval ζ h) < 1 ∧
      ∀ ψ : Polynomial (localRing A), absVal (Polynomial.aeval ζ ψ) < 1 →
        ∃ q : Polynomial (localRing A), ∀ i, absVal ((ψ - h * q).coeff i : HahnSeries ℝ κ) < 1 := by
  have hzero : ∀ ψ : Polynomial (localRing A), absVal (Polynomial.aeval ζ ψ) < 1 ↔
      Polynomial.aeval (residue ζ) (ψ.map (residueHomIn hA)) = 0 := fun ψ => by
    rw [absVal_aeval_lt_one_iff hA hζ, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  obtain ⟨p, ⟨i, hi⟩, hp⟩ := halg
  have hint : IsIntegral (residueFieldIn hA) (residue ζ) := by
    refine IsAlgebraic.isIntegral ⟨p.map (residueHomIn hA), fun h0 => ?_, (hzero p).1 hp⟩
    have h1 := congrArg (Polynomial.coeff · i) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    exact ((residueHomIn_eq_zero_iff hA).1 h1).ne hi
  obtain ⟨h, hmap, -, hmonic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => Set.mem_range.2
      (residueHomIn_surjective hA _)) (minpoly.monic hint)
  refine ⟨h, hmonic, hmap, (hzero h).2 (by rw [hmap]; exact minpoly.aeval _ _), fun ψ hψ =>
    ⟨ψ /ₘ h, fun i => ?_⟩⟩
  have hrem : (ψ %ₘ h).map (residueHomIn hA) = 0 := by
    rw [Polynomial.map_modByMonic _ hmonic, hmap]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic hint)).2
      (minpoly.dvd _ _ ((hzero ψ).1 hψ))
  rw [sub_eq_of_eq_add (Polynomial.modByMonic_add_div ψ h).symm, ← residueHomIn_eq_zero_iff hA,
    ← Polynomial.coeff_map, hrem, Polynomial.coeff_zero]

end Lift

variable {C : Chart k κ} {U : HahnSeries ℝ κ}
  {B : Module.Basis (Option (Fin C.r)) ℤ (ℤ × (Fin C.r → ℤ))}
  {l : IntermediateField k (HahnSeries ℝ κ)}

/-- If the residue `ζ̄` of `ζ` with `|ζ| ≤ 1` is algebraic over the residues of the `W` of a regular local chart `C`, some polynomial `p` over `R_C` with a coefficient of absolute value `1` has `|p(ζ)| < 1`. -/
theorem exists_absVal_aeval_lt_one (hC : IsRegularLocalChart l C) {ζ : HahnSeries ℝ κ}
    (hζ : absVal ζ ≤ 1)
    (halg : IsAlgebraic (Algebra.adjoin k (Set.range fun j => residue (C.w j))) (residue ζ)) :
    ∃ p : Polynomial C.ring, (∃ i, absVal (p.coeff i : HahnSeries ℝ κ) = 1) ∧
      absVal (Polynomial.aeval ζ p) < 1 := by
  have hA := hC.model.2.2.2
  set S := Algebra.adjoin k (Set.range fun j => residue (C.w j))
  have hS : S ≤ (residueHom hA).range := Algebra.adjoin_le <| by
    rintro _ ⟨j, rfl⟩
    exact (AlgHom.mem_range _).2 ⟨⟨C.w j, hC.w_mem j⟩, rfl⟩
  obtain ⟨P, hP0, hP⟩ := halg
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts
    (f := (residueHom hA).toRingHom) (P.map (algebraMap S κ))).2 fun n => by
      rw [Polynomial.coeff_map]
      obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 (hS (P.coeff n).2)
      exact ⟨f, hf⟩)
  obtain ⟨i, hi⟩ : ∃ i, P.coeff i ≠ 0 := by
    by_contra h
    exact hP0 (Polynomial.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  refine ⟨p, ⟨i, absVal_eq_one_of_residueHom_ne_zero hA fun h0 => hi ?_⟩, ?_⟩
  · have h1 := congrArg (Polynomial.coeff · i) hp
    simp only [Polynomial.coeff_map] at h1
    exact Subtype.ext (h1.symm.trans h0)
  · refine (absVal_aeval_lt_one_iff hA hζ p).2 ?_
    rw [← Polynomial.eval_map, hp, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact hP

/-- (C1) for the chart of toric adjunction, Step 4 of the proof of Proposition 13.2.3: let `C` be a monomial chart of `l`, let `l(U)` have the residue transcendence degree of `l`, let `|x'_j| < 1`, `|ζ| = 1` and let each `x_i` have coordinates at least `1` along the `b_j`. Then the monic lift `h` over `R_C` of the minimal polynomial of `ζ̄` over `κ(R_C)` has `|h(ζ)| < 1`, and for `θ = h(ζ)` and any `W'` the maximal ideal of `R_{C'}` is `(x', θ, y)`. -/
theorem exists_adjChart_maximalIdeal (hC : IsMonomialChart l C) (hU : U ≠ 0)
    (hs : residueTrdeg (adjoinOne l U) = residueTrdeg l)
    (hx' : ∀ j, absVal (adjMonomial C U (B (some j))) < 1)
    (hζ : absVal (adjMonomial C U (B none)) = 1)
    (hx : ∀ i j, 1 ≤ B.repr (0, Pi.single i 1) (some j)) :
    ∃ h : Polynomial C.ring, h.Monic ∧
      h.map (residueHomIn hC.model.2.2.2) =
        minpoly (residueFieldIn hC.model.2.2.2) (residue (adjMonomial C U (B none))) ∧
      absVal (Polynomial.aeval (adjMonomial C U (B none)) h) < 1 ∧
      ∀ (w' : Fin C.s → HahnSeries ℝ κ) (f : HahnSeries ℝ κ),
        f ∈ (adjChart C U B (Polynomial.aeval (adjMonomial C U (B none)) h) w').ring →
        (absVal f < 1 ↔ IsInCoordIdeal
          (adjChart C U B (Polynomial.aeval (adjMonomial C U (B none)) h) w') f) := by
  obtain ⟨h, hmonic, hmap, hθ, hh⟩ := exists_monic_isInCoordIdeal_lift hC.model.2.2.2 hζ.le
    (exists_absVal_aeval_lt_one hC.toIsRegularLocalChart hζ.le
      (isAlgebraic_residue_adjMonomial hC hs hζ))
  exact ⟨h, hmonic, hmap, hθ, fun w' f hf =>
    adjChart_maximalIdeal hC.toIsRegularLocalChart hU hx' hζ hx hθ hh hf⟩

end Singularity.Monomialization
