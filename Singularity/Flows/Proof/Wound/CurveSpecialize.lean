/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.CurveCoeff
import Singularity.Flows.Proof.Wound.Levels
import Singularity.Flows.Proof.Wound.SeparableHom
import Singularity.Flows.Proof.Wound.Specialize
import Singularity.Flows.Proof.Wound.Stabilizer

/-!
# Specialisation of stabilizing curves

This file is part of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of Statement F (issue #1434). Let `κ` be separably closed, `T : κ → E` a separable ring map and `J` a set of polynomials of bounded total degree over `κ`. A curve `c` over `E[t]` that stabilizes the image of `J` under `T` specialises to a curve `c₀` over `κ[t]` that stabilizes `J`, keeps a chosen nonzero coefficient of `c` nonzero, and has the coefficient `z` wherever `c` has the coefficient `T z`. So `c₀` has a zero coefficient wherever `c` has one, and keeps the constant term `1`, the level and the degree bounds of the entries of `c`.

The coefficients of `c` of degree below `N` are the values at a point of `E` of the coordinates of a generic curve over a polynomial ring over `κ`. Stabilization is the vanishing of the coefficients of the reduced substitutions, which are polynomials in these coordinates. So the point is an `E`-point of a variety over `κ`, and the specialisation theorem of `Proof/Wound/Specialize.lean` gives a `κ`-point.

## Main results

* `Singularity.Wound.genericCurve`: the generic curve of degree below `N`.
* `Singularity.Wound.Stabilizes.exists_specialize`: the specialisation of a stabilizing curve.
* `Singularity.Wound.coeffMatrix_zero_eq_one_of_specialize`,
  `Singularity.Wound.coeff_eq_zero_of_specialize`, `Singularity.Wound.HasLevel.of_specialize`,
  `Singularity.Wound.natDegree_le_of_specialize`: the specialisation keeps the constant term `1`,
  the zero coefficients, the level and the degree bounds of the entries.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

/-- The generic curve of degree below `N`: its entry `(a, l)` is `∑ i < N, Y (a, l, i) t ^ i` in
the coordinates `Y` of a polynomial ring over `κ`. -/
noncomputable def genericCurve (κ : Type*) [CommRing κ] (m N : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m × Fin N) κ)[X] :=
  Matrix.of fun a l => ∑ i : Fin N, monomial i (MvPolynomial.X (a, l, i))

variable {m : ℕ} {κ : Type*} [Field κ]

/-- The coefficients of a value of the generic curve. -/
theorem coeff_genericCurve_map {N : ℕ} {S : Type*} [CommRing S] [Algebra κ S]
    (z : Fin m × Fin m × Fin N → S) (a l : Fin m) (i : ℕ) :
    (((genericCurve κ m N).map (mapAlgHom (MvPolynomial.aeval z))) a l).coeff i =
      if h : i < N then z (a, l, ⟨i, h⟩) else 0 := by
  simp only [genericCurve, Matrix.map_apply, Matrix.of_apply, coe_mapAlgHom, Polynomial.map_sum,
    Polynomial.map_monomial, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩
      (fun j _ hj => ite_eq_right_iff.2 fun h' => absurd (Fin.ext h') hj)
      (fun h' => absurd (Finset.mem_univ _) h')]
    simp
  · exact Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h' => absurd (h' ▸ j.2) h

/-- The coefficients of the reduced substitutions of a value of the generic curve are the values
of those of the generic curve. -/
theorem coeff_coeff_reducedSubst_genericCurve {k N : ℕ}
    (G : Fin k → MvPolynomial (Fin m) κ) (π : Fin k → Fin m →₀ ℕ) {S : Type*} [CommRing S]
    [Algebra κ S] (z : Fin m × Fin m × Fin N → S) (s : Fin k) (β : Fin m →₀ ℕ) (j : ℕ) :
    ((reducedSubst G π S[X]
      ((genericCurve κ m N).map (mapAlgHom (MvPolynomial.aeval z))) s).coeff β).coeff j =
      MvPolynomial.aeval z
        (((reducedSubst G π _ (genericCurve κ m N) s).coeff β).coeff j) := by
  rw [← map_reducedSubst G π (mapAlgHom (MvPolynomial.aeval z)), MvPolynomial.coeff_map]
  simp

/-- **Specialisation of stabilizing curves.** Let `κ` be separably closed, `T : κ → E` separable
and `J` of bounded total degree. A curve `c` over `E[t]` that stabilizes the image of `J` under
`T`, with a nonzero coefficient `(c a l).coeff k`, specialises to a curve `c₀` over `κ[t]` that
stabilizes `J`, has `(c₀ a l).coeff k ≠ 0`, and has the coefficient `z` wherever `c` has the
coefficient `T z`. -/
theorem Stabilizes.exists_specialize [IsSepClosed κ] (p : ℕ) [ExpChar κ p] (hp : p.Prime)
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) {E : Type*} [Field E]
    {T : κ →+* E} (hT : IsSeparableHom p T) {c : Matrix (Fin m) (Fin m) E[X]}
    (hc : Stabilizes (C.comp T) J c) {a l : Fin m} {k : ℕ} (hk : (c a l).coeff k ≠ 0) :
    ∃ c₀ : Matrix (Fin m) (Fin m) κ[X], Stabilizes C J c₀ ∧ (c₀ a l).coeff k ≠ 0 ∧
      ∀ a' l' i (z : κ), (c a' l').coeff i = T z → (c₀ a' l').coeff i = z := by
  classical
  let := T.toAlgebra
  obtain ⟨K, G, π, hE, hspan⟩ := exists_isReducedEchelon_of_boundedTotalDegree MonomialOrder.lex hJ
  -- the coefficients of `c` as a point `y` with coordinates in `E`
  obtain ⟨N, hN⟩ : ∃ N, ∀ a l, (c a l).natDegree < N :=
    ⟨Finset.univ.sup (fun w : Fin m × Fin m => (c w.1 w.2).natDegree) + 1, fun a l =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun w : Fin m × Fin m => (c w.1 w.2).natDegree)
        (Finset.mem_univ (a, l)))⟩
  let y : Fin m × Fin m × Fin N → E := fun w => (c w.1 w.2.1).coeff w.2.2
  have hcy : (genericCurve κ m N).map (mapAlgHom (MvPolynomial.aeval y)) = c := by
    ext a' l' i
    rw [coeff_genericCurve_map]
    split_ifs with h
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN a' l') (not_lt.1 h))).symm
  have hkN : k < N := lt_of_le_of_lt (le_natDegree_of_ne_zero hk) (hN a l)
  -- a point `z` of `κ` that keeps the relations of `y`
  let e := Fintype.equivFin (Fin m × Fin m × Fin N)
  obtain ⟨c', hc'rel, hc'Q⟩ := exists_eval_ne_zero_of_isSepClosed p hp hT (y ∘ e.symm)
    (Q := MvPolynomial.rename e (MvPolynomial.X (a, l, ⟨k, hkN⟩)))
    (by simpa [MvPolynomial.aeval_rename, y] using hk)
  let z := c' ∘ e
  have hrel : ∀ P, MvPolynomial.aeval y P = 0 → MvPolynomial.eval z P = 0 := fun P hP => by
    have := hc'rel (MvPolynomial.rename e P) (by
      rw [MvPolynomial.aeval_rename]
      convert hP
      ext w
      simp)
    rwa [MvPolynomial.eval_rename] at this
  refine ⟨(genericCurve κ m N).map (mapAlgHom (MvPolynomial.aeval z)), ?_, ?_, ?_⟩
  · have h1 := (hE.stabilizes_iff hspan c).1 hc
    rw [← Polynomial.algebraMap_eq]
    refine (hE.stabilizes_iff hspan _).2 fun s => ?_
    ext β j
    have h2 := coeff_coeff_reducedSubst_genericCurve G π y s β j
    rw [hcy, h1 s] at h2
    rw [coeff_coeff_reducedSubst_genericCurve]
    refine (show MvPolynomial.eval z _ = 0 from hrel _ ?_).trans ?_
    · rw [← h2]
      simp
    · simp
  · rw [coeff_genericCurve_map]
    simpa [hkN, MvPolynomial.eval_rename, z] using hc'Q
  · intro a' l' i w hw
    rw [coeff_genericCurve_map]
    split_ifs with h
    · have := hrel (MvPolynomial.X (a', l', ⟨i, h⟩) - MvPolynomial.C w) (by
        simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
          RingHom.algebraMap_toAlgebra, y, hw, sub_self])
      simpa [sub_eq_zero] using this
    · have h0 : T w = 0 := by
        rw [← hw]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN a' l') (not_lt.1 h))
      exact ((map_eq_zero_iff T T.injective).1 h0).symm

section Keep

variable {E : Type*} [Field E] {T : κ →+* E} {c : Matrix (Fin m) (Fin m) E[X]}
  {c₀ : Matrix (Fin m) (Fin m) κ[X]}
  (h : ∀ a l i (z : κ), (c a l).coeff i = T z → (c₀ a l).coeff i = z)
include h

/-- A specialisation keeps the coefficient matrices of `c` that are defined over `κ`. -/
theorem coeffMatrix_eq_of_specialize {i : ℕ} {A : Matrix (Fin m) (Fin m) κ}
    (hA : coeffMatrix c i = A.map T) : coeffMatrix c₀ i = A := by
  ext a l
  exact h a l i _ (by simpa using congrFun (congrFun hA a) l)

/-- A specialisation has a zero coefficient wherever `c` has one. -/
theorem coeff_eq_zero_of_specialize {a l : Fin m} {i : ℕ} (hc : (c a l).coeff i = 0) :
    (c₀ a l).coeff i = 0 :=
  h a l i 0 (by rw [hc, map_zero])

/-- A specialisation keeps the constant term `1`. -/
theorem coeffMatrix_zero_eq_one_of_specialize (hc : coeffMatrix c 0 = 1) :
    coeffMatrix c₀ 0 = 1 :=
  coeffMatrix_eq_of_specialize h (by rw [hc, Matrix.map_one _ (map_zero T) (map_one T)])

/-- A specialisation keeps the entries of `c` that are defined over `κ`. -/
theorem eq_of_specialize {a l : Fin m} {f : κ[X]} (hf : c a l = f.map T) : c₀ a l = f := by
  ext i
  exact h a l i _ (by rw [hf, coeff_map])

/-- A specialisation keeps the level. -/
theorem HasLevel.of_specialize {r : ℕ} (hc : HasLevel r c) : HasLevel r c₀ := by
  intro a l hal
  have h1 := hc a l hal
  rw [Matrix.sub_apply, sub_eq_zero] at h1 ⊢
  refine eq_of_specialize h (h1.trans ?_)
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- A specialisation keeps the degree bounds of the entries. -/
theorem natDegree_le_of_specialize {a l : Fin m} {d : ℕ} (hd : (c a l).natDegree ≤ d) :
    (c₀ a l).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero] at hd ⊢
  exact fun i hi => coeff_eq_zero_of_specialize h (hd i hi)

end Keep

end Wound

end Singularity
