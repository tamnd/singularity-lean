/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Henselization
import Singularity.Charts.Proof.ColumnRank

/-!
# Translation by a Gauss tuple within the separation radii

Steps T1, T2 and R0′ of the proof of Statement C (Volume 10, Section 21.3, issue #1435), with the
bound T2′ that combines T1 with the distance to `C^alg`. Let `C` be a subfield of `Ω`, `z` an
`e`-tuple, `ρ_i = dist(z_i, C(z_j : j ≠ i)^alg)` its separation radii, and `Y` a Gauss tuple over
`C(z)^alg` of radii at most `ρ`.

## Main results

* `Charts.isometric_translate`: T1, `|P(z + Y)| = |P(z)|` for every polynomial `P` over `C`.
* `Charts.absVal_aeval_add_sub_le_distance`: T2′, `|P(z + Y) - P(z)| ≤ dist(P(z), C^alg)`.
* `Charts.absVal_sub_le_distance_algHull`: T2, two isometric maps that agree on `E^alg` differ at
  `x` by at most `dist(x, E^alg)`.
* `Charts.sepRadius_pos_of_minimal`: R0′, the separation radii are positive when no `z_i` lies
  in the closure of `E(z_j : j ≠ i)^alg`, in the form that some element of `E(z)` keeps a
  positive distance from it.

## The proof of T1

The proof moves one coordinate at a time. At step `j` the coordinates before `j` are already
translated, and `P` becomes a polynomial `q` in the variable of slot `j` whose coefficients are
algebraic over `F(Y)`, for `F = C(z_i : i ≠ j)`. Every root `r` of `q` is algebraic over `F(Y)`,
so the Gauss step gives `ψ` algebraic over `F` with `|z_j - ψ| ≤ |z_j - r|`. Hence
`|z_j - r| ≥ ρ_j ≥ |Y_j|`, and the ultrametric inequality, factor by factor, gives
`|q(z_j + Y_j)| ≤ |q(z_j)|`. For the reverse inequality, `P(z + Y) = R(Y)` for the polynomial
`R(X) = P(z + X)`, whose coefficients lie in `C(z)^alg` and whose constant term is `P(z)`. Since `Y`
is Gauss over `C(z)^alg`, `|R(Y)| ≥ |R(0)| = |P(z)|`. The proof is written for polynomials over
`C^alg`, which gives T2′ by applying it to `P - c` for `c ∈ C^alg`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Moving `ω` by `η` does not increase a product of factors `ω - r` when `|η| ≤ |ω - r|` for
every `r`. -/
theorem absVal_prod_add_sub_le (s : Multiset (HahnSeries ℝ κ)) {ω η : HahnSeries ℝ κ}
    (h : ∀ r ∈ s, absVal η ≤ absVal (ω - r)) :
    absVal (s.map fun r => ω + η - r).prod ≤ absVal (s.map fun r => ω - r).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons r s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    refine mul_le_mul' ?_ (ih fun r' hr' => h r' (Multiset.mem_cons_of_mem hr'))
    rw [show ω + η - r = (ω - r) + η by ring]
    exact (absVal.map_add _ _).trans (max_le le_rfl (h r (Multiset.mem_cons_self r s)))

/-- Moving `ω` by `η` does not increase the value of a polynomial over `Ω` when `|η|` is at most
the distance from `ω` to each root. -/
theorem absVal_eval_add_le_of_roots [IsAlgClosed κ] (q : Polynomial (HahnSeries ℝ κ))
    {ω η : HahnSeries ℝ κ} (h : ∀ r ∈ q.roots, absVal η ≤ absVal (ω - r)) :
    absVal (q.eval (ω + η)) ≤ absVal (q.eval ω) := by
  by_cases hq : q = 0
  · simp [hq]
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hev : ∀ x, q.eval x = q.leadingCoeff * (q.roots.map fun r => x - r).prod := by
    intro x
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  rw [hev, hev, map_mul, map_mul]
  exact mul_le_mul_of_nonneg_left (absVal_prod_add_sub_le _ h) zero_le

/-- Reading a polynomial over `E` as one over a larger `F` does not change its values. -/
theorem aeval_map_inclusion {E F : IntermediateField k (HahnSeries ℝ κ)} (h : E ≤ F) {σ : Type*}
    (w : σ → HahnSeries ℝ κ) (P : MvPolynomial σ E) :
    aeval w (P.map (IntermediateField.inclusion h).toRingHom) = aeval w P := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

variable {C : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ} {z Y : Fin e → HahnSeries ℝ κ}
  {ρ : Fin e → ℝ≥0}

/-- The lower bound of T1: `|P(z + Y)| ≥ |P(z)|` for `P` over `C^alg`, since `P(z + X)` has
coefficients in `C(z)^alg` and constant term `P(z)`. -/
theorem absVal_aeval_le_aeval_add (hY : IsGaussTuple (algHull (adjoinTuple C z)) Y ρ)
    (P : MvPolynomial (Fin e) (algHull C)) :
    absVal (aeval z P) ≤ absVal (aeval (z + Y) P) := by
  have hCM : algHull C ≤ algHull (adjoinTuple C z) := algHull_mono (le_adjoinTuple C z)
  have hzM : ∀ i, z i ∈ algHull (adjoinTuple C z) := fun i =>
    le_algHull _ (mem_adjoinTuple C z i)
  obtain ⟨R, hR, hRM⟩ : ∃ R : MvPolynomial (Fin e) (HahnSeries ℝ κ),
      (∀ w, eval w R = aeval (z + w) P) ∧ ∀ d, R.coeff d ∈ algHull (adjoinTuple C z) := by
    refine ⟨(aeval (fun i => (MvPolynomial.C (⟨z i, hzM i⟩ : algHull (adjoinTuple C z)) + X i :
        MvPolynomial (Fin e) (algHull (adjoinTuple C z))))
      (P.map (IntermediateField.inclusion hCM).toRingHom)).map (algebraMap _ _),
      fun w => ?_, fun d => by rw [coeff_map]; exact Subtype.prop _⟩
    have hg : (fun i => aeval w (MvPolynomial.C ⟨z i, hzM i⟩ + X i :
        MvPolynomial (Fin e) (algHull (adjoinTuple C z)))) = z + w := by
      funext i
      rw [map_add, aeval_C, aeval_X]
      rfl
    rw [eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval, hg, aeval_map_inclusion]
  have h0 : R.coeff 0 = aeval z P := by
    rw [← constantCoeff_eq, ← eval_zero, hR, add_zero]
  have hle := le_ambientGaussNorm (c := ρ) R 0
  rw [Finsupp.prod_zero_index, mul_one, h0, ← hY.absVal_eval_eq R hRM, hR] at hle
  exact hle

/-- The upper bound of T1: `|P(z + Y)| ≤ |P(z)|` for `P` over `C^alg`. -/
theorem absVal_aeval_add_le_aeval [IsAlgClosed κ] (hz : ∀ i, ρ i ≤ sepRadius C z i)
    (hY : IsGaussTuple (algHull (adjoinTuple C z)) Y ρ) (P : MvPolynomial (Fin e) (algHull C)) :
    absVal (aeval (z + Y) P) ≤ absVal (aeval z P) := by
  classical
  let w : ℕ → Fin e → HahnSeries ℝ κ := fun j i => z i + if (i : ℕ) < j then Y i else 0
  have hwe : w e = z + Y := funext fun i => by simp [w, i.isLt]
  suffices hw : ∀ j, j ≤ e → absVal (aeval (w j) P) ≤ absVal (aeval z P) by
    rw [← hwe]
    exact hw e le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : w 0 = z := funext fun i => by simp [w]
    exact le_of_eq (by rw [h0])
  | succ j ih =>
    intro hj
    refine le_trans ?_ (ih (Nat.le_of_succ_le hj))
    let i₀ : Fin e := ⟨j, hj⟩
    let F := adjoinTuple C fun i : {i : Fin e // i ≠ i₀} => z i
    have hCK : algHull C ≤ algHull (adjoinTuple F Y) :=
      algHull_mono ((le_adjoinTuple C _).trans (le_adjoinTuple F Y))
    have hwK : ∀ i, i ≠ i₀ → w j i ∈ algHull (adjoinTuple F Y) := fun i hi => le_algHull _ <|
      add_mem (le_adjoinTuple F Y
        (mem_adjoinTuple C (fun i : {i : Fin e // i ≠ i₀} => z i) ⟨i, hi⟩))
        (by split_ifs; exacts [mem_adjoinTuple F Y i, zero_mem _])
    -- The polynomial `q` in the variable of slot `i₀`, with coefficients in `F(Y)^alg`.
    let g : Fin e → Polynomial (algHull (adjoinTuple F Y)) := fun i =>
      if hi : i = i₀ then Polynomial.X else Polynomial.C ⟨w j i, hwK i hi⟩
    let qK := aeval g (P.map (IntermediateField.inclusion hCK).toRingHom)
    let q := qK.map (algebraMap (algHull (adjoinTuple F Y)) (HahnSeries ℝ κ))
    have hq : ∀ a, q.eval a = aeval (fun i => if i = i₀ then a else w j i) P := by
      intro a
      have hg : (fun i => Polynomial.aeval a (g i)) = fun i => if i = i₀ then a else w j i := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          simp [g]
        · simp only [g, hi, dite_false, ite_false, Polynomial.aeval_C]
          rfl
      rw [Polynomial.eval_map_algebraMap, ← AlgHom.comp_apply, comp_aeval, hg,
        aeval_map_inclusion]
    have hwj : (fun i => if i = i₀ then z i₀ else w j i) = w j := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp [w, i₀]
      · simp [hi]
    have hwj1 : (fun i => if i = i₀ then z i₀ + Y i₀ else w j i) = w (j + 1) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp [w, i₀]
      · have hc : (i : ℕ) < j + 1 ↔ (i : ℕ) < j := by
          have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
          omega
        simp [w, hi, hc]
    rw [← hwj, ← hwj1, ← hq, ← hq]
    refine absVal_eval_add_le_of_roots q fun r hr => ?_
    have hq0 : q ≠ 0 := fun h => by simp [h] at hr
    have hqK0 : qK ≠ 0 := fun h => hq0 (by simp [q, h])
    have hrK : IsAlgebraic (algHull (adjoinTuple F Y)) r := ⟨qK, hqK0, by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hq0).1 hr⟩
    have hFM : F ≤ algHull (adjoinTuple C z) :=
      (IntermediateField.adjoin_le_iff.2 (Set.union_subset (le_adjoinTuple C z) (by
        rintro _ ⟨i, rfl⟩
        exact mem_adjoinTuple C z i))).trans (le_algHull _)
    obtain ⟨ψ, hψ, hψr⟩ := exists_isAlgebraic_absVal_sub_le_of_isGaussTuple hFM
      (le_algHull _ (mem_adjoinTuple C z i₀)) hY r (isAlgebraic_of_isAlgebraic_algHull hrK)
    calc absVal (Y i₀) = ρ i₀ := hY.absVal_eq i₀
      _ ≤ sepRadius C z i₀ := hz i₀
      _ ≤ absVal (z i₀ - ψ) := distance_le (mem_algHull.2 hψ)
      _ ≤ absVal (z i₀ - r) := hψr

/-- T1 over `C^alg`: `|P(z + Y)| = |P(z)|` for every polynomial `P` over `C^alg`. -/
theorem isometric_translate_algHull [IsAlgClosed κ] (hz : ∀ i, ρ i ≤ sepRadius C z i)
    (hY : IsGaussTuple (algHull (adjoinTuple C z)) Y ρ) (P : MvPolynomial (Fin e) (algHull C)) :
    absVal (aeval (z + Y) P) = absVal (aeval z P) :=
  le_antisymm (absVal_aeval_add_le_aeval hz hY P) (absVal_aeval_le_aeval_add hY P)

/-- **T1.** Let `ρ_i ≤ dist(z_i, C(z_j : j ≠ i)^alg)` and `Y` a Gauss tuple of radii `ρ` over
`C(z)^alg`. Then `|P(z + Y)| = |P(z)|` for every polynomial `P` over `C`, so `z ↦ z + Y` is an
isometric embedding of `C(z)`. -/
theorem isometric_translate [IsAlgClosed κ] (hz : ∀ i, ρ i ≤ sepRadius C z i)
    (hY : IsGaussTuple (algHull (adjoinTuple C z)) Y ρ) (P : MvPolynomial (Fin e) C) :
    absVal (aeval (z + Y) P) = absVal (aeval z P) := by
  rw [← aeval_map_inclusion (le_algHull C), ← aeval_map_inclusion (le_algHull C)]
  exact isometric_translate_algHull hz hY _

/-- **T2′.** Under the hypotheses of T1, `|P(z + Y) - P(z)| ≤ dist(P(z), C^alg)` for every
polynomial `P` over `C`. -/
theorem absVal_aeval_add_sub_le_distance [IsAlgClosed κ] (hz : ∀ i, ρ i ≤ sepRadius C z i)
    (hY : IsGaussTuple (algHull (adjoinTuple C z)) Y ρ) (P : MvPolynomial (Fin e) C) :
    absVal (aeval (z + Y) P - aeval z P) ≤ distance (algHull C) (aeval z P) := by
  refine le_distance_iff.2 fun c hc => ?_
  have hQ : ∀ w : Fin e → HahnSeries ℝ κ, aeval w (P.map (IntermediateField.inclusion
      (le_algHull C)).toRingHom - MvPolynomial.C ⟨c, hc⟩) = aeval w P - c := fun w => by
    rw [map_sub, aeval_C, aeval_map_inclusion]
    rfl
  have h := isometric_translate_algHull hz hY
    (P.map (IntermediateField.inclusion (le_algHull C)).toRingHom - MvPolynomial.C ⟨c, hc⟩)
  rw [hQ, hQ] at h
  rw [show aeval (z + Y) P - aeval z P = (aeval (z + Y) P - c) - (aeval z P - c) by ring]
  exact (absVal.map_sub _ _).trans (max_le h.le le_rfl)

/-- **T2.** Two isometric ring maps `φ, ψ` of `Ω` that agree on `E^alg` move `x` apart by at most
`dist(x, E^alg)`: `|φ(x) - ψ(x)| ≤ dist(x, E^alg)`. -/
theorem absVal_sub_le_distance_algHull {E : IntermediateField k (HahnSeries ℝ κ)}
    {φ ψ : HahnSeries ℝ κ →+* HahnSeries ℝ κ} (hφ : ∀ f, absVal (φ f) = absVal f)
    (hψ : ∀ f, absVal (ψ f) = absVal f) (h : ∀ f ∈ algHull E, φ f = ψ f)
    (x : HahnSeries ℝ κ) :
    absVal (φ x - ψ x) ≤ distance (algHull E) x := by
  refine le_distance_iff.2 fun c hc => ?_
  rw [show φ x - ψ x = φ (x - c) - ψ (x - c) by rw [map_sub, map_sub, h c hc]; ring]
  exact (absVal.map_sub _ _).trans (max_le (hφ _).le (hψ _).le)

/-- The distance from a subfield `L` is `0` exactly at the limits of elements of `L`. -/
theorem distance_eq_zero_iff_mem_limitClosure {L : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} : distance L x = 0 ↔ x ∈ limitClosure L := by
  refine ⟨fun h ε hε => exists_lt_of_distance_lt (h ▸ hε), fun h => ?_⟩
  by_contra h0
  obtain ⟨c, hc, hlt⟩ := h _ (pos_iff_ne_zero.2 h0)
  exact (distance_le hc).not_gt hlt

/-- **R0′.** If for each `i` some element of `E(z)` has positive distance from
`E(z_j : j ≠ i)^alg`, then every separation radius `ρ_i` is positive. -/
theorem sepRadius_pos_of_minimal {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {z : Fin e → HahnSeries ℝ κ}
    (hmin : ∀ i, ∃ f ∈ adjoinTuple E z,
      0 < distance (algHull (adjoinTuple E fun j : {j : Fin e // j ≠ i} => z j)) f) :
    ∀ i, 0 < sepRadius E z i := by
  intro i
  obtain ⟨f, hf, hpos⟩ := hmin i
  refine pos_iff_ne_zero.2 fun h0 => hpos.ne' ?_
  set A := algHull (adjoinTuple E fun j : {j : Fin e // j ≠ i} => z j)
  have hA : A ≤ limitClosure A := le_limitClosure A
  have hEA : adjoinTuple E (fun j : {j : Fin e // j ≠ i} => z j) ≤ limitClosure A :=
    (le_algHull _).trans hA
  have hle : adjoinTuple E z ≤ limitClosure A := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset
      ((le_adjoinTuple E _).trans hEA) ?_)
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj
      exact distance_eq_zero_iff_mem_limitClosure.1 h0
    · exact hEA (mem_adjoinTuple E (fun j : {j : Fin e // j ≠ i} => z j) ⟨j, hj⟩)
  exact distance_eq_zero_iff_mem_limitClosure.2 (hle hf)

end Singularity.Charts
