/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PerturbStep

/-!
# A criterion for HR from a coordinate in `F`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves the last part of the step from statement 2 to statement 1 of Proposition 7.4.25 of Volume 9 of the handbook (Proposition 6.9.14): the part after Proposition 7.4.18 with `B = F`. It uses the perturbation of generators, which is the named statement `Singularity.T3QuotedInputs.PerturbationOfGenerators` (Theorem 3.52.6).

## Main results

* `Singularity.T3HRCriterion.hrWith_of_perturbation_tower`: let `F | k(x)` be separable with `t`, let `u_i ^ p ^ n = x_i` and `F_n = F(u)`. Let `T' ∈ F`, let `ζ = (T', y_1, ..., y_m)` be algebraically independent over `k` with an analytic bound, let the `y_i` have free values and be limits of elements of `F_n`, and let `F_n ⊆ h_Ω(k(ζ))`. Then HR(`F`) holds with `(y'', T')` for some `y'' ∈ F^m`.
* `Singularity.T3HRCriterion.hrWith_of_hrWith_closure`: HR(`F_n`) with `(y', T')` and `T' ∈ F` give HR(`F`) with `(φ_n(y'), T')`.

## The proof

The perturbation step (`T3PerturbStep.hrWith_of_perturbation`) gives `y' ∈ F_n^m` such that HR(`F_n`) holds with `(y', T')`. Lemma 7.4.12, part 4 (`T3FrobeniusLink.hrWith_closure_iff_towerField`), gives HR(`E_n`) with `(φ_n(y'), T'^{p^n})`, where `φ_n(a) = a ^ p ^ n` and `φ_n(y') ∈ E_n^m`. Since `T' ∈ F`, Proposition 7.4.22, part 2 (`T3FrobeniusLink.hrWith_of_hrWith_towerField`), with `b = T'^{p^n}`, gives HR(`F`) with `(φ_n(y'), T')`.

## The scope

* The data `T' ∈ F`, `y` and `F_n ⊆ h_Ω(k(T', y))` are the output of Proposition 7.4.18 with `B = F`, which is not in the library. In the handbook the coordinate `T` of statement 2 is transcendental over `l` with `dist(T, \tilde l) < ∞` by Step 4 of the proof of Proposition 7.4.15 (`T3SplitDisc.transcendental_and_not_isLimit`) and Corollary 7.2.13.
* The analytic bound `c` of `ζ` is a hypothesis, as in `T3PerturbStep`. In the handbook it comes from Theorem 7.2.15 for `F_n`. The step from the finite numbers `Λ_i` to an analytic bound in the sense of `T3QuotedInputs.IsAnalyticBound` is not in the library.
* So the step from statement 2 to statement 1 is proved here only from these data. The step from statement 1 to statement 3 needs fact (F2), that a complete field of rank one is henselian, for the closure of `k(y, t)` in the valuation subring setting. It is not proved here.
* The quoted perturbation of generators (Theorem 3.52.6) is not proved. It is a hypothesis of the main theorem, by its name.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.12, Proposition 7.4.18, Theorem 7.4.19, Proposition 7.4.22 and Proposition 7.4.25.
* The handbook, Volume 9, Section 6.9: Lemma 6.9.1, Proposition 6.9.8, Theorem 6.9.9, Proposition 6.9.12 and Proposition 6.9.14.
* The handbook, Volume 9, Section 3.52: Theorem 3.52.6.
-/

open IntermediateField

namespace Singularity

namespace T3HRCriterion

open T1DescentAssembly T3QuotedInputs T3FrobeniusLink T3SeparableTower T3InseparableBase

universe u v

variable {k Ω : Type u} {F : Type v} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω] {W : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP F p]
  [CharP Ω p] [CharP k p] [PerfectRing k p] [IsAlgClosed Ω] {m : ℕ}

/-- **HR(`F`) from HR(`F_n`) with a second generator in `F`** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14, the end of the step from statement 2 to statement 1). Let `F | k(x)` be separable with `t`, let `u_i ^ p ^ n = x_i` in `Ω`, and let `F_n = F(u)`. If HR(`F_n`) holds with `(y', T')` and `T' ∈ F`, then HR(`F`) holds with `(y'', T')` for some `y'' ∈ F^m` with `y''_i = y'_i ^ p ^ n`. -/
theorem hrWith_of_hrWith_closure {x : Fin m → F} {t : F} (h : IsSeparatingWith k x t) (n : ℕ)
    {u : Fin m → Ω} (hu : ∀ i, u i ^ p ^ n = algebraMap F Ω (x i)) {y' : Fin m → Ω} {T : F}
    (hy : HRWith k W (Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u)) y'
      (algebraMap F Ω T)) :
    ∃ y'' : Fin m → F, (∀ i, algebraMap F Ω (y'' i) = y' i ^ p ^ n) ∧
      HRWith k W (algebraMap F Ω).fieldRange (fun i => algebraMap F Ω (y'' i))
        (algebraMap F Ω T) := by
  have hE := (hrWith_closure_iff_towerField n hu).1 hy
  choose y'' _hmem hy'' using fun i => Subfield.mem_map.1 (hE.mem_y i)
  have hfun : (fun i => y' i ^ p ^ n) = fun i => algebraMap F Ω (y'' i) :=
    funext fun i => (hy'' i).symm
  rw [hfun, ← map_pow (algebraMap F Ω) T] at hE
  exact ⟨y'', hy'', hrWith_of_hrWith_towerField h n hE⟩

/-- **The step from statement 2 to statement 1, after Proposition 7.4.18** (Volume 9, Proposition 7.4.25 of the handbook, which is Proposition 6.9.14). Assume the perturbation of generators `PerturbationOfGenerators` (Theorem 3.52.6), and let the valuation of `Ω` have rank one. Let `F | k(x)` be separable with `t`, let `u_i ^ p ^ n = x_i` in `Ω`, and let `F_n = F(u)`. Let `T' ∈ F` and `y ∈ Ω^m` be the data of Proposition 7.4.18 with `B = F`: `ζ = (T', y_1, ..., y_m)` is algebraically independent over `k` with a value of `k(ζ)` that is not `0`, the `y_i` are nonzero with free values, and `F_n ⊆ h_Ω(k(ζ))`. Let the values of the nonzero `c_i` be an analytic bound for `ζ`, and let each `y_i` be a limit of elements of `F_n`. Then HR(`F`) holds with `(y'', T')` for some `y'' ∈ F^m`. -/
theorem hrWith_of_perturbation_tower (hP : PerturbationOfGenerators.{u}) (hW : ringKrullDim W = 1)
    {x : Fin m → F} {t : F} (h : IsSeparatingWith k x t) (n : ℕ) {u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = algebraMap F Ω (x i)) {T : F} {y : Fin m → Ω} (hy0 : ∀ i, y i ≠ 0)
    (hy : HasFreeValues W y)
    (hind : AlgebraicIndependent k (Fin.cons (algebraMap F Ω T) y : Fin (m + 1) → Ω))
    (hnt : ∃ a ∈ adjoin k (Set.range (Fin.cons (algebraMap F Ω T) y : Fin (m + 1) → Ω)),
      a ≠ 0 ∧ W.valuation a ≠ 1)
    {c : Fin (m + 1) → Ω} (hc0 : ∀ i, c i ≠ 0)
    (hc : IsAnalyticBound k W (Fin.cons (algebraMap F Ω T) y : Fin (m + 1) → Ω) c)
    (hLH : ∀ a ∈ Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u),
      a ∈ henselization W.valuation
        (adjoin k (Set.range (Fin.cons (algebraMap F Ω T) y : Fin (m + 1) → Ω))))
    (hdense : ∀ i, IsLimit W (Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u)) (y i)) :
    ∃ y'' : Fin m → F,
      HRWith k W (algebraMap F Ω).fieldRange (fun i => algebraMap F Ω (y'' i))
        (algebraMap F Ω T) := by
  have hT : algebraMap F Ω T ∈ Subfield.closure (Set.range (algebraMap F Ω) ∪ Set.range u) :=
    Subfield.subset_closure (Or.inl ⟨T, rfl⟩)
  obtain ⟨y', -, hy'⟩ :=
    T3PerturbStep.hrWith_of_perturbation hP W hW hT hy0 hy hind hnt hc0 hc hLH hdense
  obtain ⟨y'', -, h''⟩ := hrWith_of_hrWith_closure h n hu hy'
  exact ⟨y'', h''⟩

end T3HRCriterion

end Singularity
