/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianBlowupPrincipal
import Singularity.Invariant.LogJacobianCenter

/-!
# The blowup of a curve does not keep a principal log-Jacobian ideal

Lemma A1 of research note 104 (`exists_map_logJacobian_pointChart_eq_span`, in
`LogJacobianBlowupPrincipal.lean`) says: if the log-Jacobian ideal `Θ(g)` is principal in the
local ring of the origin, then after a chart of the blowup of the origin the new ideal `Θ'` is
principal again. This file proves Example 107.7 of research note 107, which shows that the lemma
fails for the blowup of a curve.

The variables are `x_0, x_1, x_2` (the note writes `x_1, x_2, x_3`). Let `k` be a field, let
`m ≥ 2` with `m ≠ 0` in `k`, and let `a = x_1 + x_2^m` (`curveExample m`). Let `Δ ⊆ {0}`, so the
divisor is `E = ∅` or `E = V(x_0)`. Then `∂_1 a = 1`, so `Θ_Δ(a) = (1)`
(`logJacobian_curveExample`): `J = (1)` and `h = 1`. Blow up the curve `C = V(x_0, x_1)`, which
is regular and has normal crossings with `E`, and take the chart `x_0 = s`, `x_1 = s t` at the
origin (`centerChart {0, 1} 0 0`). The total transform is `a' = x_0 x_1 + x_2^m`
(`centerChart_curveExample`), and the new divisor is `V(x_0)` (`centerDivisor_curveExample`).
So

  `Θ'(a') = (x_0 ∂_0 a', ∂_1 a', ∂_2 a') = (x_0 x_1, x_0, m x_2^(m-1)) = (x_0, x_2^(m-1))`

(`logJacobian_centerChart_curveExample`). For `Δ = {0}` this is the form of research note 107a,
Fix 9: the generator `A_0 = x_0 ∂_0 a = 0` is replaced by the chain rule term
`A_0 + x_0 x_1 A_1 = x_0 x_1`, and the coefficient of `dt` is `x_0 A_1 = x_0`.

The ideal `(x_0, x_2^(m-1))` is not principal in the local ring of the origin
(`not_isPrincipal_map_logJacobian_centerChart_curveExample`). The proof: in a local ring, if
`(a, b)` is principal, then `b ∈ (a)` or `a ∈ (b)` (`mem_span_singleton_or_of_span_pair_eq`).
Neither holds here. If `u x_2^(m-1) ∈ (x_0)` with `u(0) ≠ 0`, then the substitution `x_0 ↦ 0`
gives `u(0, x_1, x_2) x_2^(m-1) = 0`, which is false. The other case is the same with `x_0`
and `x_2` swapped (`not_mem_span_X_pow_originLocalRing`).

So the persistence of `J = (1)` holds for point blowups and fails for curve centres, even when
`a` is a regular parameter. For comparison, every chart of the blowup of the origin keeps the
ideal principal for the same `a`, by Lemma A1
(`exists_map_logJacobian_pointChart_curveExample_eq_span`). The statement is proved for every
`m ≥ 2` with `m ≠ 0` in `k`, in every characteristic.

## Main definitions

* `curveExample m`: the polynomial `x_1 + x_2^m`.

## Main results

* `mem_span_singleton_or_of_span_pair_eq`: in a local ring, if `(a, b) = (f)`, then `b ∈ (a)` or
  `a ∈ (b)`.
* `not_mem_span_X_pow_originLocalRing`: for `i ≠ j` and `b ≥ 1`, `x_i^a ∉ (x_j^b)` in the local
  ring of the origin.
* `logJacobian_curveExample`: `Θ_Δ(x_1 + x_2^m) = (1)` for `1 ∉ Δ`.
* `logJacobian_centerChart_curveExample`: `Θ'(a') = (x_0, x_2^(m-1))` in `k[x]`.
* `not_isPrincipal_map_logJacobian_centerChart_curveExample`: Example 107.7 of research note 107.
  The ideal `Θ'(a')` is not principal in the local ring of the origin of the chart.
* `exists_map_logJacobian_pointChart_curveExample_eq_span`: the contrast with Lemma A1. Each
  chart of the blowup of the origin gives `Θ' = (x_j^e)` with `e ∈ {0, 1}`.

## References

* Research note 107, Example 107.7, and research note 107a, Fix 9.
* Research note 104, Section 5: Lemma A1.
* Volume 7, Section 3.4 of the handbook.
-/

open MvPolynomial

namespace Singularity

/-! ### Principal ideals with two generators in a local ring -/

section LocalRing

/-- In a local ring, if the ideal `(a, b)` is principal, then `b ∈ (a)` or `a ∈ (b)`. -/
theorem mem_span_singleton_or_of_span_pair_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {a b f : R} (h : Ideal.span {a, b} = Ideal.span {f}) :
    b ∈ Ideal.span {a} ∨ a ∈ Ideal.span {b} := by
  have ha : a ∈ Ideal.span {f} := h ▸ Ideal.subset_span (Set.mem_insert a {b})
  have hb : b ∈ Ideal.span {f} := h ▸ Ideal.subset_span (Set.mem_insert_of_mem a rfl)
  have hf : f ∈ Ideal.span {a, b} := h ▸ Ideal.mem_span_singleton_self f
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hf
  by_cases hαu : IsUnit α
  · left
    rw [Ideal.mem_span_singleton, ← hα]
    exact hαu.mul_left_dvd.mpr (Ideal.mem_span_singleton.mp hb)
  by_cases hβu : IsUnit β
  · right
    rw [Ideal.mem_span_singleton, ← hβ]
    exact hβu.mul_left_dvd.mpr (Ideal.mem_span_singleton.mp ha)
  right
  have hm : c * α + d * β ∈ IsLocalRing.maximalIdeal R :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hαu))
      (Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr hβu))
  have hu : IsUnit (1 - (c * α + d * β)) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (c * α + d * β) with h' | h'
    · exact absurd hm (IsLocalRing.notMem_maximalIdeal.mpr h')
    · exact h'
  have hf0 : (1 - (c * α + d * β)) * f = 0 := by
    rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, hα, hβ, hcd, sub_self]
  rw [← hα, hu.mul_right_eq_zero.mp hf0, mul_zero]
  exact Ideal.zero_mem _

end LocalRing

/-! ### Monomials in the local ring of the origin -/

section Origin

variable {σ k : Type*} [Field k] [DecidableEq σ]

/-- The substitution `x_j ↦ 0` keeps the constant term. -/
theorem constantCoeff_aeval_ite_zero (j : σ) (f : MvPolynomial σ k) :
    constantCoeff (aeval (fun l => if l = j then (0 : MvPolynomial σ k) else X l) f) =
      constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P l hP =>
    rw [map_mul, map_mul, map_mul, hP, aeval_X, constantCoeff_X]
    split_ifs <;> simp

/-- In `k[x]`, if `i ≠ j`, `b ≥ 1` and `u(0) ≠ 0`, then `u x_i^a ∉ (x_j^b)`. -/
theorem mul_X_pow_notMem_span_X_pow {i j : σ} (hij : i ≠ j) (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {u : MvPolynomial σ k} (hu : constantCoeff u ≠ 0) :
    u * X i ^ a ∉ Ideal.span {(X j ^ b : MvPolynomial σ k)} := by
  intro hmem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hmem
  have hψ := congrArg (aeval fun l => if l = j then (0 : MvPolynomial σ k) else X l) hq
  simp only [map_mul, map_pow, aeval_X, ↓reduceIte, hij] at hψ
  rw [zero_pow (by omega), mul_zero] at hψ
  have hψu : aeval (fun l => if l = j then (0 : MvPolynomial σ k) else X l) u = 0 :=
    (mul_eq_zero.mp hψ.symm).resolve_right (pow_ne_zero _ (X_ne_zero i))
  exact hu (by rw [← constantCoeff_aeval_ite_zero j u]; exact congrArg constantCoeff hψu)

/-- **No monomial divisibility at the origin.** For `i ≠ j` and `b ≥ 1`, `x_i^a ∉ (x_j^b)` in
the local ring of the origin. -/
theorem not_mem_span_X_pow_originLocalRing {i j : σ} (hij : i ≠ j) (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X i ^ a) ∉
      Ideal.span {algebraMap (MvPolynomial σ k) (OriginLocalRing σ k) (X j ^ b)} := by
  intro hmem
  rw [← Set.image_singleton, ← Ideal.map_span] at hmem
  obtain ⟨⟨q, s⟩, hqs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (originIdeal σ k).primeCompl _).mp hmem
  dsimp only at hqs
  rw [← map_mul] at hqs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (originIdeal σ k).primeCompl _).mp hqs
  have hcs : constantCoeff ((c : MvPolynomial σ k) * (s : MvPolynomial σ k)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (fun h => c.2 (mem_originIdeal.mpr h))
      (fun h => s.2 (mem_originIdeal.mpr h))
  refine mul_X_pow_notMem_span_X_pow hij a hb hcs ?_
  have heq : (c : MvPolynomial σ k) * (s : MvPolynomial σ k) * X i ^ a =
      (c : MvPolynomial σ k) * (X i ^ a * (s : MvPolynomial σ k)) := by ring
  rw [heq, hc]
  exact Ideal.mul_mem_left _ _ q.2

end Origin

/-! ### Example 107.7 -/

section Example

variable {k : Type*} [Field k] [DecidableEq k] {m : ℕ} {Δ : Finset (Fin 3)}

/-- The polynomial `a = x_1 + x_2^m` of Example 107.7 of research note 107 (the note writes
`x_2 + x_3^m`). It is a regular parameter at the origin. -/
noncomputable def curveExample (m : ℕ) : MvPolynomial (Fin 3) k :=
  X 1 + X 2 ^ m

omit [DecidableEq k] in
/-- **The ideal before the blowup.** For `1 ∉ Δ`, `Θ_Δ(x_1 + x_2^m) = (1)`, since
`∂_1 a = 1`. -/
theorem logJacobian_curveExample (m : ℕ) (hΔ : (1 : Fin 3) ∉ Δ) :
    logJacobian Δ (curveExample (k := k) m) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  have h := pderiv_mem_logJacobian hΔ (curveExample (k := k) m)
  have h1 : pderiv 1 (curveExample (k := k) m) = 1 := by
    simp [curveExample, pderiv_X]
  rwa [h1] at h

omit [DecidableEq k] in
/-- The total transform of `a` in the chart `x_0 = s`, `x_1 = s t` of the blowup of
`C = V(x_0, x_1)`, at the origin: `a' = x_0 x_1 + x_2^m`. -/
theorem centerChart_curveExample (m : ℕ) :
    centerChart ({0, 1} : Finset (Fin 3)) 0 0 (curveExample (k := k) m) = X 0 * X 1 + X 2 ^ m := by
  simp [curveExample, centerChart]

/-- For `Δ ⊆ {0}`, the new divisor of the chart is `V(x_0)`. -/
theorem centerDivisor_curveExample (hΔ : Δ ⊆ {0}) :
    centerDivisor Δ ({0, 1} : Finset (Fin 3)) 0 (0 : Fin 3 → k) = {0} := by
  ext i
  rw [mem_centerDivisor, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨hi, hi0, -⟩)
    · exact h
    · exact absurd (Finset.mem_singleton.mp (hΔ hi)) hi0
  · exact Or.inl

/-- **The ideal after the blowup of the curve** (research note 107, Example 107.7). For
`Δ ⊆ {0}` and `m ≠ 0` in `k`, `Θ'(a') = (x_0 x_1, x_0, m x_2^(m-1)) = (x_0, x_2^(m-1))` in
`k[x]`. -/
theorem logJacobian_centerChart_curveExample (hΔ : Δ ⊆ {0}) (hmk : (m : k) ≠ 0) :
    logJacobian (centerDivisor Δ ({0, 1} : Finset (Fin 3)) 0 (0 : Fin 3 → k))
        (centerChart ({0, 1} : Finset (Fin 3)) 0 0 (curveExample (k := k) m)) =
      Ideal.span {X 0, X 2 ^ (m - 1)} := by
  have hs : ((({0} : Finset (Fin 3)) : Set (Fin 3)))ᶜ = {1, 2} := by
    ext i
    fin_cases i <;> simp
  have h0 : X 0 * pderiv 0 (X 0 * X 1 + X 2 ^ m : MvPolynomial (Fin 3) k) = X 0 * X 1 := by
    simp [pderiv_X]
  have h1 : pderiv 1 (X 0 * X 1 + X 2 ^ m : MvPolynomial (Fin 3) k) = X 0 := by
    simp [pderiv_X]
  have h2 : pderiv 2 (X 0 * X 1 + X 2 ^ m : MvPolynomial (Fin 3) k) =
      C (m : k) * X 2 ^ (m - 1) := by
    simp [pderiv_X, map_natCast]
  rw [centerDivisor_curveExample hΔ, centerChart_curveExample, logJacobian, hs,
    Finset.coe_singleton, Set.image_singleton, Set.image_insert_eq, Set.image_singleton,
    Set.singleton_union, h0, h1, h2]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ (rfl | rfl | rfl)
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  · rintro _ (rfl | rfl)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · have hmem := Ideal.mul_mem_left _ (C (m : k)⁻¹)
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)) :
          C (m : k) * X 2 ^ (m - 1) ∈ Ideal.span
            {X 0 * X 1, X 0, (C (m : k) * X 2 ^ (m - 1) : MvPolynomial (Fin 3) k)})
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hmk, C_1, one_mul] at hmem

/-- **Example 107.7 of research note 107** (the blowup of a curve does not keep a principal
log-Jacobian ideal). Let `a = x_1 + x_2^m` with `m ≥ 2` and `m ≠ 0` in `k`, and let `Δ ⊆ {0}`.
Then `Θ_Δ(a) = (1)`, but after the chart `x_0 = s`, `x_1 = s t` of the blowup of the curve
`V(x_0, x_1)`, the ideal `Θ'(a')` for the new divisor is not principal in the local ring of the
origin of the chart. -/
theorem not_isPrincipal_map_logJacobian_centerChart_curveExample (hΔ : Δ ⊆ {0}) (hm : 2 ≤ m)
    (hmk : (m : k) ≠ 0) :
    ¬ (Ideal.map (algebraMap (MvPolynomial (Fin 3) k) (OriginLocalRing (Fin 3) k))
        (logJacobian (centerDivisor Δ ({0, 1} : Finset (Fin 3)) 0 (0 : Fin 3 → k))
          (centerChart ({0, 1} : Finset (Fin 3)) 0 0 (curveExample (k := k) m)))).IsPrincipal := by
  rintro ⟨⟨f, hf⟩⟩
  rw [logJacobian_centerChart_curveExample hΔ hmk, Ideal.map_span, Set.image_pair] at hf
  rcases mem_span_singleton_or_of_span_pair_eq hf with h | h
  · exact not_mem_span_X_pow_originLocalRing (k := k) (b := 1) (by decide : (2 : Fin 3) ≠ 0)
      (m - 1) le_rfl (by rwa [pow_one])
  · exact not_mem_span_X_pow_originLocalRing (k := k) (b := m - 1) (by decide : (0 : Fin 3) ≠ 2)
      1 (by omega) (by rwa [pow_one])

/-- **The contrast with Lemma A1.** For the same `a = x_1 + x_2^m` and `Δ` with `1 ∉ Δ`, each
chart `pointChart j t` of the blowup of the origin keeps the ideal principal:
`Θ'(π(a)) = (x_j^e)` in the local ring of the origin of the chart, with `e ∈ {0, 1}`. -/
theorem exists_map_logJacobian_pointChart_curveExample_eq_span (m : ℕ) (hΔ : (1 : Fin 3) ∉ Δ)
    (j : Fin 3) (t : Fin 3 → k) :
    ∃ e ≤ 1, Ideal.map (algebraMap (MvPolynomial (Fin 3) k) (OriginLocalRing (Fin 3) k))
        (logJacobian (blowupDivisor Δ j t) (pointChart j t (curveExample (k := k) m))) =
      Ideal.span {algebraMap (MvPolynomial (Fin 3) k) (OriginLocalRing (Fin 3) k) (X j ^ e)} := by
  have hgen : Ideal.map (algebraMap (MvPolynomial (Fin 3) k) (OriginLocalRing (Fin 3) k))
      (logJacobian Δ (curveExample (k := k) m)) =
        Ideal.span {algebraMap (MvPolynomial (Fin 3) k) (OriginLocalRing (Fin 3) k) 1} := by
    rw [logJacobian_curveExample m hΔ, Ideal.map_top, map_one, Ideal.span_singleton_one]
  obtain ⟨e, he, h⟩ := exists_map_logJacobian_pointChart_eq_span (j := j) (t := t) hgen
  exact ⟨e, he, by rw [h, map_one, one_mul]⟩

end Example

end Singularity
