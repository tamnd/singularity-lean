/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Singularity.Valuation.T7HenselianDescent.Codim
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The curve of `Φ₂` and the ruling by `x₂/x₃` (Section 11.60, second part)

This file is part of the work on Target T7, box B7 of issue #685. It proves the algebraic and
arithmetic core of Propositions 11.60.6 and 11.60.7 of the handbook, for
`Φ₂ = x₃ (x₂^{p-1} + x₃^{p-1})`.

## Main results

* `curve_w`, `curve_x2_pow`: `w^p + w = Φ₂/x₂^p` for `w = x₃/x₂`, so `x₂^p ∈ K₀(w)`.
* `curve_sub_pow`, `curve_s_pow`, `curve_x2_eq`, `curve_x3_eq`: the parametrization of
  Proposition 11.60.6, part 2, over `K₀(c)` with `c^p = Φ₂`.
* `curve_local_eq`: `x₃^p - Φ₂ = -x₂^{p-1} x₃`, so the maximal ideal at the point `x₂ = 0` is
  `(x₂)`.
* `curve_singular`: the curve `x₃^p + x₂^{p-1} x₃ - c^p` has the singular point `(0, c)`.
* `one_le_genus`: `(p - 1)(p - 2)/2 ≥ 1` for `p ≥ 3`.
* `derivation_zpow`, `derivation_eq_zero_of_mem_closure`, `dvd_of_derivation_mul_zpow`,
  `curve_part3_ratio`: the differential argument of Proposition 11.60.6, part 3.
* `ruling_phi2`, `ruling_b5`, `val_eta0`: Proposition 11.60.7, part 1.
* `zsmul_mem_iff_dvd`, `pSq_mem_iff_dvd`: Proposition 11.60.7, part 2.
* `mem_sup_zmultiples_iff`, `ruling_part3`, `ruling_j_unique`, `ruling_line`: part 3.
* `card_le_two_of_lastCoord`: part 4.

## What is not proved here

The cohomology of plane curves, the Jacobian criterion, regular projective models, genus, the
lemma of Gauss for `K₀[x₂, x₃]`, Kähler differentials of function fields, and the extension of
derivations along a finite separable extension are not in Mathlib in the form needed. The
theorems take as hypotheses the derivations that the handbook gets from the basis
`dU, dV, ω, dy` of `Ω_{E'}`, and the factor `λ` with `d f₀ = λ d b_R` from Section 11.54. The
step from `r^p ∈ K` to `r ∈ K` uses `T7KummerChart.mem_range_of_pow_eq` and the algebraic
closedness of `K` in `K(y)`, which is a hypothesis of the handbook proof. Theorem 11.54.3 and
unobstructed steps are not used here.
-/

namespace Singularity

namespace T7HenselianDescent

open T7MonomialVariables

section CurveOfPhi2

variable {E : Type*} [Field E] {p : ℕ}

/-- Proposition 11.60.6, part 2. For `w = x₃/x₂`, `w^p + w = (x₃^p + x₂^{p-1} x₃)/x₂^p`. -/
theorem curve_w (hp : 1 ≤ p) {x₂ x₃ : E} (hx₂ : x₂ ≠ 0) :
    (x₃ / x₂) ^ p + x₃ / x₂ = (x₃ ^ p + x₂ ^ (p - 1) * x₃) / x₂ ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

/-- Proposition 11.60.6, part 2. `x₂^p = Φ₂/(w^p + w)`, so `E' = K₀(w)(x₂)` is purely
inseparable over `K₀(w)`. -/
theorem curve_x2_pow (hp : 1 ≤ p) {x₂ x₃ : E} (hx₂ : x₂ ≠ 0)
    (hw : (x₃ / x₂) ^ p + x₃ / x₂ ≠ 0) :
    x₂ ^ p = (x₃ ^ p + x₂ ^ (p - 1) * x₃) / ((x₃ / x₂) ^ p + x₃ / x₂) := by
  rw [eq_div_iff hw, curve_w hp hx₂, mul_div_cancel₀ _ (pow_ne_zero p hx₂)]

/-- Proposition 11.60.6, part 1. On the curve, `x₃^p - Φ₂ = -x₂^{p-1} x₃`. So the maximal ideal
`(x₂, x₃^p - Φ₂)` of the point with `x₂ = 0` is `(x₂)`. -/
theorem curve_local_eq (x₂ x₃ : E) :
    x₃ ^ p - (x₃ ^ p + x₂ ^ (p - 1) * x₃) = -(x₂ ^ (p - 1) * x₃) := by
  ring

variable [hp : Fact p.Prime] [CharP E p]

/-- Proposition 11.60.6, part 2. In characteristic `p`, with `c^p = Φ₂`,
`(x₃ - c)^p = -x₂^{p-1} x₃`. -/
theorem curve_sub_pow {x₂ x₃ c : E} (hc : c ^ p = x₃ ^ p + x₂ ^ (p - 1) * x₃) :
    (x₃ - c) ^ p = -(x₂ ^ (p - 1) * x₃) := by
  rw [sub_pow_char, hc]
  ring

/-- Proposition 11.60.6, part 2. For `s = (x₃ - c)/x₂`, `s^p = -w`. -/
theorem curve_s_pow {x₂ x₃ c : E} (hx₂ : x₂ ≠ 0) (hc : c ^ p = x₃ ^ p + x₂ ^ (p - 1) * x₃) :
    ((x₃ - c) / x₂) ^ p = -(x₃ / x₂) := by
  have h1 : 1 ≤ p := hp.out.one_lt.le
  rw [div_pow, curve_sub_pow hc]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

/-- Proposition 11.60.6, part 2. `x₂ (s^p + s) = -c`. -/
theorem curve_x2_mul {x₂ x₃ c : E} (hx₂ : x₂ ≠ 0) (hc : c ^ p = x₃ ^ p + x₂ ^ (p - 1) * x₃) :
    x₂ * (((x₃ - c) / x₂) ^ p + (x₃ - c) / x₂) = -c := by
  rw [curve_s_pow hx₂ hc]
  field_simp
  ring

/-- Proposition 11.60.6, part 2. `x₂ = -c/(s^p + s)`. -/
theorem curve_x2_eq {x₂ x₃ c : E} (hx₂ : x₂ ≠ 0) (hc0 : c ≠ 0)
    (hc : c ^ p = x₃ ^ p + x₂ ^ (p - 1) * x₃) :
    x₂ = -c / (((x₃ - c) / x₂) ^ p + (x₃ - c) / x₂) := by
  have h := curve_x2_mul hx₂ hc
  have hne : ((x₃ - c) / x₂) ^ p + (x₃ - c) / x₂ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact hc0 (neg_eq_zero.1 h.symm)
  rw [eq_div_iff hne, h]

/-- Proposition 11.60.6, part 2. `x₃ = c s^{p-1}/(s^{p-1} + 1)`. -/
theorem curve_x3_eq {x₂ x₃ c : E} (hx₂ : x₂ ≠ 0) (hc0 : c ≠ 0)
    (hc : c ^ p = x₃ ^ p + x₂ ^ (p - 1) * x₃) :
    x₃ = c * ((x₃ - c) / x₂) ^ (p - 1) / (((x₃ - c) / x₂) ^ (p - 1) + 1) := by
  set s := (x₃ - c) / x₂ with hs
  have h := curve_x2_mul hx₂ hc
  have hsp := curve_s_pow hx₂ hc
  rw [← hs] at h hsp
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.one_lt; omega⟩
  rw [hq, Nat.add_sub_cancel]
  rw [hq] at h hsp
  have hne : s ^ q + 1 ≠ 0 := by
    intro h0
    have : s ^ (q + 1) + s = s * (s ^ q + 1) := by ring
    rw [this, h0, mul_zero, mul_zero] at h
    exact hc0 (neg_eq_zero.1 h.symm)
  rw [eq_div_iff hne]
  have hx₃ : x₃ = -(x₂ * s ^ (q + 1)) := by
    rw [hsp]
    field_simp
  have h' : x₂ * (s ^ q + 1) * s = -c := by rw [← h]; ring
  calc x₃ * (s ^ q + 1) = -(x₂ * (s ^ q + 1) * s) * s ^ q := by rw [hx₃]; ring
    _ = c * s ^ q := by rw [h']; ring

/-- Proposition 11.60.6, part 2. Over `K₀(c)` the curve `x₃^p + x₂^{p-1} x₃ - c^p` has the
point `(0, c)`, where it and both partial derivatives vanish. So it is not smooth. -/
theorem curve_singular {K : Type*} [Field K] [CharP K p] (hp3 : 3 ≤ p) (c : K) :
    let F : MvPolynomial (Fin 2) K :=
      MvPolynomial.X 1 ^ p + MvPolynomial.X 0 ^ (p - 1) * MvPolynomial.X 1 -
        MvPolynomial.C (c ^ p)
    let P : Fin 2 → K := ![0, c]
    MvPolynomial.eval P F = 0 ∧ MvPolynomial.eval P (MvPolynomial.pderiv 0 F) = 0 ∧
      MvPolynomial.eval P (MvPolynomial.pderiv 1 F) = 0 := by
  intro F P
  have h1 : p - 1 ≠ 0 := by omega
  have h2 : p - 1 - 1 ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [F, P, zero_pow h1]
  · simp [F, P, MvPolynomial.pderiv_X, Derivation.leibniz_pow, Pi.single_apply, zero_pow h2]
  · simp [F, P, MvPolynomial.pderiv_X, Derivation.leibniz_pow, Pi.single_apply, zero_pow h1,
      CharP.cast_eq_zero]

end CurveOfPhi2

/-- Proposition 11.60.6, part 1. The arithmetic genus `(p - 1)(p - 2)/2` is at least `1` for
`p ≥ 3`. -/
theorem one_le_genus {p : ℕ} (hp : 3 ≤ p) : 1 ≤ (p - 1) * (p - 2) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have h1 : 2 ≤ p - 1 := by omega
  have h2 : 1 ≤ p - 2 := by omega
  calc 1 * 2 = 2 * 1 := by ring
    _ ≤ (p - 1) * (p - 2) := Nat.mul_le_mul h1 h2

section Differentials

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E] (D : Derivation R E E)

/-- The differential of `y^j` for an integer `j`: `D (y^j) = y^j (j (y⁻¹ D y))`. -/
theorem derivation_zpow {y : E} (hy : y ≠ 0) (j : ℤ) :
    D (y ^ j) = y ^ j * (j * (y⁻¹ * D y)) := by
  have h := logForm_zpow D (Units.mk0 y hy) j
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h
  rw [← smul_logForm D (zpow_ne_zero j hy), h, logForm, zsmul_eq_mul, smul_eq_mul,
    smul_eq_mul]

/-- The elements with `D x = 0` form a subfield. So if `D` kills all `p`-th powers and `b`, it
kills each element of the field `E^p(b)`. -/
theorem derivation_eq_zero_of_mem_closure (S : Set E) (hS : ∀ s ∈ S, D s = 0) :
    ∀ x ∈ Subfield.closure S, D x = 0 := by
  intro x hx
  induction hx using Subfield.closure_induction with
  | mem s hs => exact hS s hs
  | one => exact D.map_one_eq_zero
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | neg a _ ha => rw [map_neg, ha, neg_zero]
  | inv a _ ha =>
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero]
    · have h := D.leibniz a a⁻¹
      rw [mul_inv_cancel₀ h0, D.map_one_eq_zero, ha, smul_zero, add_zero, smul_eq_mul] at h
      exact ((mul_eq_zero.1 h.symm).resolve_left h0)
  | mul a b _ _ ha hb => rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]

/-- Proposition 11.60.6, part 3, the step `p ∣ j`. Let `D` be a derivation with `D g = 0` and
`D y = 1`, for example the derivative in `y` over `K`. If `D (g y^j) = 0`, then `p ∣ j`. -/
theorem dvd_of_derivation_mul_zpow {p : ℕ} [CharP E p] {g y : E} (hg : g ≠ 0) (hy : y ≠ 0)
    (hDg : D g = 0) (hDy : D y = 1) {j : ℤ} (h : D (g * y ^ j) = 0) : (p : ℤ) ∣ j := by
  rw [D.leibniz, hDg, smul_zero, add_zero, derivation_zpow D hy, hDy, mul_one, smul_eq_mul]
    at h
  have hne : g * y ^ j * y⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hg (zpow_ne_zero j hy)) (inv_ne_zero hy)
  have hj : (j : E) = 0 := by
    have : (j : E) * (g * y ^ j * y⁻¹) = 0 := by rw [← h]; ring
    exact (mul_eq_zero.1 this).resolve_right hne
  exact (CharP.intCast_eq_zero_iff E p j).1 hj

/-- Proposition 11.60.6, part 3, `b_R ∉ E'^p` and `p ∣ j` together. If `D` kills `K ∋ U, V, g`,
`D y = 1`, and `g y^j` lies in the field generated by the `p`-th powers and
`b_R = U + r^p V`, then `p ∣ j`. -/
theorem curve_part3_dvd {p : ℕ} [CharP E p] {g y U V r : E} (hg : g ≠ 0) (hy : y ≠ 0)
    (hDg : D g = 0) (hDy : D y = 1) (hDU : D U = 0) (hDV : D V = 0) {j : ℤ}
    (hmem : g * y ^ j ∈ Subfield.closure (insert (U + r ^ p * V) (Set.range (· ^ p)))) :
    (p : ℤ) ∣ j := by
  have hpow : ∀ x : E, D (x ^ p) = 0 := fun x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  refine dvd_of_derivation_mul_zpow D hg hy hDg hDy
    (derivation_eq_zero_of_mem_closure D _ ?_ _ hmem)
  rintro s (rfl | ⟨x, rfl⟩)
  · rw [map_add, D.leibniz, hDU, hDV, hpow, smul_zero, smul_zero, add_zero]
  · exact hpow x

/-- Proposition 11.60.6, part 3, the ratio `r^p = β/α`. Let `D₁, D₂` be derivations with
`D_i y = 0`, `D₁ U = 1`, `D₁ V = 0`, `D₂ U = 0`, `D₂ V = 1`, and let `D_i f₀ = λ D_i b_R` with
`λ ≠ 0` for `f₀ = g y^j` and `b_R = U + r^p V`. Then `D₁ g ≠ 0` and `r^p D₁ g = D₂ g`. In the
handbook `D_i` are the coordinates on `dU, dV` of the basis of `Ω_{E'}`, so `D_i g ∈ K` and
`r^p ∈ K`. -/
theorem curve_part3_ratio {p : ℕ} [CharP E p] (D₁ D₂ : Derivation R E E) {g y U V r μ : E}
    (hy : y ≠ 0) (hμ : μ ≠ 0) (h1y : D₁ y = 0) (h2y : D₂ y = 0) (h1U : D₁ U = 1)
    (h1V : D₁ V = 0) (h2U : D₂ U = 0) (h2V : D₂ V = 1) {j : ℤ}
    (h1 : D₁ (g * y ^ j) = μ * D₁ (U + r ^ p * V))
    (h2 : D₂ (g * y ^ j) = μ * D₂ (U + r ^ p * V)) :
    D₁ g ≠ 0 ∧ r ^ p * D₁ g = D₂ g := by
  have hpow : ∀ (D : Derivation R E E) (x : E), D (x ^ p) = 0 := fun D x => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hzpow : ∀ (D : Derivation R E E), D y = 0 → D (y ^ j) = 0 := fun D hD => by
    rw [derivation_zpow D hy, hD, mul_zero, mul_zero, mul_zero]
  rw [D₁.leibniz, hzpow D₁ h1y, smul_zero, zero_add, smul_eq_mul, map_add, D₁.leibniz,
    h1U, h1V, hpow, smul_zero, smul_zero, add_zero, mul_one] at h1
  rw [D₂.leibniz, hzpow D₂ h2y, smul_zero, zero_add, smul_eq_mul, map_add, D₂.leibniz,
    h2U, h2V, hpow, smul_zero, smul_eq_mul, mul_one, add_zero, zero_add] at h2
  have hyj : y ^ j ≠ 0 := zpow_ne_zero j hy
  refine ⟨fun h0 => hμ ?_, ?_⟩
  · rw [← h1, h0, mul_zero]
  · apply mul_left_cancel₀ hyj
    rw [h2, ← h1]
    ring

end Differentials

section Ruling

variable {E : Type*} [Field E] {p : ℕ}

/-- Proposition 11.60.7, part 1. With `x₂ = ξ y` and `x₃ = y`,
`Φ₂ = x₃ (x₂^{p-1} + x₃^{p-1}) = (1 + ξ^{p-1}) y^p`. -/
theorem ruling_phi2 (hp : 1 ≤ p) (ξ y : E) :
    y * ((ξ * y) ^ (p - 1) + y ^ (p - 1)) = (1 + ξ ^ (p - 1)) * y ^ p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

/-- Proposition 11.60.7, part 1. `b₅ = U + Φ₂^p V = U + η₀^p V y^{p²}` with
`η₀ = 1 + ξ^{p-1}`. -/
theorem ruling_b5 (hp : 1 ≤ p) (ξ y U V : E) :
    U + (y * ((ξ * y) ^ (p - 1) + y ^ (p - 1))) ^ p * V =
      U + (1 + ξ ^ (p - 1)) ^ p * V * y ^ (p ^ 2) := by
  rw [ruling_phi2 hp, mul_pow, ← pow_mul, sq]
  ring

/-- Proposition 11.60.7, part 1. If `ν(ξ) > 0`, that is `v ξ < 1` multiplicatively, then
`ν(η₀) = 0` for `η₀ = 1 + ξ^{p-1}` and `p ≥ 2`. -/
theorem val_eta0 {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (hp : 2 ≤ p) {ξ : E} (hξ : v ξ < 1) : v (1 + ξ ^ (p - 1)) = 1 := by
  apply Valuation.map_one_add_of_lt
  rw [map_pow]
  exact pow_lt_one₀ zero_le' hξ (by omega)

variable {G : Type*} [AddCommGroup G]

/-- Proposition 11.60.7, part 2. If `d > 0` is least with `d • γ ∈ H`, then the integers `N` with
`N • γ ∈ H` are the multiples of `d`. -/
theorem zsmul_mem_iff_dvd (H : AddSubgroup G) {γ : G} {d : ℕ} (hd : 0 < d) (hdγ : d • γ ∈ H)
    (hmin : ∀ n : ℕ, 0 < n → n < d → n • γ ∉ H) (N : ℤ) : N • γ ∈ H ↔ (d : ℤ) ∣ N := by
  constructor
  · intro hN
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hr0 : 0 ≤ N % d := Int.emod_nonneg N hd'
    have hrd : N % d < d := Int.emod_lt_of_pos N (by exact_mod_cast hd)
    have hmem : (N % d) • γ ∈ H := by
      have : (N % d) • γ = N • γ - (N / d) • ((d : ℤ) • γ) := by
        rw [smul_smul, ← sub_smul]
        congr 1
        have := Int.emod_add_ediv N d
        linarith
      rw [this, natCast_zsmul]
      exact sub_mem hN (zsmul_mem hdγ _)
    by_contra hdvd
    have hr : 0 < N % d := lt_of_le_of_ne hr0
      (fun h => hdvd (Int.dvd_of_emod_eq_zero h.symm))
    apply hmin (N % d).toNat (by omega) (by omega)
    have : ((N % d).toNat : ℤ) = N % d := Int.toNat_of_nonneg hr0
    rwa [← natCast_zsmul, this]
  · rintro ⟨k, rfl⟩
    rw [mul_comm, mul_zsmul, natCast_zsmul]
    exact zsmul_mem hdγ k

/-- Proposition 11.60.7, part 2. `p² γ₃ ∈ Γ_K` if and only if `d ∣ p²`. So if `d ∤ p²`, the last
coordinates `0` and `p²` are not congruent modulo `d`. -/
theorem pSq_mem_iff_dvd (H : AddSubgroup G) {γ : G} {d : ℕ} (hd : 0 < d) (hdγ : d • γ ∈ H)
    (hmin : ∀ n : ℕ, 0 < n → n < d → n • γ ∉ H) : (p ^ 2) • γ ∈ H ↔ d ∣ p ^ 2 := by
  rw [← natCast_zsmul, zsmul_mem_iff_dvd H hd hdγ hmin]
  exact_mod_cast Iff.rfl

/-- Proposition 11.60.7, part 3. `x ∈ H + ℤ u` if and only if `x - j u ∈ H` for some `j`. -/
theorem mem_sup_zmultiples_iff (H : AddSubgroup G) (u x : G) :
    x ∈ H ⊔ AddSubgroup.zmultiples u ↔ ∃ j : ℤ, x - j • u ∈ H := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    exact ⟨j, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, hj, j • u, AddSubgroup.mem_zmultiples_iff.2 ⟨j, rfl⟩, sub_add_cancel x _⟩

/-- Proposition 11.60.7, part 3. If `Γ_K = Γ_{F'_1} + ℤ (γ₂ - γ₃)`, then `p² γ₃ ∈ Γ_K` if and
only if `-j γ₂ + (p² + j) γ₃ ∈ Γ_{F'_1}` for some `j ∈ ℤ`. -/
theorem ruling_part3 (H : AddSubgroup G) (p : ℤ) (γ₂ γ₃ : G) :
    (p ^ 2) • γ₃ ∈ H ⊔ AddSubgroup.zmultiples (γ₂ - γ₃) ↔
      ∃ j : ℤ, (-j) • γ₂ + (p ^ 2 + j) • γ₃ ∈ H := by
  rw [mem_sup_zmultiples_iff]
  refine exists_congr fun j => ?_
  have : (p ^ 2) • γ₃ - j • (γ₂ - γ₃) = (-j) • γ₂ + (p ^ 2 + j) • γ₃ := by
    rw [zsmul_sub, add_zsmul, neg_zsmul]
    abel
  rw [this]

/-- Proposition 11.60.7, part 3. The vectors `(-j, p² + j)` and `(-j', p² + j')` are
proportional if and only if `j = j'`, so `j` is determined by the line `ℓ`. -/
theorem ruling_j_unique {p : ℤ} (hp : p ≠ 0) (j j' : ℤ) :
    (-j) * (p ^ 2 + j') = (-j') * (p ^ 2 + j) ↔ j = j' := by
  constructor
  · intro h
    have h' : j * p ^ 2 = j' * p ^ 2 := by linarith
    exact mul_right_cancel₀ (pow_ne_zero 2 hp) h'
  · rintro rfl
    rfl

/-- Proposition 11.60.7, part 3. On the line `ℚ(p - 1, 1)` we have `j = -p(p - 1)`, the vector
`(-j, p² + j)` is `p (p - 1, 1)`, and the condition reads `p((p - 1) γ₂ + γ₃) ∈ Γ_{F'_1}`. -/
theorem ruling_line (p : ℤ) (γ₂ γ₃ : G) :
    -(-(p * (p - 1))) = p * (p - 1) ∧ p ^ 2 + -(p * (p - 1)) = p * 1 ∧
      (-(-(p * (p - 1)))) • γ₂ + (p ^ 2 + -(p * (p - 1))) • γ₃ =
        p • ((p - 1) • γ₂ + γ₃) := by
  refine ⟨neg_neg _, by ring, ?_⟩
  rw [neg_neg, show p ^ 2 + -(p * (p - 1)) = p by ring, zsmul_add, mul_zsmul]

/-- Proposition 11.60.7, part 4. If the last coordinates of the elements of `T` are pairwise
distinct and lie in `{0, q}`, then `T` has at most two elements. -/
theorem card_le_two_of_lastCoord {α : Type*} (T : Finset α) (f : α → ℕ) (q : ℕ)
    (hinj : Set.InjOn f T) (hf : ∀ a ∈ T, f a = 0 ∨ f a = q) : T.card ≤ 2 := by
  classical
  calc T.card ≤ ({0, q} : Finset ℕ).card := by
        refine Finset.card_le_card_of_injOn f ?_ hinj
        intro a ha
        rcases hf a ha with h | h <;> simp [h]
    _ ≤ 2 := by
        refine (Finset.card_insert_le _ _).trans ?_
        simp

end Ruling

end T7HenselianDescent

end Singularity
