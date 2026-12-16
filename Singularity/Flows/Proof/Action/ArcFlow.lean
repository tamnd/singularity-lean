/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LiftPoint
import Singularity.Flows.Proof.Action.TaylorArc
import Singularity.Flows.Terminal.HasseBound

/-!
# The flow near an arc with coefficients near the field

This file is part 2 of item F38 of the plan for Statement F (issue #1434). Let `(K, v)` be a
function field over a perfect field `k` with bounded derivations, let `η : K → P` be an isometric
`k`-embedding in an algebraically closed valued field `(P, w)`, and let `φ : K → P[[X]]` be a
convergent arc of radius `Λ` over `η` whose coefficients lie near `η(K)`: there is `c < 1` such
that every coefficient `φ_m(g)`, `m > 0`, is within `c |g| / Λ^m` of a point of `η(K)`.

Take an almost orthogonal `p`-basis `τ` of `K` whose Taylor coefficients satisfy the Hasse bound
`|D^(I) g| |τ|^I ≤ C^|I| |g|` with `C c < 1`. For each `i`, the coefficients of `φ(τ_i)` are near
`η(K)` and tend to `0`, so there is a polynomial `A_i` over `K` with constant term `τ_i` and
`|η(A_{i,m}) - φ_m(τ_i)| Λ^m ≤ c |τ_i|` for all `m`. The Taylor shift of the constant map
`K → K[[X]]` by `A_i - τ_i` is a ring map `θ : K → K[[X]]` with `θ(τ_i) = A_i`. It is `k`-linear,
since `k` is perfect. The Taylor perturbation bound for `η ∘ θ` and `φ` gives

  `|η(θ_m(g)) - φ_m(g)| Λ^m ≤ C c |g|`,

and the terms of the difference tend to `0`. Such a map is a flow near the arc
(`Singularity.Arc.IsFlowNearArc`). A flow near a convergent arc satisfies `|θ_m(g)| Λ^m < |g|`
for `g ≠ 0` and `m > 0`, and its terms `|θ_m(g)| Λ^m` tend to `0`. If the arc is non-null, the
radius `Λ` is sharp for `θ`: otherwise, for some `Λ₁ > Λ` all the terms `|θ_m(g)| Λ^m` with
`m > 0` are at most `(Λ / Λ₁) |g|`, so all the terms of `φ(g)` are at most
`max(C c, Λ / Λ₁) |g|`, and the values of `φ` at every point `|b| ≤ Λ` are close to `η`.

## Main definitions

* `Singularity.Arc.polyFlow`: the Taylor shift of the constant map by `A_i - τ_i`.
* `Singularity.Arc.IsFlowNearArc`: a ring map `θ : K → K[[X]]` with constant terms the identity
  and `|η(θ_m(g)) - φ_m(g)| Λ^m ≤ δ |g|` for some `δ < 1`, the terms of the difference tending
  to `0`.

## Main results

* `Singularity.Arc.HasValueAtPoint.valuation_sub_coeff_zero_le`: the value of a series at a point
  `|b| ≤ Λ` differs from its constant term by at most a bound of its terms `|f_m| Λ^m`, `m > 0`.
* `Singularity.Arc.IsFlowNearArc.isApproximateFlow`: a flow near a convergent non-null arc that
  is almost additive is an approximate flow of radius `Λ`.
* `Singularity.Arc.exists_isFlowNearArc`: an arc with coefficients near `η(K)` has a flow near it
  that is a `k`-algebra map and is polynomial on a separating transcendence basis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Filter Topology

noncomputable section

namespace Singularity

namespace Arc

open Polydisc

section Value

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- If `|a| t ≤ B` and `|a - b| t ≤ B'`, then `|b| t ≤ max B B'`. -/
theorem valuation_mul_le_max_of_sub {a b : P} {t B B' : ℝ≥0} (ha : w a * t ≤ B)
    (hab : w (a - b) * t ≤ B') : w b * t ≤ max B B' := by
  have h := w.map_sub a (a - b)
  rw [sub_sub_cancel] at h
  refine (mul_le_mul_of_nonneg_right h zero_le).trans ?_
  rw [max_mul_of_nonneg _ _ zero_le]
  exact max_le_max ha hab

/-- The value of a series at a point `|b| ≤ Λ` differs from the constant term by at most a bound
`B` of the terms `|f_m| Λ^m`, `m > 0`. -/
theorem HasValueAtPoint.valuation_sub_coeff_zero_le {f : PowerSeries P} {b y : P}
    (h : HasValueAtPoint w f b y) {Λ B : ℝ≥0} (hb : w b ≤ Λ)
    (hB : ∀ m, 0 < m → w (coeff m f) * Λ ^ m ≤ B) : w (y - coeff 0 f) ≤ B := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨S, hS⟩ := h _ (zero_le.trans_lt hlt)
  have hT := hS (insert 0 S) (Finset.subset_insert _ _)
  simp_rw [mvCoeff_mul_prod_eq] at hT
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 S)] at hT
  simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one] at hT
  have hR : w (∑ u ∈ (insert 0 S).erase 0, coeff (u ()) f * b ^ u ()) ≤ B := by
    refine w.map_sum_le fun u hu => ?_
    have hu0 : 0 < u () := Nat.pos_of_ne_zero fun h0 =>
      (Finset.mem_erase.1 hu).1 (Finsupp.ext fun x => by cases x; simpa using h0)
    rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hb _) zero_le).trans (hB _ hu0)
  have e : y - coeff 0 f =
      (y - (coeff 0 f + ∑ u ∈ (insert 0 S).erase 0, coeff (u ()) f * b ^ u ())) +
        ∑ u ∈ (insert 0 S).erase 0, coeff (u ()) f * b ^ u () := by ring
  have := w.map_add_lt hT (hR.trans_lt hlt)
  rw [← e] at this
  exact lt_irrefl _ this

end Value

section PolyFlow

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {x : ι → K}

omit [Fintype ι] [DecidableEq ι] in
/-- The constant terms of the series `A_i - x_i` vanish when `A_i` has constant term `x_i`. -/
theorem constantCoeff_coe_sub_C {A : ι → Polynomial K} (hA : ∀ i, (A i).coeff 0 = x i)
    (i : ι) : constantCoeff ((A i : PowerSeries K) - C (x i)) = 0 := by
  rw [map_sub, Polynomial.constantCoeff_coe, constantCoeff_C, hA, sub_self]

/-- The Taylor shift of the constant map `K → K[[X]]` by the series `A_i - x_i`, for polynomials
`A_i` with constant terms `x_i`. It sends `x_i` to `A_i`. -/
def polyFlow (hx : IsRingPBasis p x) (A : ι → Polynomial K) (hA : ∀ i, (A i).coeff 0 = x i) :
    K →+* PowerSeries K :=
  taylorShift hx C (constantCoeff_coe_sub_C hA)

variable (hx : IsRingPBasis p x) (A : ι → Polynomial K) (hA : ∀ i, (A i).coeff 0 = x i)

theorem constantCoeff_polyFlow (g : K) : constantCoeff (polyFlow hx A hA g) = g := by
  rw [polyFlow, constantCoeff_taylorShift, constantCoeff_C]

theorem polyFlow_coord (i : ι) : polyFlow hx A hA (x i) = A i := by
  rw [polyFlow, taylorShift_coord, add_sub_cancel]

end PolyFlow

section Flow

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {φ : K →ₐ[k] PowerSeries P}
  {Λ : ℝ≥0}

/-- The terms of a convergent arc over an isometric embedding are bounded:
`|φ_m(g)| Λ^m ≤ |g|`. -/
theorem IsConvergentArc.valuation_coeff_mul_le (hφ : IsConvergentArc w η φ Λ)
    (hη : ∀ g, w (η g) = v g) (g : K) (m : ℕ) : w (coeff m (φ g)) * Λ ^ m ≤ v g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one, hφ.const, hη]
  · rw [← hη]
    exact (hφ.lt g hg m hm).le

/-- A coefficient series of a convergent arc with coefficients near `η(K)` is near a polynomial:
if every coefficient `φ_m(g)`, `m > 0`, is within `c |η(g)| / Λ^m` of `η(K)`, then there is a
polynomial `A` over `K` with constant term `g` and `|η(A_m) - φ_m(g)| Λ^m ≤ c |η(g)|` for all
`m`. -/
theorem IsConvergentArc.exists_polynomial_near (hφ : IsConvergentArc w η φ Λ) {c : ℝ≥0}
    (hc : 0 < c) {g : K}
    (hnear : ∀ m, 0 < m → ∃ a ∈ Set.range η, w (coeff m (φ g) - a) * Λ ^ m ≤ c * w (η g)) :
    ∃ A : Polynomial K, A.coeff 0 = g ∧
      ∀ m, w (η (A.coeff m) - coeff m (φ g)) * Λ ^ m ≤ c * w (η g) := by
  classical
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨0, by simp, fun m => by simp⟩
  have hpos : 0 < c * w (η g) := mul_pos hc ((Valuation.pos_iff w).2 ((map_ne_zero η).2 hg))
  obtain ⟨M, hM⟩ := exists_forall_lt_of_tendsto_zero (hφ.conv g) hpos
  have ha : ∀ m, 0 < m → ∃ a : K, w (coeff m (φ g) - η a) * Λ ^ m ≤ c * w (η g) := by
    intro m hm
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := hnear m hm
    exact ⟨a, h⟩
  choose! a ha using ha
  let f : ℕ → K := fun m => if m = 0 then g else if m < M then a m else 0
  have hA : ∀ n, (∑ m ∈ Finset.range (M + 1), Polynomial.monomial m (f m)).coeff n = f n := by
    intro n
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · have hMn : M < n := by
        simp only [Finset.mem_range, not_lt] at hn
        omega
      simp [f, show n ≠ 0 by omega, show ¬ n < M by omega]
  refine ⟨_, by rw [hA]; simp [f], fun m => ?_⟩
  rw [hA]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [f, ↓reduceIte]
    rw [hφ.const, sub_self, map_zero, zero_mul]
    exact zero_le
  by_cases hmM : m < M
  · simp only [f, hm.ne', hmM, ↓reduceIte]
    rw [Valuation.map_sub_swap]
    exact ha m hm
  · simp only [f, hm.ne', hmM, ↓reduceIte, map_zero, zero_sub, Valuation.map_neg]
    exact (hM m (not_lt.1 hmM)).le

/-- The ring map `θ : K → K[[X]]` is a flow near the arc `φ` over `η`: it has constant terms the
identity, there is `δ < 1` with `|η(θ_m(g)) - φ_m(g)| Λ^m ≤ δ |g|` for all `g` and `m`, and the
terms `|η(θ_m(g)) - φ_m(g)| Λ^m` tend to `0`. -/
structure IsFlowNearArc (v : Valuation K ℝ≥0) (w : Valuation P ℝ≥0) (η : K →ₐ[k] P)
    (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ≥0) (θ : K →+* PowerSeries K) : Prop where
  constantCoeff_eq : ∀ g, constantCoeff (θ g) = g
  near : ∃ δ : ℝ≥0, δ < 1 ∧ ∀ g m, w (η (coeff m (θ g)) - coeff m (φ g)) * Λ ^ m ≤ δ * v g
  tendsto_sub : ∀ g,
    Tendsto (fun m => w (η (coeff m (θ g)) - coeff m (φ g)) * Λ ^ m) atTop (𝓝 0)

namespace IsFlowNearArc

variable {θ : K →+* PowerSeries K} (h : IsFlowNearArc v w η φ Λ θ) (hη : ∀ g, w (η g) = v g)
  (hφ : IsConvergentArc w η φ Λ)
include h hη hφ

/-- A flow near a convergent arc has `|θ_m(g)| Λ^m < |g|` for `g ≠ 0` and `m > 0`. -/
theorem lt {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) : v (coeff m (θ g)) * Λ ^ m < v g := by
  obtain ⟨δ, hδ, hn⟩ := h.near
  rw [← hη (coeff m (θ g))]
  refine (valuation_mul_le_max_of_sub (a := coeff m (φ g)) (b := η (coeff m (θ g)))
    (t := Λ ^ m) (B' := δ * v g) le_rfl (by rw [Valuation.map_sub_swap]; exact hn g m)).trans_lt
      (max_lt ?_ ?_)
  · rw [← hη g]
    exact hφ.lt g hg m hm
  · exact mul_lt_of_lt_one_left ((Valuation.pos_iff v).2 hg) hδ

/-- The terms `|θ_m(g)| Λ^m` of a flow near a convergent arc tend to `0`. -/
theorem tendsto (g : K) : Tendsto (fun m => v (coeff m (θ g)) * Λ ^ m) atTop (𝓝 0) := by
  have hmax := (hφ.conv g).max (h.tendsto_sub g)
  rw [max_self] at hmax
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax (fun _ => zero_le)
    fun m => ?_
  dsimp only
  rw [← hη]
  exact valuation_mul_le_max_of_sub (a := coeff m (φ g)) le_rfl
    (by rw [Valuation.map_sub_swap])

/-- The radius of a flow near a convergent non-null arc is sharp: for every `Λ₁ > Λ` there are
`g ≠ 0` and `m > 0` with `|g| ≤ |θ_m(g)| Λ₁^m`. -/
theorem sharp (hn : IsNonNullArc w η φ Λ) (Λ₁ : ℝ≥0) (hΛ₁ : Λ < Λ₁) :
    ∃ g : K, g ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ v g ≤ v (coeff m (θ g)) * Λ₁ ^ m := by
  by_contra hne
  push Not at hne
  obtain ⟨δ, hδ, hθ⟩ := h.near
  obtain ⟨b, hb, y, hy, hnc⟩ := hn
  have hΛ₁0 : 0 < Λ₁ := hφ.pos.trans hΛ₁
  have hr : Λ / Λ₁ < 1 := (div_lt_one hΛ₁0).2 hΛ₁
  refine hnc ⟨max δ (Λ / Λ₁), max_lt hδ hr, fun g => ?_⟩
  have key : ∀ m, 0 < m → w (coeff m (φ g)) * Λ ^ m ≤ max δ (Λ / Λ₁) * v g := by
    intro m hm
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    have h1 : w (η (coeff m (θ g))) * Λ ^ m ≤ Λ / Λ₁ * v g := by
      rw [hη]
      calc v (coeff m (θ g)) * Λ ^ m = v (coeff m (θ g)) * Λ₁ ^ m * (Λ / Λ₁) ^ m := by
            rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hΛ₁0.ne']
        _ ≤ v g * (Λ / Λ₁) :=
            mul_le_mul (hne g hg m hm).le (pow_le_of_le_one zero_le hr.le hm.ne') zero_le zero_le
        _ = Λ / Λ₁ * v g := mul_comm _ _
    refine (valuation_mul_le_max_of_sub (a := η (coeff m (θ g))) h1 (hθ g m)).trans ?_
    exact max_le (mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)
  have := (hy g).valuation_sub_coeff_zero_le hb key
  rw [hφ.const, ← hη g] at this
  exact this

/-- A flow near a convergent non-null arc that is almost additive is an approximate flow of
radius `Λ`. -/
theorem isApproximateFlow (hn : IsNonNullArc w η φ Λ)
    (hadd : ∃ c₀ : ℝ≥0, c₀ < 1 ∧ ∀ (g : K) (l m : ℕ),
      v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) * coeff (m + l) (θ g)) *
        Λ ^ (m + l) ≤ c₀ * v g) : IsApproximateFlow v θ Λ where
  pos := hφ.pos
  constantCoeff_eq := h.constantCoeff_eq
  lt _ hg _ hm := h.lt hη hφ hg hm
  almostAdditive := hadd
  sharp := h.sharp hη hφ hn

end IsFlowNearArc

end Flow

section Exists

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {φ : K →ₐ[k] PowerSeries P}
  {Λ : ℝ≥0} [PerfectField k] [Algebra.EssFiniteType k K] [IsAlgClosed P]

/-- **The flow near an arc.** Let `K` be finitely generated over a perfect field `k`, with a
valuation `v` that has bounded derivations over `k`, let `η` be an isometric `k`-embedding of
`(K, v)` in an algebraically closed valued field `(P, w)`, and let `φ` be a convergent arc of
radius `Λ` over `η` with coefficients near `η(K)`. Then there is a `k`-algebra map
`θ : K → K[[X]]` that is a flow near `φ` and sends each member of a separating transcendence basis
`B` of `K / k` to a polynomial. -/
theorem exists_isFlowNearArc (p : ℕ) [Fact p.Prime] [CharP K p] [CharP P p] (hv : IsThick k v)
    (hη : ∀ g, w (η g) = v g) (hφ : IsConvergentArc w η φ Λ)
    (hnear : ArcCoeffsNear w η φ Λ (Set.range η)) :
    ∃ θ : K →ₐ[k] PowerSeries K, IsFlowNearArc v w η φ Λ (θ : K →+* PowerSeries K) ∧
      ∃ B : Finset K, IsTranscendenceBasis k ((↑) : B → K) ∧
        Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K ∧
        ∀ b ∈ B, ∃ Q : Polynomial K, θ b = (Q : PowerSeries K) := by
  classical
  obtain ⟨c₀, hc₀, hnear⟩ := hnear
  set c : ℝ≥0 := max c₀ (1 / 2)
  have hc : c < 1 := max_lt hc₀ (half_lt_self one_pos)
  have hc0 : 0 < c := lt_max_of_lt_right (half_pos one_pos)
  have hnear' : ∀ g m, 0 < m →
      ∃ a ∈ Set.range η, w (coeff m (φ g) - a) * Λ ^ m ≤ c * w (η g) := fun g m hm => by
    obtain ⟨a, ha, h⟩ := hnear g m hm
    exact ⟨a, ha, h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le)⟩
  have h1c : 0 < 1 + c := add_pos one_pos hc0
  set C : ℝ≥0 := 2 / (1 + c) with hC_def
  have hC1 : 1 < C := (one_lt_div h1c).2 (by
    rw [← one_add_one_eq_two]
    gcongr)
  have hCc : C * c < 1 := by
    rw [hC_def, div_mul_eq_mul_div, div_lt_one h1c, two_mul]
    gcongr
  have hc1 : 1 < NNReal.sqrt C := by
    rw [← NNReal.sqrt_one]
    exact NNReal.sqrt_lt_sqrt.2 hC1
  obtain ⟨n, τ, hτ, -, hτT, hτS, hT⟩ :=
    hv.exists_isNearOrthogonalPBasis_isTranscendenceBasis (p := p) w (η : K →+* P) hη hc1
  have hT' : ∀ g (I : Fin n →₀ ℕ), v (MvPowerSeries.coeff I (hτ.1.isRingPBasis.taylor g)) *
      ∏ i, v (τ i) ^ I i ≤ C ^ I.degree * v g := fun g I => by
    have := hT g I
    rwa [pow_mul, NNReal.sq_sqrt] at this
  choose A hA0 hA using fun i => hφ.exists_polynomial_near hc0 (hnear' (τ i))
  obtain ⟨θ₀, hθ₀c, hθ₀τ⟩ : ∃ θ₀ : K →+* PowerSeries K, (∀ g, constantCoeff (θ₀ g) = g) ∧
      ∀ i, θ₀ (τ i) = (A i : PowerSeries K) :=
    ⟨polyFlow hτ.1.isRingPBasis A hA0, constantCoeff_polyFlow _ A hA0, polyFlow_coord _ A hA0⟩
  have : CharP k p := (Algebra.charP_iff k K p).mpr inferInstance
  have : ExpChar k p := .prime Fact.out
  let θ : K →ₐ[k] PowerSeries K :=
    { θ₀ with
      commutes' := fun a => by
        rw [PowerSeries.algebraMap_apply]
        exact map_eq_C_of_perfectRing (σ := Unit) (p := p) (RingHom.id K) θ₀ hθ₀c
          (algebraMap k K) a }
  obtain ⟨ψ, hψc⟩ : ∃ ψ : K →+* PowerSeries P, ∀ g m, coeff m (ψ g) = η (coeff m (θ₀ g)) :=
    ⟨(PowerSeries.map (η : K →+* P)).comp θ₀, fun g m => by
      rw [RingHom.comp_apply, coeff_map]
      rfl⟩
  have h0 : ∀ g, constantCoeff (ψ g) = constantCoeff (φ g) := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply (ψ g), ← coeff_zero_eq_constantCoeff_apply (φ g),
      hψc, coeff_zero_eq_constantCoeff_apply (θ₀ g), hθ₀c, hφ.const]
  have hψ : ∀ i m, w (coeff m (ψ (τ i) - φ (τ i))) * Λ ^ m ≤ c * v (τ i) := fun i m => by
    rw [map_sub, hψc, hθ₀τ, Polynomial.coeff_coe, ← hη]
    exact hA i m
  have hψt : ∀ i, Tendsto (fun m => w (coeff m (ψ (τ i) - φ (τ i))) * Λ ^ m) atTop (𝓝 0) := by
    intro i
    refine (hφ.conv (τ i)).congr' (eventually_atTop.2 ⟨(A i).natDegree + 1, fun m hm => ?_⟩)
    dsimp only
    rw [map_sub, hψc, hθ₀τ, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_sub, Valuation.map_neg]
  have hφb := hφ.valuation_coeff_mul_le hη
  have hd := valuation_coeff_sub_le hτ.1.isRingPBasis (φ : K →+* PowerSeries P) hφ.pos hCc.le
    hT' hφb h0 hψ
  have ht := tendsto_coeff_sub hτ.1.isRingPBasis (φ : K →+* PowerSeries P) hφ.pos hCc hT' hφb
    hφ.conv h0 hψ hψt
  refine ⟨θ, ⟨hθ₀c, ⟨C * c, hCc, fun g m => ?_⟩, fun g => ?_⟩, Finset.univ.image τ, ?_, ?_, ?_⟩
  · have := hd g m
    rw [map_sub, hψc] at this
    exact this
  · have := ht g
    simp_rw [map_sub, hψc] at this
    exact this
  · exact hτT.to_subtype_range' (t := ((Finset.univ.image τ : Finset K) : Set K)) (by simp)
  · have e : ((Finset.univ.image τ : Finset K) : Set K) = Set.range τ := by simp
    rw [e]
    exact hτS
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨A i, hθ₀τ i⟩

end Exists

end Arc

end Singularity
