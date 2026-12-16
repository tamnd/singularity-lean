/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.FlowFamilyLaw
import Singularity.Monomialization.Chart.Monomial

/-!
# Coordinate balls

The push of Statement P (item PC.9 of #1432) moves a point of a chart along a ball of the chart. The ball is a map `q : L → L⟦X_1, …, X_d⟧` on the coordinates `ξ_1, …, ξ_d` of the chart, a separating transcendence basis of `L` over `k`. It moves every coordinate: additively, `q(ξ_i) = ξ_i + X_i`, on the coordinates that are not monomial, and multiplicatively, `q(ξ_i) = ξ_i (1 + X_i)`, on the monomial ones, which are marked by `ε`. A single axis is not enough, since the flows of the chain that normalize `q` need not normalize an axis, and an additive move of a monomial coordinate does not keep it a unit multiple of itself. In both cases `q(ξ_i) = ξ_i + λ_i X_i`, with `λ_i = 1` or `λ_i = ξ_i` (`Charts.coordScale`).

On a cube frame the chart is a product: a chart of the function field `K` of the base, with the cube variables `t_v` added as monomial coordinates. The ball moves only the coordinates of `K` and fixes every `t_v`. It then commutes with the translations `t_v ↦ t_v + T` of the chain of the cube frame and with the torus of the cube, which act on the other generators.

The push of a base `π : R → Ω` along `q` at a tuple `X` is the sum `Σ_e π(h^|e| coeff_e q(f)) (X / π h)^e`, where `h` clears the denominators of the coefficients on `R`. Ω carries no topology, so the sum is the sum of a small family of Hahn series (`Charts.IsSmall`), as for `Charts.FormalFlow.realizeComp`. The families are indexed by multi-indices.

## Main definitions and results

* `Charts.isSmall_of_le_mul_pow`: a family over the multi-indices bounded by `C q^|e|` with `q < 1` is small.
* `Charts.IsCoordinateBall`: `q` has constant coefficient the identity and moves each coordinate additively or multiplicatively. Then `q(ξ_i) = ξ_i + λ_i X_i` (`Charts.IsCoordinateBall.map_coord_eq`), its coefficients vanish in degree at least `2` (`Charts.IsCoordinateBall.coeff_map_coord_eq_zero`) and lie in every subalgebra containing the coordinates (`Charts.IsCoordinateBall.coeff_map_coord_mem`), in particular in the local ring of an affine model at its centre.
* `Charts.IsEtaleCoordModel`: the coordinates and a primitive element `θ` with a monic `P` of unit derivative at `(ξ, θ)`, the multi-variable form of the first part of `Charts.FormalFlow.IsPolynomialModel`.
* `Charts.IsBallDenominator`, `Charts.ballPushTerm`, `Charts.IsBallPushOf`: the denominators of the ball, the terms of the push and the push. The push is unique (`Charts.IsBallPushOf.unique`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

section Summable

variable {κ : Type*} [Field κ]

/-- A family over the multi-indices bounded by `C q^|e|` with `q < 1` is small. -/
theorem isSmall_of_le_mul_pow {σ : Type*} [Finite σ] {a : (σ →₀ ℕ) → HahnSeries ℝ κ}
    {C q : ℝ≥0} (hq : q < 1) (h : ∀ e, absVal (a e) ≤ C * q ^ e.degree) :
    IsSmall a := by
  intro ε hε
  rcases eq_or_ne C 0 with rfl | hC
  · refine Set.finite_empty.subset fun e he => ?_
    exact absurd ((he.trans (h e)).trans_eq (zero_mul _)) (not_le.2 hε)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 hC)) hq
  refine (Finsupp.finite_of_degree_le (σ := σ) N).subset fun e he => ?_
  by_contra hNe
  simp only [Set.mem_ofPred_eq, not_le] at hNe
  have : C * q ^ e.degree < ε :=
    calc C * q ^ e.degree ≤ C * q ^ N :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le hNe.le) zero_le
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hN (pos_iff_ne_zero.2 hC)
      _ = ε := mul_div_cancel₀ ε hC
  exact absurd ((he : ε ≤ absVal (a e)).trans (h e)) (not_le.2 this)

end Summable

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ}

/-- The ball `q` on the coordinates `ξ` of `L` (item PC.9): the constant coefficient of `q(f)` is `f`, and `q` moves `ξ_i` to `ξ_i (1 + X_i)` when `ε_i` holds (a monomial coordinate) and to `ξ_i + X_i` otherwise. -/
structure IsCoordinateBall (ξ : Fin d → L) (ε : Fin d → Bool)
    (q : L →ₐ[k] MvPowerSeries (Fin d) L) : Prop where
  constantCoeff_eq : ∀ f : L, MvPowerSeries.constantCoeff (q f) = f
  map_coord : ∀ i, q (ξ i) = if ε i then MvPowerSeries.C (ξ i) * (1 + MvPowerSeries.X i)
    else MvPowerSeries.C (ξ i) + MvPowerSeries.X i

/-- The scale `λ_i` of the move of the coordinate `ξ_i`: `ξ_i` on a monomial coordinate and `1` otherwise. -/
noncomputable def coordScale (ξ : Fin d → L) (ε : Fin d → Bool) (i : Fin d) : L :=
  if ε i then ξ i else 1

variable {ξ : Fin d → L} {ε : Fin d → Bool} {q : L →ₐ[k] MvPowerSeries (Fin d) L}

/-- Both kinds of moves are `q(ξ_i) = ξ_i + λ_i X_i`. -/
theorem IsCoordinateBall.map_coord_eq (hq : IsCoordinateBall ξ ε q) (i : Fin d) :
    q (ξ i) = MvPowerSeries.C (ξ i) + MvPowerSeries.C (coordScale ξ ε i) * MvPowerSeries.X i := by
  rw [hq.map_coord i, coordScale]
  split_ifs
  · rw [mul_add, mul_one]
  · rw [map_one, one_mul]

/-- The coefficients of `q(ξ_i)`: `ξ_i` in degree `0`, `λ_i` at `X_i`, and `0` elsewhere. -/
theorem IsCoordinateBall.coeff_map_coord (hq : IsCoordinateBall ξ ε q) (i : Fin d)
    (e : Fin d →₀ ℕ) :
    MvPowerSeries.coeff e (q (ξ i)) =
      (if e = 0 then ξ i else 0) + coordScale ξ ε i * if e = Finsupp.single i 1 then 1 else 0 := by
  rw [hq.map_coord_eq i, map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_X]

/-- `q(ξ_i)` has no terms of degree at least `2`. -/
theorem IsCoordinateBall.coeff_map_coord_eq_zero (hq : IsCoordinateBall ξ ε q) (i : Fin d)
    {e : Fin d →₀ ℕ} (he : 1 < e.degree) : MvPowerSeries.coeff e (q (ξ i)) = 0 := by
  have h0 : e ≠ 0 := by
    rintro rfl
    simp at he
  have h1 : e ≠ Finsupp.single i 1 := by
    rintro rfl
    simp [Finsupp.degree_single] at he
  rw [hq.coeff_map_coord i e]
  simp [h0, h1]

/-- The coefficients of `q(ξ_i)` lie in every subalgebra of `Ω` that contains the coordinates. -/
theorem IsCoordinateBall.coeff_map_coord_mem (hq : IsCoordinateBall ξ ε q)
    {A : Subalgebra k (HahnSeries ℝ κ)} (hξ : ∀ i, (ξ i : HahnSeries ℝ κ) ∈ A) (i : Fin d)
    (e : Fin d →₀ ℕ) : ((MvPowerSeries.coeff e (q (ξ i)) : L) : HahnSeries ℝ κ) ∈ A := by
  have hs : (coordScale ξ ε i : HahnSeries ℝ κ) ∈ A := by
    unfold coordScale
    split
    · exact hξ i
    · simp
  rw [hq.coeff_map_coord i e]
  split_ifs <;> simp only [IntermediateField.coe_add, IntermediateField.coe_zero, mul_one, mul_zero,
    add_zero, zero_add]
  · exact A.add_mem (hξ i) hs
  · exact hξ i
  · exact hs
  · exact A.zero_mem

/-- **Étale coordinate model** of `L` on the coordinates `ξ`: a primitive element `θ ∈ Ω` and a monic `P ∈ k[T_1, …, T_d][Y]` with `L = k(ξ, θ)`, every element of `L` separable over `k(ξ)`, `|ξ_i| ≤ 1`, `|θ| ≤ 1`, `P(ξ, θ) = 0` and `|∂_Y P(ξ, θ)| = 1`. This is the multi-variable form of the part of `Charts.FormalFlow.IsPolynomialModel` that does not involve the flow; for a coordinate ball the remaining clause holds by `Charts.IsCoordinateBall.coeff_map_coord_mem` and `Charts.IsCoordinateBall.coeff_map_coord_eq_zero`. -/
def IsEtaleCoordModel (ξ : Fin d → L) (θ : HahnSeries ℝ κ)
    (P : Polynomial (MvPolynomial (Fin d) k)) : Prop :=
  P.Monic ∧ L = IntermediateField.adjoin k (insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ))) ∧
    (∀ f ∈ L, IsSeparable (IntermediateField.adjoin k (Set.range fun i => (ξ i : HahnSeries ℝ κ))) f) ∧
    (∀ i, absVal (ξ i : HahnSeries ℝ κ) ≤ 1) ∧ absVal θ ≤ 1 ∧
    P.eval₂ (MvPolynomial.aeval fun i => (ξ i : HahnSeries ℝ κ)).toRingHom θ = 0 ∧
    absVal (P.derivative.eval₂ (MvPolynomial.aeval fun i => (ξ i : HahnSeries ℝ κ)).toRingHom θ) = 1

/-- The coefficients of `q(ξ_i)` lie in the local ring of `k[ξ, θ]` at its centre. -/
theorem IsCoordinateBall.coeff_map_coord_mem_localRing (hq : IsCoordinateBall ξ ε q)
    (θ : HahnSeries ℝ κ) (i : Fin d) (e : Fin d →₀ ℕ) :
    ((MvPowerSeries.coeff e (q (ξ i)) : L) : HahnSeries ℝ κ) ∈
      localRing (Algebra.adjoin k (insert θ (Set.range fun i => (ξ i : HahnSeries ℝ κ)))) :=
  Monomialization.mem_localRing_of_mem (hq.coeff_map_coord_mem
    (fun j => Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_range_self j))) i e)

section Push

variable {R : Subalgebra k (HahnSeries ℝ κ)} {hRL : R ≤ L.toSubalgebra}

/-- `h` clears the denominators of `q` on `R`: `h^|e| coeff_e q(f) ∈ R` for `f ∈ R`. -/
def IsBallDenominator (R : Subalgebra k (HahnSeries ℝ κ)) (hRL : R ≤ L.toSubalgebra)
    (q : L →ₐ[k] MvPowerSeries (Fin d) L) (h : R) : Prop :=
  ∀ f : R, ∀ e : Fin d →₀ ℕ,
    (h : HahnSeries ℝ κ) ^ e.degree * ((MvPowerSeries.coeff e (q ⟨f, hRL f.2⟩) : L) : HahnSeries ℝ κ) ∈ R

variable {h : R}

/-- The terms `π(h^|e| coeff_e q(f)) (X / π h)^e` of the push of `π` along `q` at `X`. -/
noncomputable def ballPushTerm (hh : IsBallDenominator R hRL q h) (π : R →ₐ[k] HahnSeries ℝ κ)
    (X : Fin d → HahnSeries ℝ κ) (f : R) (e : Fin d →₀ ℕ) : HahnSeries ℝ κ :=
  π ⟨_, hh f e⟩ * e.prod fun i n => (X i / π h) ^ n

/-- `Q` is the push of the base `π` along `q` at the tuple `X`: `Q(f)` is the sum of a summable family whose terms are `Charts.ballPushTerm`. -/
def IsBallPushOf (hh : IsBallDenominator R hRL q h) (π : R →ₐ[k] HahnSeries ℝ κ)
    (X : Fin d → HahnSeries ℝ κ) (Q : R →ₐ[k] HahnSeries ℝ κ) : Prop :=
  ∀ f : R, ∃ s : HahnSeries.SummableFamily ℝ κ (Fin d →₀ ℕ),
    (∀ e, s e = ballPushTerm hh π X f e) ∧ s.hsum = Q f

variable {hh : IsBallDenominator R hRL q h} {π : R →ₐ[k] HahnSeries ℝ κ}
  {X : Fin d → HahnSeries ℝ κ}

/-- The push is unique. -/
theorem IsBallPushOf.unique {Q₁ Q₂ : R →ₐ[k] HahnSeries ℝ κ} (h₁ : IsBallPushOf hh π X Q₁)
    (h₂ : IsBallPushOf hh π X Q₂) : Q₁ = Q₂ := by
  ext f
  obtain ⟨s₁, hs₁, e₁⟩ := h₁ f
  obtain ⟨s₂, hs₂, e₂⟩ := h₂ f
  rw [← e₁, ← e₂, HahnSeries.SummableFamily.ext (s := s₁) (t := s₂)
    fun e => (hs₁ e).trans (hs₂ e).symm]

/-- If the terms of the push form a small family, their family gives the push. -/
theorem isBallPushOf_iff_of_isSmall (hT : ∀ f, IsSmall (ballPushTerm hh π X f))
    {Q : R →ₐ[k] HahnSeries ℝ κ} : IsBallPushOf hh π X Q ↔ ∀ f, (hT f).family.hsum = Q f := by
  refine ⟨fun hQ f => ?_, fun hQ f => ⟨(hT f).family, fun _ => rfl, hQ f⟩⟩
  obtain ⟨s, hs, e⟩ := hQ f
  rw [← e, HahnSeries.SummableFamily.ext (s := s) (t := (hT f).family) fun e => hs e]

end Push

end Singularity.Charts
