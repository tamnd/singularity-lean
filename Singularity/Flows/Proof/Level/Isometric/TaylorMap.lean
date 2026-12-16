/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Taylor
import Singularity.Flows.Proof.PBasis.Orthonormal
import Singularity.Flows.Proof.PBasis.TaylorBound

/-!
# Taylor maps of subfields

This file is part 1 of step F26-2 of item F26 of the plan for Statement F (issue #1434), the
step `Singularity.Model.ExistsTaylorData`. The Taylor data of a level tower consist of three
Taylor maps, of the fields `KK`, `KKj` and `K'` of a big extension `E`, with values in power
series over `E`, and two coordinate changes relating them. They enter the input
`Singularity.Model.ExistsIsometricLevel` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3). Here these maps are built for any ring map
`f : K → E` and a finite `p`-basis `x` of `K`, as the Taylor map `T_x` of `K` followed by `f` on
coefficients.

Let `K` and `P` be rings of characteristic `p`. Two ring maps `α, β : K → P[[X]]` with the same
constant terms that agree on a `p`-basis `x` of `K` are equal. So the Taylor map is the only ring
map `θ : K → E[[X]]` with constant terms `f` and `θ(x_i) = f(x_i) + X_i`, and a ring map
`θ : K → E[[Y]]` with constant terms `f` and `θ(x_i) = f(x_i) + c_i`, where the `c_i` have
constant terms `0`, is the Taylor map followed by the substitution of `c`. When `x` is an
orthonormal `p`-basis for the valuation `v ∘ f`, the coefficients of the Taylor map are bounded
by the value: `|D^(I) g| ≤ |g|`.

## Main definitions

* `Singularity.IsRingPBasis.taylorMap`: the Taylor map `K → E[[X]]` of a `p`-basis of `K`
  followed by `f : K → E`.

## Main results

* `Singularity.ringHom_mvPowerSeries_ext_of_mem` and
  `Singularity.IsRingPBasis.ringHom_mvPowerSeries_ext`: ring maps `K → P[[X]]` with the same
  constant terms that agree on elements `x` with `K = K^p[x]`, for instance a `p`-basis, are
  equal.
* `Singularity.IsRingPBasis.eq_taylorMap`: the Taylor map is the only ring map with constant
  terms `f` and `x_i ↦ f(x_i) + X_i`.
* `Singularity.IsRingPBasis.eq_subst_taylorMap`: a ring map with constant terms `f` and
  `x_i ↦ f(x_i) + c_i` is the Taylor map followed by the substitution of `c`.
* `Singularity.IsRingPBasis.valuation_coeff_taylorMap_le`: for an orthonormal `p`-basis the
  coefficients of the Taylor map are at most the value.

## Proof

For the uniqueness, `α - β` has order at least `1` by the constant terms. If `α(g) - β(g)` has
order at least `n + 1` for all `g`, write `g = ∑_c g_c^p x^c`. Then
`α(g) - β(g) = ∑_c (α(g_c) - β(g_c))^p α(x^c)` has order at least `p (n + 1) ≥ n + 2`. A series
of infinite order is `0`. The other statements apply the uniqueness: the constant term of
`subst c F` is that of `F` when the `c_i` have constant terms `0`, and the bound is the Hasse
bound of item F17 with `c = 1`, since an orthogonal `p`-basis is `1`-near-orthogonal and
`|x_i| = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

section Unique

variable {K P : Type*} [CommRing K] [CommRing P] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  [CharP P p] {ι σ : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- Two ring maps `K → P[[X]]` with the same constant terms that agree on elements `x` with
`K = K^p[x]`, for instance a `p`-basis of `K`, are equal. -/
theorem ringHom_mvPowerSeries_ext_of_mem (hx : ∀ g, g ∈ frobeniusAdjoin p x)
    {α β : K →+* MvPowerSeries σ P} (h0 : ∀ g, constantCoeff (α g) = constantCoeff (β g))
    (h1 : ∀ i, α (x i) = β (x i)) : α = β := by
  have : CharP (MvPowerSeries σ P) p :=
    charP_of_injective_ringHom (C_injective (σ := σ) (R := P)) p
  have hmon : ∀ e, α (taylorMonomial x e) = β (taylorMonomial x e) := fun e => by
    simp only [taylorMonomial, map_prod, map_pow, h1]
  have key : ∀ n g, α g - β g ∈ orderIdeal σ P (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro g
      rw [zero_add, mem_orderIdeal_one, map_sub, sub_eq_zero]
      exact h0 g
    | succ n ih =>
      intro g
      obtain ⟨c, hc⟩ := mem_frobeniusAdjoin.mp (hx g)
      rw [hc, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun e _ => ?_
      rw [map_mul, map_mul, map_pow, map_pow, hmon, ← sub_mul, ← sub_pow_char]
      refine Ideal.mul_mem_right _ _ (orderIdeal_anti ?_ (pow_mem_orderIdeal (ih _) p))
      nlinarith [hp.out.two_le]
  exact RingHom.ext fun g => sub_eq_zero.mp (eq_zero_of_forall_mem_orderIdeal fun n =>
    orderIdeal_anti (Nat.le_succ n) (key n g))

/-- Two ring maps `K → P[[X]]` with the same constant terms that agree on a `p`-basis of `K` are
equal. -/
theorem IsRingPBasis.ringHom_mvPowerSeries_ext (hx : IsRingPBasis p x)
    {α β : K →+* MvPowerSeries σ P} (h0 : ∀ g, constantCoeff (α g) = constantCoeff (β g))
    (h1 : ∀ i, α (x i) = β (x i)) : α = β :=
  ringHom_mvPowerSeries_ext_of_mem hx.mem h0 h1

end Unique

section TaylorMap

variable {K E : Type*} [Field K] [CommRing E] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- The Taylor map `K → E[[X]]` of a finite `p`-basis `x` of `K`, followed by the ring map
`f : K → E` on coefficients. For a subfield `K` of `E` and `f` the inclusion it is the Taylor
map of `K` with values in power series over `E`. -/
def IsRingPBasis.taylorMap (hx : IsRingPBasis p x) (f : K →+* E) : K →+* MvPowerSeries ι E :=
  (MvPowerSeries.map f).comp hx.taylor

/-- The coefficients of the Taylor map followed by `f` are the images of the Hasse derivatives. -/
theorem IsRingPBasis.coeff_taylorMap (hx : IsRingPBasis p x) (f : K →+* E) (g : K)
    (u : ι →₀ ℕ) : coeff u (hx.taylorMap f g) = f (coeff u (hx.taylor g)) :=
  coeff_map _ _ _

/-- The Taylor map followed by `f` has constant terms `f`. -/
theorem IsRingPBasis.constantCoeff_taylorMap (hx : IsRingPBasis p x) (f : K →+* E) (g : K) :
    constantCoeff (hx.taylorMap f g) = f g := by
  rw [IsRingPBasis.taylorMap, RingHom.comp_apply, constantCoeff_map, hx.taylor_constantCoeff]

/-- The Taylor map followed by `f` sends `x_i` to `f(x_i) + X_i`. -/
theorem IsRingPBasis.taylorMap_coord (hx : IsRingPBasis p x) (f : K →+* E) (i : ι) :
    hx.taylorMap f (x i) = C (f (x i)) + X i := by
  rw [IsRingPBasis.taylorMap, RingHom.comp_apply, hx.taylor_coord, map_add, map_C, map_X]

variable [CharP E p]

/-- The Taylor map followed by `f` is the only ring map `θ : K → E[[X]]` with constant terms `f`
and `θ(x_i) = f(x_i) + X_i`. -/
theorem IsRingPBasis.eq_taylorMap (hx : IsRingPBasis p x) (f : K →+* E)
    {θ : K →+* MvPowerSeries ι E} (h0 : ∀ g, constantCoeff (θ g) = f g)
    (h1 : ∀ i, θ (x i) = C (f (x i)) + X i) : θ = hx.taylorMap f :=
  hx.ringHom_mvPowerSeries_ext (fun g => by rw [h0, hx.constantCoeff_taylorMap])
    fun i => by rw [h1, hx.taylorMap_coord]

/-- **Coordinate changes of Taylor maps.** Let `θ : K → E[[Y]]` be a ring map with constant terms
`f` and `θ(x_i) = f(x_i) + c_i`, where the series `c_i` have constant terms `0`. Then `θ` is the
Taylor map followed by `f` and the substitution of `c`. -/
theorem IsRingPBasis.eq_subst_taylorMap (hx : IsRingPBasis p x) (f : K →+* E)
    {θ : K →+* MvPowerSeries σ E} {c : ι → MvPowerSeries σ E}
    (hc : ∀ i, constantCoeff (c i) = 0) (h0 : ∀ g, constantCoeff (θ g) = f g)
    (h1 : ∀ i, θ (x i) = C (f (x i)) + c i) (g : K) : θ g = subst c (hx.taylorMap f g) := by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc
  have h : θ = (substAlgHom ha).toRingHom.comp (hx.taylorMap f) := by
    refine hx.ringHom_mvPowerSeries_ext (fun g => ?_) fun i => ?_
    · rw [h0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        constantCoeff_subst_of_constantCoeff_zero ha hc, hx.constantCoeff_taylorMap]
    · rw [h1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply,
        hx.taylorMap_coord, subst_add ha, subst_C, subst_X ha]
  rw [h, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_apply]

end TaylorMap

section Bound

variable {K E : Type*} [Field K] [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- **The coefficient bound.** If `x` is an orthonormal `p`-basis of `K` for the valuation
`v ∘ f`, then the coefficients of the Taylor map followed by `f` are at most the value:
`|D^(I) g| ≤ |g|`. -/
theorem IsRingPBasis.valuation_coeff_taylorMap_le (hx : IsRingPBasis p x)
    (f : K →+* E) {v : Valuation E ℝ≥0} (hτ : IsOrthonormalPBasis p (v.comap f) x) (g : K)
    (u : ι →₀ ℕ) : v (coeff u (hx.taylorMap f g)) ≤ v (f g) := by
  have h := (isNearOrthogonalPBasis_one_iff.mpr hτ.1).valuation_coeff_taylor_mul_prod_le le_rfl
    hx g u
  simp only [hτ.2, one_pow, Finset.prod_const_one, mul_one, one_mul] at h
  rw [hx.coeff_taylorMap]
  exact h

end Bound

end Singularity
