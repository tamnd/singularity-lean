/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Transport
import Singularity.Flows.Proof.Level.Isometric.TaylorDisplace

/-!
# Taylor series at points of a curve

This file is a step of the residue rigidity of item F41 of the plan for Statement F (issue
#1434). It evaluates the Taylor map of the field `K'` of a curve setting at the points of the
curve, and computes it on the perfect field `P₀`.

* Taylor points. A point `x` of the curve, bounded and close to the inclusion, takes each
  `κ ∈ K'` to the value of its Taylor series at the displacement `x(u) - u` of the orthonormal
  `p`-basis `u` of `K'` (`Singularity.Arc.CurveSetting.hasValueAt_taylorK'`). This is the Taylor
  expansion at a displacement of item F36 applied to the restriction of `x` to `K'`.
* Constants. The Taylor series of an element of `P₀` is constant
  (`Singularity.Arc.CurveSetting.taylorK'_of_mem_P₀`): an element `κ` of the perfect field `P₀`
  is a `p^e`-th power `y^(p^e)` in `P₀` for every `e`, so `T(κ) - κ = (T(y) - y)^(p^e)` has order
  at least `p^e`. So the Taylor map of the ring of the curve is constant on `P₀` as well
  (`Singularity.Arc.GenericFrameSetting.taylor_of_mem_P₀`).

## Main results

* `Singularity.Arc.CurveSetting.hasValueAt_taylorK'`: Taylor series at points of the curve.
* `Singularity.Arc.CurveSetting.taylorK'_of_mem_P₀`: the Taylor series of `K'` are constant on
  `P₀`.
* `Singularity.Arc.GenericFrameSetting.taylor_of_mem_P₀`: the Taylor map of the ring of the curve
  is constant on `P₀`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Arc

open Polydisc

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- **Taylor series at points of the curve.** A point `x` of the curve, bounded and close to the
inclusion, takes each `κ ∈ K'` to the value of the Taylor series of `κ` at the displacement
`x(u_i) - u_i` of the orthonormal `p`-basis `u` of `K'`. -/
theorem hasValueAt_taylorK' {x : S.A →+* S.P} (hx : IsBoundedCloseToInclusion S.w S.K' S.A x)
    (κ : S.K') :
    HasValueAt S.w (fun i => x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i) (S.taylorK' κ)
      (x ⟨κ, S.mem_A_of_mem_K' κ.2⟩) := by
  obtain ⟨c, hc, hcl⟩ := hx.2
  let ι : S.K' →+* S.A :=
    { toFun := fun κ => ⟨κ, S.mem_A_of_mem_K' κ.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact S.isOrthonormalPBasis_u.hasValueAt_taylorMap_of_close S.isLarge.isSphericallyComplete
    (x.comp ι) hc (fun g => hcl (ι g) g.2) κ

/-- **The Taylor series of `K'` are constant on `P₀`.** An element `κ` of the perfect field `P₀`
is a `p^e`-th power `y^(p^e)` in `P₀` for every `e`, so `T(κ) - κ = (T(y) - y)^(p^e)` has order at
least `p^e` for every `e`, and vanishes. -/
theorem taylorK'_of_mem_P₀ (κ : S.K') (hκ : (κ : S.P) ∈ S.P₀) :
    S.taylorK' κ = C (κ : S.P) := by
  have : CharP (MvPowerSeries (Fin S.j) S.P) p :=
    charP_of_injective_ringHom (C_injective (σ := Fin S.j) (R := S.P)) p
  refine sub_eq_zero.1 (eq_zero_of_forall_mem_orderIdeal fun e => ?_)
  obtain ⟨y, hy, hye⟩ := S.exists_pow_pow_eq hκ e
  have hyκ : (⟨y, S.P₀_le hy⟩ : S.K') ^ p ^ e = κ := Subtype.ext (by simpa using hye)
  have h1 : S.taylorK' ⟨y, S.P₀_le hy⟩ - C y ∈ orderIdeal (Fin S.j) S.P 1 := by
    rw [mem_orderIdeal_one, map_sub, constantCoeff_taylorK', constantCoeff_C, sub_self]
  have h2 := pow_mem_orderIdeal h1 (p ^ e)
  rw [sub_pow_char_pow, ← map_pow, ← map_pow, hyκ, mul_one, hye] at h2
  exact orderIdeal_anti (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le h2

end CurveSetting

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)

/-- **The Taylor map of the ring of the curve is constant on `P₀`.** -/
theorem taylor_of_mem_P₀ {κ : S.P} (hκ : κ ∈ S.P₀) :
    G.taylor ⟨κ, S.mem_A_of_mem_P₀ hκ⟩ = C κ := by
  have h := G.taylor_K' ⟨κ, S.P₀_le hκ⟩
  rw [S.taylorK'_of_mem_P₀ ⟨κ, S.P₀_le hκ⟩ hκ, subst_C] at h
  exact h

end GenericFrameSetting

end Arc

end Singularity
