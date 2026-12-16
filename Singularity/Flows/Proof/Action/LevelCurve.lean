/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.FrameOfTangent
import Singularity.Flows.Proof.Action.OrthonormalLocalization

/-!
# The curve setting of a level

This file is a step of item F41 of the plan for Statement F (issue #1434). Level data
(`Singularity.Model.LevelData`) and an orthonormal flag frame of its tangent setting give a curve
setting (`Singularity.Arc.CurveSetting`) whose fields `K'`, `N`, `P₀` and `p`-basis `u` are those
of the hull setting of the level, and whose ring is the closure of `K'[η(K)]`, with the vectors of
the frame as generators. The scale is `1`. The approximation of `η(K)` by `p^e`-th powers, the
Gauss points, the extension of isometries, the approximation of powers by `K'` and the lifted
action are kept as hypotheses. The generic frame setting of this curve setting is the one given
by the tangent setting of the level (`Singularity.Arc.GenericFrameSetting.ofTangentSetting`).

The field `k` is asked to be perfect. The field `P₀` contains `k` and is perfect, so for `k`
not perfect an element `c ∈ k` that is not a `p`-th power in `K` has `η(c)` in `N^p`, and the
approximation condition asks `c` to be a limit of `p`-th powers of elements of `K`.

## Main results

* `Singularity.Arc.ExtendsIsometries`: isometric embeddings over `k` of subfields of `N` extend to
  isometric automorphisms.
* `Singularity.Hull.TangentSetting.adjoinClosureSubring`: the closure of `K'[η(K)]` as a subring.
* `Singularity.Arc.CurveSetting.ofLevel`: the curve setting of a level.
* `Singularity.Arc.GenericFrameSetting.ofLevel`: its generic frame setting.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Arc

variable (k : Type*) [Field k] {P : Type*} [Field P] [Algebra k P] (w : Valuation P ℝ≥0)

/-- Isometric embeddings over `k` of subfields of `N` into `P` extend to isometric automorphisms
of `P` over `k`: the extension clause of a curve setting. -/
def ExtendsIsometries (N : Subfield P) : Prop :=
  ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
    (∀ g, w (x g) = w g) → (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
    ∃ g : P ≃ₐ[k] P, (∀ z, w (g z) = w z) ∧ ∀ z : M, g z = x z

end Arc

namespace Hull.TangentSetting

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- The closure of `K'[η(K)]` as a subring of `P`. -/
def adjoinClosureSubring : Subring P :=
  Arc.valuedClosureSubring w (Subring.closure ((T.K' : Set P) ∪ Set.range η))

theorem coe_adjoinClosureSubring : (T.adjoinClosureSubring : Set P) = T.adjoinClosure :=
  rfl

/-- The closure of `K'[η(K)]` is closed. -/
theorem isValuedClosed_adjoinClosureSubring :
    IsValuedClosed w (T.adjoinClosureSubring : Set P) :=
  Arc.valuedClosure_valuedClosure_subset w _

/-- `η(K)` lies in the closure of `K'[η(K)]`. -/
theorem map_mem_adjoinClosureSubring (g : K) : η g ∈ T.adjoinClosureSubring :=
  subset_valuedClosure _ (Subring.subset_closure (Or.inr ⟨g, rfl⟩))

/-- `K'` lies in the closure of `K'[η(K)]`. -/
theorem K'_le_adjoinClosureSubring : T.K'.toSubring ≤ T.adjoinClosureSubring :=
  fun _ hx => subset_valuedClosure _ (Subring.subset_closure (Or.inl hx))

/-- The field `K'` of a tangent setting is closed, being spherically complete. -/
theorem isValuedClosed_K' : IsValuedClosed w (T.K' : Set P) := by
  have h := isValuedClosed_image (φ := T.K'.subtype) (v := w.comap T.K'.subtype) (v' := w)
    (fun _ => rfl) T.isSphericallyComplete (C := Set.univ) (fun _ _ => trivial)
  simpa using h

/-- The vectors of an orthonormal flag frame lie in the closure of `K'[η(K)]`. -/
theorem flagVec_mem_adjoinClosureSubring (F : OrthonormalFlagFrame T) (a : Fin F.M) :
    flagVec F.A η F.h a ∈ T.adjoinClosureSubring :=
  subset_valuedClosure _ (Subring.sum_mem _ fun l _ =>
    Subring.mul_mem _ (Subring.subset_closure (Or.inl (F.A_mem a l)))
      (Subring.subset_closure (Or.inr ⟨F.h l, rfl⟩)))

/-- The vectors of an orthonormal flag frame give an affinoid presentation of the closure of
`K'[η(K)]` over `K'`. -/
theorem isAffinoidPresentation_flagVec (F : OrthonormalFlagFrame T) :
    Arc.IsAffinoidPresentation w T.K' T.adjoinClosureSubring (flagVec F.A η F.h) :=
  ⟨fun a => ⟨T.flagVec_mem_adjoinClosureSubring F a, F.valuation_le_one a⟩,
    T.isValuedClosed_adjoinClosureSubring, T.K'_le_adjoinClosureSubring,
    fun y hy => F.exists_series y hy⟩

end Hull.TangentSetting

namespace Arc

open Polydisc Hull Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [Fact p.Prime] [ExpChar P p] {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}
  {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

/-- **The curve setting of a level.** Level data `Y` over an isometric embedding `η` and an
orthonormal flag frame `F` of its tangent setting give a curve setting. Its fields `P₀`, `K'`, `N`
and `p`-basis `u` are those of the hull setting of `Y`, its ring is the closure of `K'[η(K)]`
with the vectors of `F` as generators, and its scale is `1`. The approximation condition, the
Gauss points of `N`, the extension of isometries, the approximation of powers by `K'` and the
lifted action `D` are hypotheses.

The field `k` is perfect: `P₀` is perfect and contains `k`, so for `k` not perfect the
approximation condition asks each element of `k` to be a limit of `p`-th powers in `K`. -/
def CurveSetting.ofLevel [PerfectField k] (hη : ∀ g, w (η g) = v g)
    (Y : LevelData p w η t j hj κ) (F : OrthonormalFlagFrame Y.T.toTangentSetting)
    (happrox : ∀ (h : K) (e : ℕ) (Z : P), Z ∈ Y.T.KK → ∀ s : ℝ≥0, w (η h - Z ^ p ^ e) < s →
      ∃ a : K, w (η (h - a ^ p ^ e)) < s)
    (hgauss : HasGaussPoints (k := k) w (Y.T.KK : Set P))
    (hext : ExtendsIsometries k w Y.T.KK)
    (hconst : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ Y.T.K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e)
    (D : ℕ → Y.T.adjoinClosureSubring → Y.T.adjoinClosureSubring)
    (hga : IsLiftOfGaAction w Y.T.K' Y.T.adjoinClosureSubring D) : CurveSetting k p v where
  P := P
  instCharP := (expChar_prime_iff P Fact.out).1 inferInstance
  w := w
  isLarge := Y.T.isLarge
  η := η
  iso := hη
  P₀ := Y.T.P₀
  K' := Y.T.K'
  N := Y.T.KK
  A := Y.T.adjoinClosureSubring
  scal := ⟨Y.T.exists_pow_eq, Y.T.exists_valuation_eq⟩
  algebraMap_mem := Y.T.algebraMap_mem
  P₀_le := Y.T.P₀_le
  A_le _ hx := Y.T.adjoinClosure_subset_KK hx
  mem_A := Y.T.map_mem_adjoinClosureSubring
  isValuedClosed_N := Y.T.isValuedClosed
  isValuedClosed_K' := Y.T.isValuedClosed_K'
  approx := happrox
  j := j
  u := Y.T.u
  isOrthonormalPBasis_u := Y.T.isOrthonormalPBasis_u
  hasGaussPoints := hgauss
  isSmallSet := Y.T.isSmallSet
  extend := hext
  r := F.M
  gen := flagVec F.A η F.h
  aff := Y.T.isAffinoidPresentation_flagVec F
  const := hconst
  D := D
  ga := hga
  lam := 1
  lam_mem := Y.T.P₀.one_mem
  lam_ne := one_ne_zero

/-- **The generic frame setting of the curve setting of a level.** When the tangent setting of the
level preserves orthonormality, its Taylor map and base series form a generic frame setting of
the curve setting of the level in `n + 0` variables. -/
def GenericFrameSetting.ofLevel [PerfectField k] (hη : ∀ g, w (η g) = v g)
    (Y : LevelData p w η t j hj κ) (F : OrthonormalFlagFrame Y.T.toTangentSetting)
    (happrox : ∀ (h : K) (e : ℕ) (Z : P), Z ∈ Y.T.KK → ∀ s : ℝ≥0, w (η h - Z ^ p ^ e) < s →
      ∃ a : K, w (η (h - a ^ p ^ e)) < s)
    (hgauss : HasGaussPoints (k := k) w (Y.T.KK : Set P))
    (hext : ExtendsIsometries k w Y.T.KK)
    (hconst : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ Y.T.K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e)
    (D : ℕ → Y.T.adjoinClosureSubring → Y.T.adjoinClosureSubring)
    (hga : IsLiftOfGaAction w Y.T.K' Y.T.adjoinClosureSubring D)
    (hO : Y.T.OrthonormalPreserved) :
    GenericFrameSetting (CurveSetting.ofLevel hη Y F happrox hgauss hext hconst D hga) :=
  ofTangentSetting _ Y.T.toTangentSetting rfl rfl (fun _ => rfl) hO

end Arc

end Singularity
