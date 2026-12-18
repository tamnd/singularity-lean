/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeChain

/-!
# A ball tube without its ball

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`). Replacing the flows of the ball of `C` by the constant embedding gives a frame `noBall` that receives a witness map from `A` at every point. The ball of amount `1` of `A` keeps divisibility by a boundary monomial.

## Main results

* `Singularity.LinkFrame.BallTube.noBall`, `Singularity.LinkFrame.BallTube.witnessMap`: the frame `C` without its ball receives a witness map from `A`.
* `Singularity.LinkFrame.BallTube.exists_iterCoeff_baseBall`: the ball of amount `1` keeps divisibility by a boundary monomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- The frame `C` with the flows of its ball replaced by the constant embedding. -/
noncomputable def noBall : LinkFrame.{u} k :=
  { C with
    flow := fun i => if A.chainLength + (Tb.q + 1) ≤ (i : ℕ) then PowerSeries.C else C.flow i
    constantCoeff_flow := fun i g => by
      split_ifs
      · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_C, ite_eq_left rfl]
      · exact C.constantCoeff_flow i g
    flow_weight := fun i => by
      split_ifs
      · refine ⟨0, fun ℓ g m hg => ?_⟩
        rw [smul_zero, add_zero, PowerSeries.coeff_C]
        split_ifs
        exacts [hg, zero_mem _]
      · exact C.flow_weight i
    flow_boundary := OnDomain.of_mem fun i w hw g hg m hm => by
      split_ifs
      · rw [PowerSeries.coeff_C, ite_eq_right (Nat.pos_iff_ne_zero.1 hm)]
        exact BethPoint.normLE_zero (div_nonneg (w.idealNorm_nonneg _)
          (pow_nonneg (C.radius_pos i).le _))
      · exact C.flow_boundary.apply hw g hg m hm }

theorem noBall_flow (i : Fin C.chainLength) : Tb.noBall.flow i =
    if A.chainLength + (Tb.q + 1) ≤ (i : ℕ) then PowerSeries.C else C.flow i :=
  rfl

theorem noBall_flow_oldIdx (i : Fin A.chainLength) :
    Tb.noBall.flow (oldIdx Tb.hlen i) = C.flow (oldIdx Tb.hlen i) :=
  ite_eq_right (by
    show ¬A.chainLength + (Tb.q + 1) ≤ (i : ℕ)
    have := i.isLt
    omega)

theorem noBall_flow_cubeIdx (w : Fin (Tb.q + 1)) :
    Tb.noBall.flow (cubeIdx Tb.hlen w) = C.flow (cubeIdx Tb.hlen w) :=
  ite_eq_right (by
    show ¬A.chainLength + (Tb.q + 1) ≤ A.chainLength + (w : ℕ)
    have := w.isLt
    omega)

theorem noBall_flow_ballIdx (j : Fin Tb.r) :
    Tb.noBall.flow (ballIdx Tb.hlen j) = PowerSeries.C :=
  ite_eq_left (Nat.le_add_right (A.chainLength + (Tb.q + 1)) j)

/-- A check of the definition: the ball of `noBall` is the constant embedding. -/
example (j : Fin Tb.r) (f : C.X.functionField) :
    Tb.noBall.flow (ballIdx Tb.hlen j) f = PowerSeries.C f :=
  congrArg (fun θ => θ f) (Tb.noBall_flow_ballIdx j)

/-- The torus and chain variables of `A` as variables of `C`. -/
def eOld : Fin A.rank ⊕ Fin A.chainLength ↪ Fin C.rank ⊕ Fin C.chainLength :=
  Tb.eA.sumMap ⟨oldIdx Tb.hlen, fun a b h => by
    have h' := congrArg Fin.val h
    exact Fin.ext h'⟩

/-- A check of the definition: the chain variable `i` of `A` is the chain variable `oldIdx i` of `C`. -/
example (i : Fin A.chainLength) : Tb.eOld (Sum.inr i) = Sum.inr (oldIdx Tb.hlen i) := rfl

/-- The witness map from `A` at the image of `z` to the frame `C` without its ball at `z`. -/
noncomputable def witnessMap (z : C.X) : A.WitnessMap Tb.noBall (Tb.base z) z where
  φ := (Tb.base.stalkMap z).hom
  isLocalHom := (inferInstance : IsLocalHom (Tb.base.stalkMap z).hom)
  ι := Tb.ι
  ι_algebraMap g := RingHom.congr_fun (Tb.hι z) g
  eT := Tb.eA
  weight_map := Tb.weight_old
  eC := OrderEmbedding.ofStrictMono (oldIdx Tb.hlen) fun _ _ h => h
  flow_map i g := (congrArg (fun θ => θ (Tb.ι g)) (Tb.noBall_flow_oldIdx i)).trans (Tb.flow_old i g)
  flow_fix j hj g := by
    rcases idx_cases Tb.hlen j with ⟨i, rfl⟩ | ⟨w, rfl⟩ | ⟨j, rfl⟩
    · exact absurd ⟨i, rfl⟩ hj
    · exact (congrArg (fun θ => θ (Tb.ι g)) (Tb.noBall_flow_cubeIdx w)).trans (Tb.cube_old w g)
    · exact congrArg (fun θ => θ (Tb.ι g)) (Tb.noBall_flow_ballIdx j)
  dom_map i := Tb.dom_old i z
  radius_eq := Tb.radius_old
  boundary_map := Tb.boundary z

/-- A check of the definition: the chain of `A` sits in the chain of `C` along the old indices. -/
example (z : C.X) (i : Fin A.chainLength) : (Tb.witnessMap z).eC i = oldIdx Tb.hlen i := rfl

/-- **The ball of amount `1` keeps divisibility by a boundary monomial**: `Δ^(e)(n u) = n g` for a germ `g`. The ball is integral by `locA`, and maps the generator `a` of the boundary into `a 𝒪` by `ball_boundary`, so it maps `n 𝒪` into itself since `a ∈ √(n)`. -/
theorem exists_iterCoeff_baseBall (z : C.X) {a n : A.X.presheaf.stalk (Tb.base z)}
    (ha : stalkIdeal A.boundary (Tb.base z) = Ideal.span {a})
    (hn : A.IsBoundaryMonomialAt (Tb.base z) n) (e : Fin Tb.r → ℕ)
    (u : A.X.presheaf.stalk (Tb.base z)) : ∃ g : A.X.presheaf.stalk (Tb.base z),
      algebraMap _ A.X.functionField (n * g) =
        iterCoeff Tb.baseBall e (algebraMap _ A.X.functionField (n * u)) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have := A.isIntegrallyClosed (Tb.base z)
  have ha0 := ne_zero_of_stalkIdeal_boundary_eq ha
  have hrad := hn.mem_radical ha
  obtain ⟨y, hy, hloc⟩ := Tb.locA z
  have hθy : ∀ j i, Tb.baseBall j (algebraMap _ A.X.functionField (y i)) ∈
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk (Tb.base z)) A.X.functionField)).range := by
    intro j i
    rw [hy i]
    by_cases hij : i = j
    · subst hij
      rw [baseBall, pBasisBall_coord_self, ← hy i]
      cases Tb.isLog i
      · exact ⟨PowerSeries.C (y i) + PowerSeries.C 1 * PowerSeries.X, by simp⟩
      · exact ⟨PowerSeries.C (y i) * (1 + PowerSeries.C 1 * PowerSeries.X), by simp⟩
    · rw [baseBall, pBasisBall_coord_of_ne _ _ _ hij, ← hy i]
      exact ⟨PowerSeries.C (y i), by simp⟩
  have hΘ : ∀ j (r : A.X.presheaf.stalk (Tb.base z)),
      CoeffsIn (⊤ : Ideal _) (Tb.baseBall j (algebraMap _ A.X.functionField r)) := fun j r m => by
    obtain ⟨g, hg⟩ := coeff_mem_range_of_frobenius (algebraMap _ A.X.functionField) y hloc
      (constantCoeff_pBasisBall Tb.hxA 1 (Tb.isLog j) j) (hθy j) r m
    exact ⟨g, Submodule.mem_top, hg⟩
  obtain ⟨y', hy', e'⟩ := iterCoeff_induction (P := fun _ h =>
      ∃ y ∈ Ideal.span {n}, algebraMap _ A.X.functionField y = h) Tb.baseBall (fun _ => 0)
    (fun j _ _ ⟨y, hy, hyh⟩ m => by
      rw [← hyh]
      exact coeffsIn_span_of_forall_mem_radical (Tb.baseBall j)
        (constantCoeff_pBasisBall _ _ _ _) (hΘ j) ha0 (Tb.ball_boundary z j a ha)
        (fun μ hμ => by rw [Set.mem_singleton_iff.1 hμ]; exact hrad) hy m)
    e _ 0 ⟨n * u, Ideal.mul_mem_right u _ (Ideal.mem_span_singleton_self n), rfl⟩
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hy'
  exact ⟨g, by rw [mul_comm]; exact e'⟩

end BallTube

end LinkFrame

end Singularity
