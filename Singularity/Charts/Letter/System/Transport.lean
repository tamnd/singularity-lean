/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Defs

/-!
# The isometric automorphisms over `k` in ring form

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-1, part 1: the isometric
`k`-automorphisms of `HahnSeries ℝ κ = κ((t^ℝ))` of `Singularity/Charts/Letter/Defs.lean`,
compared with the isometries over `k` of `Singularity/Charts/Proof/MoveOverK.lean`.

An isometric `k`-automorphism `g` of `HahnSeries ℝ κ` maps the constant `c ∈ k` to itself, so its
residue map fixes `k`: `g` is an isometry over `k`, and its residue map is a `k`-automorphism of
`κ`, which on the closed unit ball sends the residue of `z` to the residue of `g z`. Conversely,
an isometry that carries a point over `k` to a point over `k` fixes the image of `k`, so it is a
`k`-automorphism.

## Main definitions

* `isometricAut.toKIso`, `isometricAut.res`: an isometric `k`-automorphism as an isometry over
  `k`, and its residue map.
* `isometricAut.ofIso`, `isometricAut.ofSmulEq`: an isometry that fixes `k`, or that carries a
  point over `k` to a point over `k`, as an isometric `k`-automorphism.

## Main results

* `isometricAut.res_residue`: the residue map commutes with residues on the closed unit ball.
* `smulPt_ofSmulEq`: the automorphism carries the first point to the second.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### The residue map of an isometric `k`-automorphism -/

theorem isometricAut.toIso_apply (g : isometricAut k κ) (x : HahnSeries ℝ κ) :
    ((isometricAut.toIso g : isometryGroup (κ := κ)) : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) x =
      (g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) x :=
  rfl

theorem isometricAut.toIso_mem_kIso (g : isometricAut k κ) : isometricAut.toIso g ∈ kIso k κ :=
  mem_kIso.2 fun c => by
    change residue ((g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (HahnSeries.C (algebraMap k κ c))) = _
    rw [← HahnSeries.algebraMap_apply, AlgEquiv.commutes, HahnSeries.algebraMap_apply]
    exact Monomialization.residue_C _

/-- An isometric `k`-automorphism of `HahnSeries ℝ κ` as an isometry over `k`. -/
def isometricAut.toKIso : isometricAut k κ →* kIso k κ :=
  isometricAut.toIso.codRestrict _ isometricAut.toIso_mem_kIso

/-- The residue map of an isometric `k`-automorphism of `HahnSeries ℝ κ`, a `k`-automorphism of
`κ`. -/
def isometricAut.res : isometricAut k κ →* (κ ≃ₐ[k] κ) :=
  kRes.comp isometricAut.toKIso

theorem isometricAut.res_apply (g : isometricAut k κ) (c : κ) :
    isometricAut.res g c = residue ((g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (HahnSeries.C c)) :=
  rfl

/-- On the closed unit ball, the residue map sends the residue of `z` to the residue of `g z`. -/
theorem isometricAut.res_residue (g : isometricAut k κ) {z : HahnSeries ℝ κ} (hz : absVal z ≤ 1) :
    isometricAut.res g (residue z) = residue ((g : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) z) :=
  (residue_residueAut (isometricAut.toIso g) hz).symm

/-! ### Isometries that fix `k` -/

/-- An isometry of `HahnSeries ℝ κ` that fixes `k`, as an isometric `k`-automorphism. -/
def isometricAut.ofIso (g : isometryGroup (κ := κ))
    (hg : ∀ c : k, (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (HahnSeries ℝ κ) c) :
    isometricAut k κ :=
  ⟨AlgEquiv.ofRingEquiv hg, mem_isometricAut.2 fun x => mem_isometryGroup.1 g.2 x⟩

theorem isometricAut.ofIso_apply (g : isometryGroup (κ := κ))
    (hg : ∀ c : k, (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (HahnSeries ℝ κ) c)
    (x : HahnSeries ℝ κ) :
    ((isometricAut.ofIso g hg : isometricAut k κ) : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) x =
      (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) x :=
  rfl

theorem isometricAut.toIso_ofIso (g : isometryGroup (κ := κ))
    (hg : ∀ c : k, (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (HahnSeries ℝ κ) c) :
    isometricAut.toIso (isometricAut.ofIso g hg) = g :=
  Subtype.ext (RingEquiv.ext fun _ => rfl)

/-- An isometry that carries a point over `k` to a point over `k` fixes `k`. -/
theorem algebraMap_fix_of_smul_eq {g : isometryGroup (κ := κ)} {P Q : pointsOver K}
    (h : g • toIsoPoint P = toIsoPoint Q) (c : k) :
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (HahnSeries ℝ κ) c := by
  have e :
      (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (P.1 (algebraMap k K c)) = Q.1 (algebraMap k K c) :=
    congrArg (fun R : IsoPoint K => R.1 (algebraMap k K c)) h
  rwa [AlgHom.commutes, AlgHom.commutes] at e

/-- An isometry that carries a point over `k` to a point over `k`, as an isometric
`k`-automorphism. -/
def isometricAut.ofSmulEq {g : isometryGroup (κ := κ)} {P Q : pointsOver K}
    (h : g • toIsoPoint P = toIsoPoint Q) : isometricAut k κ :=
  isometricAut.ofIso g (algebraMap_fix_of_smul_eq h)

theorem isometricAut.toIso_ofSmulEq {g : isometryGroup (κ := κ)} {P Q : pointsOver K}
    (h : g • toIsoPoint P = toIsoPoint Q) : isometricAut.toIso (isometricAut.ofSmulEq h) = g :=
  isometricAut.toIso_ofIso g _

theorem smulPt_ofSmulEq {g : isometryGroup (κ := κ)} {P Q : pointsOver K}
    (h : g • toIsoPoint P = toIsoPoint Q) : smulPt (isometricAut.ofSmulEq h) P = Q :=
  Subtype.ext (AlgHom.ext fun f => congrArg (fun R : IsoPoint K => R.1 f) h)

end

end Singularity.Charts.Letter
