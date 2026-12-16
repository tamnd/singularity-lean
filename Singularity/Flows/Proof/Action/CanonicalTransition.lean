/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ActionCore
import Singularity.Flows.Proof.Action.CanonicalAction
import Singularity.Flows.Proof.Action.FlowOfGen
import Singularity.Flows.Proof.Action.GaussTwist
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Level.Isometric.TaylorBasis
import Singularity.Flows.Proof.Wound.SeriesPBasis

/-!
# The residue transition of the canonical lift

This file is the glue step of item F41 of the plan for Statement F (issue #1434). Let `F` be an
orthonormal flag frame of a tangent setting `T` that is not wound, on a curve setting `S` built
on `T`. The canonical lift `D` of `F` (`Singularity.Arc.canonicalLift`) and the canonical scale
`λ` of `F` (`Singularity.Hull.OrthonormalFlagFrame.canonicalScale`) satisfy the residue
transition at every generic frame setting of `S`, so the action core at frame settings holds.

## Main definitions

* `Singularity.Hull.OrthonormalFlagFrame.residueCoeff`: the matrix of the coefficients of `t ^ m`
  of the canonical curve, moved to the residue field of `P`.

## Main results

* `Singularity.Hull.TangentSetting.res_sum_canonicalLift_flagVec`: the residues of the partial
  sums of the canonical lift on the flag vectors.
* `Singularity.Arc.GenericFrameSetting.residueCoeff_twist`: the twist of the residue coefficients
  of the canonical curve by an isometry fixing `η(K)`.
* `Singularity.Arc.GenericFrameSetting.residueTransitionAt_canonicalLift`: the residue transition
  for the canonical lift and the canonical scale.
* `Singularity.Arc.actionCoreAtFrameSettings`: the action core at frame settings.

## Proof

Write `y` for the flag vectors, `ȳ` for their residues, `Γ_m` for the residue coefficient
matrices and `Γ(u) = ∑_m u^m Γ_m`. By the residue formula of the canonical lift, the residue of
`∑_{m < M} D_m(y_a) s^m` is `(Γ(s̄) ȳ)_a` for large `M`, so a point `x` with the flow value `t`
has `x̄(y) = Γ(t̄) ȳ`. Let `h` be an isometry fixing `η(K)` and `x'` the transport of `x`. With
`Θ = h(A) A⁻¹`, residue rigidity gives `x̄'(y) = Θ̄⁻¹ h̄(x̄(y))` and `h̄(ȳ) = Θ̄ ȳ`. The twist of the
canonical curve, applied over the fraction field of the power series to the reduced twist matrix
of `exists_gaussResidue` and pulled back to constant terms, gives `Γ_m^{h̄} Θ̄ = r^m Θ̄ Γ_m` with
`r` the residue of `h(λ) / λ`. Hence `x̄'(y) = Γ(r h̄(t̄)) ȳ = Γ(s̄) ȳ` with `s = h(λ t) / λ`, which
is the flow value `s` on the flag vectors. These generate the ring, so the flow has the value
`s` at `x'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal
open scoped Matrix

noncomputable section

universe u

namespace Singularity

open Polydisc Hull

namespace Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] [Fact p.Prime] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

namespace OrthonormalFlagFrame

/-- The matrix of the coefficients of `t ^ m` of the canonical curve of a frame that is not wound,
moved from the residue field of `K'` to the residue field of `P`. -/
def residueCoeff (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) (m : ℕ) :
    Matrix (Fin F.M) (Fin F.M) (LargeField.ResidueField w) :=
  (F.canonicalCurve hF).map fun f =>
    LargeField.resMap T.K'.subtype (LargeField.valuation_subtype_apply w T.K') (f.coeff m)

/-- The residue coefficients vanish beyond the degrees of the entries of the canonical curve. -/
theorem exists_residueCoeff_eq_zero (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    ∃ N, ∀ m, N ≤ m → F.residueCoeff hF m = 0 := by
  classical
  refine ⟨Finset.univ.sup (fun q : Fin F.M × Fin F.M => (F.canonicalCurve hF q.1 q.2).natDegree)
    + 1, fun m hm => ?_⟩
  ext a l
  simp only [residueCoeff, Matrix.map_apply, Matrix.zero_apply]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt, map_zero]
  exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup
    (f := fun q : Fin F.M × Fin F.M => (F.canonicalCurve hF q.1 q.2).natDegree)
    (Finset.mem_univ (a, l)))) hm

/-- The residue coefficients of `t ^ 0` form the identity matrix. -/
theorem residueCoeff_zero (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    F.residueCoeff hF 0 = 1 := by
  have hc : Wound.coeffMatrix (F.canonicalCurve hF) 0 = 1 :=
    (Wound.isCanonicalCurve_canonicalCurve p F.boundedTotalDegree_reducedRelations hF).constantCoeff
  have e : F.residueCoeff hF 0 = (Wound.coeffMatrix (F.canonicalCurve hF) 0).map
      (LargeField.resMap T.K'.subtype (LargeField.valuation_subtype_apply w T.K')) := by
    ext; rfl
  rw [e, hc]
  exact Matrix.map_one _ (map_zero _) (map_one _)

end OrthonormalFlagFrame

namespace TangentSetting

/-- **The residues of the partial sums of the canonical lift** on the flag vectors: for `|s| ≤ 1`
the residue of `∑_{m < M} D_m(y_a) s^m` is `∑_{m < M} s̄^m (Γ_m ȳ)_a`. -/
theorem res_sum_canonicalLift_flagVec (T : TangentSetting p w η n n' j)
    (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) {s : P} (hs : w s ≤ 1) (a : Fin F.M)
    (M : ℕ) :
    LargeField.res w (∑ m ∈ Finset.range M,
        (T.canonicalLift F hF m ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩ :
          P) * s ^ m) =
      ∑ m ∈ Finset.range M, LargeField.res w s ^ m *
        (F.residueCoeff hF m *ᵥ fun l => LargeField.res w (flagVec F.A η F.h l)) a := by
  classical
  have hga := T.isLiftOfGaAction_canonicalLift F hF
  have hy1 : ∀ l, w (flagVec F.A η F.h l) ≤ 1 := F.valuation_le_one
  have hD1 : ∀ m, w (T.canonicalLift F hF m
      ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩ : P) ≤ 1 := fun m =>
    (hga.le m _ (hy1 a)).1
  have hsm : ∀ m : ℕ, w (s ^ m) ≤ 1 := fun m => by
    rw [map_pow]; exact pow_le_one₀ zero_le hs
  have hterm : ∀ m, w ((T.canonicalLift F hF m
      ⟨flagVec F.A η F.h a, T.flagVec_mem_adjoinClosureSubring F a⟩ : P) * s ^ m) ≤ 1 :=
    fun m => by rw [map_mul]; exact mul_le_one' (hD1 m) (hsm m)
  rw [LargeField.res_sum _ fun m _ => hterm m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LargeField.res_mul (hD1 m) (hsm m), LargeField.res_pow hs, mul_comm (LargeField.res w _)]
  congr 1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hga.zero, F.residueCoeff_zero hF, Matrix.one_mulVec]
  choose c hc using fun l => IsLocalRing.residue_surjective ((F.canonicalCurve hF a l).coeff m)
  have hc1 : ∀ l, w ((c l : T.K') : P) ≤ 1 := fun l =>
    (Valuation.mem_valuationSubring_iff _ _).1 (c l).2
  have hcl : ∀ l, w (((c l : T.K') : P) * flagVec F.A η F.h l) ≤ 1 := fun l => by
    rw [map_mul]; exact mul_le_one' (hc1 l) (hy1 l)
  have hcres : ∀ l, LargeField.resMap T.K'.subtype (LargeField.valuation_subtype_apply w T.K')
      ((F.canonicalCurve hF a l).coeff m) = LargeField.res w ((c l : T.K') : P) := fun l => by
    rw [← hc l, ← LargeField.res_coe (c l)]
    exact LargeField.resMap_res _ _ _
  rw [(LargeField.res_eq_res_iff (hD1 m) (Valuation.map_sum_le _ fun l _ => hcl l)).2
    (T.canonicalLift_flagVec F hF hm a c hc), LargeField.res_sum _ fun l _ => hcl l]
  simp only [Matrix.mulVec, dotProduct, OrthonormalFlagFrame.residueCoeff, Matrix.map_apply]
  exact Finset.sum_congr rfl fun l _ => by rw [LargeField.res_mul (hc1 l) (hy1 l), hcres l]

end TangentSetting

end Hull

namespace Arc

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)
  {n n' : ℕ} {T : Hull.TangentSetting p S.w S.η n n' S.j} (hK' : T.K' = S.K')
  (F : Hull.OrthonormalFlagFrame T)

include G hK' in
/-- **The twist of the residue coefficients.** Let `h` be an isometry of `P` fixing `η(K)` and
`Θ̄` the residue of `h(A) A⁻¹` for the matrix `A` of `F`. Then `Γ_m^{h̄} Θ̄ = r^m Θ̄ Γ_m` for the
residue coefficients `Γ_m` of the canonical curve, with `r` the residue of `h(λ) / λ` for the
canonical scale `λ`. -/
theorem residueCoeff_twist (hP₀ : T.P₀ ≤ S.P₀) (hu : ∀ i, (T.u i : S.P) = S.u i)
    (hF : ¬ F.IsWound) {h : S.P ≃ₐ[k] S.P} (hh : IsIsometryFixing S.w (Set.range S.η) h)
    (m : ℕ) :
    (F.residueCoeff hF m).map (LargeField.resMap (h : S.P →+* S.P) hh.1) *
        (F.A.map h * F.A⁻¹).map (LargeField.res S.w) =
      LargeField.res S.w (h (F.canonicalScale hF) / F.canonicalScale hF) ^ m •
        ((F.A.map h * F.A⁻¹).map (LargeField.res S.w) * F.residueCoeff hF m) := by
  classical
  obtain ⟨τ, σ, hτσ⟩ := G.induced h hh
  obtain ⟨T₁, σR, Θ, hT₁, hT₁u, hσR, hlow, hdg, hcc, hcar⟩ :=
    G.exists_gaussResidue hK' F hP₀ hh hτσ
  have : IsDomain (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) :=
    NoZeroDivisors.to_isDomain _
  have : CharP (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) p :=
    charP_of_injective_ringHom C_injective p
  have : PerfectRing (LargeField.ResidueField S.w) p := S.perfectRing_residueField
  have : CharP (FractionRing (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))) p :=
    charP_of_injective_algebraMap
      (IsFractionRing.injective (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) (FractionRing (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)))) p
  set ιE : MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w) →+*
      FractionRing (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) :=
    algebraMap _ _ with hιE_def
  have hιE : Function.Injective ιE :=
    IsFractionRing.injective (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)) (FractionRing (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w)))
  have : CharP T.K' p := RingHom.charP T.K'.subtype Subtype.val_injective p
  have hū := T.isOrthonormalPBasis_u.isAbsolutePBasis_residue (p := p)
  have hγ := F.isCanonicalCurve_canonicalCurve hF hū
  -- The predicate of the twist holds at `ιE ∘ T₁`: the images of the `ū_i` are the `p`-basis
  -- `c_i + X_i` of the fraction field.
  have hfam : ((ιE.comp T₁) ∘ fun i => IsLocalRing.residue (S.w.comap T.K'.subtype).valuationSubring
      ⟨T.u i, (T.isOrthonormalPBasis_u.2 i).le⟩) =
      fun i => ιE (C (LargeField.res S.w (S.u i)) + X i) := by
    funext i
    have e : (⟨S.u i, by rw [hK']; exact (S.u i).2⟩ : T.K') = T.u i := Subtype.ext (hu i).symm
    have hi := hT₁u i
    rw [e, LargeField.res_of_le_one (T.isOrthonormalPBasis_u.2 i).le] at hi
    simp only [Function.comp_apply, RingHom.comp_apply, hi]
  have h₁ : ∃ _ : ExpChar (FractionRing (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))) p,
      IsAbsolutePBasis p ((ιE.comp T₁) ∘ fun i =>
      IsLocalRing.residue (S.w.comap T.K'.subtype).valuationSubring
        ⟨T.u i, (T.isOrthonormalPBasis_u.2 i).le⟩) :=
    ⟨ExpChar.prime Fact.out, by
      rw [hfam]; exact isAbsolutePBasis_C_add_X fun i => LargeField.res S.w (S.u i)⟩
  -- The reduced twist matrix over the fraction field.
  have hunit : ∀ a, S.w (h (F.A a a) / F.A a a) = 1 := fun a => by
    rw [map_div₀, hh.1, div_self (S.w.ne_zero_iff.2 (F.diag_ne_zero a))]
  have hlowE : (Θ.map ιE).IsLowerTriangular := fun a b hab => by
    rw [Matrix.map_apply, hlow hab, map_zero]
  have hdE : ∀ a, Θ.map ιE a a ≠ 0 := fun a h0 => by
    have e : ιE (C (LargeField.res S.w (h (F.A a a) / F.A a a))) = ιE (C 0) := by
      rw [map_zero, map_zero, ← hdg a]; exact h0
    exact (LargeField.res_ne_zero_iff (hunit a).le).2 (hunit a) (C_injective (hιE e))
  -- The ratio of the pivot entries.
  have hresdiv : ∀ x y : S.P, S.w x = 1 → S.w y = 1 →
      LargeField.res S.w (x / y) = LargeField.res S.w x / LargeField.res S.w y := by
    intro x y hx hy
    have hy0 : y ≠ 0 := S.w.ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
    have hxy : S.w (x / y) = 1 := by rw [map_div₀, hx, hy, div_one]
    rw [eq_div_iff ((LargeField.res_ne_zero_iff hy.le).2 hy), ← LargeField.res_mul hxy.le hy.le,
      div_mul_cancel₀ x hy0]
  have hr : LargeField.res S.w (h (F.canonicalScale hF) / F.canonicalScale hF) =
      LargeField.res S.w (h (F.A (F.canonicalPivot hF).2 (F.canonicalPivot hF).2) /
          F.A (F.canonicalPivot hF).2 (F.canonicalPivot hF).2) /
        LargeField.res S.w (h (F.A (F.canonicalPivot hF).1 (F.canonicalPivot hF).1) /
          F.A (F.canonicalPivot hF).1 (F.canonicalPivot hF).1) := by
    rw [← hresdiv _ _ (hunit _) (hunit _)]
    congr 1
    rw [Hull.OrthonormalFlagFrame.canonicalScale, map_div₀, div_div_div_comm]
  have hratio : Θ.map ιE (F.canonicalPivot hF).2 (F.canonicalPivot hF).2 /
      Θ.map ιE (F.canonicalPivot hF).1 (F.canonicalPivot hF).1 =
      ιE (C (LargeField.res S.w (h (F.canonicalScale hF) / F.canonicalScale hF))) := by
    rw [Matrix.map_apply, Matrix.map_apply, hdg, hdg, hr]
    exact (map_div₀ (ιE.comp C) _ _).symm
  have htw := hγ.twist_coeff h₁ hlowE hdE (hcar.map ιE) m
  rw [hratio] at htw
  ext a c
  have e := congrFun (congrFun htw a) c
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply] at e
  have e' : ιE (∑ b, σR (T₁ ((F.canonicalCurve hF a b).coeff m)) * Θ b c) =
      ιE (C (LargeField.res S.w (h (F.canonicalScale hF) / F.canonicalScale hF)) ^ m *
        ∑ b, Θ a b * T₁ ((F.canonicalCurve hF b c).coeff m)) := by
    simpa only [map_sum, map_mul, map_pow, Matrix.map_apply, smul_eq_mul, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using e
  have e2 := congrArg constantCoeff (hιE e')
  simp only [map_sum, map_mul, map_pow, hσR, hT₁, hcc, constantCoeff_C] at e2
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply, smul_eq_mul, Hull.OrthonormalFlagFrame.residueCoeff]
  exact e2

include hK' in
/-- **The residue transition of the canonical lift.** On a curve setting `S` built on a tangent
setting `T`, the canonical lift and the canonical scale of a frame of `T` that is not wound satisfy
the residue transition at every generic frame setting of `S`. -/
theorem residueTransitionAt_canonicalLift (hA : (S.A : Set S.P) = T.adjoinClosure)
    (hu : ∀ i, (T.u i : S.P) = S.u i) (hP₀ : T.P₀ ≤ S.P₀) (hF : ¬ F.IsWound) :
    G.ResidueTransitionAt (canonicalLift S T hA F hF) (F.canonicalScale hF) := by
  classical
  intro h hh
  obtain ⟨τ, σ, hτσ⟩ := G.induced h hh
  refine ⟨τ, σ, hτσ, fun x x' t ht hx hx' hflow htr => ?_⟩
  set D := canonicalLift S T hA F hF with hD
  have hga : IsLiftOfGaAction S.w S.K' S.A D := isLiftOfGaAction_canonicalLift S T hK' hA F hF
  set lam := F.canonicalScale hF with hlam
  have hlam0 : lam ≠ 0 := F.canonicalScale_ne_zero hF
  set s := h (lam * t) / lam with hs_def
  have hs : S.w s ≤ 1 := by
    rw [hs_def, map_div₀, hh.1, map_mul, mul_comm, mul_div_assoc,
      div_self (S.w.ne_zero_iff.2 hlam0), mul_one]
    exact ht
  have haff : IsAffinoidPresentation S.w S.K' S.A (flagVec F.A S.η F.h) := by
    have := T.isAffinoidPresentation_flagVec F
    rwa [hK', ← S.eq_adjoinClosureSubring hA] at this
  let y : Fin F.M → S.A := fun a => ⟨flagVec F.A S.η F.h a, (haff.1 a).1⟩
  have hy1 : ∀ a, S.w (y a : S.P) ≤ 1 := F.valuation_le_one
  set ybar : Fin F.M → LargeField.ResidueField S.w := fun l =>
    LargeField.res S.w (flagVec F.A S.η F.h l) with hybar
  -- The residues of the partial sums of `D` at the flag vectors.
  have hsum : ∀ {s' : S.P}, S.w s' ≤ 1 → ∀ a M,
      LargeField.res S.w (∑ m ∈ Finset.range M, (D m (y a) : S.P) * s' ^ m) =
        ∑ m ∈ Finset.range M, LargeField.res S.w s' ^ m * (F.residueCoeff hF m *ᵥ ybar) a :=
    fun hs' a M => T.res_sum_canonicalLift_flagVec F hF hs' a M
  have hsumle : ∀ {s' : S.P}, S.w s' ≤ 1 → ∀ a M,
      S.w (∑ m ∈ Finset.range M, (D m (y a) : S.P) * s' ^ m) ≤ 1 := fun hs' a M =>
    Valuation.map_sum_le _ fun m _ => by
      rw [map_mul, map_pow]
      exact mul_le_one' (hga.le m (y a) (hy1 a)).1 (pow_le_one₀ zero_le hs')
  obtain ⟨N, hN⟩ := F.exists_residueCoeff_eq_zero hF
  set Γ : LargeField.ResidueField S.w → Matrix (Fin F.M) (Fin F.M) (LargeField.ResidueField S.w) :=
    fun u => ∑ m ∈ Finset.range N, u ^ m • F.residueCoeff hF m with hΓ
  have htrunc : ∀ (u : LargeField.ResidueField S.w) M, N ≤ M → ∀ a,
      ∑ m ∈ Finset.range M, u ^ m * (F.residueCoeff hF m *ᵥ ybar) a = (Γ u *ᵥ ybar) a := by
    intro u M hM a
    have hz : ∑ m ∈ Finset.Ico N M, u ^ m * (F.residueCoeff hF m *ᵥ ybar) a = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [hN m (Finset.mem_Ico.1 hm).1, Matrix.zero_mulVec, Pi.zero_apply, mul_zero]
    rw [← Finset.sum_range_add_sum_Ico _ hM, hz, add_zero]
    simp only [hΓ, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  -- The residues of `x` at the flag vectors.
  have hX : ∀ b, LargeField.res S.w (x (y b)) = (Γ (LargeField.res S.w t) *ᵥ ybar) b := by
    intro b
    obtain ⟨M₀, hM₀⟩ := hflow (y b) (hy1 b)
    have hxle : S.w (x (y b)) ≤ 1 := (hx.1 (y b)).trans (hy1 b)
    rw [(LargeField.res_eq_res_iff hxle (hsumle ht b _)).2 (hM₀ (max M₀ N) (le_max_left _ _)),
      hsum ht b, htrunc _ _ (le_max_right _ _)]
  -- Residue rigidity.
  obtain ⟨hint, happ⟩ := G.residueRigidity h hh τ σ x x' hx hx' htr F.M F.A F.h
    (fun a l => hK' ▸ F.A_mem a l) (fun a => hP₀ (F.diag_mem a)) F.diag_ne_zero F.lower y
    (fun a => rfl) hy1 (fun c hc a => F.orthonormal c (fun b => hK' ▸ hc b) a)
  set hbar := LargeField.resMap (h : S.P →+* S.P) hh.1 with hhbar
  have hbar_res : ∀ z, hbar (LargeField.res S.w z) = LargeField.res S.w (h z) := fun _ =>
    LargeField.resMap_res _ _ _
  set Θb := (F.A.map h * F.A⁻¹).map (LargeField.res S.w) with hΘb
  set Bb := (F.A * (F.A.map h)⁻¹).map (LargeField.res S.w) with hBb
  have hAlow : F.A.IsLowerTriangular := fun a l hal =>
    F.lower a l (OrderDual.toDual_lt_toDual.1 hal)
  have hdetA : F.A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ hAlow]
    exact Finset.prod_ne_zero_iff.2 fun a _ => F.diag_ne_zero a
  -- `h̄(ȳ) = Θ̄ ȳ`, since `h` fixes `η(K)`.
  have hhy : ∀ l, hbar (ybar l) = (Θb *ᵥ ybar) l := fun l => by
    have e : h (flagVec F.A S.η F.h l) =
        ∑ b, (F.A.map h * F.A⁻¹) l b * flagVec F.A S.η F.h b :=
      map_flagVec (h : S.P →+* S.P) hdetA (fun l => hh.2 _ ⟨F.h l, rfl⟩) l
    have hterm : ∀ b, S.w ((F.A.map h * F.A⁻¹) l b * flagVec F.A S.η F.h b) ≤ 1 := fun b => by
      rw [map_mul]; exact mul_le_one' (hint l b).1 (hy1 b)
    calc hbar (ybar l) = LargeField.res S.w (h (flagVec F.A S.η F.h l)) :=
          LargeField.resMap_res _ _ _
      _ = (Θb *ᵥ ybar) l := by
          rw [e, LargeField.res_sum _ fun b _ => hterm b]
          show _ = ∑ b, Θb l b * ybar b
          exact Finset.sum_congr rfl fun b _ => LargeField.res_mul (hint l b).1 (hy1 b)
  -- `B̄ Θ̄ = 1`.
  have hBΘ : Bb * Θb = 1 := by
    have hdeth : (F.A.map h).det ≠ 0 := by
      have e : (F.A.map h).det = h F.A.det := ((h : S.P →+* S.P).map_det F.A).symm
      rw [e]
      exact fun h0 => hdetA (h.injective (by rw [h0, map_zero]))
    have hprod : F.A * (F.A.map h)⁻¹ * (F.A.map h * F.A⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F.A.map h)⁻¹,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdeth), Matrix.one_mul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetA)]
    ext a c
    have hterm : ∀ b, S.w ((F.A * (F.A.map h)⁻¹) a b * (F.A.map h * F.A⁻¹) b c) ≤ 1 :=
      fun b => by rw [map_mul]; exact mul_le_one' (hint a b).2 (hint b c).1
    calc (Bb * Θb) a c = LargeField.res S.w
          (((F.A * (F.A.map h)⁻¹) * (F.A.map h * F.A⁻¹)) a c) := by
          rw [Matrix.mul_apply, Matrix.mul_apply, LargeField.res_sum _ fun b _ => hterm b]
          exact Finset.sum_congr rfl fun b _ =>
            (LargeField.res_mul (hint a b).2 (hint b c).1).symm
      _ = (1 : Matrix (Fin F.M) (Fin F.M) (LargeField.ResidueField S.w)) a c := by
          rw [hprod, Matrix.one_apply, Matrix.one_apply]
          split_ifs <;> simp
  -- The twist of `Γ`.
  set r := LargeField.res S.w (h lam / lam) with hr
  set Γh : LargeField.ResidueField S.w → Matrix (Fin F.M) (Fin F.M) (LargeField.ResidueField S.w) :=
    fun u => ∑ m ∈ Finset.range N, u ^ m • (F.residueCoeff hF m).map hbar with hΓh
  have hmapΓ : ∀ u, (Γ u).map hbar = Γh (hbar u) := fun u => by
    ext a l
    simp only [hΓ, hΓh, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      map_sum, map_mul, map_pow]
  have hΓtw : ∀ u, Γh u * Θb = Θb * Γ (r * u) := fun u => by
    calc Γh u * Θb = ∑ m ∈ Finset.range N, u ^ m • ((F.residueCoeff hF m).map hbar * Θb) := by
          show (∑ m ∈ Finset.range N, u ^ m • (F.residueCoeff hF m).map hbar) * Θb = _
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => Matrix.smul_mul _ _ _
      _ = ∑ m ∈ Finset.range N, (r * u) ^ m • (Θb * F.residueCoeff hF m) :=
          Finset.sum_congr rfl fun m _ => by
            rw [show (F.residueCoeff hF m).map hbar * Θb = r ^ m • (Θb * F.residueCoeff hF m) from
              G.residueCoeff_twist hK' F hP₀ hu hF hh m, smul_smul, mul_pow, mul_comm (u ^ m)]
      _ = Θb * Γ (r * u) := by
          show _ = Θb * ∑ m ∈ Finset.range N, (r * u) ^ m • F.residueCoeff hF m
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => (Matrix.mul_smul _ _ _).symm
  have hrs : r * hbar (LargeField.res S.w t) = LargeField.res S.w s := by
    have hunit : S.w (h lam / lam) = 1 := by
      rw [map_div₀, hh.1, div_self (S.w.ne_zero_iff.2 hlam0)]
    have hht : S.w (h t) ≤ 1 := by rw [hh.1]; exact ht
    rw [hr, hbar_res, ← LargeField.res_mul hunit.le hht, hs_def, map_mul, div_mul_eq_mul_div]
  -- The residues of `x'` at the flag vectors.
  have hX' : ∀ a, LargeField.res S.w (x' (y a)) = (Γ (LargeField.res S.w s) *ᵥ ybar) a := by
    intro a
    have hhx : ∀ b, S.w (h (x (y b))) ≤ 1 := fun b => by
      rw [hh.1]; exact (hx.1 (y b)).trans (hy1 b)
    have hterm : ∀ b, S.w ((F.A * (F.A.map h)⁻¹) a b * h (x (y b))) ≤ 1 := fun b => by
      rw [map_mul]; exact mul_le_one' (hint a b).2 (hhx b)
    have hx'le : S.w (x' (y a)) ≤ 1 := (hx'.1 (y a)).trans (hy1 a)
    rw [(LargeField.res_eq_res_iff hx'le (Valuation.map_sum_le _ fun b _ => hterm b)).2 (happ a),
      LargeField.res_sum _ fun b _ => hterm b]
    have hvec : (fun b => hbar (LargeField.res S.w (x (y b)))) =
        (Γh (hbar (LargeField.res S.w t)) * Θb) *ᵥ ybar := funext fun b => by
      rw [hX b, RingHom.map_mulVec, ← Matrix.mulVec_mulVec, hmapΓ,
        show hbar ∘ ybar = Θb *ᵥ ybar from funext hhy]
    have e : ∑ b, LargeField.res S.w ((F.A * (F.A.map h)⁻¹) a b * h (x (y b))) =
        (Bb *ᵥ fun b => hbar (LargeField.res S.w (x (y b)))) a := by
      simp only [Matrix.mulVec, dotProduct, hBb, Matrix.map_apply]
      exact Finset.sum_congr rfl fun b _ => by
        rw [LargeField.res_mul (hint a b).2 (hhx b)]
        exact congrArg (LargeField.res S.w ((F.A * (F.A.map h)⁻¹) a b) * ·) (hbar_res _).symm
    rw [e, hvec, Matrix.mulVec_mulVec, hΓtw, ← Matrix.mul_assoc, hBΘ, Matrix.one_mul, hrs]
  -- The flow value at the flag vectors, and on the whole ring.
  refine hasResidueFlowAt_of_gen haff hga hs hx' fun a => ?_
  refine (⟨N, fun M hM => ?_⟩ : ∃ M₀, ∀ M, M₀ ≤ M →
    S.w (x' (y a) - partialSum (flowSeries D (y a)) s M) < 1)
  have hps : partialSum (flowSeries D (y a)) s M =
      ∑ m ∈ Finset.range M, (D m (y a) : S.P) * s ^ m := by
    simp only [partialSum, coeff_flowSeries]
  have hx'le : S.w (x' (y a)) ≤ 1 := (hx'.1 (y a)).trans (hy1 a)
  rw [hps, ← LargeField.res_eq_res_iff hx'le (hsumle hs a M), hsum hs a M, htrunc _ M hM, hX' a]

end GenericFrameSetting

/-- **The action core at frame settings.** The canonical lift and the canonical scale of an
orthonormal flag frame that is not wound satisfy the residue transition at the generic frame
setting of the tangent setting. -/
theorem actionCoreAtFrameSettings {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [Algebra k K] {v : Valuation K ℝ≥0} : ActionCoreAtFrameSettings k p v := by
  intro S n n' T hK' hA hu hT hP₀ F hF
  exact ⟨canonicalLift S T hA F hF, F.canonicalScale hF,
    isLiftOfGaAction_canonicalLift S T hK' hA F hF, hP₀ (F.canonicalScale_mem hF),
    F.canonicalScale_ne_zero hF,
    (GenericFrameSetting.ofTangentSetting S T hK' hA hu hT).residueTransitionAt_canonicalLift
      hK' F hA hu hP₀ hF⟩

end Arc

end Singularity
