/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussRelations
import Singularity.Flows.Proof.Action.Rigidity
import Singularity.Flows.Proof.Wound.Levels

/-!
# The residue of the twist matrix carries the reduced relations

This file is part 4 of step C3a of item F41 of the plan for Statement F (issue #1434), step 4 of
Lemma RS. Let `F` be an orthonormal flag frame of a tangent setting whose field `K'` is the field
of a curve setting with a generic frame setting `G`, let `h` be an isometry of `P` fixing `η(K)`
with an induced pair `(τ, σ)`, and let `Θ = σ(h(T(A))) T(A)⁻¹` be the twist matrix of the matrix
`A` of `F` (`Singularity.Arc.GenericFrameSetting.twistMatrix`). Over power series in the base
variables with coefficients in the residue field `κ` of `P`, with `T₁` the residue of the Taylor
map of `K'` and `σR` the residue of the twist, the reduction `Θ̄` of `Θ` carries the image of the
reduced relations of `F` under `σR ∘ T₁` into the span of their image under `T₁`.

## Main results

* `Singularity.Wound.Carries.map`: carrying passes along a change of coefficients.
* `Singularity.Hull.OrthonormalFlagFrame.exists_lift_of_mem_reducedRelations`: a reduced relation
  has a lift of total degree at most the degree bound.
* `Singularity.Arc.GenericFrameSetting.exists_gaussResidue`: the residue maps `T₁` and `σR` and
  the reduced twist matrix `Θ̄`, lower triangular with constant diagonal `h(A_aa) / A_aa` and
  constant term `h(A) A⁻¹`, with `Θ̄` carrying the reduced relations from `σR ∘ T₁` to `T₁`.

## Proof

Let `Ḡ` be a reduced relation, with a lift `G` of degree at most `N` and `|G(y)| < 1` at the flag
vectors `y`. Map the coefficients of `G` by `x ↦ σ(h(T(x)))` and substitute `Θ`, to get `Q`. By
Lemma TW (`Singularity.Arc.GenericFrameSetting.twistMatrix_spec`) the entries of `Θ` have
integral coefficients and `Θ` multiplies the Taylor series of `y` into their twists, so
`∑_β base(Q_β) taylor(y^β)` is the twist `τ(h(taylor(G(y))))`, whose sup norm is that of
`taylor(G(y))`, at most `|G(y)| < 1`. Steps 1 to 3 of Lemma RS
(`Singularity.Arc.GenericFrameSetting.mem_spanMap_reducedRelations`) then put the reduction of
`Q`, which is `Θ̄` substituted into `σR(T₁(Ḡ))`, into the span of the image of the reduced
relations under `T₁`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

open Polydisc Hull

namespace Wound

variable {m : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluating a linear substitution evaluates at the substituted point. -/
theorem eval₂_linearSubst (f : R →+* S) (g : Fin m → S) (A : Matrix (Fin m) (Fin m) R)
    (Q : MvPolynomial (Fin m) R) :
    MvPolynomial.eval₂ f g (linearSubst A Q) =
      MvPolynomial.eval₂ f (fun a => ∑ l, f (A a l) * g l) Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp only [linearSubst_C, MvPolynomial.eval₂_C]
  | add p q hp hq => simp only [map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, MvPolynomial.eval₂_mul, hp, linearSubst_X, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]

/-- Carrying passes along a change of coefficients. -/
theorem Carries.map {κ : Type*} [CommRing κ] {T₁ T₂ : κ →+* R}
    {J : Set (MvPolynomial (Fin m) κ)} {A : Matrix (Fin m) (Fin m) R} (hA : Carries T₁ T₂ J A)
    (ψ : R →+* S) : Carries (ψ.comp T₁) (ψ.comp T₂) J (A.map ψ) :=
  carries_iff.2 fun G hG => by
    rw [← MvPolynomial.map_map, ← map_linearSubst]
    exact map_mem_spanMap T₁ ψ (hA _ (Submodule.subset_span ⟨G, hG, rfl⟩))

end Wound

namespace LargeField

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {ι : Type*}

/-- The reduction of a constant series is the constant series of the residue. -/
theorem gaussReduce_C (c : P) : gaussReduce w (C c : MvPowerSeries ι P) = C (res w c) := by
  classical
  ext u
  rw [coeff_gaussReduce, coeff_C, coeff_C]
  split_ifs
  · rfl
  · simp

end LargeField

namespace Hull.OrthonormalFlagFrame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

/-- **Lifts of reduced relations.** A reduced relation is the reduction of a polynomial `G` with
coefficients in the valuation ring of `K'`, of total degree at most the degree bound, with
`|G(x)| < 1`: dropping the terms of a lift outside the support of the reduced relation changes
its value by less than `1`. -/
theorem exists_lift_of_mem_reducedRelations {F : OrthonormalFlagFrame T}
    {Gb : MvPolynomial (Fin F.M) (LargeField.ResidueField (w.comap T.K'.subtype))}
    (hGb : Gb ∈ F.reducedRelations) :
    ∃ G : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring,
      G.totalDegree ≤ F.N ∧ w (F.evalVec G) < 1 ∧
        MvPolynomial.map (IsLocalRing.residue _) G = Gb := by
  classical
  obtain ⟨hdeg, G, hlt, rfl⟩ := hGb
  obtain ⟨B, hBdef⟩ : ∃ B : Finset (Fin F.M →₀ ℕ),
      B = (MvPolynomial.map (IsLocalRing.residue _) G).support := ⟨_, rfl⟩
  obtain ⟨G1, hc⟩ : ∃ G1 : MvPolynomial (Fin F.M) (w.comap T.K'.subtype).valuationSubring,
      ∀ β, G1.coeff β = if β ∈ B then G.coeff β else 0 :=
    ⟨∑ β ∈ B, MvPolynomial.monomial β (G.coeff β), fun β => by
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have hmap : MvPolynomial.map (IsLocalRing.residue _) G1 =
      MvPolynomial.map (IsLocalRing.residue _) G := by
    ext β
    rw [MvPolynomial.coeff_map, hc]
    split_ifs with hβ
    · rw [MvPolynomial.coeff_map]
    · rw [map_zero]
      rw [hBdef] at hβ
      exact (MvPolynomial.notMem_support_iff.1 hβ).symm
  have hsub : G1.support ⊆ (MvPolynomial.map (IsLocalRing.residue _) G).support := by
    rw [← hBdef]
    intro β hβ
    by_cases hB : β ∈ B
    · exact hB
    · rw [MvPolynomial.mem_support_iff, hc, if_neg hB] at hβ
      exact absurd rfl hβ
  have htd : G1.totalDegree ≤ (MvPolynomial.map (IsLocalRing.residue _) G).totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono hsub
  refine ⟨G1, htd.trans hdeg, ?_, hmap⟩
  have hprod : ∀ β : Fin F.M →₀ ℕ, w (∏ a, flagVec F.A η F.h a ^ β a) ≤ 1 := fun β => by
    rw [map_prod]
    exact Finset.prod_le_one fun a _ => by
      rw [map_pow]; exact pow_le_one₀ zero_le (F.valuation_le_one a)
  have hlt' : w (F.evalVec (G - G1)) < 1 := by
    rw [evalVec, MvPolynomial.eval₂_eq']
    refine Valuation.map_sum_lt _ one_ne_zero fun β _ => ?_
    have hres : IsLocalRing.residue _ ((G - G1).coeff β) = 0 := by
      have hβm := MvPolynomial.ext_iff.1 hmap β
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hβm
      rw [MvPolynomial.coeff_sub, map_sub, hβm, sub_self]
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hprod β)).trans_lt
      ((Valuation.mem_maximalIdeal_iff _ _).1 ((IsLocalRing.residue_eq_zero_iff _).1 hres))
  have heq : F.evalVec G1 = F.evalVec G - F.evalVec (G - G1) := by
    simp only [evalVec, MvPolynomial.eval₂_sub, sub_sub_cancel]
  rw [heq]
  exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt hlt')

end Hull.OrthonormalFlagFrame

namespace Arc

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)
  {n n' : ℕ} {T : Hull.TangentSetting p S.w S.η n n' S.j} (hK' : T.K' = S.K')
  (F : Hull.OrthonormalFlagFrame T)

/-- **Step 4 of Lemma RS: the residue of the twist matrix.** Let `h` be an isometry of `P` fixing
`η(K)` with an induced pair `(τ, σ)`, and let the diagonal of the matrix `A` of `F` lie in `P₀`.
Over power series in the base variables with coefficients in the residue field `κ` of `P`, there
are

* a ring map `T₁` from the residue field of `K'` with constant term the residue map, sending the
  residue of `u_i` to `ū_i + X_i` (the residue of the Taylor map of `K'`),
* a ring automorphism `σR` whose constant term moves by `h̄` (the residue of the twist),
* a lower triangular matrix `Θ̄` with constant diagonal `(h(A_aa) / A_aa)‾` and constant term the
  residue of `h(A) A⁻¹` (the reduction of the twist matrix),

such that `Θ̄` carries the image of the reduced relations of `F` under `σR ∘ T₁` into the span of
their image under `T₁`. -/
theorem exists_gaussResidue (hP₀ : T.P₀ ≤ S.P₀) {h : S.P ≃ₐ[k] S.P}
    (hh : IsIsometryFixing S.w (Set.range S.η) h) {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P}
    {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ) :
    ∃ (T₁ : LargeField.ResidueField (S.w.comap T.K'.subtype) →+*
        MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))
      (σR : MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w) ≃+*
        MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))
      (Θ : Matrix (Fin F.M) (Fin F.M) (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))),
      (∀ e, constantCoeff (T₁ e) =
        LargeField.resMap T.K'.subtype (LargeField.valuation_subtype_apply S.w T.K') e) ∧
      (∀ i, T₁ (LargeField.res (S.w.comap T.K'.subtype) ⟨S.u i, by rw [hK']; exact (S.u i).2⟩) =
        C (LargeField.res S.w (S.u i)) + X i) ∧
      (∀ f, constantCoeff (σR f) = LargeField.resMap (h : S.P →+* S.P) hh.1 (constantCoeff f)) ∧
      Θ.IsLowerTriangular ∧ (∀ a, Θ a a = C (LargeField.res S.w (h (F.A a a) / F.A a a))) ∧
      (∀ a b, constantCoeff (Θ a b) = LargeField.res S.w ((F.A.map h * F.A⁻¹) a b)) ∧
      Wound.Carries T₁ (σR.toRingHom.comp T₁) F.reducedRelations Θ := by
  classical
  have hσ := hτσ.2.2.1
  have hσ0 := hτσ.2.2.2.1
  have hσs : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero hτσ.2.1
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  obtain ⟨Sb, hSb⟩ : ∃ Sb : MvPowerSeries (Fin S.j) S.P →+* MvPowerSeries (Fin G.n) S.P,
      ∀ f, Sb f = subst G.base f := ⟨(substAlgHom hb).toRingHom, fun f => substAlgHom_apply hb f⟩
  obtain ⟨Hτ, hHτ⟩ : ∃ Hτ : MvPowerSeries (Fin G.n) S.P →+* MvPowerSeries (Fin G.n) S.P,
      ∀ f, Hτ f = subst τ (MvPowerSeries.map (h : S.P →+* S.P) f) :=
    ⟨(substAlgHom hτs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P)),
      fun f => substAlgHom_apply hτs _⟩
  -- The matrix of the frame over `K'`, and Lemma TW.
  let A : Matrix (Fin F.M) (Fin F.M) S.K' := Matrix.of fun a l => ⟨F.A a l, hK' ▸ F.A_mem a l⟩
  have hAF : A.map S.K'.subtype = F.A := by ext; rfl
  have hA : A.IsLowerTriangular := fun a l hal =>
    Subtype.ext (F.lower a l (OrderDual.toDual_lt_toDual.1 hal))
  have hdiag : ∀ a, (A a a : S.P) ∈ S.P₀ := fun a => hP₀ (F.diag_mem a)
  have hd : ∀ a, A a a ≠ 0 := fun a h0 => F.diag_ne_zero a (congrArg Subtype.val h0)
  let y : Fin F.M → S.A := fun a => ⟨Hull.flagVec F.A S.η F.h a,
    show ∑ l, F.A a l * S.η (F.h l) ∈ S.A from sum_mem fun l _ =>
      mul_mem (S.mem_A_of_mem_K' (hK' ▸ F.A_mem a l)) (S.mem_A _)⟩
  have hy : ∀ a, (y a : S.P) = Hull.flagVec (A.map S.K'.subtype) S.η F.h a := fun a => by
    rw [hAF]
  obtain ⟨hlow, hdg, hbd, htw⟩ := G.twistMatrix_spec hh hτσ hA hdiag hd hy
    (fun a => F.valuation_le_one a) fun c hc a => F.orthonormal c (fun b => hK' ▸ hc b) a
  set tw := twistMatrix σ h A
  have htwi : ∀ a b, HasIntegralCoeffs S.w (tw a b) := fun a b u => by
    exact_mod_cast ((hbd a b).1.valuation_coeff_le u).trans (hbd a b).2
  choose Θ' hΘ' using fun a b => LargeField.exists_map_subtype_eq (htwi a b)
  -- The twisted Taylor map on the valuation ring of `K'`.
  set O := (S.w.comap T.K'.subtype).valuationSubring
  let incl : O →+* S.K' := (Subfield.inclusion hK'.le).comp (algebraMap O T.K')
  have htK : ∀ x : O, HasIntegralCoeffs S.w (S.taylorK' (incl x)) := fun x u =>
    (S.valuation_coeff_taylorK'_le _ u).trans ((Valuation.mem_valuationSubring_iff _ _).1 x.2)
  obtain ⟨φ, hφ⟩ : ∃ φ : O →+* MvPowerSeries (Fin S.j) S.P,
      ∀ x, φ x = subst σ (MvPowerSeries.map (h : S.P →+* S.P) (S.taylorK' (incl x))) :=
    ⟨((substAlgHom hσs).toRingHom.comp (MvPowerSeries.map (h : S.P →+* S.P))).comp
      (S.taylorK'.comp incl), fun x => substAlgHom_apply hσs _⟩
  have hφi : ∀ x, HasIntegralCoeffs S.w (φ x) := fun x => by
    rw [hφ]
    exact (LargeField.gaussReduce_subst hσ.1 hσ0 ((htK x).map (h : S.P →+* S.P) hh.1)).1
  have hφr : ∀ x : O, LargeField.gaussReduce S.w (φ x) =
      LargeField.gaussTwist hσ hσ0 h.toRingEquiv hh.1
        (S.gaussTaylorK' hK' (IsLocalRing.residue O x)) := fun x => by
    rw [hφ]
    exact (LargeField.gaussTwist_gaussReduce hσ hσ0 h.toRingEquiv hh.1 (htK x)).symm
  let ψ : O →+* S.A := (S.K'.subtype.comp incl).codRestrict S.A fun x =>
    S.mem_A_of_mem_K' (incl x).2
  have hcomp : Sb.comp φ = Hτ.comp (G.taylor.comp ψ) := RingHom.ext fun x => by
    simp only [RingHom.comp_apply]
    rw [hSb, hφ, hHτ]
    exact (subst_map_taylor_K' hτσ (incl x)).symm
  refine ⟨S.gaussTaylorK' hK', LargeField.gaussTwist hσ hσ0 h.toRingEquiv hh.1,
    tw.map (LargeField.gaussReduce S.w), S.constantCoeff_gaussTaylorK' hK',
    S.gaussTaylorK'_res_u hK', LargeField.constantCoeff_gaussTwist hσ hσ0 h.toRingEquiv hh.1,
    fun a l hal => ?_, fun a => ?_, fun a b => ?_, Wound.carries_iff.2 fun Gb hGb => ?_⟩
  · rw [Matrix.map_apply, hlow hal, LargeField.gaussReduce_zero]
  · rw [Matrix.map_apply, hdg a, LargeField.gaussReduce_C]
    rfl
  · rw [Matrix.map_apply, LargeField.constantCoeff_gaussReduce,
      constantCoeff_twistMatrix h hσ0 hA hdiag hd, hAF]
  -- Step 4 of Lemma RS.
  obtain ⟨G0, hdeg0, hlt0, rfl⟩ := F.exists_lift_of_mem_reducedRelations hGb
  obtain ⟨Gφ, hGφ⟩ : MvPolynomial.map φ G0 ∈
      Set.range (MvPolynomial.map (MvPowerSeries.map (σ := Fin S.j) S.w.valuationSubring.subtype)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      rw [MvPolynomial.coeff_map]
      exact LargeField.exists_map_subtype_eq (hφi _)
  have hQ : MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
      (Wound.linearSubst (Matrix.of Θ') Gφ) = Wound.linearSubst tw (MvPolynomial.map φ G0) := by
    rw [Wound.map_linearSubst, hGφ]
    congr 2
    exact Matrix.ext fun a b => hΘ' a b
  have hred : MvPolynomial.map (MvPowerSeries.map (IsLocalRing.residue S.w.valuationSubring))
      (Wound.linearSubst (Matrix.of Θ') Gφ) =
      Wound.linearSubst (tw.map (LargeField.gaussReduce S.w))
        (MvPolynomial.map ((LargeField.gaussTwist hσ hσ0 h.toRingEquiv hh.1).toRingHom.comp
          (S.gaussTaylorK' hK')) (MvPolynomial.map (IsLocalRing.residue O) G0)) := by
    have hΘρ : (Matrix.of Θ').map (MvPowerSeries.map (IsLocalRing.residue S.w.valuationSubring)) =
        tw.map (LargeField.gaussReduce S.w) := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [← hΘ' a b, LargeField.gaussReduce_map_subtype]
    have hGρ : MvPolynomial.map (MvPowerSeries.map (IsLocalRing.residue S.w.valuationSubring)) Gφ =
        MvPolynomial.map ((LargeField.gaussTwist hσ hσ0 h.toRingEquiv hh.1).toRingHom.comp
          (S.gaussTaylorK' hK')) (MvPolynomial.map (IsLocalRing.residue O) G0) := by
      refine MvPolynomial.ext _ _ fun β => ?_
      have hβ := MvPolynomial.ext_iff.1 hGφ β
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at hβ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
        ← LargeField.gaussReduce_map_subtype, hβ, hφr]
      rfl
    rw [Wound.map_linearSubst, hΘρ, hGρ]
  refine G.mem_spanMap_reducedRelations hK' F (y := y) (fun a => rfl)
    (MvPolynomial.map (MvPowerSeries.map S.w.valuationSubring.subtype)
      (Wound.linearSubst (Matrix.of Θ') Gφ)) (fun β => ?_) ?_ ?_
    fun β => ?_
  · rw [MvPolynomial.coeff_map]
    exact LargeField.hasIntegralCoeffs_map_subtype _
  · rw [hQ]
    refine (Wound.totalDegree_linearSubst_le _ _).trans (le_trans ?_ hdeg0)
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  · -- The value is the twist of the Taylor series of `G(y)`.
    have hsum : ∀ Q : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) S.P),
        ∑ β ∈ Q.support, subst G.base (Q.coeff β) * G.taylor (∏ a, y a ^ β a) =
          MvPolynomial.eval₂ Sb (G.taylor ∘ y) Q := fun Q => by
      rw [MvPolynomial.eval₂_eq']
      simp only [hSb, map_prod, map_pow, Function.comp_apply]
    have hrow : (fun a => ∑ l, Sb (tw a l) * (G.taylor ∘ y) l) = Hτ ∘ (G.taylor ∘ y) :=
      funext fun a => by
        simp only [Function.comp_apply]
        rw [hHτ, htw a]
        simp only [hSb]
    have hval : ((MvPolynomial.eval₂ ψ y G0 : S.A) : S.P) = F.evalVec G0 := by
      rw [show ((MvPolynomial.eval₂ ψ y G0 : S.A) : S.P) =
        S.A.subtype (MvPolynomial.eval₂ ψ y G0) from rfl, MvPolynomial.eval₂_comp_left]
      exact congrArg₂ (fun f g => MvPolynomial.eval₂ f g G0) (RingHom.ext fun _ => rfl)
        (funext fun _ => rfl)
    rw [hQ, hsum, Wound.eval₂_linearSubst, MvPolynomial.eval₂_map, hrow, hcomp,
      ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.eval₂_comp_left, hHτ,
      (unitNorm_subst_map_of_isUnitPolydiscAutomorphism hτσ.1 hτσ.2.1 (h : S.P →+* S.P) hh.1
        (G.isUnitBounded_taylor _).1).2]
    exact (G.isUnitBounded_taylor _).2.trans_lt (by rw [hval]; exact_mod_cast hlt0)
  · rw [← hred]
    simp only [MvPolynomial.coeff_map, LargeField.gaussReduce_map_subtype]

end GenericFrameSetting

end Arc

end Singularity
