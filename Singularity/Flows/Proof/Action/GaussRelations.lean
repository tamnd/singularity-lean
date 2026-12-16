/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussResidue
import Singularity.Flows.Proof.Frame.CoeffKernel
import Singularity.Flows.Proof.Frame.Reduced

/-!
# Series relations reduce into the span of the reduced relations

This file is part 3b of step C3a of item F41 of the plan for Statement F (issue #1434), steps 1 to 3
of Lemma RS. Let `F` be an orthonormal flag frame of a tangent setting whose field `K'` is the field
of a curve setting with a generic frame setting `G`, and let `y` be the flag vectors of `F` in the
ring of the curve. A polynomial `Q` of degree at most `N` in the flag variables, with series
coefficients that have integral coefficients, whose value `∑_β base(Q_β) taylor(y^β)` has sup norm
below `1`, reduces into the span of the reduced relations of `F` under the residue `T₁` of the
Taylor map of `K'`.

## Main results

* `Singularity.Arc.GenericFrameSetting.exists_orthonormal_coords`: finitely many elements of the
  `K'`-span of `η(K)` lie in the `K'`-span of one orthonormal family of the ring of the curve.
* `Singularity.Arc.GenericFrameSetting.mem_spanMap_reductions`: without a degree bound, the
  reduction of `Q` lies in the span of the image under `T₁` of the reductions of approximate
  relations of degree at most that of `Q`.
* `Singularity.Arc.GenericFrameSetting.mem_spanMap_reducedRelations`: the reduction of `Q` lies in
  the span of the image of the reduced relations under `T₁`.
* `Singularity.Arc.GenericFrameSetting.mem_map_reductionIdeal`: without a degree bound, the
  reduction of `Q` lies in the extension of the reduction ideal along `T₁` (Lemma RS').

## Proof

Step 1. The monomials `y^β`, `β` in the support `B` of `Q`, lie in the `K'`-span of `η(K)`, hence
`y^β = ∑_s c_βs z_s` for one orthonormal family `z` with `|z_s| ≤ 1`, and `|c_βs| ≤ 1`. A
polynomial `Ḡ` over the residue field of `K'` with support in `B` and `∑_β Ḡ_β c̄_βs = 0` for all
`s` is a reduced relation: a lift `G` has `G(y) = ∑_s d_s z_s` with `|d_s| < 1`.

Step 2. The value of `Q` is `∑_s base(Ψ_s) taylor(z_s)` with `Ψ_s = ∑_β Q_β T(c_βs)`. By the
orthonormality of `G`, every `Ψ_s` has sup norm below `1`, so `∑_β Q̄_β T₁(c̄_βs) = 0`.

Step 3. The kernel of `c̄` extends by scalars along `T₁`
(`Singularity.Wound.mem_spanMap_coeffKernel`, in `Frame/CoeffKernel.lean`), so `Q̄` lies in the
span of the image of the kernel, which by step 1 consists of reduced relations.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

open Polydisc

namespace LargeField

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {ι σ : Type*}

/-- The reduction of a finite sum of series with integral coefficients is the sum of the
reductions. -/
theorem gaussReduce_sum (s : Finset σ) {f : σ → MvPowerSeries ι P}
    (hf : ∀ i ∈ s, HasIntegralCoeffs w (f i)) :
    gaussReduce w (∑ i ∈ s, f i) = ∑ i ∈ s, gaussReduce w (f i) := by
  ext u
  simp only [coeff_gaussReduce, map_sum]
  exact res_sum s fun i hi => hf i hi u

/-- A series with integral coefficients and sup norm below `1` reduces to `0`. -/
theorem gaussReduce_eq_zero {f : MvPowerSeries ι P} (hf : HasIntegralCoeffs w f)
    (h : unitNorm w f < 1) : gaussReduce w f = 0 := by
  ext u
  rw [coeff_gaussReduce, map_zero, res_eq_zero_iff (hf u)]
  exact_mod_cast (hf.isUnitBounded.coeff_le u).trans_lt h

end LargeField

namespace Arc

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0}

/-- The residue of the Taylor map of `K'` at the residue of an integral element. -/
theorem gaussTaylorK'_res (S : CurveSetting k p v) {L : Subfield S.P} (hL : L = S.K') {x : L}
    (hx : S.w x ≤ 1) :
    S.gaussTaylorK' hL (LargeField.res (S.w.comap L.subtype) x) =
      LargeField.gaussReduce S.w (S.taylorK' (Subfield.inclusion hL.le x)) :=
  LargeField.gaussTaylor_res (S.taylorK'.comp (Subfield.inclusion hL.le))
    (fun _ u => S.valuation_coeff_taylorK'_le _ u) hx

end CurveSetting

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v}

open scoped Pointwise in
/-- Products of powers of elements of the `K'`-span of `η(K)` lie in that span. -/
theorem prod_pow_mem_span_eta {M : ℕ} {x : Fin M → S.P}
    (hx : ∀ a, x a ∈ Submodule.span S.K' (Set.range S.η)) (β : Fin M →₀ ℕ) :
    ∏ a, x a ^ β a ∈ Submodule.span S.K' (Set.range S.η) := by
  let V : Submonoid S.P :=
    { carrier := Submodule.span S.K' (Set.range S.η)
      mul_mem' := fun {x y} hx hy => by
        have hxy := Submodule.mul_mem_mul hx hy
        rw [Submodule.span_mul_span] at hxy
        refine Submodule.span_mono ?_ hxy
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        exact ⟨a * b, map_mul _ _ _⟩
      one_mem' := Submodule.subset_span ⟨1, map_one _⟩ }
  exact prod_mem (S := V) fun a _ => pow_mem (S := V) (hx a) _

variable (G : GenericFrameSetting S)

include G in
/-- **Orthonormal coordinates.** Finitely many elements `x_β`, `β ∈ B`, of the `K'`-span of `η(K)`
lie in the `K'`-span of one family `z` of the ring of the curve with `|z_s| ≤ 1`, orthonormal over
`K'`. -/
theorem exists_orthonormal_coords {ι : Type*} (B : Finset ι) {x : ι → S.P}
    (hx : ∀ β ∈ B, x β ∈ Submodule.span S.K' (Set.range S.η)) (hx1 : ∀ β ∈ B, S.w (x β) ≤ 1) :
    ∃ (r : ℕ) (z : Fin r → S.A) (c : ι → Fin r → S.P), (∀ s, S.w (z s) ≤ 1) ∧
      (∀ β s, c β s ∈ S.K' ∧ S.w (c β s) ≤ 1) ∧ (∀ β ∈ B, x β = ∑ s, c β s * z s) ∧
      ∀ d : Fin r → S.P, (∀ s, d s ∈ S.K') → ∀ s, S.w (d s) ≤ S.w (∑ b, d b * z b) := by
  classical
  have hf : ∀ β, ∃ f : K →₀ S.K', β ∈ B → (f.sum fun g a => a • S.η g) = x β := fun β => by
    by_cases hβ : β ∈ B
    · obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hx β hβ)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hβ⟩
  choose f hf using hf
  set U := B.biUnion fun β => (f β).support
  obtain ⟨r, z, c₀, hz1, hc₀, hz, horth⟩ :=
    G.exists_orthonormal_span U.card fun l => (U.equivFin.symm l : K)
  set c : ι → Fin r → S.P := fun β s => ∑ l, (f β (U.equivFin.symm l) : S.P) * c₀ l s
  have hc : ∀ β s, c β s ∈ S.K' := fun β s => sum_mem fun l _ => mul_mem (f β _).2 (hc₀ l s)
  have key : ∀ β ∈ B, x β = ∑ s, c β s * z s := fun β hβ => by
    rw [← hf β hβ, Finsupp.sum_of_support_subset (f β)
      (Finset.subset_biUnion_of_mem (fun β => (f β).support) hβ)
      (fun g a => a • S.η g) fun _ _ => zero_smul _ _, ← Finset.sum_coe_sort U,
      ← Equiv.sum_comp U.equivFin.symm]
    simp only [c, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, ← hz l]
    rfl
  refine ⟨r, z, fun β s => if β ∈ B then c β s else 0, hz1, fun β s => ?_,
    fun β hβ => by simp only [ite_eq_left hβ]; exact key β hβ, horth⟩
  dsimp only
  split_ifs with hβ
  · exact ⟨hc β s, (horth (c β) (hc β) s).trans (by rw [← key β hβ]; exact hx1 β hβ)⟩
  · exact ⟨zero_mem _, by simp⟩

variable {n n' : ℕ} {T : Hull.TangentSetting p S.w S.η n n' S.j} (hK' : T.K' = S.K')
  (F : Hull.OrthonormalFlagFrame T)

include hK' in
/-- The flag vectors of a frame lie in the `K'`-span of `η(K)`. -/
theorem flagVec_mem_span (a : Fin F.M) :
    Hull.flagVec F.A S.η F.h a ∈ Submodule.span S.K' (Set.range S.η) :=
  sum_mem fun l _ => by
    have hl : F.A a l ∈ S.K' := hK' ▸ F.A_mem a l
    exact Submodule.smul_mem _ (⟨F.A a l, hl⟩ : S.K') (Submodule.subset_span ⟨F.h l, rfl⟩)

/-- **Series relations reduce into the reductions of relations** (steps 1 to 3 of Lemma RS, without
a degree bound). Let `y` be the flag vectors of `F` in the ring of the curve, and let `Q` be a
polynomial in the flag variables whose coefficients are series with integral coefficients. If the
series `∑_β base(Q_β) taylor(y^β)` has sup norm below `1`, then the reduction `Q̄` of `Q` lies in
the span of the image under the residue `T₁` of the Taylor map of `K'` of the reductions of
degree at most that of `Q` of the polynomials `G` with coefficients in the valuation ring of `K'`
and `|G(x)| < 1`. -/
theorem mem_spanMap_reductions {y : Fin F.M → S.A}
    (hy : ∀ a, (y a : S.P) = Hull.flagVec F.A S.η F.h a)
    (Q : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) S.P))
    (hQ : ∀ β, HasIntegralCoeffs S.w (Q.coeff β))
    (hlt : unitNorm S.w
      (∑ β ∈ Q.support, subst G.base (Q.coeff β) * G.taylor (∏ a, y a ^ β a)) < 1)
    {Qb : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))}
    (hQb : ∀ β, Qb.coeff β = LargeField.gaussReduce S.w (Q.coeff β)) :
    Qb ∈ Wound.spanMap (S.gaussTaylorK' hK')
      {Gb | Gb.totalDegree ≤ Q.totalDegree ∧
        ∃ G : MvPolynomial (Fin F.M) (S.w.comap T.K'.subtype).valuationSubring,
          S.w (F.evalVec G) < 1 ∧ MvPolynomial.map (IsLocalRing.residue _) G = Gb} := by
  classical
  set B := Q.support
  have hb : HasSubst G.base := hasSubst_of_constantCoeff_zero G.constantCoeff_base
  obtain ⟨Sb, hSb⟩ : ∃ Sb : MvPowerSeries (Fin S.j) S.P →+* MvPowerSeries (Fin G.n) S.P,
      ∀ f, Sb f = subst G.base f := ⟨(substAlgHom hb).toRingHom, fun f => substAlgHom_apply hb f⟩
  have hy1 : ∀ a, S.w (y a) ≤ 1 := fun a => by rw [hy]; exact F.valuation_le_one a
  -- Step 1: orthonormal coordinates of the monomials.
  obtain ⟨r, z, c, hz1, hcK, hxz, horth⟩ := G.exists_orthonormal_coords B
    (x := fun β => ∏ a, (y a : S.P) ^ β a)
    (fun β _ => prod_pow_mem_span_eta (fun a => hy a ▸ flagVec_mem_span hK' F a) β)
    fun β _ => by
      rw [map_prod]
      exact Finset.prod_le_one₀ (fun _ _ => zero_le)
        fun a _ => by rw [map_pow]; exact pow_le_one₀ (zero_le) (hy1 a)
  let cK : (Fin F.M →₀ ℕ) → Fin r → S.K' := fun β s => ⟨c β s, (hcK β s).1⟩
  have hcT : ∀ β s, c β s ∈ T.K' := fun β s => hK' ▸ (hcK β s).1
  let cb : (Fin F.M →₀ ℕ) → Fin r → LargeField.ResidueField (S.w.comap T.K'.subtype) :=
    fun β s => LargeField.res (S.w.comap T.K'.subtype) ⟨c β s, hcT β s⟩
  -- Step 2: the coefficient relations over the series.
  have htK : ∀ β s, HasIntegralCoeffs S.w (S.taylorK' (cK β s)) := fun β s u =>
    (S.valuation_coeff_taylorK'_le _ u).trans (hcK β s).2
  let Ψ : Fin r → MvPowerSeries (Fin S.j) S.P := fun s => ∑ β ∈ B, Q.coeff β * S.taylorK' (cK β s)
  have hΨi : ∀ s, HasIntegralCoeffs S.w (Ψ s) := fun s =>
    Finset.sum_induction _ (HasIntegralCoeffs S.w) (fun _ _ => HasIntegralCoeffs.add)
      (fun u => by simp) fun β _ => (hQ β).mul (htK β s)
  have hsum : ∑ β ∈ B, subst G.base (Q.coeff β) * G.taylor (∏ a, y a ^ β a) =
      ∑ s, subst G.base (Ψ s) * G.taylor (z s) := by
    have hmono : ∀ β ∈ B, (∏ a, y a ^ β a : S.A) =
        ∑ s, (⟨(cK β s : S.P), S.mem_A_of_mem_K' (cK β s).2⟩ : S.A) * z s := fun β hβ =>
      Subtype.ext (by push_cast; exact hxz β hβ)
    simp only [Ψ, ← hSb, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [hmono β hβ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, G.taylor_K', hSb, mul_assoc, hSb]
  have hker : ∀ s, ∑ β ∈ B, Qb.coeff β * S.gaussTaylorK' hK' (cb β s) = 0 := fun s => by
    have h0 := LargeField.gaussReduce_eq_zero (hΨi s)
      ((G.orthonormal r z hz1 horth Ψ (fun s => (hΨi s).isUnitBounded) s).trans_lt
        (hsum ▸ hlt))
    rw [LargeField.gaussReduce_sum _ fun β _ => (hQ β).mul (htK β s)] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hQb, S.gaussTaylorK'_res hK' (x := ⟨c β s, hcT β s⟩) (hcK β s).2,
      LargeField.gaussReduce_mul (hQ β) (htK β s)]
    rfl
  -- Step 3: the kernel extends by scalars, and lies in the reduced relations.
  have hQbB : Qb.support ⊆ B := fun β hβ => by
    rw [MvPolynomial.mem_support_iff, hQb] at hβ
    by_contra hB
    rw [MvPolynomial.notMem_support_iff.1 hB, LargeField.gaussReduce_zero] at hβ
    exact hβ rfl
  refine Submodule.span_mono (Set.image_mono ?_)
    (Wound.mem_spanMap_coeffKernel (S.gaussTaylorK' hK') cb hQbB hker)
  rintro Gb ⟨hGB, hGc⟩
  refine ⟨show Gb.totalDegree ≤ Q.totalDegree from Finset.sup_mono hGB, ?_⟩
  set O := (S.w.comap T.K'.subtype).valuationSubring
  have hsurj := IsLocalRing.residue_surjective (R := O)
  let lift := Function.surjInv hsurj
  have hlift : ∀ b, IsLocalRing.residue O (lift b) = b := Function.surjInv_eq hsurj
  refine ⟨∑ β ∈ B, MvPolynomial.monomial β (lift (Gb.coeff β)), ?_, ?_⟩
  · have hcO : ∀ β s, (⟨c β s, hcT β s⟩ : T.K') ∈ O := fun β s => (hcK β s).2
    let d : Fin r → O := fun s => ∑ β ∈ B, lift (Gb.coeff β) * ⟨⟨c β s, hcT β s⟩, hcO β s⟩
    have hd : ∀ s, S.w ((d s : T.K') : S.P) < 1 := fun s => by
      have hres : IsLocalRing.residue O (d s) = 0 := by
        simp only [d, map_sum, map_mul, hlift]
        rw [← hGc s]
        refine Finset.sum_congr rfl fun β _ => congrArg (Gb.coeff β * ·) ?_
        exact (LargeField.res_of_le_one (v := S.w.comap T.K'.subtype)
          (x := ⟨c β s, hcT β s⟩) (hcK β s).2).symm
      exact (Valuation.mem_maximalIdeal_iff _ _).1 ((IsLocalRing.residue_eq_zero_iff _).1 hres)
    have heval : F.evalVec (∑ β ∈ B, MvPolynomial.monomial β (lift (Gb.coeff β))) =
        ∑ s, ((d s : T.K') : S.P) * z s := by
      simp only [Hull.OrthonormalFlagFrame.evalVec, MvPolynomial.eval₂_sum,
        MvPolynomial.eval₂_monomial, Finsupp.prod_pow, d]
      push_cast
      simp only [← hy, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [← Finset.mul_sum, ← hxz β hβ]
      rfl
    rw [heval]
    exact Valuation.map_sum_lt _ one_ne_zero fun s _ => by
      rw [map_mul]
      exact (mul_le_of_le_one_right (zero_le) (hz1 s)).trans_lt (hd s)
  · rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    calc _ = ∑ β ∈ B, MvPolynomial.monomial β (Gb.coeff β) :=
          Finset.sum_congr rfl fun β _ => congrArg _ (hlift _)
      _ = Gb := by
          rw [← Finset.sum_subset hGB fun β _ hβ => by
            rw [MvPolynomial.notMem_support_iff.1 hβ, MvPolynomial.monomial_zero]]
          exact (MvPolynomial.as_sum Gb).symm

/-- **Series relations reduce into the reduced relations** (steps 1 to 3 of Lemma RS). Let `y` be
the flag vectors of `F` in the ring of the curve, and let `Q` be a polynomial of degree at most `N`
in the flag variables whose coefficients are series with integral coefficients. If the series
`∑_β base(Q_β) taylor(y^β)` has sup norm below `1`, then the reduction `Q̄` of `Q` lies in the span
of the image of the reduced relations of `F` under the residue `T₁` of the Taylor map of `K'`. -/
theorem mem_spanMap_reducedRelations {y : Fin F.M → S.A}
    (hy : ∀ a, (y a : S.P) = Hull.flagVec F.A S.η F.h a)
    (Q : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) S.P))
    (hQ : ∀ β, HasIntegralCoeffs S.w (Q.coeff β)) (hdeg : Q.totalDegree ≤ F.N)
    (hlt : unitNorm S.w
      (∑ β ∈ Q.support, subst G.base (Q.coeff β) * G.taylor (∏ a, y a ^ β a)) < 1)
    {Qb : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))}
    (hQb : ∀ β, Qb.coeff β = LargeField.gaussReduce S.w (Q.coeff β)) :
    Qb ∈ Wound.spanMap (S.gaussTaylorK' hK') F.reducedRelations := by
  refine Submodule.span_mono (Set.image_mono ?_) (G.mem_spanMap_reductions hK' F hy Q hQ hlt hQb)
  intro Gb hGb
  exact ⟨hGb.1.trans hdeg, hGb.2⟩

/-- **Lemma RS without a degree bound.** Under the hypotheses of
`Singularity.Arc.GenericFrameSetting.mem_spanMap_reducedRelations` without the degree bound on
`Q`, the reduction `Q̄` of `Q` lies in the extension of the reduction ideal of `F` along the
residue `T₁` of the Taylor map of `K'`: by the span lemma
(`Singularity.Hull.OrthonormalFlagFrame.mem_reductionIdeal_iff`), the reductions of all
approximate relations lie in the reduction ideal. -/
theorem mem_map_reductionIdeal {y : Fin F.M → S.A}
    (hy : ∀ a, (y a : S.P) = Hull.flagVec F.A S.η F.h a)
    (Q : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) S.P))
    (hQ : ∀ β, HasIntegralCoeffs S.w (Q.coeff β))
    (hlt : unitNorm S.w
      (∑ β ∈ Q.support, subst G.base (Q.coeff β) * G.taylor (∏ a, y a ^ β a)) < 1)
    {Qb : MvPolynomial (Fin F.M) (MvPowerSeries (Fin S.j) (LargeField.ResidueField S.w))}
    (hQb : ∀ β, Qb.coeff β = LargeField.gaussReduce S.w (Q.coeff β)) :
    Qb ∈ F.reductionIdeal.map (MvPolynomial.map (S.gaussTaylorK' hK')) := by
  have h := G.mem_spanMap_reductions hK' F hy Q hQ hlt hQb
  clear hQb
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Gb, hGb, rfl⟩ := hx
    exact Ideal.mem_map_of_mem _ (Hull.OrthonormalFlagFrame.mem_reductionIdeal_iff.2 hGb.2)
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r x _ hx =>
    rw [MvPolynomial.smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hx

end GenericFrameSetting

end Arc

end Singularity
