/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.ModelLarge
import Singularity.Charts.Proof.GaussNear
import Singularity.Charts.Proof.HenselFunIsometry
import Singularity.Charts.Proof.ThetaPushBall
import Singularity.Charts.Tower.ChartTowerEq

/-!
# Hensel extensions, isometries and Gauss tuples for the tower

The walk through a tower record moves points of product charts by isometric automorphisms of
`Ω` and reads their extensions to `H(C, a)`. This file collects what that walk needs: at the
inclusion the Hensel extension is the inclusion, moving a point by an isometry keeps the absolute
values of its extension, centred points stay centred under isometries, and in the model a Gauss
tuple over a field and one over its image give an isometric automorphism extending an embedding.

## Main results

* `Tower.extendToHensel_val`: at the inclusion, the Hensel extension is the inclusion.
* `Tower.absVal_extendToHensel_comp_isometry`: the Hensel extension of `j ∘ π`, for an isometric
  automorphism `j` of `Ω`, has the absolute values of that of `π`.
* `Tower.IsCentredPt.comp_isometry`: a centred point stays centred after an isometry of `Ω`.
* `Tower.absVal_eval₂_eq_gaussNorm_of_fieldRange`: over an isometric `ψ`, a Gauss tuple over
  `ψ(L)` has the Gauss norm as its values.
* `Tower.exists_isometricAlgEquiv_extend`: in the model, a Gauss tuple over `F` and one over
  `σ(F)` give an isometric `k`-automorphism of `Ω` that is `σ` on `F`.
* `Tower.exists_point_apply_eq_eval₂`: an embedding of `K(a)` fixing `a` evaluates polynomials
  over `K` in `a` through its restriction to `K`.

This is part of the R1 route for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See NOTICE.md.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts.Tower

open Letter Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### Hensel extensions -/

section Hensel

variable {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- At the inclusion of the ring of the product chart, the Hensel extension is the inclusion
of `H(C, a)`, for a regular local chart `C` and `|a| ≤ 1`. -/
theorem extendToHensel_val {L : IntermediateField k Ω} (hC : IsRegularLocalChart L C)
    (ha1 : ∀ i, absVal (a i) ≤ 1) :
    extendToHensel (productChart C a).ring.val = (chartHenselSubring C a).subtype :=
  extendToHensel_eq _ _ (hC.isLocalContraction_subtype ha1) fun _ => rfl

/-- The Hensel extension of `j ∘ π`, for an isometric `k`-automorphism `j` of `Ω`, has the
absolute values of the Hensel extension of `π`. The extensions themselves need not differ by `j`:
when `π` has no local-contraction extension, both are the inclusion. -/
theorem absVal_extendToHensel_comp_isometry (π : ChartPt C a) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, absVal (j z) = absVal z) (f : chartHenselSubring C a) :
    absVal (extendToHensel ((j : Ω →ₐ[k] Ω).comp π) f) = absVal (extendToHensel π f) := by
  have hjs : IsIsometric j.symm.toRingEquiv := fun z =>
    (hj (j.symm z)).symm.trans (congrArg absVal (j.apply_symm_apply z))
  by_cases h : ∃ π' : chartHenselSubring C a →+* Ω, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = π f
  · have e : extendToHensel π = h.choose := by unfold extendToHensel; rw [dite_eq_left h]
    rw [extendToHensel_eq _ ((j.toRingEquiv : Ω →+* Ω).comp (extendToHensel π))]
    · exact hj _
    · rw [e]
      exact h.choose_spec.1.isometric_comp (g := j.toRingEquiv) hj
    · intro f
      rw [e]
      exact congrArg j (h.choose_spec.2 f)
  · have h' : ¬ ∃ π' : chartHenselSubring C a →+* Ω, IsLocalContraction π' ∧
        ∀ f, π' (inclHens C a f) = ((j : Ω →ₐ[k] Ω).comp π) f := by
      rintro ⟨π', h1, h2⟩
      refine h ⟨(j.symm.toRingEquiv : Ω →+* Ω).comp π', h1.isometric_comp hjs, fun f => ?_⟩
      rw [RingHom.comp_apply, h2]
      exact j.symm_apply_apply (π f)
    unfold extendToHensel
    rw [dite_eq_right h, dite_eq_right h']

end Hensel

/-! ### Points, lifts and Gauss tuples -/

/-- A centred point stays centred after an isometric `k`-endomorphism of `Ω`. -/
theorem IsCentredPt.comp_isometry {B : Subalgebra k Ω} {ι : Type*} {x : ι → B}
    {π : B →ₐ[k] Ω} (hπ : IsCentredPt x π) (j : Ω →ₐ[k] Ω) (hj : ∀ z, absVal (j z) = absVal z) :
    IsCentredPt x (j.comp π) :=
  ⟨fun f h => (hj _).trans_le (hπ.1 f h), fun f h => (hj _).trans_lt (hπ.2.1 f h),
    fun i => (hj _).trans (hπ.2.2 i)⟩

/-- For an isometric `ψ`, a Gauss tuple over `ψ(L)` has the Gauss norm as its values over `ψ`. -/
theorem absVal_eval₂_eq_gaussNorm_of_fieldRange {L : IntermediateField k Ω} {ι : Type*}
    {ψ : L →ₐ[k] Ω} (hψ : ∀ x, absVal (ψ x) = absVal (x : Ω)) {z : ι → Ω} {c : ι → ℝ≥0}
    (h : IsGaussTuple ψ.fieldRange z c) (P : MvPolynomial ι L) :
    absVal (MvPolynomial.eval₂ (ψ : L →+* Ω) z P) = gaussNorm P c := by
  rw [(isGaussTuple_fieldRange_iff ψ z c).1 h P, gaussNorm]
  exact Finset.sup_congr rfl fun d _ => by rw [hψ]

/-- **Isometric extension in the model.** Let `k` have characteristic `p` and `κ ⊇ k` be
algebraically closed of transcendence degree larger than `ℵ₀` and `#k`. For `trdeg_k F ≤ ℵ₀`, a
`k`-embedding `σ` of `F`, a finite Gauss tuple `z` of positive radii `c` over `F` and a Gauss
tuple `z'` of radii `c` over `σ(F)`, some isometric `k`-automorphism of `Ω` is `σ` on `F` and
maps `z` to `z'`. -/
theorem exists_isometricAlgEquiv_extend {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k Ω} (hF : Algebra.trdeg k F ≤ ℵ₀) {ι : Type*} [Finite ι]
    (σ : F →ₐ[k] Ω) {z z' : ι → Ω} {c : ι → ℝ≥0} (hz : IsGaussTuple F z c)
    (hc : ∀ i, 0 < c i)
    (hz' : ∀ P : MvPolynomial ι F, absVal (MvPolynomial.eval₂ (σ : F →+* Ω) z' P) = gaussNorm P c) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ w, absVal (j w) = absVal w) ∧ (∀ f : F, j f = σ f) ∧
      ∀ i, j (z i) = z' i := by
  obtain ⟨j, hj, hjF, hjz⟩ := exists_isIsometric_of_isGaussTuple (p := p) h0 h1 hF hz hc hz'
  exact ⟨AlgEquiv.ofRingEquiv (f := j) fun c => (hjF (algebraMap k F c)).trans (σ.commutes c),
    hj, hjF, hjz⟩

/-- An embedding `Q` of `K(a)` that fixes `a` sends a polynomial `F` over `K` evaluated at `a`
to `F` evaluated at `a` over the restriction of `Q` to `K`. -/
theorem exists_point_apply_eq_eval₂ {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}
    (Q : adjoinTuple K a →ₐ[k] Ω) (hQa : ∀ i (x : adjoinTuple K a), (x : Ω) = a i → Q x = a i)
    {x : adjoinTuple K a} (hx : (x : Ω) ∈ Algebra.adjoin K (Set.range a)) :
    ∃ F : MvPolynomial (Fin N) K, (x : Ω) = MvPolynomial.aeval a F ∧
      Q x = MvPolynomial.eval₂ ((Q.comp (IntermediateField.inclusion
        (le_adjoinTuple K a)) : K →ₐ[k] Ω) : K →+* Ω) a F := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨F, hF⟩ := hx
  refine ⟨F, hF.symm, ?_⟩
  let a' : Fin N → adjoinTuple K a := fun i => ⟨a i, mem_adjoinTuple K a i⟩
  let ι : K →+* adjoinTuple K a :=
    (IntermediateField.inclusion (le_adjoinTuple K a) : K →ₐ[k] adjoinTuple K a)
  have key : ∀ G : MvPolynomial (Fin N) K,
      MvPolynomial.aeval a G = ((MvPolynomial.eval₂ ι a' G : adjoinTuple K a) : Ω) ∧
      Q (MvPolynomial.eval₂ ι a' G) = MvPolynomial.eval₂ ((Q.comp (IntermediateField.inclusion
        (le_adjoinTuple K a)) : K →ₐ[k] Ω) : K →+* Ω) a G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r =>
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
        rfl
      · rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
        rfl
    | add p q hp hq =>
      refine ⟨?_, ?_⟩
      · rw [map_add, MvPolynomial.eval₂_add, IntermediateField.coe_add, hp.1, hq.1]
      · rw [MvPolynomial.eval₂_add, map_add, MvPolynomial.eval₂_add, hp.2, hq.2]
    | mul_X p i hp =>
      refine ⟨?_, ?_⟩
      · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
          IntermediateField.coe_mul, hp.1]
      · rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.eval₂_mul,
          MvPolynomial.eval₂_X, hp.2, hQa i (a' i) rfl]
  have hx' : x = MvPolynomial.eval₂ ι a' F := Subtype.ext (hF.symm.trans (key F).1)
  rw [hx']
  exact (key F).2

end Singularity.Charts.Tower
