/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ActionLift
import Singularity.Charts.Proof.ChartNormal

/-!
# Inputs of the lift of a point action

The lift of a Henselian point action `ℓ` from a chart `C` to a dominating chart `C'` is built from
`ℓ` on finitely many generators of the ring of `C`, through Henselian functions of the polynomial
ring over `chartSub K C'`. This file has the inputs of that construction.

## Main results

* `HenselFun.OverconvergentEvaluation κ`: the overconvergent evaluation of Henselian functions on
  the closed unit polydisc, as a statement.
* `Tower.isIntegrallyClosed_mvPolynomial_chartSub`, `Tower.isPrime_ballCIdeal_chartSub`: the
  polynomial ring over `chartSub K C` and its ideal of small constants meet the hypotheses of the
  identity principle `HenselFun.IsHenselFun.eq_zero`.
* `Tower.injective_evalPt_scaled`: the evaluation at `ν` times a Gauss tuple is injective.
* `Tower.exists_finset_generators`: finitely many generators of `chartSub K C` with denominators
  of absolute value `1`.

This is item B4.4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace HenselFun

variable (κ) in
/-- **Overconvergent evaluation**, as a statement. Let `L` be a subfield of `Ω` with an element
`r ≠ 0` of absolute value `< 1`, and let `f` be Henselian for the small constants of the
polynomial ring over the closed unit ball of `L`, with `|f| ≤ θ < |ϖ|` at one Gauss point. Then
there is `ρ < 1` such that for each `ν` with `ρ < |ν|` there is a finite set `S` of the closed
unit ball with this property: over each subring `R` of the closed unit ball that contains `S`,
`f = P ϖ · f'` on the isometric points of the closed polydisc, for a Henselian `f'` with residue
`0` in the variables scaled by `P ν`. -/
def OverconvergentEvaluation : Prop :=
  ∀ (k : Type u) [Field k] [Algebra k κ] (L : IntermediateField k (HahnSeries ℝ κ)) (e : ℕ)
    (f : (MvPolynomial (Fin e) (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer →+*
      HahnSeries ℝ κ) → HahnSeries ℝ κ),
    (∃ a₀, IsHenselFun (ballCIdeal (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer e) f a₀) →
    ∀ P₀ : (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer →+* HahnSeries ℝ κ,
    IsIsometricPt P₀ → ∀ s₀ : Fin e → HahnSeries ℝ κ, IsGaussPt P₀ s₀ →
    ∀ θ : ℝ≥0, absVal (f (evalPt P₀ s₀)) ≤ θ →
    ∀ ϖ : (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer,
    θ < absVal (((ϖ : L)) : HahnSeries ℝ κ) →
    (∃ r : L, r ≠ 0 ∧ absVal ((r : L) : HahnSeries ℝ κ) < 1) →
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ ν : (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer,
      ρ < absVal (((ν : L)) : HahnSeries ℝ κ) →
      ∃ S : Finset L, (∀ x ∈ S, absVal (x : HahnSeries ℝ κ) ≤ 1) ∧
        ∀ (R : Subring L) (hR : R ≤ (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer),
          (↑S : Set L) ⊆ R →
          ∃ f' : (MvPolynomial (Fin e) R →+* HahnSeries ℝ κ) → HahnSeries ℝ κ,
            IsHenselFun (ballCIdeal R e) f' 0 ∧
            ∀ P : (absVal.comap (algebraMap L (HahnSeries ℝ κ))).integer →+* HahnSeries ℝ κ,
              IsIsometricPt P → ∀ s : Fin e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ 1) →
                f (evalPt P s) =
                  P ϖ * f' (evalPt (P.comp (Subring.inclusion hR)) fun i => P ν * s i)

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- A Gauss tuple of radius `1` over `K` is a Gauss point over the inclusion of a subring of
`K`: the value of a polynomial is its Gauss norm, which bounds each coefficient. -/
theorem isGaussPt_of_isGaussTuple {R : Subring K} {s : Fin e → HahnSeries ℝ κ}
    (hs : IsGaussTuple K s 1) : IsGaussPt ((algebraMap K (HahnSeries ℝ κ)).comp R.subtype) s := by
  refine ⟨fun i => (hs.absVal_eq i).le, fun q d => ?_⟩
  have h := coeff_mul_le_gaussNorm (MvPolynomial.map R.subtype q) 1 d
  have h' : gaussNorm (MvPolynomial.map R.subtype q) 1 =
      absVal (evalPt ((algebraMap K (HahnSeries ℝ κ)).comp R.subtype) s q) := by
    rw [evalPt_apply, ← eval₂_map, ← aeval_def]
    exact (hs _).symm
  rw [← h']
  simpa [coeff_map] using h

end HenselFun

namespace Tower

open HenselFun

variable {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {e : ℕ}

/-- The elements of `chartSub K C` have absolute value at most `1`. -/
theorem absVal_le_one_of_mem_chartSub (hC : IsRegularLocalChart K C) (f : chartSub K C) :
    absVal (((f : K) : HahnSeries ℝ κ)) ≤ 1 :=
  hC.model.absVal_le_one (mem_chartSub.mp f.2)

/-- `chartSub K C` is integrally closed: it is a copy of the ring of `C`. -/
theorem isIntegrallyClosed_chartSub (hC : IsRegularLocalChart K C) :
    IsIntegrallyClosed (chartSub K C) :=
  have := hC.isIntegrallyClosed_toSubring
  IsIntegrallyClosed.of_equiv
    ({ toFun := fun x => ⟨⟨x, hC.model.localRing_subset x.2⟩, x.2⟩
       invFun := fun f => ⟨((f : K) : HahnSeries ℝ κ), f.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_mul' := fun _ _ => rfl
       map_add' := fun _ _ => rfl } : C.ring.toSubring ≃+* chartSub K C)

/-- The polynomial ring in `e` variables over `chartSub K C` is integrally closed. -/
theorem isIntegrallyClosed_mvPolynomial_chartSub (hC : IsRegularLocalChart K C) :
    IsIntegrallyClosed (MvPolynomial (Fin e) (chartSub K C)) :=
  have := isIntegrallyClosed_chartSub hC
  Singularity.Algebra.isIntegrallyClosed_mvPolynomial_fin _ e

/-- The ideal of small constants of the polynomial ring over `chartSub K C` is prime: it is
generated by the prime ideal of the elements of absolute value `< 1`. -/
theorem isPrime_ballCIdeal_chartSub (hC : IsRegularLocalChart K C) :
    (ballCIdeal (chartSub K C) e).IsPrime := by
  let m : Ideal (chartSub K C) :=
    { carrier := {r | absVal (((r : K) : HahnSeries ℝ κ)) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subring.coe_add, IntermediateField.coe_add] at ha hb ⊢
        exact (Valuation.map_add _ _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun a b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, IntermediateField.coe_mul,
          map_mul]
        exact (mul_le_of_le_one_left' (absVal_le_one_of_mem_chartSub hC a)).trans_lt hb }
  have hm : m.IsPrime := by
    refine Ideal.isPrime_iff.2 ⟨(Ideal.ne_top_iff_one m).2 (by simp [m]), fun {x y} hxy => ?_⟩
    by_contra h
    simp only [not_or] at h
    refine not_lt.2 ?_ (show absVal (((x * y : chartSub K C) : K) : HahnSeries ℝ κ) < 1 from hxy)
    rw [Subring.coe_mul, IntermediateField.coe_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (not_lt.1 h.1) (not_lt.1 h.2)
  have hb : ballCIdeal (chartSub K C) e = Ideal.map MvPolynomial.C m := by
    unfold ballCIdeal Ideal.map
    congr 1
    ext q
    simp [m, eq_comm]
  rw [hb, ← Ideal.mk_ker (I := m), ← MvPolynomial.ker_map]
  exact RingHom.ker_isPrime _

/-- An element of `chartSub K C` of absolute value `1` is a unit: `a / s` with `|a| = |s| = 1` has
the inverse `s / a`. -/
theorem exists_mul_eq_one_of_absVal_eq_one {b : chartSub K C}
    (hb : absVal (((b : K) : HahnSeries ℝ κ)) = 1) : ∃ u : chartSub K C, u * b = 1 := by
  have hb0 : (b : K) ≠ 0 := fun h => by simp [h] at hb
  obtain ⟨a, ha, s, hs, hs1, hab⟩ := mem_chartSub.mp b.2
  have ha1 : absVal a = 1 := by
    rw [hab, map_div₀, hs1, div_one] at hb
    exact hb
  refine ⟨⟨(b : K)⁻¹, mem_chartSub.mpr ⟨s, hs, a, ha, ha1, ?_⟩⟩, Subtype.ext (inv_mul_cancel₀ hb0)⟩
  rw [IntermediateField.coe_inv, hab, inv_div]

/-- At an admissible point `π`, a constant of absolute value `1` has value of absolute value
`1`: both it and its inverse have values in the closed unit ball. -/
theorem absVal_apply_C_eq_one {b : chartSub K C} (hb : absVal (((b : K) : HahnSeries ℝ κ)) = 1)
    {π : MvPolynomial (Fin e) (chartSub K C) →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint (ballCIdeal (chartSub K C) e) π) :
    absVal (π (MvPolynomial.C b)) = 1 := by
  obtain ⟨u, hu⟩ := exists_mul_eq_one_of_absVal_eq_one hb
  refine le_antisymm (hπ.1 _) ?_
  calc (1 : ℝ≥0) = absVal (π (MvPolynomial.C u)) * absVal (π (MvPolynomial.C b)) := by
        rw [← map_mul, ← map_mul, ← map_mul, hu, map_one, map_one, map_one]
    _ ≤ 1 * absVal (π (MvPolynomial.C b)) := mul_le_mul_left (hπ.1 _) _
    _ = absVal (π (MvPolynomial.C b)) := one_mul _

/-- **The scaled Gauss point is injective.** For a Gauss tuple `s` of radius `1` over `K` and
`ν ≠ 0` in `K`, the evaluation at `ν s` is injective on the polynomial ring over a subring of
`K`: `s` is algebraically independent over `K`, and `X_i ↦ ν X_i` is invertible. -/
theorem injective_evalPt_scaled {R : Subring K} {s : Fin e → HahnSeries ℝ κ}
    (hs : IsGaussTuple K s 1) {ν : K} (hν : ν ≠ 0) :
    Function.Injective (evalPt ((algebraMap K (HahnSeries ℝ κ)).comp R.subtype)
      fun i => (ν : HahnSeries ℝ κ) * s i) := by
  have hind := algebraicIndependent_iff_injective_aeval.1
    (hs.algebraicIndependent fun _ => one_pos)
  let σ : MvPolynomial (Fin e) K →ₐ[K] MvPolynomial (Fin e) K :=
    aeval fun i => MvPolynomial.C ν * X i
  have hσ : Function.Injective σ := by
    refine Function.LeftInverse.injective (g := aeval fun i => MvPolynomial.C ν⁻¹ * X i)
      fun p => ?_
    have : (aeval fun i => MvPolynomial.C ν⁻¹ * X i).comp σ = AlgHom.id K _ := by
      refine algHom_ext fun i => ?_
      simp only [σ, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
        AlgHom.id_apply]
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hν, MvPolynomial.C_1, one_mul]
    rw [← AlgHom.comp_apply, this, AlgHom.id_apply]
  have key : ∀ p, aeval s (σ (MvPolynomial.map R.subtype p)) =
      evalPt ((algebraMap K (HahnSeries ℝ κ)).comp R.subtype)
        (fun i => (ν : HahnSeries ℝ κ) * s i) p := by
    intro p
    rw [← AlgHom.comp_apply, comp_aeval, aeval_def, eval₂_map, evalPt_apply]
    congr 1
    funext i
    simp
  intro p q hpq
  rw [← key, ← key] at hpq
  exact map_injective _ Subtype.val_injective (hσ (hind hpq))

/-- **Generators of the chart ring.** There is a finite subset `S` of `K` in the ring of `C`,
containing the monomial coordinates of `C`, such that each element of `chartSub K C` is `p / q`
for polynomials `p` and `q` over `k` in `S` with `|q| = 1`. -/
theorem exists_finset_generators (hC : IsRegularLocalChart K C) :
    ∃ S : Finset K, (∀ g ∈ S, ((g : K) : HahnSeries ℝ κ) ∈ C.ring) ∧
      (∀ i, ∃ g ∈ S, (g : HahnSeries ℝ κ) = C.z i) ∧
      ∀ f : chartSub K C, ∃ p q : MvPolynomial S k,
        absVal (((aeval (fun g : S => (g : K)) q : K) : HahnSeries ℝ κ)) = 1 ∧
          (f : K) * aeval (fun g : S => (g : K)) q = aeval (fun g : S => (g : K)) p := by
  classical
  obtain ⟨S₀, hS₀⟩ := hC.model.1
  have hK : ∀ x ∈ C.ring, x ∈ K := fun x hx => hC.model.localRing_subset hx
  let S₁ : Finset (HahnSeries ℝ κ) := S₀ ∪ Finset.univ.image C.z
  have hS₁ : ∀ x ∈ S₁, x ∈ C.ring := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact Monomialization.mem_localRing_of_mem (hS₀ ▸ Algebra.subset_adjoin hx)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hC.z_mem i
  let S : Finset K := S₁.preimage (fun g : K => (g : HahnSeries ℝ κ)) Subtype.val_injective.injOn
  have hmem : ∀ x (hx : x ∈ S₁), (⟨x, hK x (hS₁ x hx)⟩ : K) ∈ S := fun x hx =>
    Finset.mem_preimage.2 hx
  have hgen : ∀ a ∈ C.model, ∃ p : MvPolynomial S k,
      ((aeval (fun g : S => (g : K)) p : K) : HahnSeries ℝ κ) = a := by
    intro a ha
    have hle : C.model ≤ Algebra.adjoin k (Set.range fun g : S => ((g : K) : HahnSeries ℝ κ)) := by
      rw [← hS₀, Algebra.adjoin_le_iff]
      intro x hx
      exact Algebra.subset_adjoin ⟨⟨_, hmem x (Finset.mem_union_left _ hx)⟩, rfl⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hle
    obtain ⟨p, hp⟩ := hle ha
    refine ⟨p, ?_⟩
    rw [← hp, ← IntermediateField.coe_val, ← AlgHom.comp_apply, comp_aeval]
    rfl
  refine ⟨S, fun g hg => hS₁ _ (Finset.mem_preimage.1 hg),
    fun i => ⟨_, hmem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
      rfl⟩, fun f => ?_⟩
  obtain ⟨a, ha, t, ht, ht1, hfat⟩ := mem_chartSub.mp f.2
  obtain ⟨p, hp⟩ := hgen a ha
  obtain ⟨q, hq⟩ := hgen t ht
  have ht0 : t ≠ 0 := fun h => by simp [h] at ht1
  refine ⟨p, q, by rw [hq, ht1], Subtype.ext ?_⟩
  rw [IntermediateField.coe_mul, hq, hp, hfat, div_mul_cancel₀ _ ht0]

end Tower

end Singularity.Charts
