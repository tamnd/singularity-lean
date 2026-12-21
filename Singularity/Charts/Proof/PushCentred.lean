/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.GaussExtend
import Singularity.Charts.Proof.PushFullInputs

/-!
# The centred point of a push on `C₂`

Let `P` be a push over a tower record `R` over `(K, a)`, with `a` Gauss of radius `1` over `K`.
This file builds a point of the product chart of `C₂` and `a` that is `Q` on `K`, fixes `a` and
is centred for the coordinates of `C₂` followed by `a`.

## Main statements

* `Charts.Descent.PushView.IsPushCoreView.absVal_QK_of_isMonomial`: `Q` keeps the absolute value
  of the monomials of `C₂` in its ring; in particular `|Q ν₂| = |ν₂|`.
* `Charts.Descent.PushView.IsPushCoreView.exists_centredPt_of`: the centred point on `C₂` at a
  Gauss tuple `b` over `K`, mapping `b` to a Gauss tuple `b'` over `Q(K)`.
* `Charts.Descent.PushView.IsPushCoreView.exists_centredPt`: the case `b = b' = a`.

## The proofs

On the ring of `C₂`, which lies in the ring of `C₃`, `Q` maps into the closed unit ball and keeps
the open unit ball. On the affine model it also reflects the open unit ball: if `|b| = 1` then
`b⁻¹` is in the ring of `C₂`, so `|Q b| ≤ 1` and `|Q b⁻¹| ≤ 1` force `|Q b| = 1`.

The tuple `a` is Gauss of radius `1` over `Q(K)`, so `Q` on `K` extends to `K(a)` with `a ↦ a`.
An element of the model of the product chart is `∑ b_d a^d` with `b_d` in the model of `C₂`. By
the two Gauss properties its absolute value is `max |b_d|` and that of its image is
`max |Q b_d|`, which gives the two centred bounds on the model and then on its local ring.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A finite supremum of values `g d ≤ 1` is `≤ 1`, and it is `< 1` exactly when the supremum of
values `f d` with `g d < 1 ↔ f d < 1` is. -/
private theorem sup_le_one_and_lt_iff {ι : Type*} (s : Finset ι) {f g : ι → ℝ≥0}
    (h : ∀ d, g d ≤ 1 ∧ (g d < 1 ↔ f d < 1)) : s.sup g ≤ 1 ∧ (s.sup g < 1 ↔ s.sup f < 1) := by
  have h0 : (⊥ : ℝ≥0) < 1 := by simp
  refine ⟨Finset.sup_le_iff.2 fun d _ => (h d).1, ?_⟩
  rw [Finset.sup_lt_iff h0, Finset.sup_lt_iff h0]
  exact forall₂_congr fun d _ => (h d).2

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView

namespace IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- On a push, `Q` maps the ring of `C₂` into the closed unit ball, and its elements of absolute
value `< 1` into the open one. -/
theorem absVal_QK_le_one (b : K) (hb : (b : Ω) ∈ R.C₂.ring) :
    absVal (P.QK b) ≤ 1 ∧ (absVal (b : Ω) < 1 → absVal (P.QK b) < 1) :=
  hP.absVal_Q_le_one (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) b)
    ((R.h₃ true).ring_le hb)

/-- **Monomials of `C₂` keep their absolute value.** On a push, `|Q m| = |m|` for a monomial `m`
of `C₂` in its ring. -/
theorem absVal_QK_of_isMonomial (b : K) (hb : (b : Ω) ∈ R.C₂.ring) (hm : IsMonomial R.C₂ b) :
    absVal (P.QK b) = absVal (b : Ω) :=
  hP.absVal_Q_of_isMonomial (IntermediateField.inclusion (le_adjoinTuple K ![P.u]) b)
    ((R.h₃ true).ring_le hb) (Chart.Dominates.isMonomial R.mono.2.1.toIsRegularLocalChart
      R.mono.2.2.1.toIsRegularLocalChart (R.h₃ true).dom hm)

/-- On a push, `|Q ν₂| = |ν₂|`. -/
theorem absVal_QK_ν₂ : absVal (P.QK (R.ν₂ : K)) = absVal ((R.ν₂ : K) : Ω) :=
  hP.absVal_QK_of_isMonomial (R.ν₂ : K) R.ν₂.2 (R.h₂ true).mono

/-- On the affine model of `C₂`, `|Q b| ≤ 1`, and `|Q b| < 1` exactly when `|b| < 1`. -/
theorem absVal_QK_model {b : K} (hb : (b : Ω) ∈ R.C₂.model) :
    absVal (P.QK b) ≤ 1 ∧ (absVal (P.QK b) < 1 ↔ absVal (b : Ω) < 1) := by
  obtain ⟨h1, h2⟩ := hP.absVal_QK_le_one b (mem_localRing_of_mem hb)
  refine ⟨h1, fun hlt => ?_, h2⟩
  by_contra hne
  have hb1 : absVal (b : Ω) = 1 :=
    le_antisymm (R.mono.2.1.toIsRegularLocalChart.model.2.2.2 _ hb) (not_lt.1 hne)
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb1
  have hinv := (hP.absVal_QK_le_one b⁻¹
    (mem_localRing.2 ⟨1, R.C₂.model.one_mem, b, hb, hb1, by simp⟩)).1
  have hmul : absVal (P.QK b) * absVal (P.QK b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb0, map_one, map_one]
  have h11 := (mul_le_of_le_one_right' hinv).trans_lt hlt
  rw [hmul] at h11
  exact lt_irrefl 1 h11

/-- **The centred point on `C₂` at a Gauss tuple.** On a push, for `b` Gauss of radius `1` over `K`
and `b'` Gauss of radius `1` over `Q(K)`, there is a point of the product chart of `C₂` and `b` that
is centred for the coordinates of `C₂` followed by `b`, equals `Q` on the ring of `C₂` and maps `b`
to `b'`. -/
theorem exists_centredPt_of {M : ℕ} {b b' : Fin M → HahnSeries ℝ κ}
    (hb : IsGaussTuple K b fun _ => 1) (hb' : IsGaussTuple P.QK.fieldRange b' fun _ => 1) :
    ∃ π : ChartPt R.C₂ b, IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart b) π ∧
      (∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ b f) = P.QK (f : K)) ∧
      ∀ i (x : (productChart R.C₂ b).ring), (x : Ω) = b i → π x = b' i := by
  classical
  have hC := R.mono.2.1.toIsRegularLocalChart
  obtain ⟨Qa, hQa1, hQa2⟩ :=
    exists_extend_adjoinTuple_of_isGaussTuple (fun _ => one_pos) hb P.QK hb'
  have hmK : ((productChart R.C₂ b).model : Set Ω) ⊆ adjoinTuple K b := fun x hx =>
    Algebra.adjoin_le (S := (adjoinTuple K b).toSubalgebra) (Set.union_subset
      (fun y hy => le_adjoinTuple K b (hC.model.2.1 hy))
      (Set.range_subset_iff.2 fun i => mem_adjoinTuple K b i)) hx
  have hsub : (productChart R.C₂ b).ring ≤ (adjoinTuple K b).toSubalgebra := fun _ hx =>
    Chart.ring_subset_of_model_subset hmK hx
  -- Elements of the model are `∑ e_d b^d` with `e_d` in the model of `C₂`.
  let S : Subalgebra k K := R.C₂.model.comap K.val
  set Ψ : MvPolynomial (Fin M) S →+* Ω :=
    MvPolynomial.eval₂Hom ((algebraMap K Ω).comp (S.val : S →+* K)) b with hΨ
  have hdec : ∀ x ∈ (productChart R.C₂ b).model, ∃ ψ, Ψ ψ = x := by
    intro x hx
    have hx' : x ∈ Algebra.adjoin k ((R.C₂.model : Set Ω) ∪ Set.range b) := hx
    have hm : ∀ y ∈ R.C₂.model, y ∈ Ψ.rangeS := fun y hy => RingHom.mem_rangeS.2
      ⟨MvPolynomial.C ⟨⟨y, hC.model.2.1 hy⟩, hy⟩, by rw [hΨ, MvPolynomial.eval₂Hom_C]; rfl⟩
    refine RingHom.mem_rangeS.1 (Algebra.adjoin_induction (p := fun y _ => y ∈ Ψ.rangeS) ?_
      (fun c => hm _ (R.C₂.model.algebraMap_mem c)) (fun _ _ _ _ => add_mem)
      (fun _ _ _ _ => mul_mem) hx')
    rintro y (hy | ⟨i, rfl⟩)
    · exact hm y hy
    · exact RingHom.mem_rangeS.2 ⟨MvPolynomial.X i, by rw [hΨ, MvPolynomial.eval₂Hom_X']⟩
  -- The values of `Qa` on such sums.
  set Φ : MvPolynomial (Fin M) S →+* adjoinTuple K b := MvPolynomial.eval₂Hom
    ((IntermediateField.inclusion (le_adjoinTuple K b) : K →+* adjoinTuple K b).comp
      (S.val : S →+* K)) (fun i => ⟨b i, mem_adjoinTuple K b i⟩) with hΦd
  have hΦ : ((adjoinTuple K b).val : adjoinTuple K b →+* Ω).comp Φ = Ψ := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) fun i => ?_
    · rw [RingHom.comp_apply, hΦd, hΨ, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      rfl
    · rw [RingHom.comp_apply, hΦd, hΨ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      rfl
  have hQΦ : (Qa : adjoinTuple K b →+* Ω).comp Φ =
      MvPolynomial.eval₂Hom ((P.QK : K →+* Ω).comp (S.val : S →+* K)) b' := by
    refine MvPolynomial.ringHom_ext (fun s => ?_) fun i => ?_
    · rw [RingHom.comp_apply, hΦd, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
      exact hQa1 _
    · rw [RingHom.comp_apply, hΦd, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      exact hQa2 i
  -- The two Gauss properties on the model.
  have hmodel : ∀ x (hx : x ∈ (productChart R.C₂ b).model), absVal (Qa ⟨x, hmK hx⟩) ≤ 1 ∧
      (absVal (Qa ⟨x, hmK hx⟩) < 1 ↔ absVal x < 1) := by
    intro x hx
    obtain ⟨ψ, rfl⟩ := hdec x hx
    have hv : Qa ⟨Ψ ψ, hmK hx⟩ =
        MvPolynomial.eval₂ ((P.QK : K →+* Ω).comp (S.val : S →+* K)) b' ψ := by
      rw [← MvPolynomial.coe_eval₂Hom, ← hQΦ, RingHom.comp_apply]
      exact congrArg Qa (Subtype.ext (congrArg (· ψ) hΦ).symm)
    have hK := hb (MvPolynomial.map (S.val : S →+* K) ψ)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← MvPolynomial.coe_eval₂Hom, ← hΨ] at hK
    have hQK := (isGaussTuple_fieldRange_iff P.QK b' fun _ => 1).1 hb'
      (MvPolynomial.map (S.val : S →+* K) ψ)
    rw [MvPolynomial.eval₂_map] at hQK
    rw [hv, hQK, hK]
    refine sup_le_one_and_lt_iff _ fun d => ?_
    simp only [MvPolynomial.coeff_map, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    exact hP.absVal_QK_model (ψ.coeff d).2
  let π : ChartPt R.C₂ b :=
    Qa.comp (Subalgebra.inclusion (T := (adjoinTuple K b).toSubalgebra) hsub)
  -- The centred bounds on the ring, a local ring of the model.
  have hring : ∀ f : (productChart R.C₂ b).ring,
      absVal (π f) ≤ 1 ∧ (absVal (f : Ω) < 1 → absVal (π f) < 1) := by
    intro f
    obtain ⟨g, hg, s, hs, hs1, hf⟩ := mem_localRing.1 f.2
    have hdiv : π f = Qa ⟨g, hmK hg⟩ / Qa ⟨s, hmK hs⟩ := by
      show Qa (Subalgebra.inclusion hsub f) = _
      rw [← map_div₀]
      exact congrArg Qa (Subtype.ext hf)
    obtain ⟨hg1, hg2⟩ := hmodel g hg
    obtain ⟨hs1', hs2'⟩ := hmodel s hs
    have hQs : absVal (Qa ⟨s, hmK hs⟩) = 1 :=
      le_antisymm hs1' (not_lt.1 fun h => (hs2'.1 h).ne hs1)
    rw [hdiv, map_div₀, hQs, div_one, hf, map_div₀, hs1, div_one]
    exact ⟨hg1, hg2.2⟩
  refine ⟨π, ⟨fun f _ => (hring f).1, fun f hf => (hring f).2 hf, ?_⟩, fun f => hQa1 f,
    fun i x hx => ?_⟩
  · rintro (i | j)
    · have hzK := Chart.ring_subset_of_model_subset hC.model.2.1 (hC.z_mem i)
      exact (congrArg absVal (hQa1 ⟨R.C₂.z i, hzK⟩)).trans
        (hP.absVal_QK_of_isMonomial ⟨R.C₂.z i, hzK⟩ (hC.z_mem i) (isMonomial_z (C := R.C₂) i))
    · exact (congrArg absVal (hQa2 j)).trans ((hb'.absVal_eq j).trans (hb.absVal_eq j).symm)
  · show Qa (Subalgebra.inclusion hsub x) = b' i
    rw [← hQa2 i]
    exact congrArg Qa (Subtype.ext hx)

/-- **The centred point on `C₂`.** On a push with `a` Gauss of radius `1` over `K`, there is a
point of the product chart of `C₂` and `a` that is centred for the coordinates of `C₂` followed
by `a`, equals `Q` on the ring of `C₂` and fixes `a`. -/
theorem exists_centredPt (ha : IsGaussTuple K a fun _ => 1) :
    ∃ π : ChartPt R.C₂ a, IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π ∧
      (∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K)) ∧
      ∀ i (x : (productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i := by
  -- `a` is Gauss of radius `1` over `Q(K)`.
  have hQ : IsGaussTuple P.QK.fieldRange a fun _ => 1 := by
    have h := (hP.isGaussTuple_later_adjoin ha).comp (Fin.castAdd_injective N R.e)
    rw [show Fin.append a P.c ∘ Fin.castAdd R.e = a from funext (Fin.append_left a P.c)] at h
    exact h.mono (le_adjoinTuple P.field ![P.u])
  exact hP.exists_centredPt_of ha hQ

end IsPushCoreView

end PushView

end Descent

end Singularity.Charts
