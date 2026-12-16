/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.Proof.PatchCompose
import Singularity.Charts.Proof.PushIsometry
import Singularity.Charts.Proof.ThetaExpansion

/-!
# The flow at a point that is `Q` on `K`, on sums in `u`

Let `P` be a push over a tower record `R` and `π` a centred point of the product chart of `C₂`
that is `Q` on the ring of `C₂` in `K` and fixes `a`. The values of `π` lie in `Q(K)(a)`, so the
values of its extension `Q̂` to `H(C₂, a)` lie in the henselization `Q(K)(a)^h`, and `u` is Gauss
of radius `r` over that field. So a sum `Σ_d c_d u^d` with coefficients in `Q(K)(a)^h` has the
absolute value `max_d |c_d| r^d`, and the isometry of the flow passes to such sums.

The large model, local monomialization of `K`, the Gauss property of `a` over `K`, the bound
`trdeg K(a) ≤ ℵ₀` and the centredness of `π` are hypotheses of the statements here. They are
forwarded to the later parts of item C-S4.

## Main statements

* `Charts.Tower.IsCentredPt.extendToHensel_mem_henselizationField`: the values of `Q̂` lie in the
  henselization of every field that contains the values of `π`.
* `Charts.Tower.chartPt_mem_of_mem`: a point of a product chart that sends the model and `a` into
  a field `F` sends the whole ring into `F`.
* `Charts.IsGaussTuple.absVal_sum_mul_pow_eq`: `|Σ_{d < M} y_d u^d| = max_d |y_d| r^d` at a Gauss
  element `u` of radius `r`.
* `Charts.Descent.PushView.IsPushCoreView.isGaussTuple_u_henselization`: `u` is Gauss of radius
  `r` over `Q(K)(a)^h`.
* `Charts.Descent.PushView.IsPushCoreView.absVal_sum_extendToHensel_flow`:
  `|Σ_d Q̂ (g y_d) u^d| = |Σ_d π y_d u^d|`.

## The proofs

The preimage of a Hensel closed ring under a local contraction of `Hens(D)` is Hensel closed
(`Charts.map_hensClosure_mem`), and the integers of a henselization are Hensel closed. For the
Gauss property, `(u, (a, c))` is Gauss over `Q(K)`, so `(a, u)` is, and `u` is Gauss over the
henselization of `Q(K)(a)`. The sums are then compared term by term with
`Charts.Descent.PushView.IsPushCoreView.absVal_extendToHensel_flow`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Tower

/-- **Values of `extendToHensel` at a centred point.** If `π` is centred and its values lie in
`F`, then the values of `extendToHensel π` on `H(C, a)` lie in the henselization of `F`. -/
theorem IsCentredPt.extendToHensel_mem_henselizationField {L : IntermediateField k Ω}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → Ω}
    (ha : IsGaussTuple L a fun _ => 1) (ha1 : ∀ i, absVal (a i) ≤ 1) {ι : Type*}
    {x : ι → (Monomialization.productChart C a).ring} {π : ChartPt C a} (hπ : IsCentredPt x π)
    {F : IntermediateField k Ω} (hF : ∀ f : (Monomialization.productChart C a).ring, π f ∈ F)
    (f : chartHenselSubring C a) :
    extendToHensel π f ∈ henselizationField F := by
  obtain ⟨hσ, hσπ⟩ :=
    extendToHensel_spec (hπ.existsUnique_extend_chartHensel hC ha ha1).exists
  refine (Subring.mem_inf.1 (map_hensClosure_mem hσ
    (isHenselClosed_henselization_integer F) (fun y hy => ?_) f)).1
  have hyR : y ∈ (Monomialization.productChart C a).ring :=
    (Subring.closure_le (t := (chartBaseRing C a).toSubring)).2
      ring_union_range_subset_chartBaseRing hy
  refine Subring.mem_inf.2 ⟨?_, (Valuation.mem_integer_iff _ _).2 (hσ.1 _)⟩
  change extendToHensel π (inclHens C a ⟨y, hyR⟩) ∈ henselizationField F
  rw [hσπ]
  exact le_henselizationField F (hF _)

/-- A point of the product chart of `C` and `a` that sends the model of `C` and the `a_i` into a
field `F` sends the whole ring of the product chart into `F`. -/
theorem chartPt_mem_of_mem {C : Chart k κ} {N : ℕ} {a : Fin N → Ω} (π : ChartPt C a)
    {F : IntermediateField k Ω}
    (hC : ∀ x : (Monomialization.productChart C a).ring, (x : Ω) ∈ C.model → π x ∈ F)
    (ha : ∀ i (x : (Monomialization.productChart C a).ring), (x : Ω) = a i → π x ∈ F)
    (f : (Monomialization.productChart C a).ring) : π f ∈ F := by
  have hle : (Monomialization.productChart C a).model ≤
      (F.toSubalgebra.comap π).map (Monomialization.productChart C a).ring.val := by
    refine Algebra.adjoin_le fun y hy => Subalgebra.mem_map.2 ?_
    refine ⟨⟨y, Monomialization.mem_localRing_of_mem (Algebra.subset_adjoin hy)⟩, ?_, rfl⟩
    rcases hy with hy | ⟨i, rfl⟩
    exacts [hC _ hy, ha i _ rfl]
  have hB : ∀ x : (Monomialization.productChart C a).ring,
      (x : Ω) ∈ (Monomialization.productChart C a).model → π x ∈ F := fun x hx => by
    obtain ⟨z, hz, hzx⟩ := Subalgebra.mem_map.1 (hle hx)
    rw [← Subtype.ext hzx]
    exact hz
  -- Write `f = b * s⁻¹` with `b, s` in the model and `|s| = 1`.
  obtain ⟨b, hb, s, hs, hs1, hf⟩ := mem_localRing.1 f.2
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hs1
    exact zero_ne_one hs1
  let b' : (Monomialization.productChart C a).ring := ⟨b, Monomialization.mem_localRing_of_mem hb⟩
  let s' : (Monomialization.productChart C a).ring := ⟨s, Monomialization.mem_localRing_of_mem hs⟩
  let t : (Monomialization.productChart C a).ring :=
    ⟨s⁻¹, Monomialization.inv_mem_localRing (Monomialization.mem_localRing_of_mem hs) hs1⟩
  have hst : s' * t = 1 := Subtype.ext (mul_inv_cancel₀ hs0)
  have hft : f = b' * t := Subtype.ext (hf.trans (div_eq_mul_inv b s))
  have ht : π t = (π s')⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← map_mul, hst, map_one])).symm
  rw [hft, map_mul, ht]
  exact mul_mem (hB b' hb) (inv_mem (hB s' hs))

end Tower

/-- **Sums in one Gauss element.** At a Gauss element `u` of radius `r` over `F`, a sum
`Σ_{d < M} y_d u^d` with `y_d ∈ F` has the absolute value `max_{d < M} |y_d| r^d`. -/
theorem IsGaussTuple.absVal_sum_mul_pow_eq {F : IntermediateField k Ω} {u : Ω} {r : ℝ≥0}
    (hu : IsGaussTuple F ![u] fun _ => r) (y : ℕ → F) (M : ℕ) :
    absVal (∑ d ∈ Finset.range M, (y d : Ω) * u ^ d) =
      (Finset.range M).sup fun d => absVal (y d : Ω) * r ^ d := by
  have h := hu.absVal_sum_eq
    ((Finset.range M).map ⟨fun d _ => d, fun d d' h => congrFun h 0⟩) fun n => y (n 0)
  rw [Finset.sum_map, Finset.sup_map] at h
  simp only [Fin.prod_univ_one, Fin.sum_univ_one, Matrix.cons_val_fin_one,
    Function.Embedding.coeFn_mk, Function.comp_def] at h
  exact h

namespace Descent

open Tower

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
  {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1} {R : TowerData p K a FF ℓA}

namespace PushView.IsPushCoreView

variable {P : PushView R} (hP : P.IsPushCoreView)
include hP

/-- **The new variable over `Q(K)(a)^h`.** On a push, `u` is Gauss of radius `r` over the
henselization of `Q(K)(a)` when `a` is Gauss of radius `1` over `K`. -/
theorem isGaussTuple_u_henselization (ha : IsGaussTuple K a fun _ => 1) :
    IsGaussTuple (henselizationField (adjoinTuple P.field a)) ![P.u] fun _ => P.r := by
  have h := ((hP.isGaussTuple_u.sumElim (hP.isGaussTuple_later_adjoin ha)).sumElim_swap).comp
    (f := Sum.map (Fin.castAdd R.e) id) (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _,
      Function.injective_id⟩)
  have e1 : Sum.elim (Fin.append a P.c) ![P.u] ∘ Sum.map (Fin.castAdd R.e) id =
      Sum.elim a ![P.u] := by
    funext j
    rcases j with i | i <;> simp
  have e2 : Sum.elim (fun _ : Fin (N + R.e) => (1 : ℝ≥0)) (fun _ : Fin 1 => P.r) ∘
      Sum.map (Fin.castAdd R.e) id = Sum.elim (fun _ => 1) fun _ => P.r := by
    funext j
    rcases j with i | i <;> simp
  rw [e1, e2] at h
  exact h.of_sumElim_henselization

/-- **The norm form on sums in `u`.** Under the hypotheses of `absVal_extendToHensel_flow`, for
the flow `g` of the family `t`, `|Σ_{d < M} Q̂ (g y_d) u^d| = |Σ_{d < M} π y_d u^d|`. -/
theorem absVal_sum_extendToHensel_flow [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω]
    (hLM : HasLM K) (hk : IsLarge k κ) (ha : IsGaussTuple K a fun _ => 1)
    (hF : Algebra.trdeg k (adjoinTuple K a) ≤ Cardinal.aleph0) {π : ChartPt R.C₂ a}
    (hπ : IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) π)
    (hK : ∀ f : chartSub K R.C₂, π (chartPtIncl K R.C₂ a f) = P.QK (f : K))
    (ha₂ : ∀ i (x : (Monomialization.productChart R.C₂ a).ring), (x : Ω) = a i → π x = a i)
    (t : Fin n) (M : ℕ) (y : ℕ → (Monomialization.productChart R.C₁ a).ring)
    (f' : ℕ → chartHenselSubring R.C₂ a) (hf' : ∀ d, (f' d : Ω) = (FF t).flow true (y d)) :
    absVal (∑ d ∈ Finset.range M, extendToHensel π (f' d) * P.u ^ d) =
      absVal (∑ d ∈ Finset.range M,
        restrictChartPt π (R.h₂ true).dom.ring_le (y d) * P.u ^ d) := by
  set F₀ := adjoinTuple P.field a
  have hC := R.mono.2.1.toIsRegularLocalChart
  -- The values of `π` lie in `Q(K)(a)`.
  have hπF : ∀ x, π x ∈ F₀ := by
    refine chartPt_mem_of_mem π (fun x hx => ?_) fun i x hx => ?_
    · have hxR : (x : Ω) ∈ R.C₂.ring := Monomialization.mem_localRing_of_mem hx
      let f : chartSub K R.C₂ := ⟨⟨(x : Ω), hC.model.2.1 hx⟩, mem_chartSub.2 hxR⟩
      rw [show π x = π (chartPtIncl K R.C₂ a f) from
        congrArg π (Subtype.ext (coe_chartPtIncl K R.C₂ a f).symm), hK f]
      exact le_adjoinTuple P.field a
        (show P.QK (f : K) ∈ P.field from AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · rw [ha₂ i x hx]
      exact mem_adjoinTuple P.field a i
  have hQ (d : ℕ) : extendToHensel π (f' d) ∈ henselizationField F₀ :=
    hπ.extendToHensel_mem_henselizationField hC ha (fun i => (ha.absVal_eq i).le) hπF (f' d)
  have hπ₁ (d : ℕ) :
      restrictChartPt π (R.h₂ true).dom.ring_le (y d) ∈ henselizationField F₀ := by
    rw [restrictChartPt_apply]
    exact le_henselizationField F₀ (hπF _)
  have hu := hP.isGaussTuple_u_henselization ha
  refine (hu.absVal_sum_mul_pow_eq (fun d => ⟨_, hQ d⟩) M).trans
    (Eq.trans ?_ (hu.absVal_sum_mul_pow_eq (fun d => ⟨_, hπ₁ d⟩) M).symm)
  exact Finset.sup_congr rfl fun d _ => congrArg (· * P.r ^ d)
    (hP.absVal_extendToHensel_flow hLM hk ha hF hπ hK ha₂ t (y d) (f' d) (hf' d))

end PushView.IsPushCoreView

end Descent

end Singularity.Charts
