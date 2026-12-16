/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPushTorusU
import Singularity.Charts.Proof.ThetaPushLetter
import Singularity.Charts.Ascent
import Singularity.Charts.GaussExtension

/-!
# Local monomialization of the later field of a push

The push point `Q` sends `K` into the closure of `K(a)(s′ / u)`: on the Henselian ring of the chart
it is the chart tower at `s′ / u`, whose values are limits from `K(a)(s′ / u)`, and every element of
`K` is a quotient of elements of the affine model of the chart. Since `(u, s′, c)` is a Gauss tuple
over `K(a)`, the tuple `c` is a Gauss tuple of radius `1` over `K(a)(u, s′)`, and so over
`Q(K)(u)(a)`, whose elements are limits from `K(a)(u, s′)`.

The later field is `K₀′(T′)` with `K₀′ = Q(K₀)` and `T′ = (Q ∘ T, u)`. The field `K₀′` is the image
of `K₀` under a `k`-embedding, so it is finitely generated and has local monomialization. When the
later tuple is a Gauss tuple of radius `1` over the later field, the compatible letters over the torus
letters of the datum and the torus flow of `u` are isometric torus flows for every later variable,
so `T′` is a Gauss tuple over `K₀′`, and local monomialization ascends to the later field.

## Main results

* `Charts.ThetaPush.Qf_mem_limitClosure`: `Q(K)` lies in the closure of `K(a)(s′ / u)`.
* `Charts.ThetaPush.isGaussTuple_c`: `c` is a Gauss tuple of radius `1` over `Q(K)(u)(a)`.
* `Charts.ThetaPush.isGaussTuple_later_T`: the later variables are a Gauss tuple over `K₀′`.
* `Charts.ThetaPush.hasLM_later`: the later field has local monomialization.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- `Q` takes quotients in `K` to quotients. -/
theorem Qf_div (hP : P.IsPushCore) {x y : HahnSeries ℝ κ} (hx : x ∈ D.field) (hy : y ∈ D.field) :
    P.Qf (x / y) = P.Qf x / P.Qf y := by
  have h := map_div₀ (P.pushOn hP (le_adjoinTuple D.field D.a)) ⟨x, hx⟩ ⟨y, hy⟩
  simpa only [P.pushOn_apply, IntermediateField.coe_div] using h

/-- **The push of `K` is a limit from `K(a)(s′ / u)`.** On the affine model of the chart `C` of the
tower, `Q` is the tower at `s′ / u`, whose values are limits from `K(a)(s′ / u)`; every element of
`K` is a quotient of two elements of the model. -/
theorem Qf_mem_limitClosure (hP : P.IsPushCore) {f : HahnSeries ℝ κ} (hf : f ∈ D.field) :
    P.Qf f ∈ limitClosure (adjoinTuple (adjoinTuple D.field D.a) fun i => P.s' i / P.u) := by
  have hA := T.H.chart.model
  have hm : ∀ x ∈ T.H.C.model,
      P.Qf x ∈ limitClosure (adjoinTuple (adjoinTuple D.field D.a) fun i => P.s' i / P.u) := by
    intro x hx
    have hxR : x ∈ chartHenselSubring T.H.C D.a :=
      le_hensClosure _ (Subring.subset_closure (Or.inl (model_le_localRing _ hx)))
    rw [P.Qf_apply_of_mem (adjoinTuple_le_hensRing D (le_adjoinTuple _ _ (hA.2.1 hx))),
      hP.Q_eq _ _ hxR]
    exact mem_limitClosure.2 (T.closure _ ⟨x, hxR⟩)
  obtain ⟨x, hx, y, hy, -, rfl⟩ := hA.2.2.1 f hf
  rw [P.Qf_div hP (hA.2.1 hx) (hA.2.1 hy)]
  exact div_mem (hm x hx) (hm y hy)

/-- The indices of `(u, s′)` and of `c` in the Gauss tuple `(u, s′, c)` of the push. -/
private def splitIndex (e : ℕ) : Fin (e + 1) ⊕ Fin e → Fin (e + e + 1) :=
  Sum.elim (Fin.castLE (by omega)) fun i => (Fin.natAdd e i).succ

private theorem splitIndex_injective (e : ℕ) : Function.Injective (splitIndex e) := by
  rintro (i | i) (j | j) h <;> simp only [splitIndex, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
    Fin.val_castLE, Fin.val_succ, Fin.val_natAdd, Sum.inl.injEq, Sum.inr.injEq] at h ⊢ <;> omega

/-- The Gauss tuple `(u, s′, c)` of the push, split as `((u, s′), c)`. -/
theorem isGaussTuple_split (hP : P.IsPushCore) :
    IsGaussTuple (adjoinTuple D.field D.a)
      (Sum.elim (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s') P.c)
      (Sum.elim (Fin.cons (α := fun _ => ℝ≥0) P.r 1) fun _ => 1) := by
  have h := hP.gauss.comp (splitIndex_injective e)
  have hw : (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u (Fin.append P.s' P.c)) ∘ splitIndex e =
      Sum.elim (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s') P.c := by
    funext x
    rcases x with j | i
    · induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        change Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u (Fin.append P.s' P.c)
          (Fin.castAdd e j).succ = _
        simp [Fin.append_left]
    · change Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u (Fin.append P.s' P.c)
        (Fin.natAdd e i).succ = P.c i
      rw [Fin.cons_succ, Fin.append_right]
  have hr : (Fin.cons (α := fun _ => ℝ≥0) P.r 1) ∘ splitIndex e =
      Sum.elim (Fin.cons (α := fun _ => ℝ≥0) P.r 1) fun _ => 1 := by
    funext x
    rcases x with j | i
    · induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        change Fin.cons (α := fun _ => ℝ≥0) P.r 1 (Fin.castAdd e j).succ = _
        simp
    · simp [splitIndex]
  rw [hw, hr] at h
  exact h

/-- `c` is a Gauss tuple of radius `1` over `K(a)(u, s′)`. -/
theorem isGaussTuple_c_adjoin (hP : P.IsPushCore) :
    IsGaussTuple (adjoinTuple (adjoinTuple D.field D.a) (Fin.cons (α := fun _ => HahnSeries ℝ κ)
      P.u P.s')) P.c fun _ => 1 :=
  (P.isGaussTuple_split hP).of_sumElim

/-- **The `c` part of the later Gauss tuple.** `c` is a Gauss tuple of radius `1` over
`Q(K)(u)(a)`: every element of that field is a limit from `K(a)(u, s′)`, since `Q(K)` is a limit
from `K(a)(s′ / u)`. -/
theorem isGaussTuple_c (hP : P.IsPushCore) :
    IsGaussTuple (adjoinTuple (adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) ![P.u])
      D.a) P.c fun _ => 1 := by
  set E := adjoinTuple (adjoinTuple D.field D.a) (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s')
  have hu : P.u ∈ E := mem_adjoinTuple _ (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s') 0
  have hs : ∀ i, P.s' i ∈ E := fun i => by
    simpa using mem_adjoinTuple _ (Fin.cons (α := fun _ => HahnSeries ℝ κ) P.u P.s') i.succ
  have hsE : adjoinTuple (adjoinTuple D.field D.a) (fun i => P.s' i / P.u) ≤ E :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (le_adjoinTuple _ _) (by
      rintro _ ⟨i, rfl⟩
      exact div_mem (hs i) hu))
  have hQ : IntermediateField.adjoin k (P.Qf '' D.field) ≤ limitClosure E :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨f, hf, rfl⟩
      exact limitClosure_mono hsE (P.Qf_mem_limitClosure hP hf))
  have hle : adjoinTuple (adjoinTuple (IntermediateField.adjoin k (P.Qf '' D.field)) ![P.u]) D.a ≤
      limitClosure E := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun x hx => ?_) ?_)
    · refine (IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun y hy => hQ hy) ?_)) hx
      rintro _ ⟨i, rfl⟩
      rw [Fin.fin_one_eq_zero i]
      exact le_limitClosure E hu
    · rintro _ ⟨i, rfl⟩
      exact le_limitClosure E (le_adjoinTuple _ _ (mem_adjoinTuple D.field D.a i))
  exact (P.isGaussTuple_c_adjoin hP).of_limit fun f hf => hle hf

/-- **`K₀′` has local monomialization.** It is the image of `K₀` under `Q`. -/
theorem hasLM_later_K₀ (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n) : HasLM P.later.K₀ := by
  have h := hD.lm (P.pushOn hP ((le_adjoinTuple D.K₀ D.T).trans (le_adjoinTuple D.field D.a)))
  rwa [P.pushOn_fieldRange] at h

/-- `K₀′` is finitely generated over `k`. -/
theorem later_K₀_fg (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n) : P.later.K₀.FG := by
  have h := fg_fieldRange hD.fg
    (P.pushOn hP ((le_adjoinTuple D.K₀ D.T).trans (le_adjoinTuple D.field D.a)))
  rwa [P.pushOn_fieldRange] at h

/-- The later variables are nonzero: `Q` is injective on `K`, and `|u| = r > 0`. -/
theorem later_T_ne_zero (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n) (i : Fin (D.j + 1)) : P.later.T i ≠ 0 := by
  induction i using Fin.lastCases with
  | last =>
    have hu : absVal P.u = P.r := by simpa using hP.gauss_u.absVal_eq 0
    have hlast : P.later.T (Fin.last D.j) = P.u := by simp [later]
    rw [hlast]
    intro h
    rw [h, map_zero] at hu
    exact hP.r_pos.ne hu
  | cast j =>
    have hj : P.later.T (Fin.castSucc j) = P.Qf (D.T j) := by simp [later]
    have hK := le_adjoinTuple D.field D.a
    rw [hj, ← P.pushOn_apply hP hK ⟨D.T j, mem_adjoinTuple D.K₀ D.T j⟩]
    refine (map_ne_zero _).2 fun h => hD.algebraicIndependent.ne_zero j ?_
    simpa using congrArg Subtype.val h

/-- **The later variables are a Gauss tuple over `K₀′`.** If the later tuple is a Gauss tuple of
radius `1` over the later field, each later variable has an isometric torus flow: a compatible
letter over a torus letter of the datum for `Q(T_i)`, and the torus flow of `u` for `u`. -/
theorem isGaussTuple_later_T {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n) (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁) (hIso : P.IsIsometricOnChartAdjoin C₁)
    (hIII : IsGaussTuple P.later.field P.later.a fun _ => 1) :
    IsGaussTuple P.later.K₀ P.later.T fun i => absVal (P.later.T i) := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  refine isGaussTuple_of_isTorusFlow (le_adjoinTuple _ _) (mem_adjoinTuple _ _) hIII fun i => ?_
  induction i using Fin.lastCases with
  | last => exact P.exists_isometric_isTorusFlow_u (p := p) hP hD h0 h1 hIII
  | cast j =>
    obtain ⟨t, htor⟩ := hD.torus j
    obtain ⟨g, hg⟩ := P.exists_isCompatibleLetter (p := p) hP hD h0 h1 hC₁ hIso t
    have hk : FixesGround k (D.g t) := fun c => htor.1 _ (D.K₀.algebraMap_mem c)
    exact ⟨g, hg.1, hg.isTorusFlow P hP (hg.fixesGround P hP hk) htor⟩

/-- **Local monomialization of the later field.** If the later tuple is a Gauss tuple of radius `1`
over the later field, then `K₀′(T′)` has local monomialization (Theorem 20.4.1 of Volume 10 over
the finitely generated field `K₀′`). -/
theorem hasLM_later {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (hP : P.IsPushCore) {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsFlatDatum G n) (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁) (hIso : P.IsIsometricOnChartAdjoin C₁)
    (hIII : IsGaussTuple P.later.field P.later.a fun _ => 1) :
    HasLM P.later.field :=
  hasLM_gaussExtension (P.hasLM_later_K₀ hP hD) (P.later_K₀_fg hP hD)
    (P.isGaussTuple_later_T (p := p) hP hD h0 h1 hC₁ hIso hIII)
    fun i => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (P.later_T_ne_zero hP hD i))

end ThetaPush

end Singularity.Charts
