/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PatchCompose
import Singularity.Charts.Proof.ThetaPushConjugate

/-!
# The letters after the push stay in the henselization of the image

Let `g_t` be a letter of the datum and `Q` the push point. If `g_t` maps the ring `R₁` of a monomial
chart of `K` into the henselized chart ring `H(C, a)` of the tower, then `Q(g_t x)` lies in the
henselization of `Q(K)(a)` for every `x ∈ K(a)`.

On `H(C, a)` the push point is the tower at `s′ / u` over the inclusion, a ball point and so a local
contraction. It sends the generators `k[R_C, a]` of `H(C, a)` into `Q(K(a))`, so it sends `H(C, a)`
into the Hensel closed ring `Q(K(a))^h ∩ 𝒪`. Then `Q(g_t x)` lies in `Q(K(a))^h` for `x ∈ R₁` and for
`x = a_i`, hence on `k[R₁, a]` and on its field of fractions, which contains `K(a)`.

## Main results

* `Charts.ThetaPush.Qf_mem_henselizationField`: `Q` maps `H(C, a)` into `Q(K(a))^h`.
* `Charts.ThetaPush.push_letter_mem_henselization`: `Q(g_t x) ∈ Q(K(a))^h` for `x ∈ K(a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The generators `k[R_C, a]` of the chart ring of a chart `C` of `L` lie in `L(a)`. -/
theorem closure_chart_le_adjoinTuple {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤ (adjoinTuple L a).toSubring :=
  Subring.closure_le.2 (Set.union_subset (fun _ hx => le_adjoinTuple L a (hC.model.localRing_subset hx))
    (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple L a i))

/-- The generators `k[R_C, a]` of the chart ring lie in `𝒪` when `|a_i| ≤ 1`. -/
theorem closure_chart_le_integer {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → HahnSeries ℝ κ} (ha : ∀ i, absVal (a i) ≤ 1) :
    Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a) ≤ (absVal (κ := κ)).integer :=
  Subring.closure_le.2 (Set.union_subset (fun _ hx => hC.model.absVal_le_one hx)
    (by rintro _ ⟨i, rfl⟩; exact ha i))

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ} (P : ThetaPush D T)

/-- The push point on `H(C, a)` takes its values in `Q(K(a))^h`. -/
theorem Qf_mem_henselizationField (hP : P.IsPushCore) {y : HahnSeries ℝ κ}
    (hy : y ∈ chartHensel T.H.C D.a) (hyh : y ∈ hensRing D) :
    P.Qf y ∈ henselizationField (P.imageAdjoin hP) := by
  set σ := T.eval (chartHenselSubring T.H.C' D.a).subtype fun i => P.s' i / P.u
  have hB : IsBallPoint k (chartHenselSubring T.H.C D.a) T.H.C.z 0 σ :=
    T.ballPoint _ (IsBallPoint.subtype _ T.H.chart'.z_ne_zero 0) _ (P.absVal_div_le_ρ hP)
  have hint := hensClosure_le_integer (closure_chart_le_integer T.H.chart.toIsRegularLocalChart T.H.a_le)
  have hσ : IsLocalContraction σ :=
    ⟨fun x => hB.absVal_map_le_one (hint x.2), fun _ hx => hB.absVal_map_lt_one hx⟩
  have hDT : ∀ x (hx : x ∈ Subring.closure ((T.H.C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a)),
      σ ⟨x, le_hensClosure _ hx⟩ ∈ (henselizationField (P.imageAdjoin hP)).toSubalgebra.toSubring ⊓
        (absVal (κ := κ)).integer := by
    intro x hx
    have hxK := closure_chart_le_adjoinTuple T.H.chart.toIsRegularLocalChart D.a hx
    have hxh := adjoinTuple_le_hensRing D hxK
    refine Subring.mem_inf.2 ⟨?_, hB.absVal_map_le_one (hint (le_hensClosure _ hx))⟩
    have hQ : P.Qf x ∈ P.imageAdjoin hP := P.mem_imageAdjoin hP ⟨x, hxK⟩
    rw [P.Qf_apply_of_mem hxh, hP.Q_eq x hxh (le_hensClosure _ hx)] at hQ
    exact le_henselizationField _ hQ
  have hR : y ∈ chartHenselSubring T.H.C D.a := hy
  have hmem := map_hensClosure_mem hσ (isHenselClosed_henselization_integer _) hDT ⟨y, hR⟩
  rw [P.Qf_apply_of_mem hyh, hP.Q_eq y hyh hR]
  exact (Subring.mem_inf.1 hmem).1

/-- On `k[R₁, a]` for the ring `R₁` of a monomial chart of `K` whose ring the letters map into
`H(C, a)`, the push point after a letter takes its values in `Q(K(a))^h`.

The hypothesis LettersEnter fails for the C₁ tower on the char p models, so this lemma has no
known nontrivial instance; kept only for history. -/
@[deprecated "the hypothesis LettersEnter fails on the char p models" (since := "2026-12-14")]
theorem letterPush_mem_henselizationField (hP : P.IsPushCore)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} (hD : D.IsFlatDatum G n)
    {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁) (hE : T.LettersEnter C₁) (t : Fin D.q)
    {y : HahnSeries ℝ κ} (hy : y ∈ Algebra.adjoin k ((C₁.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a))
    (hyK : y ∈ adjoinTuple D.field D.a) :
    P.letterPush (hD.flow t) ⟨y, hyK⟩ ∈ henselizationField (P.imageAdjoin hP) := by
  set S : Set (HahnSeries ℝ κ) := (C₁.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a
  have hSK : Algebra.adjoin k S ≤ (adjoinTuple D.field D.a).toSubalgebra := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun z hz => le_adjoinTuple D.field D.a (hC₁.model.localRing_subset hz)
    · rintro _ ⟨i, rfl⟩
      exact mem_adjoinTuple D.field D.a i
  have hring : ∀ z ∈ C₁.ring, ∀ hz : z ∈ adjoinTuple D.field D.a,
      P.letterPush (hD.flow t) ⟨z, hz⟩ ∈ henselizationField (P.imageAdjoin hP) := fun z hz hzK => by
    rw [P.letterPush_apply (hD.flow t)]
    exact P.Qf_mem_henselizationField hP (hE t z hz).1 (mem_hensRing_of_isGenericFlow (hD.flow t) hzK)
  suffices h : P.letterPush (hD.flow t) ⟨y, hSK hy⟩ ∈ henselizationField (P.imageAdjoin hP) from h
  clear hyK
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | ⟨i, rfl⟩
    · exact hring z hz _
    · obtain ⟨-, hfix, -⟩ := hD.flow t
      have hQ : P.Qf (D.a i) ∈ P.imageAdjoin hP :=
        P.mem_imageAdjoin hP ⟨D.a i, mem_adjoinTuple D.field D.a i⟩
      rw [P.letterPush_apply (hD.flow t), hfix i]
      exact le_henselizationField _ hQ
  | algebraMap c => exact hring _ (C₁.ring.algebraMap_mem c) _
  | add x z hx hz ihx ihz =>
    have h : P.letterPush (hD.flow t) ⟨x + z, hSK (add_mem hx hz)⟩ =
        P.letterPush (hD.flow t) ⟨x, hSK hx⟩ + P.letterPush (hD.flow t) ⟨z, hSK hz⟩ := by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (by simp))
    rw [h]
    exact add_mem ihx ihz
  | mul x z hx hz ihx ihz =>
    have h : P.letterPush (hD.flow t) ⟨x * z, hSK (mul_mem hx hz)⟩ =
        P.letterPush (hD.flow t) ⟨x, hSK hx⟩ * P.letterPush (hD.flow t) ⟨z, hSK hz⟩ := by
      rw [← map_mul]
      exact congrArg _ (Subtype.ext (by simp))
    rw [h]
    exact mul_mem ihx ihz

/-- **The letters after the push stay in the henselization of the image.** If the letters map the
ring of a monomial chart of `K` into `H(C, a)`, then `Q(g_t x) ∈ Q(K(a))^h` for every `x ∈ K(a)`.

The hypothesis LettersEnter fails for the C₁ tower on the char p models, so this lemma has no
known nontrivial instance; kept only for history. -/
@[deprecated "the hypothesis LettersEnter fails on the char p models" (since := "2026-12-14")]
theorem push_letter_mem_henselization (hP : P.IsPushCore)
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} (hD : D.IsFlatDatum G n)
    {C₁ : Chart k κ} (hC₁ : IsMonomialChart D.field C₁) (hE : T.LettersEnter C₁) (t : Fin D.q) :
    ∀ x ∈ adjoinTuple D.field D.a, P.Qf (D.g t x) ∈ henselization (P.imageAdjoin hP) := by
  intro x hxK
  set S : Set (HahnSeries ℝ κ) := (C₁.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a
  have hSK : Algebra.adjoin k S ≤ (adjoinTuple D.field D.a).toSubalgebra := by
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun z hz => le_adjoinTuple D.field D.a (hC₁.model.localRing_subset hz)
    · rintro _ ⟨i, rfl⟩
      exact mem_adjoinTuple D.field D.a i
  have hAS : Algebra.adjoin k ((C₁.model : Set (HahnSeries ℝ κ)) ∪ Set.range D.a) ≤
      Algebra.adjoin k S :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (model_le_localRing C₁.model))
  obtain ⟨r, hr, s, hs, hrs⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (adjoinTuple_le_adjoin_model hC₁.model D.a hxK)
  have hxe : (⟨x, hxK⟩ : adjoinTuple D.field D.a) = ⟨r, hSK (hAS hr)⟩ / ⟨s, hSK (hAS hs)⟩ :=
    Subtype.ext (by simp [hrs])
  have hmem : P.letterPush (hD.flow t) ⟨x, hxK⟩ ∈ henselizationField (P.imageAdjoin hP) := by
    rw [hxe, map_div₀]
    exact div_mem (P.letterPush_mem_henselizationField hP hD hC₁ hE t (hAS hr) _)
      (P.letterPush_mem_henselizationField hP hD hC₁ hE t (hAS hs) _)
  rw [P.letterPush_apply (hD.flow t)] at hmem
  rw [← coe_henselizationField]
  exact hmem

end ThetaPush

end Singularity.Charts
