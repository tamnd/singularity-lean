/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LogDualBound
import Singularity.Charts.Proof.ThetaStart

/-!
# Close pairs of embeddings and the close scale of a chart

Three facts for the Close form of route R1 (Statement C, B5 adapters 2 and 5).

* `Charts.Bridge.absVal_sub_le_of_mem_localRing_adjoin₂`: if `|s| ≤ 1` on `S ⊆ K`, the embedding `P`
  of `K` is isometric and `|Q s - P s| ≤ c < 1` on `S`, then `|Q f - P f| ≤ c` on the local ring of
  `k[S]`.
* `Charts.Bridge.exists_uniform_of_forall_lt_ring`: if `|Q f - P f| < 1` on the ring of a regular
  local chart `C`, then one `θu < 1` bounds `|Q f - P f|` on that ring.
* `Charts.Bridge.isCloseScale_of_lt_logJacInf`: with local monomialization, `θ` is a close scale of
  `C` once `θ < logJacInf L C ^ 4`.

## The proofs

For the first, the bound holds on `S`, on constants, on sums, and on products by
`Q(ab) - P(ab) = Q(a) (Q(b) - P(b)) + (Q(a) - P(a)) P(b)`, since `|P(b)| = |b| ≤ 1` and
`|Q(a)| ≤ 1`. For a quotient `f = a / s` with `|s| = 1` we have `|Q(s)| = 1` and
`Q(s) (Q(f) - P(f)) = (Q(a) - P(a)) - (Q(s) - P(s)) P(f)`.

For the second, the ring of `C` is the local ring of a finitely generated model, so the maximum of
`|Q g - P g|` over a finite set of generators `g` is the bound. For the third, take
`ε = logJacInf L C`: it is positive since `θ < ε ^ 4`, at most `1` since the log Jacobian against a
dominating monomial chart lies in the ring of that chart, and a lower bound by the definition of
the infimum.
-/

open NNReal

universe u

namespace Singularity.Charts.Bridge

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- If `|s| ≤ 1` on `S ⊆ K`, the `k`-embedding `P` of `K` is isometric and the `k`-embedding `Q`
of `K` stays within `c < 1` of `P` on `S`, then `Q` stays within `c` of `P` on the local ring of
`k[S]`. -/
theorem absVal_sub_le_of_mem_localRing_adjoin₂ {S : Set (HahnSeries ℝ κ)}
    {K : IntermediateField k (HahnSeries ℝ κ)} (hSK : S ⊆ K) (hS : ∀ s ∈ S, absVal s ≤ 1)
    {c : ℝ≥0} (hc : c < 1) (P Q : K →ₐ[k] HahnSeries ℝ κ)
    (hP : ∀ f : K, absVal (P f) = absVal (f : HahnSeries ℝ κ))
    (hPQ : ∀ f : K, (f : HahnSeries ℝ κ) ∈ S → absVal (Q f - P f) ≤ c) (f : K)
    (hf : (f : HahnSeries ℝ κ) ∈ localRing (Algebra.adjoin k S)) : absVal (Q f - P f) ≤ c := by
  have hBK : Algebra.adjoin k S ≤ K.toSubalgebra := Algebra.adjoin_le hSK
  have hB1 : ∀ x ∈ Algebra.adjoin k S, absVal x ≤ 1 := fun x hx => absVal_le_one_of_mem_adjoin hS hx
  have hQ1 : ∀ x : K, absVal (x : HahnSeries ℝ κ) ≤ 1 → absVal (Q x - P x) ≤ c →
      absVal (Q x) ≤ 1 := fun x hx hxc => by
    simpa using Valuation.map_add_le absVal (hxc.trans hc.le) ((hP x).trans_le hx)
  have hmul : ∀ a b : K, absVal (a : HahnSeries ℝ κ) ≤ 1 → absVal (b : HahnSeries ℝ κ) ≤ 1 →
      absVal (Q a - P a) ≤ c → absVal (Q b - P b) ≤ c → absVal (Q (a * b) - P (a * b)) ≤ c := by
    intro a b ha hb hac hbc
    rw [map_mul, map_mul, show Q a * Q b - P a * P b = Q a * (Q b - P b) + (Q a - P a) * P b by ring]
    refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul' (hQ1 a ha hac) hbc).trans_eq (one_mul c)
    · exact (mul_le_mul' hac ((hP b).trans_le hb)).trans_eq (mul_one c)
  have hT : ∀ x (hx : x ∈ Algebra.adjoin k S),
      absVal (Q ⟨x, hBK hx⟩ - P ⟨x, hBK hx⟩) ≤ c := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hPQ ⟨x, hSK hx⟩ hx
    | algebraMap r =>
      have e : (⟨algebraMap k _ r, hBK (Subalgebra.algebraMap_mem _ r)⟩ : K) = algebraMap k K r :=
        rfl
      rw [e, AlgHom.commutes, AlgHom.commutes, sub_self, map_zero]
      exact zero_le
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, hBK (add_mem hx hy)⟩ : K) = ⟨x, hBK hx⟩ + ⟨y, hBK hy⟩ := rfl
      rw [e, map_add, map_add, add_sub_add_comm]
      exact Valuation.map_add_le _ ihx ihy
    | mul x y hx hy ihx ihy =>
      have e : (⟨x * y, hBK (mul_mem hx hy)⟩ : K) = ⟨x, hBK hx⟩ * ⟨y, hBK hy⟩ := rfl
      rw [e]
      exact hmul _ _ (hB1 x hx) (hB1 y hy) ihx ihy
  have hf1 : absVal (f : HahnSeries ℝ κ) ≤ 1 := absVal_le_one_of_mem_localRing hB1 hf
  obtain ⟨a, ha, s, hs, hs1, hfas⟩ := hf
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  have hfs : f * ⟨s, hBK hs⟩ = ⟨a, hBK ha⟩ :=
    Subtype.ext (by rw [IntermediateField.coe_mul, hfas]; exact div_mul_cancel₀ a hs0)
  have hPs : absVal (P ⟨s, hBK hs⟩) = 1 := (hP _).trans hs1
  have hQs : absVal (Q ⟨s, hBK hs⟩) = 1 := by
    rw [← sub_add_cancel (Q ⟨s, hBK hs⟩) (P ⟨s, hBK hs⟩),
      Valuation.map_add_eq_of_lt_right _ ((hT s hs).trans_lt (hc.trans_eq hPs.symm)), hPs]
  have hQf := congrArg Q hfs
  have hPf := congrArg P hfs
  rw [map_mul] at hQf hPf
  have key : Q ⟨s, hBK hs⟩ * (Q f - P f) =
      (Q ⟨a, hBK ha⟩ - P ⟨a, hBK ha⟩) - (Q ⟨s, hBK hs⟩ - P ⟨s, hBK hs⟩) * P f := by
    linear_combination hQf - hPf
  calc absVal (Q f - P f) = absVal (Q ⟨s, hBK hs⟩ * (Q f - P f)) := by
        rw [map_mul, hQs, one_mul]
    _ ≤ c := by
        rw [key]
        refine Valuation.map_sub_le _ (hT a ha) ?_
        rw [map_mul, hP f]
        exact (mul_le_mul' (hT s hs) hf1).trans_eq (mul_one c)

/-- If the isometric `k`-embedding `P` and the `k`-embedding `Q` of `L` differ by less than `1` at
each element of the ring of a regular local chart `C` of `L`, then a single `θu < 1` bounds their
difference on that ring. -/
theorem exists_uniform_of_forall_lt_ring {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) (P Q : L →ₐ[k] HahnSeries ℝ κ)
    (hP : ∀ f : L, absVal (P f) = absVal (f : HahnSeries ℝ κ))
    (h : ∀ f : L, (f : HahnSeries ℝ κ) ∈ C.ring → absVal (Q f - P f) < 1) :
    ∃ θu : ℝ≥0, θu < 1 ∧ ∀ f : L, (f : HahnSeries ℝ κ) ∈ C.ring → absVal (Q f - P f) ≤ θu := by
  classical
  obtain ⟨G, hG⟩ := hC.model.1
  have hGm : ∀ g ∈ (G : Set (HahnSeries ℝ κ)), g ∈ C.model := fun g hg =>
    hG ▸ Algebra.subset_adjoin hg
  have hGL : ∀ g ∈ (G : Set (HahnSeries ℝ κ)), g ∈ L := fun g hg => hC.model.2.1 (hGm g hg)
  let F : HahnSeries ℝ κ → ℝ≥0 := fun g =>
    if hg : g ∈ L then absVal (Q ⟨g, hg⟩ - P ⟨g, hg⟩) else 0
  have hlt : G.sup F < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun g hg => by
    simp only [F, dite_eq_left (hGL g hg)]
    exact h _ (mem_localRing_of_mem (hGm g hg))
  refine ⟨G.sup F, hlt, fun f hf => ?_⟩
  refine absVal_sub_le_of_mem_localRing_adjoin₂ hGL (fun g hg => hC.model.2.2.2 g (hGm g hg))
    hlt P Q hP (fun g hg => ?_) f (by rw [hG]; exact hf)
  have h1 := Finset.le_sup (f := F) hg
  simp only [F, dite_eq_left g.2] at h1
  exact h1

/-- With local monomialization, every `θ < logJacInf L C ^ 4` is a close scale of a regular local
chart `C` of `L`, with `ε = logJacInf L C`. -/
theorem isCloseScale_of_lt_logJacInf {L : IntermediateField k (HahnSeries ℝ κ)} (hLM : HasLM L)
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {θ : ℝ≥0} (hθ : θ < logJacInf L C ^ 4) :
    IsCloseScale L C θ := by
  have hpos : 0 < logJacInf L C := pos_iff_ne_zero.2 fun h0 => by simp [h0] at hθ
  obtain ⟨C', hC', hd, -, -⟩ := hLM.exists_dominates_dominates hC hC ∅ (by simp)
  have hR' := hC'.toIsRegularLocalChart
  obtain ⟨e⟩ := hC.nonempty_idx_equiv hR'
  refine ⟨hC, _, hpos, ?_, hθ, fun Φ hΦ => ?_⟩
  · refine le_trans (csInf_le (OrderBot.bddBelow _) ?_)
      (hR'.model.absVal_le_one (Chart.Dominates.det_logJacobian_mem hC hR' hd e))
    exact ⟨C', e, _, hC', hd, isLogJacobianMatrix_logDual hR' e, rfl⟩
  · obtain ⟨C'', hC'', hd', -, had⟩ := hLM.exists_dominates_dominates hC hC Φ hΦ
    exact ⟨C'', hC'', hd', had, fun e M hM =>
      csInf_le (OrderBot.bddBelow _) ⟨C'', e, M, hC'', hd', hM, rfl⟩⟩

end Singularity.Charts.Bridge
