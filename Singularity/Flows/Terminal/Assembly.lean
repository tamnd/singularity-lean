/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Questions
import Singularity.Flows.Terminal.Bridge
import Singularity.Flows.Terminal.ConvergentFamily
import Singularity.Flows.Terminal.Ranks
import Singularity.Flows.Terminal.SliceThick
import Singularity.Flows.Terminal.Weierstrass

/-!
# Statement F implies Statement T

Item T8 of the passage from Statement F to Statement T, the answer to Question 25.2.2 of Volume 10 of the handbook (Section 19.3). Let `k` be a perfect field of characteristic `p` over which Statement `F_n` holds. Then Statement `T_n` holds over `k`: every function field `L` in the big field `Ω` with `trdeg_k L ≤ n`, positive corank and bounded derivations has a terminal pair `(l, W)`.

## Main results

* `Singularity.Monomialization.statementT_of_approximateAdditiveFlowOver`: Statement `F_n(k)` gives Statement `T_n` over `k`.
* `Singularity.questionFToT`: the answer to Question 25.2.2 is yes.

## The proof

Statement F gives an approximate additive flow `θ` on `L` for the absolute value of `Ω` (item T1, `exists_flow_of_approximateAdditiveFlowOver`). Item T7 gives a finite set `S` of nonzero elements of `L` that determines the ranks, and we add one element `f` of `L` with `|f| ≠ 1`. Item T4 makes `θ` a convergent stable family on the localization `A` of a finitely generated algebra at its elements of index zero, with bounded dual derivations and fraction field `L`, in which the elements of `S` and `f` lie and have index zero. Item T5 gives a Weierstrass divisor `W`, and item T6 a finitely generated subfield `l` of `L^h` with `trdeg_k l + 1 = trdeg_k L` and `l(W)^h = L^h` that approximates every element of index zero of `A`. So `l` approximates the elements of `S`, which gives `rr(l) = rr(L)` and `s(l) = s(L)`, and it approximates `f`, which gives an element of `l` with absolute value `|f|`, so `l` is a function field in `Ω`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

/-- **Item T8, Statement F implies Statement T.** Let `k` be a perfect field of characteristic `p` over which Statement `F_n` holds. Then Statement `T_n` holds over `k`. -/
theorem statementT_of_approximateAdditiveFlowOver {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]
    [PerfectField k] [CharP k p] {n : ℕ} (hF : ApproximateAdditiveFlowOver p k n) :
    StatementT k n := by
  classical
  intro κ _ _ hκ L hL hn hc hB
  have : PerfectRing k p := PerfectField.toPerfectRing p
  have := hκ.isAlgClosed
  obtain ⟨θ, Λ, hθ⟩ := exists_flow_of_approximateAdditiveFlowOver hF hL hn hc hB
  obtain ⟨S, hS0, hSr⟩ := exists_finset_determining_ranks_of_fg hL.1
  obtain ⟨f, hfL, hf0, hf1⟩ := hL.2
  set f' : L := ⟨f, hfL⟩
  have hf'0 : f' ≠ 0 := fun h => hf0 (by
    rw [show f = (f' : HahnSeries ℝ κ) from rfl, h, IntermediateField.coe_zero, map_zero])
  obtain ⟨ρ, -, c, A₀, hA₀, hS, hD, hfrac, hSA⟩ :=
    hθ.exists_convergentStableFamily (isFunctionField_of_isFunctionFieldIn hL) hB absVal
      (algebraMap L (HahnSeries ℝ κ)) (fun _ => rfl) (countable_range_absVal_comap hL.1)
      (insert f' S) (by rw [Finset.mem_insert, not_or]; exact ⟨Ne.symm hf'0, hS0⟩)
  obtain ⟨W, hW⟩ := hS.exists_isWeierstrassDivisor p
  obtain ⟨l, hlfg, htr, hh, hlL, -, happ⟩ :=
    exists_coefficientField hB hL.1 hS hD hA₀ rfl hfrac hW
  have happ' : ∀ s ∈ insert f' S, ∃ t ∈ l,
      absVal (t - (s : HahnSeries ℝ κ)) < absVal (s : HahnSeries ℝ κ) := fun s hs =>
    happ s (hSA s hs).1 (hSA s hs).2
  obtain ⟨hrr, hrs⟩ := hSr l (fun z hz => (hlL hz).2) fun s hs =>
    happ' s (Finset.mem_insert_of_mem hs)
  obtain ⟨t, htl, ht⟩ := happ' f' (Finset.mem_insert_self _ _)
  have htf : absVal t = absVal f := absVal_eq_of_absVal_sub_lt ht
  exact ⟨l, W, ⟨⟨hlfg, t, htl, htf ▸ hf0, htf ▸ hf1⟩, htr, hh, hrr, hrs⟩⟩

end Singularity.Monomialization

namespace Singularity

/-- **Question 25.2.2 has a positive answer.** Over a perfect field `k` of characteristic `p`, Statement `F_n(k)` implies Statement `T_n` over `k`. -/
theorem questionFToT (p : ℕ) [Fact p.Prime] : QuestionFToT.{u} p := by
  intro k _ _ _ n _ hF
  have : PerfectField k := PerfectRing.toPerfectField k p
  exact Monomialization.statementT_of_approximateAdditiveFlowOver hF

end Singularity
