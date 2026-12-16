/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallPointPrescribed
import Singularity.Charts.Proof.ChainAdapted

/-!
# The ball criterion for toric refinements

This file is item L5-3a-3 of the ball-map descent (Statement C, route Θ), the last of the three steps of the ball criterion (S8.2). Let `C` be a monomial chart with ring `R`, and write `z^q = ∏ z_i^(q_i)` for `q ∈ ℕ^r`. Suppose that `w ∈ R` is nonzero and that `|π w| = |w|` at every ball point `π` of `R` with bound `0` on `k`. In general `w` is not a unit times `z^α` in `C` (take `w = z_1 + z_2` with `|z_1| ≠ |z_2|`), but it becomes an adapted monomial after one toric refinement. Similarly, if `|π m| ≤ |z^α|` at all ball points, then `m / z^α` lies in the ring of a toric refinement.

## Main results

* `Charts.IsMonomialChart.exists_eq_mul_prod_add_sum`: the boundary decomposition. Every nonzero `g ∈ R` is `h z^α + Σ_{q ∈ F} c_q z^q` with `h, c_q ∈ R`, `h ∉ (z)` and `|z^q| < |z^α|`.
* `Charts.IsRegularLocalChart.exists_ballPoint_lt_absVal`: for such a decomposition and any `t < 1`, some ball point `π` has `|π g| > t |z^α|`, when `κ` is infinite.
* `Charts.IsMonomialChart.exists_toricRefinement_of_ballPoint`: the ball criterion. For finite sets `s₁` (nonzero elements of `R` whose absolute value every ball point keeps) and `s₂` (pairs `(m, α)` with `|π m| ≤ |z^α|` at every ball point) there is a toric refinement `C'` of `C` in which every `w ∈ s₁` is an adapted monomial and every `m / z^α` lies in the ring.
* `Charts.IsMonomialChart.exists_toricRefinement_div_mem_of_ballPoint`: the same for finitely many families, possibly infinite, divided by monomials `μ_t ∈ R`, with `exists_toricRefinement_div_mem_of_ballPoint_one` for one family.

## The proofs

The boundary decomposition does not use Krull's theorem. Among all representations `g = Σ c_q z^q` with `c_q ∈ R`, take one whose largest value `M = max |z^q|` is least. This minimum exists: `M ≥ |g| > 0`, and only finitely many `q` have `|z^q| ≥ |g|`, since `|z_i| < 1`. By (C2) distinct exponents give distinct values `|z^q|`, so the largest term `c_α z^α` is unique. If `c_α = Σ g_i z_i` with `g_i ∈ R`, then expanding gives a representation with a smaller largest value, a contradiction. So `h = c_α` is not in `(z)`.

For the ball points, L5-3a-2 (`Charts.IsRegularLocalChart.exists_ballPoint_absVal_eq_pow`) gives a degree `d` and, for every `τ` with `|z_i| < |τ|^d` and `|τ| < 1`, a ball point `Q` that fixes `z` and has `|Q h| = |τ|^d`. The coefficients `Q c_q` stay in `𝒪`, so `|Q g| = |τ|^d |z^α|` once `|τ|^d |z^α| > |z^q|` for all `q ∈ F`. Values `|τ|` close to `1` give `|Q g| > t |z^α|`.

For the criterion, the ball points give `|z^α| ≤ |w|` for `w ∈ s₁`, and `|z^α| ≤ |z^β|` for `(m, β) ∈ s₂`, where `α` is the exponent of the boundary decomposition. The toric refinement `C'` of Proposition 13.2.2(b) (`Monomialization.exists_toricRefinement`) for the monomials `z^α`, `z^q` and `z^β` puts every quotient of them with absolute value at most `1` in the ring of `C'`. Then `w / z^α = h + Σ c_q z^q / z^α` lies in the ring of `C'` and has absolute value `1`, so it is a unit, and `w` is a unit times the adapted monomial `z^α`. In the same way, `m / z^β = h z^α / z^β + Σ c_q z^q / z^β` lies in the ring of `C'`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- In a regular local chart, `|z^q| ≤ |z_i|^(q_i)` for every `i`. -/
theorem IsRegularLocalChart.absVal_prod_pow_le (hC : IsRegularLocalChart L C) (q : Fin C.r → ℕ)
    (i : Fin C.r) : absVal (∏ j, C.z j ^ q j) ≤ absVal (C.z i) ^ q i := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_pow]
  refine mul_le_of_le_one_right zero_le ?_
  rw [map_prod]
  exact Finset.prod_le_one fun j _ => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hC.absVal_z_lt_one j).le

/-- In a regular local chart, `|z^q| > 0`. -/
theorem IsRegularLocalChart.absVal_prod_pow_pos (hC : IsRegularLocalChart L C) (q : Fin C.r → ℕ) :
    0 < absVal (∏ i, C.z i ^ q i) :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hC.z_ne_zero i)))

/-- **Boundary decomposition.** Let `C` be a monomial chart with ring `R`. Every nonzero `g ∈ R` is `h z^α + Σ_{q ∈ F} c_q z^q` with `h, c_q ∈ R`, `h` not in the ideal `(z)` and `|z^q| < |z^α|` for `q ∈ F`. Take a representation `g = Σ c_q z^q` whose largest value `max |z^q|` is least; its largest term is unique by (C2), and its coefficient is not in `(z)`, or expanding it would lower the largest value. -/
theorem IsMonomialChart.exists_eq_mul_prod_add_sum (hC : IsMonomialChart L C)
    {g : HahnSeries ℝ κ} (hg : g ∈ C.ring) (hg0 : g ≠ 0) :
    ∃ (α : Fin C.r → ℕ) (h : HahnSeries ℝ κ) (F : Finset (Fin C.r → ℕ))
      (c : (Fin C.r → ℕ) → HahnSeries ℝ κ), h ∈ C.ring ∧
      (¬∃ g' : Fin C.r → HahnSeries ℝ κ, (∀ i, g' i ∈ C.ring) ∧ h = ∑ i, g' i * C.z i) ∧
      (∀ q ∈ F, c q ∈ C.ring) ∧
      (∀ q ∈ F, absVal (∏ i, C.z i ^ q i) < absVal (∏ i, C.z i ^ α i)) ∧
      g = h * ∏ i, C.z i ^ α i + ∑ q ∈ F, c q * ∏ i, C.z i ^ q i := by
  classical
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  obtain ⟨zq, hzq⟩ : ∃ zq : (Fin C.r → ℕ) → HahnSeries ℝ κ, ∀ q, zq q = ∏ i, C.z i ^ q i :=
    ⟨_, fun _ => rfl⟩
  have hzqpos : ∀ q, 0 < absVal (zq q) := fun q => by
    rw [hzq]
    exact hC.absVal_prod_pow_pos q
  -- the exponents `q` with `|z^q| ≥ |g|` lie in a finite box `B`
  have hg' : 0 < absVal g := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hg0)
  set μ : ℝ≥0 := Finset.univ.sup fun i => absVal (C.z i) with hμdef
  have hμ : μ < 1 := (Finset.sup_lt_iff zero_lt_one).2 fun i _ => hC.absVal_z_lt_one i
  obtain ⟨N, hN⟩ := _root_.exists_pow_lt_of_lt_one hg' hμ
  set B : Finset (Fin C.r → ℕ) := Fintype.piFinset fun _ => Finset.range N with hBdef
  have hB : ∀ q, absVal g ≤ absVal (zq q) → q ∈ B := fun q hq => by
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
    by_contra hi
    have h1 : absVal (zq q) ≤ μ ^ N := by
      rw [hzq]
      exact (hC.absVal_prod_pow_le q i).trans
        ((pow_le_pow_of_le_one zero_le (hC.absVal_z_lt_one i).le (not_lt.1 hi)).trans
          (pow_le_pow_left₀ zero_le
            (Finset.le_sup (f := fun i => absVal (C.z i)) (Finset.mem_univ i)) N))
    exact not_le.2 hN (hq.trans h1)
  -- the largest value of a representation, and the number of exponents in `B` below it
  obtain ⟨M, hM⟩ : ∃ M : ((Fin C.r → ℕ) →₀ HahnSeries ℝ κ) → ℝ≥0,
      ∀ c, M c = c.support.sup fun q => absVal (zq q) := ⟨_, fun _ => rfl⟩
  obtain ⟨cnt, hcnt⟩ : ∃ cnt : ((Fin C.r → ℕ) →₀ HahnSeries ℝ κ) → ℕ,
      ∀ c, cnt c = (B.filter fun q => absVal (zq q) ≤ M c).card := ⟨_, fun _ => rfl⟩
  have hex : ∃ n, ∃ c : (Fin C.r → ℕ) →₀ HahnSeries ℝ κ, (∀ q, c q ∈ C.ring) ∧
      g = ∑ q ∈ c.support, c q * zq q ∧ cnt c = n := by
    refine ⟨_, Finsupp.single 0 g, fun q => ?_, ?_, rfl⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · exact hg
      · exact zero_mem _
    · rw [Finsupp.support_single 0 hg0, Finset.sum_singleton, Finsupp.single_eq_same,
        hzq]
      simp
  obtain ⟨c, hcR, hgc, hcn⟩ := Nat.find_spec hex
  have hsupp : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.sum_empty] at hgc
    exact hg0 hgc
  obtain ⟨β, hβ, hβmax⟩ := c.support.exists_max_image (fun q => absVal (zq q)) hsupp
  have hMβ : M c = absVal (zq β) := by
    rw [hM]
    exact le_antisymm (Finset.sup_le hβmax) (Finset.le_sup (f := fun q => absVal (zq q)) hβ)
  have hlt : ∀ q ∈ c.support.erase β, absVal (zq q) < absVal (zq β) := fun q hq =>
    lt_of_le_of_ne (hβmax q (Finset.mem_of_mem_erase hq)) fun h => Finset.ne_of_mem_erase hq
      (hC.absVal_prod_pow_injective (by simpa only [hzq] using h))
  have hgβ : g = c β * zq β + ∑ q ∈ c.support.erase β, c q * zq q := by
    rw [hgc]
    exact (Finset.add_sum_erase _ (fun q => c q * zq q) hβ).symm
  have hgM : absVal g ≤ absVal (zq β) := by
    rw [hgc]
    refine absVal.map_sum_le fun q hq => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hR _ (hcR q))).trans (hβmax q hq)
  by_cases hz : ∃ g' : Fin C.r → HahnSeries ℝ κ, (∀ i, g' i ∈ C.ring) ∧ c β = ∑ i, g' i * C.z i
  swap
  · refine ⟨β, c β, c.support.erase β, c, hcR β, hz, fun q _ => hcR q, fun q hq => ?_, ?_⟩
    · rw [← hzq, ← hzq]
      exact hlt q hq
    · simpa only [hzq] using hgβ
  exfalso
  obtain ⟨g', hg'R, hβeq⟩ := hz
  -- expand the coefficient of the largest term
  set c' : (Fin C.r → ℕ) →₀ HahnSeries ℝ κ :=
    c.erase β + ∑ i, Finsupp.single (β + Pi.single i 1) (g' i) with hc'def
  have hc'R : ∀ q, c' q ∈ C.ring := fun q => by
    rw [hc'def, Finsupp.add_apply, Finsupp.finsetSum_apply]
    refine add_mem ?_ (sum_mem fun i _ => ?_)
    · rw [Finsupp.erase_apply]
      split_ifs
      · exact zero_mem _
      · exact hcR q
    · rw [Finsupp.single_apply]
      split_ifs
      · exact hg'R i
      · exact zero_mem _
  have hsum : ∀ d : (Fin C.r → ℕ) →₀ HahnSeries ℝ κ,
      ∑ q ∈ d.support, d q * zq q = d.sum fun q a => a * zq q := fun _ => rfl
  have h0 : ∀ q, (0 : HahnSeries ℝ κ) * zq q = 0 := fun _ => zero_mul _
  have hadd : ∀ q (a b : HahnSeries ℝ κ), (a + b) * zq q = a * zq q + b * zq q :=
    fun _ _ _ => add_mul _ _ _
  have hE : ((c.erase β).sum fun q a => a * zq q) = ∑ q ∈ c.support.erase β, c q * zq q := by
    rw [Finsupp.sum, Finsupp.support_erase]
    exact Finset.sum_congr rfl fun q hq => by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hq)]
  have hzq_add : ∀ i, zq (β + Pi.single i 1) = C.z i * zq β := fun i => by
    rw [hzq, hzq, prod_pow_add_single]
  have hgc' : g = ∑ q ∈ c'.support, c' q * zq q := by
    rw [hsum, hc'def, Finsupp.sum_add_index' (h := fun q a => a * zq q) h0 hadd,
      ← Finsupp.sum_finsetSum_index (h := fun q a => a * zq q) h0 hadd, hE, hgβ,
      add_comm (c β * zq β)]
    congr 1
    rw [hβeq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_single_index (h := fun q a => a * zq q) (h0 _), hzq_add, mul_assoc]
  have hM' : M c' < absVal (zq β) := by
    rw [hM]
    refine (Finset.sup_lt_iff (hzqpos β)).2 fun q hq => ?_
    rcases Finset.mem_union.1 (Finsupp.support_add hq) with hq1 | hq2
    · rw [Finsupp.support_erase] at hq1
      exact hlt q hq1
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hq2)
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hi)
      rw [hzq_add, map_mul]
      exact mul_lt_of_lt_one_left (hzqpos β) (hC.absVal_z_lt_one i)
  have hlt' : cnt c' < cnt c := by
    rw [hcnt, hcnt]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2 ⟨β, ?_, ?_⟩)
    · rw [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.trans (hM'.le.trans hMβ.ge)⟩
    · exact Finset.mem_filter.2 ⟨hB β hgM, hMβ.ge⟩
    · intro h
      exact not_le.2 hM' (Finset.mem_filter.1 h).2
  rw [hcn] at hlt'
  exact Nat.find_min hex hlt' ⟨c', hc'R, hgc', rfl⟩

/-- **Ball points that see the boundary term.** Let `C` be a regular local chart with ring `R` and `κ` infinite, and let `g = h z^α + Σ_{q ∈ F} c_q z^q` with `h, c_q ∈ R`, `h ∉ (z)` and `|z^q| < |z^α|`. For every `t < 1` some ball point `π` of `R` with bound `0` on `k` has `|π g| > t |z^α|`. -/
theorem IsRegularLocalChart.exists_ballPoint_lt_absVal [Infinite κ] (hC : IsRegularLocalChart L C)
    {g h : HahnSeries ℝ κ} (hg : g ∈ C.ring) (hh : h ∈ C.ring)
    (hz : ¬∃ g' : Fin C.r → HahnSeries ℝ κ, (∀ i, g' i ∈ C.ring) ∧ h = ∑ i, g' i * C.z i)
    {α : Fin C.r → ℕ} {F : Finset (Fin C.r → ℕ)} {c : (Fin C.r → ℕ) → HahnSeries ℝ κ}
    (hc : ∀ q ∈ F, c q ∈ C.ring)
    (hF : ∀ q ∈ F, absVal (∏ i, C.z i ^ q i) < absVal (∏ i, C.z i ^ α i))
    (hgh : g = h * ∏ i, C.z i ^ α i + ∑ q ∈ F, c q * ∏ i, C.z i ^ q i) {t : ℝ≥0} (ht : t < 1) :
    ∃ π : C.ring.toSubring →+* HahnSeries ℝ κ, IsBallPoint k C.ring.toSubring C.z 0 π ∧
      t * absVal (∏ i, C.z i ^ α i) < absVal (π ⟨g, hg⟩) := by
  classical
  have hR : ∀ f ∈ C.ring, absVal f ≤ 1 := fun f hf => hC.absVal_le_one_of_mem_ring hf
  obtain ⟨d, hd⟩ := hC.exists_ballPoint_absVal_eq_pow hh hz
  have hA0 := hC.absVal_prod_pow_pos α
  set A := absVal (∏ i, C.z i ^ α i) with hA
  have hbot : (⊥ : ℝ≥0) < 1 := by rw [bot_eq_zero]; exact zero_lt_one
  have h₁ : (Finset.univ.sup fun i : Fin C.r => absVal (C.z i)) < 1 :=
    (Finset.sup_lt_iff hbot).2 fun i _ => hC.absVal_z_lt_one i
  have h₂ : (F.sup fun q : Fin C.r → ℕ => absVal (∏ i, C.z i ^ q i) / A) < 1 :=
    (Finset.sup_lt_iff hbot).2 fun q hq => (div_lt_one hA0).2 (hF q hq)
  obtain ⟨b, hb1, htb, hzb, hFb⟩ : ∃ b : ℝ≥0, b < 1 ∧ t ≤ b ∧
      (∀ i, absVal (C.z i) ≤ b) ∧ ∀ q ∈ F, absVal (∏ i, C.z i ^ q i) / A ≤ b :=
    ⟨max t (max (Finset.univ.sup fun i : Fin C.r => absVal (C.z i))
        (F.sup fun q : Fin C.r → ℕ => absVal (∏ i, C.z i ^ q i) / A)),
      max_lt ht (max_lt h₁ h₂), le_max_left _ _,
      fun i => (Finset.le_sup (f := fun i : Fin C.r => absVal (C.z i)) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _)),
      fun q hq => (Finset.le_sup (f := fun q : Fin C.r → ℕ => absVal (∏ i, C.z i ^ q i) / A)
        hq).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨τ, hτ1, hτd⟩ : ∃ τ : HahnSeries ℝ κ, absVal τ < 1 ∧ b < absVal τ ^ d := by
    rcases eq_or_ne d 0 with rfl | hd0
    · exact ⟨0, by simp, by simpa using hb1⟩
    · obtain ⟨e, hbe, he1⟩ := exists_between hb1
      have he0 : 0 < e := lt_of_le_of_lt zero_le hbe
      obtain ⟨τ, hτ⟩ := exists_absVal_eq (κ := κ) (NNReal.rpow_pos (p := (d : ℝ)⁻¹) he0)
      refine ⟨τ, ?_, ?_⟩
      · rw [hτ]
        exact NNReal.rpow_lt_one he1 (inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)))
      · rw [hτ, NNReal.rpow_inv_natCast_pow _ hd0]
        exact hbe
  have hτ0 : 0 < absVal τ ^ d := lt_of_le_of_lt zero_le hτd
  have hzτ : ∀ i, absVal (C.z i) < absVal τ ^ d := fun i => (hzb i).trans_lt hτd
  have hqτ : ∀ q ∈ F, absVal (∏ i, C.z i ^ q i) < absVal τ ^ d * A := fun q hq =>
    (div_lt_iff₀ hA0).1 ((hFb q hq).trans_lt hτd)
  obtain ⟨Q, hQ, hQz, hQh⟩ := hd τ hτ1 hzτ
  refine ⟨Q.toRingHom, hQ, ?_⟩
  set zR : Fin C.r → C.ring := fun i => ⟨C.z i, hC.z_mem i⟩ with hzR
  have hS : ((∑ q ∈ F.attach, (⟨c q, hc q q.2⟩ : C.ring) * ∏ i, zR i ^ q.1 i : C.ring) :
      HahnSeries ℝ κ) = ∑ q ∈ F, c q * ∏ i, C.z i ^ q i := by
    rw [← Finset.sum_attach F]
    simp [zR]
  have hgS : (⟨g, hg⟩ : C.ring) = ⟨h, hh⟩ * ∏ i, zR i ^ α i +
      ∑ q ∈ F.attach, (⟨c q, hc q q.2⟩ : C.ring) * ∏ i, zR i ^ q.1 i :=
    Subtype.ext (by rw [Subalgebra.coe_add, hS]; refine hgh.trans ?_; simp [zR])
  show t * A < absVal (Q ⟨g, hg⟩)
  have hQzR : ∀ i, Q (zR i) = C.z i := hQz
  rw [hgS, map_add, map_mul, map_prod, map_sum]
  simp only [map_mul, map_prod, map_pow, hQzR]
  rw [absVal.map_add_eq_of_lt_left, map_mul, hQh]
  · exact mul_lt_mul_of_pos_right (htb.trans_lt hτd) hA0
  · rw [map_mul, hQh]
    refine absVal.map_sum_lt (mul_pos hτ0 hA0).ne' fun q _ => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hQ.absVal_map_le_one (f := ⟨c q, hc q q.2⟩)
      (hR _ (hc q q.2)))).trans_lt (hqτ q q.2)

/-- **The ball criterion (S8.2).** Let `C` be a monomial chart with ring `R` and `κ` infinite. Let `s₁` be a finite set of nonzero `w ∈ R` with `|π w| = |w|` at every ball point `π` of `R` with bound `0` on `k`, and `s₂` a finite set of pairs `(m, β)` with `m ∈ R` and `|π m| ≤ |z^β|` at every such ball point. There is a toric refinement `C'` of `C` in which every `w ∈ s₁` is an adapted monomial and every `m / z^β` lies in the ring. -/
theorem IsMonomialChart.exists_toricRefinement_of_ballPoint [Infinite κ] (hC : IsMonomialChart L C)
    (s₁ : Finset (HahnSeries ℝ κ))
    (hs₁ : ∀ w ∈ s₁, ∃ hw : w ∈ C.ring, w ≠ 0 ∧ ∀ π : C.ring.toSubring →+* HahnSeries ℝ κ,
      IsBallPoint k C.ring.toSubring C.z 0 π → absVal (π ⟨w, hw⟩) = absVal w)
    (s₂ : Finset (HahnSeries ℝ κ × (Fin C.r → ℕ)))
    (hs₂ : ∀ p ∈ s₂, ∃ hm : p.1 ∈ C.ring, ∀ π : C.ring.toSubring →+* HahnSeries ℝ κ,
      IsBallPoint k C.ring.toSubring C.z 0 π → absVal (π ⟨p.1, hm⟩) ≤ absVal (∏ i, C.z i ^ p.2 i)) :
    ∃ (z' : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C.r) (Fin C.r) ℕ), IsToricRefinement L C z' w' M ∧
      (∀ w ∈ s₁, IsAdapted (C.refine z' w') w) ∧
      ∀ p ∈ s₂, p.1 / ∏ i, C.z i ^ p.2 i ∈ (C.refine z' w').ring := by
  classical
  have hdec := fun g (hg : g ∈ C.ring) (hg0 : g ≠ 0) => hC.exists_eq_mul_prod_add_sum hg hg0
  choose! α h F c hhR hhz hcR hF hgeq using hdec
  -- the ball points bound the boundary term
  have hlim : ∀ g (hg : g ∈ C.ring) (hg0 : g ≠ 0) (B : ℝ≥0),
      (∀ π : C.ring.toSubring →+* HahnSeries ℝ κ, IsBallPoint k C.ring.toSubring C.z 0 π →
        absVal (π ⟨g, hg⟩) ≤ B) → absVal (∏ i, C.z i ^ α g i) ≤ B := by
    intro g hg hg0 B hB
    by_contra hlt
    rw [not_le] at hlt
    have hA0 := hC.absVal_prod_pow_pos (α g)
    obtain ⟨π, hπ, hlt'⟩ := hC.toIsRegularLocalChart.exists_ballPoint_lt_absVal hg
      (hhR g hg hg0) (hhz g hg hg0) (hcR g hg hg0) (hF g hg hg0) (hgeq g hg hg0)
      ((div_lt_one hA0).2 hlt)
    rw [div_mul_cancel₀ B hA0.ne'] at hlt'
    exact not_le.2 hlt' (hB π hπ)
  -- the exponents of the monomials to refine
  set E : Finset (Fin C.r → ℕ) := s₁.biUnion (fun w => insert (α w) (F w)) ∪
    (s₂.filter fun p => p.1 ≠ 0).biUnion (fun p => insert p.2 (insert (α p.1) (F p.1)))
    with hEdef
  set Ψ : Finset (HahnSeries ℝ κ) := E.image fun q => ∏ i, C.z i ^ q i with hΨdef
  have hΨ : ∀ ψ ∈ Ψ, IsMonomial C ψ := fun ψ hψ => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨1, isUnitIn_one, fun i => (q i : ℤ), by simp [zpow_natCast]⟩
  obtain ⟨b, hT, hRle, hx, hα, -, -, had, hrat⟩ := exists_toricRefinement hC Ψ hΨ
  refine ⟨_, _, _, isToricRefinement_toricChart b hT hx hα, ?_⟩
  change (∀ w ∈ s₁, IsAdapted (toricChart C b) w) ∧
    ∀ p ∈ s₂, p.1 / ∏ i, C.z i ^ p.2 i ∈ (toricChart C b).ring
  have hquot : ∀ q ∈ E, ∀ q' ∈ E, absVal (∏ i, C.z i ^ q i) ≤ absVal (∏ i, C.z i ^ q' i) →
      (∏ i, C.z i ^ q i) / ∏ i, C.z i ^ q' i ∈ (toricChart C b).ring := fun q hq q' hq' hle => by
    have h1 : absVal ((∏ i, C.z i ^ q i) / ∏ i, C.z i ^ q' i) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    exact (hrat _ (Finset.mem_image_of_mem _ hq) _ (Finset.mem_image_of_mem _ hq') h1).2.1 h1
  -- `g / z^β` lies in the ring of `C'` when `|z^α| ≤ |z^β|`
  have hmem : ∀ g (hg : g ∈ C.ring) (hg0 : g ≠ 0) (β : Fin C.r → ℕ), β ∈ E → α g ∈ E →
      (∀ q ∈ F g, q ∈ E) → absVal (∏ i, C.z i ^ α g i) ≤ absVal (∏ i, C.z i ^ β i) →
      g / ∏ i, C.z i ^ β i ∈ (toricChart C b).ring := by
    intro g hg hg0 β hβ hαE hFE hle
    rw [hgeq g hg hg0, add_div, Finset.sum_div, mul_div_assoc]
    refine add_mem (mul_mem (hRle (hhR g hg hg0)) (hquot _ hαE _ hβ hle))
      (sum_mem fun q hq => ?_)
    rw [mul_div_assoc]
    exact mul_mem (hRle (hcR g hg hg0 q hq))
      (hquot _ (hFE q hq) _ hβ ((hF g hg hg0 q hq).le.trans hle))
  have hA : ∀ a ∈ (toricChart C b).model, absVal a ≤ 1 := hT.model.2.2.2
  refine ⟨fun w hw => ?_, fun p hp => ?_⟩
  · obtain ⟨hwR, hw0, hwπ⟩ := hs₁ w hw
    have hwE : insert (α w) (F w) ⊆ E := fun q hq =>
      Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨w, hw, hq⟩)
    have hαE : α w ∈ E := hwE (Finset.mem_insert_self _ _)
    have hle : absVal (∏ i, C.z i ^ α w i) ≤ absVal w :=
      hlim w hwR hw0 _ fun π hπ => (hwπ π hπ).le
    have hA0 := hC.absVal_prod_pow_pos (α w)
    have hu : w / ∏ i, C.z i ^ α w i ∈ (toricChart C b).ring :=
      hmem w hwR hw0 (α w) hαE hαE (fun q hq => hwE (Finset.mem_insert_of_mem hq)) le_rfl
    have hu1 : absVal (w / ∏ i, C.z i ^ α w i) = 1 := by
      refine le_antisymm (hT.absVal_le_one_of_mem_ring hu) ?_
      rw [map_div₀]
      exact (one_le_div₀ hA0).2 hle
    have hunit : IsUnitIn (toricChart C b).ring (w / ∏ i, C.z i ^ α w i) :=
      (isUnitIn_localRing_iff hA).2 ⟨hu, hu1⟩
    have hz0 : (∏ i, C.z i ^ α w i) ≠ 0 := (Valuation.ne_zero_iff _).1 hA0.ne'
    rw [← div_mul_cancel₀ w hz0]
    exact isAdapted_mul_of_isUnitIn hA hunit (had _ (Finset.mem_image_of_mem _ hαE))
  · obtain ⟨hmR, hmπ⟩ := hs₂ p hp
    by_cases hp0 : p.1 = 0
    · rw [hp0, zero_div]
      exact zero_mem _
    have hpE : insert p.2 (insert (α p.1) (F p.1)) ⊆ E := fun q hq =>
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨hp, hp0⟩, hq⟩)
    exact hmem p.1 hmR hp0 p.2 (hpE (Finset.mem_insert_self _ _))
      (hpE (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (fun q hq => hpE (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)))
      (hlim p.1 hmR hp0 _ hmπ)

/-- **The ball criterion for families.** Let `C` be a monomial chart with ring `R` and `κ` infinite. Let `μ_1, …, μ_n ∈ R` be monomials of `C` (with exponents in `ℤ^r`), and for each `t` let `g_t : ι_t → R` be a family, possibly infinite, with `|π (g_t j)| ≤ |μ_t|` at every ball point `π` of `R` with bound `0` on `k`. There is one toric refinement `C'` of `C` with every `g_t j / μ_t` in its ring. Since `R` is Noetherian, each family spans its ideal with finitely many members, and the case of finite sets applies to these after clearing the negative part of the exponent of `μ_t`. -/
theorem IsMonomialChart.exists_toricRefinement_div_mem_of_ballPoint [Infinite κ]
    (hC : IsMonomialChart L C) {n : ℕ} (μ : Fin n → HahnSeries ℝ κ)
    (hμ : ∀ t, μ t ∈ C.ring ∧ IsMonomial C (μ t)) {ι : Fin n → Type*} (g : ∀ t, ι t → C.ring)
    (hg : ∀ t j, ∀ π : C.ring.toSubring →+* HahnSeries ℝ κ,
      IsBallPoint k C.ring.toSubring C.z 0 π → absVal (π (g t j)) ≤ absVal (μ t)) :
    ∃ (z' : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C.r) (Fin C.r) ℕ), IsToricRefinement L C z' w' M ∧
      ∀ t j, (g t j : HahnSeries ℝ κ) / μ t ∈ (C.refine z' w').ring := by
  classical
  have := Monomialization.IsRegularLocalChart.isNoetherianRing hC.toIsRegularLocalChart
  have hA : ∀ a ∈ C.model, absVal a ≤ 1 := hC.model.2.2.2
  -- finitely many members of each family span its ideal
  have hfg : ∀ t, ∃ s : Finset C.ring, (s : Set C.ring) ⊆ Set.range (g t) ∧
      Submodule.span C.ring (Set.range (g t)) = Submodule.span C.ring (s : Set C.ring) := fun t =>
    (Submodule.fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian _)
  choose s hsg hspan using hfg
  -- the monomials `μ_t = e_t z^(m_t)`, with `m_t = m⁺ - m⁻`
  choose e he m hm using fun t => (hμ t).2
  set mp : Fin n → Fin C.r → ℕ := fun t i => (m t i).toNat with hmp
  set mn : Fin n → Fin C.r → ℕ := fun t i => (-m t i).toNat with hmn
  have hzpow : ∀ t, ∏ i, C.z i ^ m t i = (∏ i, C.z i ^ mp t i) / ∏ i, C.z i ^ mn t i := fun t => by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hC.z_ne_zero i), hmp, hmn,
      Int.toNat_sub_toNat_neg]
  have hP0 : ∀ q : Fin C.r → ℕ, (∏ i, C.z i ^ q i) ≠ 0 := fun q =>
    (Valuation.ne_zero_iff _).1 (hC.absVal_prod_pow_pos q).ne'
  have he1 : ∀ t, absVal (e t) = 1 := fun t => ((isUnitIn_localRing_iff hA).1 (he t)).2
  have hμabs : ∀ t, absVal (μ t) * absVal (∏ i, C.z i ^ mn t i) = absVal (∏ i, C.z i ^ mp t i) :=
    fun t => by
      rw [hm t, hzpow t, map_mul, he1 t, one_mul, map_div₀,
        div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (hP0 _))]
  have hzmem : ∀ q : Fin C.r → ℕ, (∏ i, C.z i ^ q i) ∈ C.ring := fun q =>
    prod_mem fun i _ => pow_mem (hC.z_mem i) _
  -- the pairs `(x z^(m⁻), m⁺)` for the spanning members `x`
  set s₂ : Finset (HahnSeries ℝ κ × (Fin C.r → ℕ)) := Finset.univ.biUnion fun t =>
    (s t).image fun x : C.ring => ((x : HahnSeries ℝ κ) * ∏ i, C.z i ^ mn t i, mp t) with hs₂def
  have hs₂ : ∀ p ∈ s₂, ∃ hm : p.1 ∈ C.ring, ∀ π : C.ring.toSubring →+* HahnSeries ℝ κ,
      IsBallPoint k C.ring.toSubring C.z 0 π →
        absVal (π ⟨p.1, hm⟩) ≤ absVal (∏ i, C.z i ^ p.2 i) := fun p hp => by
    obtain ⟨t, -, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, rfl⟩ := hsg t hx
    refine ⟨mul_mem (g t j).2 (hzmem _), fun π hπ => ?_⟩
    have hsplit : (⟨(g t j : HahnSeries ℝ κ) * ∏ i, C.z i ^ mn t i,
        mul_mem (g t j).2 (hzmem _)⟩ : C.ring.toSubring) =
        g t j * ∏ i, (⟨C.z i, hC.z_mem i⟩ : C.ring.toSubring) ^ mn t i :=
      Subtype.ext (by simp)
    rw [hsplit, map_mul, map_mul, hπ.absVal_map_prod_coord (fun i => hC.z_mem i)]
    dsimp only
    rw [← hμabs t, map_prod]
    simp only [map_pow]
    exact mul_le_mul_of_nonneg_right (hg t j π hπ) zero_le
  obtain ⟨z', w', M, hT, -, h₂⟩ := hC.exists_toricRefinement_of_ballPoint ∅
    (fun w hw => absurd hw (Finset.notMem_empty w)) s₂ hs₂
  refine ⟨z', w', M, hT, fun t j => ?_⟩
  have hR := C.ring_subset_refine z' w'
  -- the spanning members first
  have hx : ∀ x ∈ s t, (x : HahnSeries ℝ κ) / μ t ∈ (C.refine z' w').ring := fun x hx => by
    have h := h₂ _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ hx⟩)
    dsimp only at h
    have he0 : e t ≠ 0 := (he t).2.1
    have hμN : μ t * ∏ i, C.z i ^ mn t i = e t * ∏ i, C.z i ^ mp t i := by
      rw [hm t, hzpow t, mul_assoc, div_mul_cancel₀ _ (hP0 _)]
    have hμ0 : μ t ≠ 0 := fun h0 => mul_ne_zero he0 (hP0 (mp t)) (by rw [← hμN, h0, zero_mul])
    have key : ∀ a e' m' N P : HahnSeries ℝ κ, e' ≠ 0 → P ≠ 0 → m' ≠ 0 → m' * N = e' * P →
        a / m' = e'⁻¹ * (a * N / P) := by
      intro a e' m' N P he' hP hm' hmN
      rw [div_eq_iff hm', show e'⁻¹ * (a * N / P) * m' = e'⁻¹ * a * (m' * N) / P by ring, hmN,
        show e'⁻¹ * a * (e' * P) / P = a * (e'⁻¹ * e') * (P / P) by ring, inv_mul_cancel₀ he',
        div_self hP, mul_one, mul_one]
    have hq := key (x : HahnSeries ℝ κ) _ _ _ _ he0 (hP0 (mp t)) hμ0 hμN
    rw [hq]
    exact mul_mem (hR (he t).2.2) h
  -- then every member, as a combination of the spanning ones
  have hj : g t j ∈ Submodule.span C.ring (s t : Set C.ring) := by
    rw [← hspan t]
    exact Submodule.subset_span ⟨j, rfl⟩
  obtain ⟨f, hf⟩ := Submodule.mem_span_finset.1 hj
  have hf' : ∑ a ∈ s t, f a • a = g t j := hf.2
  have hcoe := congrArg (fun y : C.ring => (y : HahnSeries ℝ κ)) hf'
  simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul] at hcoe
  rw [← hcoe, Finset.sum_div]
  refine sum_mem fun a ha => ?_
  rw [mul_div_assoc]
  exact mul_mem (hR (f a).2) (hx a ha)

/-- `exists_toricRefinement_div_mem_of_ballPoint` for one monomial `μ` and one family `g`. -/
theorem IsMonomialChart.exists_toricRefinement_div_mem_of_ballPoint_one [Infinite κ]
    (hC : IsMonomialChart L C) {μ : HahnSeries ℝ κ} (hμ : μ ∈ C.ring) (hμm : IsMonomial C μ)
    {ι : Type*} (g : ι → C.ring)
    (hg : ∀ j, ∀ π : C.ring.toSubring →+* HahnSeries ℝ κ,
      IsBallPoint k C.ring.toSubring C.z 0 π → absVal (π (g j)) ≤ absVal μ) :
    ∃ (z' : Fin C.r → HahnSeries ℝ κ) (w' : Fin C.s → HahnSeries ℝ κ)
      (M : Matrix (Fin C.r) (Fin C.r) ℕ), IsToricRefinement L C z' w' M ∧
      ∀ j, (g j : HahnSeries ℝ κ) / μ ∈ (C.refine z' w').ring := by
  obtain ⟨z', w', M, hT, h⟩ := hC.exists_toricRefinement_div_mem_of_ballPoint (n := 1)
    (fun _ => μ) (fun _ => ⟨hμ, hμm⟩) (ι := fun _ => ι) (fun _ => g) fun _ => hg
  exact ⟨z', w', M, hT, h 0⟩

end Singularity.Charts
