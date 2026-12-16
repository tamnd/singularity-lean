/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ArcGroupLaw
import Singularity.Flows.Proof.Action.StabiliseDefs

/-!
# The separating flow of a pre-arc with large residue field

This file is part 4b of item F38 of the plan for Statement F (issue #1434). A pre-arc with large residue field (`Singularity.Arc.PreArc`) gives a separating flow of `(K, v)` (Section 19.3, subsection "The descent on levels"), given the two large field steps stated in `Action/StabiliseDefs.lean`: the limit isometry (`Singularity.Arc.ExistsLimitIsometry`) and Theorem 5.3.7 in a large field (`Singularity.Arc.AxSenTateInLargeField`).

## The proof

Let `(P, w)` be the large field of the pre-arc, `η : K → P` the embedding, `φ` the arc of radius `Λ`, and `F ⊆ N` the fields of the pre-arc, with `η(K) ⊆ F` and `F^(p^a) ⊆ η(K)`.

1. *Countable transcendence degree.* `F` is algebraic over `η(K)`, so `trdeg_k F` is finite.
2. *Uniform stabilisation.* There is one `c₀ < 1` such that every isometric automorphism fixing `F` moves each coefficient `φ_m(g)` by at most `c₀ |g| / Λ^m`. Otherwise pick isometries `H_n` fixing `F` whose moves are not bounded by `1 / C_n`, with `C_n = 1 + 1/(n + 1)`. For every `r` take a `p`-basis `τ_r` of `K` whose Taylor coefficients satisfy the Hasse bound with constant `C_r`. The coefficients of the series `φ(τ_{r,i})` form a countable family, and the limit isometry gives one isometry `h` fixing `F` whose moves on it are the limits of those of the `H_n` along an ultrafilter finer than the cofinite filter. By the pre-arc `h` moves the coefficients by at most `c₀ < 1`. Take `c₀ < c' < 1` and `r` with `C_r^2 c' < 1`. The moves of the coefficients of `φ(τ_{r,i})` by `H_n` are at most `c'` for large `m`, since the terms of a convergent arc tend to `0`, and for the finitely many other `m` they are below `c'` for `n` in a member of the ultrafilter. For such `n ≥ r` the Taylor perturbation bound gives that `H_n` moves all coefficients by at most `C_r c' ≤ 1 / C_n`, a contradiction.
3. *Coefficients near `η(K)`.* Let `τ = φ_m(g)`. By the stabilisation and Theorem 5.3.7, `τ` is close to some `α` with `α^(p^e) ∈ F`. By the pre-arc, `τ` is close to some `y ∈ η(K) ⊔ N^(p^a)`, hence so is `α`, and the approximation clause of the pre-arc gives `x₀ ∈ η(K)` as close to `α`, so `τ` is close to `η(K)`. The tensor norm condition implies that clause. Write `y = ∑_s l_s m_s^(p^a)` with `l_s ∈ η(K)` and `m_s ∈ N`. Raising `α - y` to the power `q = p^e` gives `∑_s x_s z_s` with `x = (α^q, l_s^q)` in `F` and `z = (1, -m_s^(p^(a + e)))` in `N^(p^(a + e))`. The tensor norm condition for `F^(p^(a + e)) ⊆ F` and `N^(p^(a + e))` rewrites this sum. Either `|α^q|` is already small, or some coefficient `A_{0 j} = b_0^(p^(a + e))` has `|A_{0 j}| |z'_j| ≥ 1`, and then `x₀ = -(∑_s b_(s + 1)^(p^a) l_s) / b_0^(p^a)`, which lies in `η(K)` because `F^(p^a) ⊆ η(K)`, has `(α - x₀)^q = (∑_s A_{s j} x_s) / A_{0 j}`. In both cases `α` is close to `η(K)`.
4. The arc is then convergent, non-null, has the group law at a generic pair and coefficients near `η(K)`, and part 3 (`Singularity.Arc.hasSeparatingFlow_of_arc`) gives the flow.

## Main results

* `Singularity.Arc.exists_mem_sub_lt_of_hasTensorNorm`: the tensor norm step of 3.
* `Singularity.Arc.PreArc.exists_arcCoeffsMovedLe`: the uniform stabilisation.
* `Singularity.Arc.PreArc.arcCoeffsNear_range`: the coefficients of a pre-arc are near `η(K)`.
* `Singularity.Arc.hasSeparatingFlow_of_preArc`: a pre-arc with large residue field gives `HasSeparatingFlow k v`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Cardinal Filter Topology

universe u

namespace Singularity

namespace Arc

open Hull

section Tensor

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) (p : ℕ) [Fact p.Prime] [CharP P p]

/-- An element of `L ⊔ N^(p^a)` with `L ⊆ N` is a sum `∑_s l_s m_s^(p^a)` with `l_s ∈ L` and
`m_s ∈ N`. -/
theorem exists_sum_of_mem_sup {L N : Subfield P} (hLN : L ≤ N) {a : ℕ} {y : P}
    (hy : y ∈ L ⊔ iterateFrobeniusImage p a N) :
    ∃ (R : ℕ) (l m : Fin R → P), (∀ s, l s ∈ L) ∧ (∀ s, m s ∈ N) ∧
      y = ∑ s, l s * m s ^ p ^ a := by
  set N' := iterateFrobeniusImage p a N
  have hN' : ∀ x ∈ N', x ∈ N := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hx
    rw [iterateFrobenius_def]
    exact pow_mem hz _
  have hN'm : ∀ z ∈ N, z ^ p ^ a ∈ N' := fun z hz =>
    Subfield.mem_map.2 ⟨z, hz, iterateFrobenius_def _ _ _⟩
  let A : Subalgebra N' P := Algebra.adjoin N' (L : Set P)
  have hAN : ∀ z ∈ A, z ∈ N := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact hLN hx
    | algebraMap r => exact hN' _ r.2
    | add x y _ _ hx hy => exact N.add_mem hx hy
    | mul x y _ _ hx hy => exact N.mul_mem hx hy
  have hinv : ∀ z ∈ A, z⁻¹ ∈ A := fun z hz => by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [inv_zero]
      exact A.zero_mem
    have hq : 0 < p ^ a := pow_pos (Fact.out : p.Prime).pos a
    have e : z⁻¹ = z ^ (p ^ a - 1) * algebraMap N' P ⟨z⁻¹ ^ p ^ a, hN'm _ (N.inv_mem (hAN z hz))⟩ := by
      change z⁻¹ = z ^ (p ^ a - 1) * z⁻¹ ^ p ^ a
      rw [inv_pow, ← pow_sub_one_mul hq.ne' z, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hz0), one_mul]
    rw [e]
    exact A.mul_mem (A.pow_mem hz _) (A.algebraMap_mem _)
  have hle : L ⊔ N' ≤ (A.toIntermediateField hinv).toSubfield := sup_le
    (fun x hx => Algebra.subset_adjoin hx) fun x hx => A.algebraMap_mem (⟨x, hx⟩ : N')
  have hyA : y ∈ Subalgebra.toSubmodule A := hle hy
  rw [Algebra.adjoin_eq_span] at hyA
  have hcl : Submonoid.closure (L : Set P) = L.toSubmonoid := Submonoid.closure_eq L.toSubmonoid
  rw [hcl] at hyA
  obtain ⟨R, f, g, hfg⟩ := Submodule.mem_span_set'.1 hyA
  choose m hm hfm using fun s => Subfield.mem_map.1 (f s).2
  refine ⟨R, fun s => g s, m, fun s => (g s).2, hm, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Subfield.smul_def, smul_eq_mul, ← hfm, iterateFrobenius_def, mul_comm]

variable {p}

/-- **The tensor norm step.** Let `L ⊆ F ⊆ N` be subfields of `P` with `F^(p^a) ⊆ L`, such that
for every `n` the Frobenius images `F^(p^n) ⊆ F` and `N^(p^n)` satisfy the tensor norm condition.
If `α^(p^e) ∈ F` and `|α - y| < r` for some `y ∈ L ⊔ N^(p^a)`, then `|α - x| < r` for some
`x ∈ L`. -/
theorem exists_mem_sub_lt_of_hasTensorNorm {L F N : Subfield P} {a : ℕ} (hLF : L ≤ F)
    (hFN : F ≤ N) (hFa : iterateFrobeniusImage p a F ≤ L)
    (tens : ∀ n, HasTensorNorm w (iterateFrobeniusImage p n F) F (iterateFrobeniusImage p n N))
    {α y : P} {e : ℕ} (hα : α ^ p ^ e ∈ F) (hy : y ∈ L ⊔ iterateFrobeniusImage p a N)
    {r : ℝ≥0} (hr : w (α - y) < r) : ∃ x ∈ L, w (α - x) < r := by
  obtain ⟨R, l, m, hl, hm, rfl⟩ := exists_sum_of_mem_sup p (hLF.trans hFN) hy
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨W, hW_def⟩ : ∃ W, W = w (α - ∑ s, l s * m s ^ p ^ a) ^ p ^ e := ⟨_, rfl⟩
  have hW : W < r ^ p ^ e := hW_def ▸ pow_lt_pow_left₀ hr zero_le hq
  obtain ⟨C, hC1, hCW⟩ : ∃ C : ℝ≥0, 1 < C ∧ C * W < r ^ p ^ e := by
    obtain ⟨t, hWt, htr⟩ := exists_between hW
    have ht : 0 < t := lt_of_le_of_lt zero_le hWt
    refine ⟨r ^ p ^ e / t, (one_lt_div ht).2 htr, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ ht]
    exact mul_lt_mul_of_pos_left hWt (ht.trans htr)
  let x : Fin (R + 1) → P := Fin.cons (α ^ p ^ e) fun s => l s ^ p ^ e
  let z : Fin (R + 1) → P := Fin.cons 1 fun s => -(m s ^ p ^ (a + e))
  have hx : ∀ s, x s ∈ F := Fin.cases hα fun s => pow_mem (hLF (hl s)) _
  have hz : ∀ s, z s ∈ iterateFrobeniusImage p (a + e) N := Fin.cases (Subfield.one_mem _)
    fun s => Subfield.neg_mem _ (Subfield.mem_map.2 ⟨m s, hm s, iterateFrobenius_def _ _ _⟩)
  have hsum : ∑ s, x s * z s = (α - ∑ s, l s * m s ^ p ^ a) ^ p ^ e := by
    rw [Fin.sum_univ_succ, sub_pow_char_pow, sum_pow_char_pow, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    simp only [x, z, Fin.cons_zero, Fin.cons_succ, mul_one, mul_neg, mul_pow, ← pow_mul,
      ← pow_add]
  obtain ⟨R', z', A, -, hA, h1, h2⟩ := tens (a + e) (R + 1) x z hx hz C hC1
  rw [hsum, map_pow, ← hW_def] at h1 h2
  by_cases hcase : w (α ^ p ^ e) ≤ C * W
  · refine ⟨0, L.zero_mem, lt_of_pow_lt_pow_left₀ (p ^ e) zero_le ?_⟩
    rw [sub_zero, ← map_pow]
    exact hcase.trans_lt hCW
  push Not at hcase
  have h10 := h1 0
  simp only [x, z, Fin.cons_zero] at h10
  have hlt : w (1 - ∑ s', A 0 s' * z' s') < 1 := by
    by_contra hge
    push Not at hge
    have := (mul_le_mul_of_nonneg_right hge (zero_le : 0 ≤ w (α ^ p ^ e))).trans h10
    rw [one_mul] at this
    exact (hcase.trans_le this).false
  have heq : w (∑ s', A 0 s' * z' s') = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := ∑ s', A 0 s' * z' s')
      (by rwa [map_one, Valuation.map_sub_swap])
    rwa [map_one] at this
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ w (A 0 j * z' j) := by
    by_contra hne
    push Not at hne
    have := Valuation.map_sum_lt w (s := Finset.univ) one_ne_zero fun j _ => hne j
    rw [heq] at this
    exact lt_irrefl _ this
  rw [map_mul] at hj
  have hA0 : A 0 j ≠ 0 := by
    rintro h
    rw [h, map_zero, zero_mul] at hj
    exact not_le.2 one_pos hj
  choose b hb hbA using fun s => Subfield.mem_map.1 (hA s j)
  simp only [iterateFrobenius_def] at hbA
  have hFaL : ∀ z ∈ F, z ^ p ^ a ∈ L := fun z hz =>
    hFa (Subfield.mem_map.2 ⟨z, hz, iterateFrobenius_def _ _ _⟩)
  have hdq : (b 0 ^ p ^ a) ^ p ^ e = A 0 j := by
    rw [← hbA 0, ← pow_mul, ← pow_add]
  refine ⟨-((∑ s : Fin R, b s.succ ^ p ^ a * l s) / b 0 ^ p ^ a), L.neg_mem (L.div_mem
    (L.sum_mem fun s _ => L.mul_mem (hFaL _ (hb _)) (hl s)) (hFaL _ (hb _))),
    lt_of_pow_lt_pow_left₀ (p ^ e) zero_le ?_⟩
  have hkey : (α - -((∑ s : Fin R, b s.succ ^ p ^ a * l s) / b 0 ^ p ^ a)) ^ p ^ e =
      (∑ s, A s j * x s) / A 0 j := by
    rw [eq_div_iff hA0, sub_neg_eq_add, add_pow_char_pow, div_pow, hdq, add_mul,
      div_mul_cancel₀ _ hA0, sum_pow_char_pow, Fin.sum_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ, ← hbA, mul_pow, ← pow_mul, ← pow_add]
    ring
  rw [← map_pow, hkey, map_div₀]
  have hA0p : 0 < w (A 0 j) := (Valuation.pos_iff w).2 hA0
  calc w (∑ s, A s j * x s) / w (A 0 j) ≤ w (∑ s, A s j * x s) * w (z' j) := by
        rw [div_le_iff₀ hA0p, mul_assoc]
        exact le_mul_of_one_le_right zero_le (by rwa [mul_comm])
    _ ≤ C * W := h2 j
    _ < r ^ p ^ e := hCW

end Tensor

section Stabilise

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0}

namespace PreArc

variable (S : PreArc k p v)

/-- The Frobenius power `x^(p^a)` of an element of the field `F` of a pre-arc is in `η(K)`. -/
theorem exists_eq_pow {x : S.P} (hx : x ∈ S.F) : ∃ g, S.η g = x ^ p ^ S.a := by
  have := S.frobenius_le (Subfield.mem_map.2 ⟨x, hx, rfl⟩)
  rw [iterateFrobenius_def] at this
  exact AlgHom.mem_fieldRange.1 this

variable [Algebra.EssFiniteType k K]

/-- The field `F` of a pre-arc has finite, hence countable, transcendence degree over `k`. -/
theorem trdeg_le : Algebra.trdeg k S.F ≤ ℵ₀ := by
  let f : K →+* S.F := (S.η : K →+* S.P).codRestrict S.F fun g =>
    S.fieldRange_le (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩)
  let _ : Algebra K S.F := f.toAlgebra
  have : IsScalarTower k K S.F := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext <| by
    change algebraMap k S.P c = S.η (algebraMap k K c)
    rw [AlgHom.commutes]
  have : Algebra.IsAlgebraic K S.F := ⟨fun x => by
    obtain ⟨g, hg⟩ := S.exists_eq_pow x.2
    refine ⟨Polynomial.X ^ p ^ S.a - Polynomial.C g,
      Polynomial.X_pow_sub_C_ne_zero (pow_pos (Fact.out : p.Prime).pos _) g, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero]
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow, ← hg]; rfl)⟩
  have := FinTrdeg.trans k K S.F
  exact (trdeg_lt_aleph0 k S.F).le

variable [CharP K p] [PerfectField k]

/-- **The uniform stabilisation.** Given the limit isometry, there is one `c₀ < 1` such that
every isometric automorphism of `P` fixing `F` moves the coefficients of the arc by at most
`c₀`. -/
theorem exists_arcCoeffsMovedLe (hv : IsThick k v) (hL : ExistsLimitIsometry k p) :
    ∃ c₀ : ℝ≥0, c₀ < 1 ∧ ∀ h : S.P ≃ₐ[k] S.P, IsIsometryFixing S.w (S.F : Set S.P) h →
      ArcCoeffsMovedLe S.w S.η S.φ S.Λ h c₀ := by
  classical
  have : IsAlgClosed S.P := S.isLarge.isAlgClosed
  have hφ := S.isConvergentArc
  have hφb := hφ.valuation_coeff_mul_le S.iso
  set C : ℕ → ℝ≥0 := fun r => 1 + 1 / (r + 1) with hC_def
  have hC1 : ∀ r, 1 < C r := fun r => lt_add_of_pos_right _ (by positivity)
  have hCanti : ∀ {r n : ℕ}, r ≤ n → C n ≤ C r := fun {r n} h => by
    simp only [hC_def]
    gcongr
  have hCt : Tendsto C atTop (𝓝 1) := by
    have h0 : Tendsto (fun r : ℕ => (1 : ℝ≥0) / (r + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (tendsto_const_nhds (x := (1 : ℝ≥0))).add h0
    rwa [add_zero] at this
  have hs1 : ∀ r, 1 < NNReal.sqrt (C r) := fun r => by
    rw [← NNReal.sqrt_one]
    exact NNReal.sqrt_lt_sqrt.2 (hC1 r)
  choose n τ hτ _h1 _h2 _h3 hT using fun r =>
    hv.exists_isNearOrthogonalPBasis_isTranscendenceBasis (p := p) S.w (S.η : K →+* S.P)
      S.iso (hs1 r)
  have hT' : ∀ r g (I : Fin (n r) →₀ ℕ), v (MvPowerSeries.coeff I
      ((hτ r).1.isRingPBasis.taylor g)) * ∏ i, v (τ r i) ^ I i ≤ C r ^ I.degree * v g :=
    fun r g I => by
      have := hT r g I
      rwa [pow_mul, NNReal.sq_sqrt] at this
  -- the coefficients of the series `φ(τ_{r,i})`, enumerated by `ℕ`
  let f : ℕ → ℕ → ℕ → S.P := fun r i m =>
    if hi : i < n r then coeff m (S.φ (τ r ⟨i, hi⟩)) else 0
  let a : ℕ → S.P := fun j => f j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2
  have ha : ∀ r (i : Fin (n r)) m, a (Nat.pair r (Nat.pair i m)) = coeff m (S.φ (τ r i)) :=
    fun r i m => by
      simp only [a, Nat.unpair_pair]
      simp [f, i.2]
  by_contra hne
  push Not at hne
  choose H hHf hHn using fun r => hne (C r)⁻¹ (inv_lt_one_of_one_lt₀ (hC1 r))
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨h, hhf, hlim⟩ := hL S.P S.w S.isLarge S.F S.trdeg_le a H hHf U
  obtain ⟨c₀, hc₀, hmv⟩ := S.movedLe h hhf
  obtain ⟨c', hc₀', hc'⟩ := exists_between hc₀
  obtain ⟨r, hr⟩ : ∃ r, C r * C r * c' < 1 := by
    have : Tendsto (fun r => C r * C r * c') atTop (𝓝 (1 * 1 * c')) :=
      (hCt.mul hCt).mul_const c'
    rw [one_mul, one_mul] at this
    exact (this.eventually (gt_mem_nhds hc')).exists
  -- the move of a coefficient by an isometry is at most its absolute value
  have hmove : ∀ (G : S.P ≃ₐ[k] S.P), IsIsometryFixing S.w (S.F : Set S.P) G → ∀ x : S.P,
      S.w (G x - x) ≤ S.w x := fun G hG x => by
    have := Valuation.map_sub S.w (G x) x
    rwa [hG.1, max_self] at this
  have hzero : ∀ (G : S.P ≃ₐ[k] S.P) i m, v (τ r i) = 0 →
      S.w (G (coeff m (S.φ (τ r i))) - coeff m (S.φ (τ r i))) * S.Λ ^ m ≤ c' * v (τ r i) :=
    fun G i m h0 => by
      rw [(Valuation.zero_iff v).1 h0, map_zero, map_zero, map_zero, sub_zero, map_zero,
        zero_mul]
      exact zero_le
  -- large `m`: the terms of the arc are small
  have htail : ∀ i : Fin (n r), ∃ M, ∀ m, M ≤ m → ∀ G : S.P ≃ₐ[k] S.P,
      IsIsometryFixing S.w (S.F : Set S.P) G →
        S.w (G (coeff m (S.φ (τ r i))) - coeff m (S.φ (τ r i))) * S.Λ ^ m ≤ c' * v (τ r i) :=
    fun i => by
      rcases eq_or_ne (v (τ r i)) 0 with h0 | h0
      · exact ⟨0, fun m _ G _ => hzero G i m h0⟩
      have hpos : 0 < c' * v (τ r i) :=
        mul_pos (lt_of_le_of_lt zero_le hc₀') (pos_iff_ne_zero.2 h0)
      obtain ⟨M, hM⟩ := eventually_atTop.1 ((hφ.conv (τ r i)).eventually (gt_mem_nhds hpos))
      exact ⟨M, fun m hm G hG => (mul_le_mul_of_nonneg_right (hmove G hG _) zero_le).trans
        (hM m hm).le⟩
  choose M hM using htail
  -- small `m`: the moves by `H_N` tend to those by `h`
  have hpt : ∀ i : Fin (n r), ∀ m, ∀ᶠ N in (U : Filter ℕ),
      S.w (H N (coeff m (S.φ (τ r i))) - coeff m (S.φ (τ r i))) * S.Λ ^ m ≤ c' * v (τ r i) :=
    fun i m => by
      rcases eq_or_ne (v (τ r i)) 0 with h0 | h0
      · exact Eventually.of_forall fun N => hzero (H N) i m h0
      have hl := (hlim (Nat.pair r (Nat.pair i m))).mul_const (S.Λ ^ m)
      rw [ha] at hl
      have hlt : S.w (h (coeff m (S.φ (τ r i))) - coeff m (S.φ (τ r i))) * S.Λ ^ m <
          c' * v (τ r i) := by
        refine (hmv (τ r i) m).trans_lt ?_
        rw [S.iso]
        exact mul_lt_mul_of_pos_right hc₀' (pos_iff_ne_zero.2 h0)
      exact (hl.eventually (gt_mem_nhds hlt)).mono fun N hN => hN.le
  have hev : ∀ᶠ N in (U : Filter ℕ), ∀ i : Fin (n r), ∀ m ∈ Finset.range (M i),
      S.w (H N (coeff m (S.φ (τ r i))) - coeff m (S.φ (τ r i))) * S.Λ ^ m ≤ c' * v (τ r i) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all_finset]
    exact fun m _ => hpt i m
  obtain ⟨N, hN, hNr⟩ := (hev.and (hU (eventually_ge_atTop r))).exists
  refine hHn N fun g m => ?_
  let ψ : K →+* PowerSeries S.P :=
    (PowerSeries.map (H N : S.P →+* S.P)).comp (S.φ : K →+* PowerSeries S.P)
  have hψc : ∀ g m, coeff m (ψ g - (S.φ : K →+* PowerSeries S.P) g) =
      H N (coeff m (S.φ g)) - coeff m (S.φ g) :=
    fun g m => by
      rw [map_sub, RingHom.comp_apply, coeff_map]
      rfl
  have h0 : ∀ g, constantCoeff (ψ g) = constantCoeff (S.φ g) := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      RingHom.comp_apply, coeff_map]
    change H N (coeff 0 (S.φ g)) = _
    rw [hφ.const]
    exact (hHf N).2 _ (S.fieldRange_le (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩))
  have hψ : ∀ i m, S.w (coeff m (ψ (τ r i) - (S.φ : K →+* PowerSeries S.P) (τ r i))) *
      S.Λ ^ m ≤ c' * v (τ r i) :=
    fun i m => by
      rw [hψc]
      rcases lt_or_ge m (M i) with hm | hm
      · exact hN i m (Finset.mem_range.2 hm)
      · exact hM i m hm (H N) (hHf N)
  have hCc : C r * c' ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (hC1 r).le (zero_le : 0 ≤ C r * c')
    rw [one_mul, ← mul_assoc] at this
    exact this.trans hr.le
  have hd := valuation_coeff_sub_le (hτ r).1.isRingPBasis (S.φ : K →+* PowerSeries S.P)
    hφ.pos hCc (hT' r) hφb h0 hψ g m
  rw [hψc, ← S.iso] at hd
  refine hd.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  rw [NNReal.le_inv_iff_mul_le (ne_of_gt (lt_trans one_pos (hC1 N)))]
  calc C r * c' * C N ≤ C r * c' * C r := mul_le_mul_of_nonneg_left (hCanti hNr) zero_le
    _ = C r * C r * c' := by ring
    _ ≤ 1 := hr.le

/-- **The coefficients of a pre-arc are near `η(K)`.** Given the limit isometry and Theorem 5.3.7
in a large field, there is `c < 1` with every coefficient `φ_m(g)`, `m > 0`, within
`c |g| / Λ^m` of `η(K)`. -/
theorem arcCoeffsNear_range (hv : IsThick k v) (hL : ExistsLimitIsometry k p)
    (hA : AxSenTateInLargeField k p) : ArcCoeffsNear S.w S.η S.φ S.Λ (Set.range S.η) := by
  obtain ⟨c₀, hc₀, hmv⟩ := S.exists_arcCoeffsMovedLe hv hL
  obtain ⟨c₂, hc₂, hnear⟩ := S.coeffsNear
  obtain ⟨c, hc, hc1⟩ := exists_between (max_lt hc₀ hc₂)
  refine ⟨c, hc1, fun g m hm => ?_⟩
  rcases eq_or_ne g 0 with rfl | hg
  · exact ⟨S.η 0, ⟨0, rfl⟩, by simp⟩
  have hΛm : 0 < S.Λ ^ m := pow_pos S.isConvergentArc.pos m
  have hηg : 0 < S.w (S.η g) := by
    rw [S.iso]
    exact (Valuation.pos_iff v).2 hg
  obtain ⟨y, hy, hτy⟩ := hnear g m hm
  have hr : c₀ * S.w (S.η g) / S.Λ ^ m < c * S.w (S.η g) / S.Λ ^ m :=
    (div_lt_div_iff_of_pos_right hΛm).2
      (mul_lt_mul_of_pos_right ((le_max_left _ _).trans_lt hc) hηg)
  obtain ⟨α, e, hα, hτα⟩ := hA S.P S.w S.isLarge S.F S.trdeg_le (coeff m (S.φ g))
    (c₀ * S.w (S.η g) / S.Λ ^ m) (fun h hh => by
      rw [le_div_iff₀ hΛm]
      exact hmv h hh g m) _ hr
  have hτy' : S.w (coeff m (S.φ g) - y) < c * S.w (S.η g) / S.Λ ^ m := by
    rw [lt_div_iff₀ hΛm]
    exact hτy.trans_lt (mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hc) hηg)
  have hαy : S.w (α - y) < c * S.w (S.η g) / S.Λ ^ m := by
    have e : α - y = (coeff m (S.φ g) - y) - (coeff m (S.φ g) - α) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hτy' hτα)
  obtain ⟨x, hx, hαx⟩ := S.approx α y e _ hα hy hαy
  obtain ⟨g', rfl⟩ := AlgHom.mem_fieldRange.1 hx
  refine ⟨S.η g', ⟨g', rfl⟩, ?_⟩
  have e : coeff m (S.φ g) - S.η g' = (coeff m (S.φ g) - α) + (α - S.η g') := by ring
  have := (Valuation.map_add _ _ _).trans_lt (max_lt hτα hαx)
  rw [← e, lt_div_iff₀ hΛm] at this
  exact this.le

end PreArc

/-- **A pre-arc with large residue field gives a separating flow.** Let `K` be finitely generated
over a perfect field `k` of characteristic `p`, with a valuation `v` that has bounded derivations
over `k`. Given the limit isometry and Theorem 5.3.7 in a large field, a pre-arc with large
residue field for `(K, v)` gives `HasSeparatingFlow k v`. -/
theorem hasSeparatingFlow_of_preArc [CharP K p] [PerfectField k] [Algebra.EssFiniteType k K]
    (hv : IsThick k v) (hL : ExistsLimitIsometry k p) (hA : AxSenTateInLargeField k p)
    (h : PreArcWithLargeResidueField k p v) : HasSeparatingFlow k v := by
  obtain ⟨S⟩ := h
  have : IsAlgClosed S.P := S.isLarge.isAlgClosed
  exact hasSeparatingFlow_of_arc p hv S.iso S.isConvergentArc S.isNonNullArc S.hasGroupLaw
    (S.arcCoeffsNear_range hv hL hA)

end Stabilise

end Arc

end Singularity
