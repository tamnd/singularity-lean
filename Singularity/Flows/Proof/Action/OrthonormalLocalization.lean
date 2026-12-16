/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.PBasisLocalization
import Singularity.Flows.Proof.Action.ResidueAction

/-!
# An orthonormal `p`-basis of the closure of an invariant localization

This file is part 2c of item F37L of the plan for Statement F (issue #1434). It proves step 2,
`Singularity.Arc.ExistsOrthonormalPBasisOfLocalization` of `Proof/Action/RestrictedLiftDefs.lean`,
from step 1 (`Singularity.Arc.existsOrthonormalPBasisOfLocalization_of_pBasis`), and so
unconditionally (`Singularity.Arc.existsOrthonormalPBasisOfLocalization`).

Let `f` and `z` be given by the reduction step
(`Singularity.Arc.exists_lift_of_pBasisLocalization`), and let `B` be the closure of `A[1/f]`.

* The closure of a subring is a closed subring (`Singularity.Arc.valuedClosureSubring`).
* For `δ < 1` the elements of the unit ball within `δ` of some `∑_I z^I c_I^p` with `c_I` in the
  unit ball of `B` form a subring (`Singularity.Arc.approxSubring`). For `δ` at least the errors of
  the generators `a_ν`, of the orthonormal `p`-basis `u` of `K'` and of `1/2`, it contains the unit
  ball of `K'`, hence that of `A` by the presentation, then `1/f = f^(p - 1) (1/f)^p`, and so the
  unit ball of `B`.
* Over a spherically complete field and a perfect subfield onto all values, such approximations
  within a fixed `δ < 1` give exact expansions `y = ∑_I z^I c_I^p` with `c_I ∈ B`, as limits of
  the successive approximations (`Singularity.Arc.exists_eq_pComb_of_approx`).
* If sums `∑_I z^I c_I^p` of absolute value less than `1` with `c_I` in the unit ball of `B` have
  all `|c_I| < 1`, then `|c_J|^p ≤ |∑_I z^I c_I^p|` for all `c_I ∈ B`
  (`Singularity.Arc.pow_le_valuation_pComb`). This hypothesis holds in `B` because it holds in `A`
  and `A[1/f]` is dense in `B`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Finset

universe u

noncomputable section

namespace Singularity

open Polydisc

namespace Arc

section Closure

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

theorem valuedClosure_valuedClosure_subset (S : Set P) :
    valuedClosure w (valuedClosure w S) ⊆ valuedClosure w S := by
  intro x hx ε hε
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  obtain ⟨y', hy', hyy'⟩ := hy ε hε
  refine ⟨y', hy', ?_⟩
  rw [show x - y' = (x - y) + (y - y') by ring]
  exact (w.map_add _ _).trans_lt (max_lt hxy hyy')

/-- The closure of a subring for the absolute value `w`, as a subring. -/
def valuedClosureSubring (S : Subring P) : Subring P where
  carrier := valuedClosure w S
  zero_mem' := subset_valuedClosure _ S.zero_mem
  one_mem' := subset_valuedClosure _ S.one_mem
  add_mem' := by
    intro x x' hx hx' ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    obtain ⟨y', hy', hxy'⟩ := hx' ε hε
    refine ⟨y + y', S.add_mem hy hy', ?_⟩
    rw [show x + x' - (y + y') = (x - y) + (x' - y') by ring]
    exact (w.map_add _ _).trans_lt (max_lt hxy hxy')
  neg_mem' := by
    intro x hx ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    refine ⟨-y, S.neg_mem hy, ?_⟩
    rwa [show -x - -y = -(x - y) by ring, Valuation.map_neg]
  mul_mem' := by
    intro x x' hx hx' ε hε
    set M : ℝ≥0 := max 1 (max (w x) (w x'))
    have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_left _ _)
    set η : ℝ≥0 := min 1 (ε / M)
    have hη : 0 < η := lt_min one_pos (div_pos hε hM)
    obtain ⟨y, hy, hxy⟩ := hx η hη
    obtain ⟨y', hy', hxy'⟩ := hx' η hη
    refine ⟨y * y', S.mul_mem hy hy', ?_⟩
    have hy'M : w y' ≤ M := by
      rw [show y' = x' - (x' - y') by ring]
      exact (w.map_sub _ _).trans (max_le ((le_max_right _ _).trans (le_max_right _ _))
        (hxy'.le.trans ((min_le_left _ _).trans (le_max_left _ _))))
    have key : ∀ {b d : ℝ≥0}, b ≤ M → d < η → b * d < ε := fun hb hd =>
      calc _ ≤ M * _ := mul_le_mul_of_nonneg_right hb zero_le
        _ < M * (ε / M) := mul_lt_mul_of_pos_left (hd.trans_le (min_le_right _ _)) hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    rw [show x * x' - y * y' = x * (x' - y') + (x - y) * y' by ring]
    refine (w.map_add _ _).trans_lt (max_lt ?_ ?_) <;> rw [map_mul]
    · exact key ((le_max_left _ _).trans (le_max_right _ _)) hxy'
    · rw [mul_comm]
      exact key hy'M hxy

theorem coe_valuedClosureSubring (S : Subring P) :
    (valuedClosureSubring w S : Set P) = valuedClosure w S :=
  rfl

end Closure

section Approx

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) (p : ℕ) {s : ℕ} (B : Subring P)
  (z : Fin s → P)

theorem pComb_mem {c : (Fin s → Fin p) → P} (hz : ∀ i, z i ∈ B) (hc : ∀ I, c I ∈ B) :
    pComb p z c ∈ B :=
  B.sum_mem fun I _ => B.mul_mem (B.prod_mem fun i _ => B.pow_mem (hz i) _) (B.pow_mem (hc I) _)

variable [Fact p.Prime] [CharP P p] (δ : ℝ≥0)

/-- The elements of the unit ball within `δ` of a sum `∑_I z^I c_I^p` with `c_I` in the unit ball
of `B`. For `z` in the unit ball of `B` they form a subring. -/
def approxSubring (hz : ∀ i, z i ∈ B ∧ w (z i) ≤ 1) : Subring P where
  carrier := {y | w y ≤ 1 ∧ ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B ∧ w (c I) ≤ 1) ∧
    w (y - pComb p z c) ≤ δ}
  zero_mem' := ⟨by simp, 0, fun _ => ⟨B.zero_mem, by simp⟩, by simp [pComb_zero]⟩
  one_mem' := by
    refine ⟨by simp, Pi.single 0 1, fun I => ?_, ?_⟩
    · by_cases hI : I = 0
      · subst hI
        simp
      · simp [Pi.single_eq_of_ne hI]
    · simp [pComb_single]
  add_mem' := by
    rintro y y' ⟨hy, c, hc, hyc⟩ ⟨hy', c', hc', hyc'⟩
    refine ⟨(w.map_add _ _).trans (max_le hy hy'), c + c', fun I =>
      ⟨B.add_mem (hc I).1 (hc' I).1, (w.map_add _ _).trans (max_le (hc I).2 (hc' I).2)⟩, ?_⟩
    rw [pComb_add, show y + y' - (pComb p z c + pComb p z c') =
      (y - pComb p z c) + (y' - pComb p z c') by ring]
    exact (w.map_add _ _).trans (max_le hyc hyc')
  mul_mem' := by
    rintro y y' ⟨hy, c, hc, hyc⟩ ⟨hy', c', hc', hyc'⟩
    let O : Subring P := B ⊓ w.valuationSubring.toSubring
    have hzO : ∀ i, z i ∈ O := fun i => hz i
    obtain ⟨c'', hc'', he⟩ := (pCombSubring p z O hzO).mul_mem
      (show pComb p z c ∈ pCombSubring p z O hzO from ⟨c, fun I => hc I, rfl⟩)
      (show pComb p z c' ∈ pCombSubring p z O hzO from ⟨c', fun I => hc' I, rfl⟩)
    have hm' : w (pComb p z c') ≤ 1 := by
      simpa using valuation_pComb_le p (fun i => (hz i).2) (fun I => (hc' I).2)
    refine ⟨by rw [map_mul]; exact mul_le_one' hy hy', c'', fun I => hc'' I, ?_⟩
    rw [he, show y * y' - pComb p z c * pComb p z c' =
      y * (y' - pComb p z c') + (y - pComb p z c) * pComb p z c' by ring]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · simpa using mul_le_mul' hy hyc'
    · simpa using mul_le_mul' hyc hm'
  neg_mem' := by
    rintro y ⟨hy, c, hc, hyc⟩
    refine ⟨by rwa [Valuation.map_neg], -c, fun I => ⟨B.neg_mem (hc I).1, by
      simpa using (hc I).2⟩, ?_⟩
    rwa [pComb_neg, show -y - -pComb p z c = -(y - pComb p z c) by ring, Valuation.map_neg]

variable {w p B z δ}

theorem mem_approxSubring {hz : ∀ i, z i ∈ B ∧ w (z i) ≤ 1} {y : P} :
    y ∈ approxSubring w p B z δ hz ↔ w y ≤ 1 ∧ ∃ c : (Fin s → Fin p) → P,
      (∀ I, c I ∈ B ∧ w (c I) ≤ 1) ∧ w (y - pComb p z c) ≤ δ :=
  Iff.rfl

theorem pComb_mem_approxSubring (hz : ∀ i, z i ∈ B ∧ w (z i) ≤ 1)
    {c : (Fin s → Fin p) → P} (hc : ∀ I, c I ∈ B ∧ w (c I) ≤ 1) :
    pComb p z c ∈ approxSubring w p B z δ hz :=
  ⟨by simpa using valuation_pComb_le p (fun i => (hz i).2) (fun I => (hc I).2), c, hc, by simp⟩

theorem pow_mem_approxSubring (hz : ∀ i, z i ∈ B ∧ w (z i) ≤ 1) {x : P}
    (hx : x ∈ B) (hx1 : w x ≤ 1) : x ^ p ∈ approxSubring w p B z δ hz := by
  classical
  have h := pComb_mem_approxSubring (δ := δ) hz (c := Pi.single 0 x) fun I => by
    by_cases hI : I = 0
    · subst hI
      simpa using ⟨hx, hx1⟩
    · simp [Pi.single_eq_of_ne hI]
  simpa [pComb_single] using h

theorem mem_approxSubring_of_sub {hz : ∀ i, z i ∈ B ∧ w (z i) ≤ 1} {y t : P}
    (hy : w y ≤ 1) (ht : t ∈ approxSubring w p B z δ hz) (hyt : w (y - t) ≤ δ) :
    y ∈ approxSubring w p B z δ hz := by
  obtain ⟨-, c, hc, htc⟩ := ht
  refine ⟨hy, c, hc, ?_⟩
  rw [show y - pComb p z c = (y - t) + (t - pComb p z c) by ring]
  exact (w.map_add _ _).trans (max_le hyt htc)

end Approx

section Affinoid

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {A : Subring P} {r : ℕ}
  {a : Fin r → P}

/-- A subring `T` that contains the generators and the unit ball of `K'` and is closed under
perturbations of size `δ > 0` in the unit ball contains the unit ball of `A`. -/
theorem mem_of_isAffinoidPresentation (hA : IsAffinoidPresentation w K' A a) (T : Subring P)
    {δ : ℝ≥0} (hδ : 0 < δ) (hT : ∀ y t, w y ≤ 1 → t ∈ T → w (y - t) ≤ δ → y ∈ T)
    (hK : ∀ k ∈ K', w k ≤ 1 → k ∈ T) (ha : ∀ ν, a ν ∈ T) {y : P} (hy : y ∈ A)
    (hy1 : w y ≤ 1) : y ∈ T := by
  obtain ⟨c, -, hcK, hval⟩ := hA.2.2.2 y hy
  obtain ⟨S, hS⟩ := hval δ hδ
  refine hT y _ hy1 (T.sum_mem fun u _ => T.mul_mem ?_ ?_) (hS S subset_rfl).le
  · exact hK _ (hcK u).1 ((hcK u).2.trans hy1)
  · exact T.prod_mem fun i _ => T.pow_mem (ha i) _

end Affinoid

section Expansion

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Field P] [CharP P p] {w : Valuation P ℝ≥0}
  {s : ℕ} {B : Subring P} {z : Fin s → P}

/-- **Exact expansions.** Over a spherically complete field with a perfect subfield `P₀ ⊆ B` onto
all values, if `B` is closed and every `y` in the unit ball of `B` is within a fixed `δ < 1` of a
sum `∑_I z^I c_I^p` with `c_I` in the unit ball of `B`, then every `y ∈ B` is such a sum with
`c_I ∈ B`. -/
theorem exists_eq_pComb_of_approx (hsc : IsSphericallyComplete w) {P₀ : Subfield P}
    (hP₀ : IsPerfectFullValueGroup w p P₀) (hB₀ : ∀ x ∈ P₀, x ∈ B)
    (hBc : IsValuedClosed w (B : Set P)) (hz : ∀ i, z i ∈ B ∧ w (z i) ≤ 1) {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (happ : ∀ y ∈ B, w y ≤ 1 → ∃ c : (Fin s → Fin p) → P,
      (∀ I, c I ∈ B ∧ w (c I) ≤ 1) ∧ w (y - pComb p z c) ≤ δ)
    (y : P) (hy : y ∈ B) : ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B) ∧ y = pComb p z c := by
  classical
  have hp : p.Prime := Fact.out
  -- an element `π` of `P₀` with `|π|^p = δ`
  obtain ⟨d, hd, hwd⟩ := hP₀.2 δ
  obtain ⟨π, hπ, hπd⟩ := hP₀.1 d hd
  set ε := w π with hε
  have hεp : ε ^ p = δ := by rw [hε, ← map_pow, hπd, hwd]
  have hε0 : 0 < ε := by
    refine pos_of_ne_zero fun h0 => hδ0.ne' ?_
    rw [← hεp, h0, zero_pow hp.ne_zero]
  have hε1 : ε < 1 := (pow_lt_one_iff_of_nonneg zero_le hp.ne_zero).1 (hεp ▸ hδ1)
  have hπ0 : π ≠ 0 := fun h0 => hε0.ne' (by rw [hε, h0, map_zero])
  have hπB : π ∈ B := hB₀ π hπ
  have hπiB : π⁻¹ ∈ B := hB₀ _ (P₀.inv_mem hπ)
  have key : ∀ y ∈ B, w y ≤ 1 → ∃ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B) ∧ y = pComb p z c := by
    intro y hy hy1
    let g : P → (Fin s → Fin p) → P := fun e =>
      if h : e ∈ B ∧ w e ≤ 1 then (happ e h.1 h.2).choose else 0
    have hg : ∀ e, e ∈ B → w e ≤ 1 → (∀ I, g e I ∈ B ∧ w (g e I) ≤ 1) ∧
        w (e - pComb p z (g e)) ≤ δ := fun e he he1 => by
      simp only [g, he, he1, and_self, ↓reduceDIte]
      exact (happ e he he1).choose_spec
    let E : ℕ → P := fun n => Nat.rec y (fun _ e => (e - pComb p z (g e)) / π ^ p) n
    have hEs : ∀ n, E (n + 1) = (E n - pComb p z (g (E n))) / π ^ p := fun n => rfl
    have hE : ∀ n, E n ∈ B ∧ w (E n) ≤ 1 := by
      intro n
      induction n with
      | zero => exact ⟨hy, hy1⟩
      | succ n ih =>
        obtain ⟨hgB, hgδ⟩ := hg _ ih.1 ih.2
        rw [hEs, div_eq_mul_inv, ← inv_pow]
        refine ⟨B.mul_mem (B.sub_mem ih.1 (pComb_mem p B z (fun i => (hz i).1)
          fun I => (hgB I).1)) (B.pow_mem hπiB p), ?_⟩
        rw [map_mul, map_pow, map_inv₀, ← hε, inv_pow, hεp]
        exact (mul_le_mul_of_nonneg_right hgδ zero_le).trans
          (mul_inv_cancel₀ hδ0.ne').le
    let C : ℕ → (Fin s → Fin p) → P := fun n I => ∑ m ∈ range n, π ^ m * g (E m) I
    have hCs : ∀ n, C (n + 1) = C n + fun I => π ^ n * g (E n) I := fun n => by
      funext I
      simp only [C, sum_range_succ, Pi.add_apply]
    have hCB : ∀ n I, C n I ∈ B := fun n I =>
      B.sum_mem fun m _ => B.mul_mem (B.pow_mem hπB m) ((hg _ (hE m).1 (hE m).2).1 I).1
    have hyC : ∀ n, y = pComb p z (C n) + (π ^ n) ^ p * E n := by
      intro n
      induction n with
      | zero =>
        have hC0 : C 0 = 0 := by
          funext I
          simp [C]
        rw [hC0, pComb_zero, pow_zero, one_pow, one_mul, zero_add]
        rfl
      | succ n ih =>
        rw [hCs, pComb_add, pComb_smul, hEs, pow_succ, mul_pow, mul_assoc,
          mul_div_cancel₀ _ (pow_ne_zero p hπ0)]
        nth_rw 1 [ih]
        ring
    have hstep : ∀ I n, w (C (n + 1) I - C n I) ≤ ε ^ n := fun I n => by
      rw [hCs, Pi.add_apply, add_sub_cancel_left, map_mul, map_pow, ← hε]
      exact mul_le_of_le_one_right zero_le ((hg _ (hE n).1 (hE n).2).1 I).2
    choose x hx using fun I => hsc.exists_forall_of_seq (fun n => C n I) (fun n => ε ^ n)
      (pow_right_anti₀ zero_le hε1.le) (hstep I)
    have hxB : ∀ I, x I ∈ B := fun I => hBc (show x I ∈ valuedClosure w (B : Set P) from
      fun t ht => by
        obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ht hε1
        exact ⟨C n I, hCB n I, (hx I n).trans_lt hn⟩)
    refine ⟨x, hxB, ?_⟩
    have hεn : ∀ n : ℕ, (ε ^ n) ^ p ≤ ε ^ n := fun n =>
      pow_le_of_le_one zero_le (pow_le_one₀ zero_le hε1.le) hp.ne_zero
    have hle : ∀ n, w (y - pComb p z x) ≤ ε ^ n := fun n => by
      have e : y - pComb p z x = (π ^ n) ^ p * E n - pComb p z (x - C n) := by
        rw [pComb_sub]
        nth_rw 1 [hyC n]
        ring
      rw [e]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, map_pow, ← hε]
        exact (mul_le_of_le_one_right zero_le (hE n).2).trans (hεn n)
      · exact (valuation_pComb_le p (fun i => (hz i).2) fun I => hx I n).trans (hεn n)
    have h0 : w (y - pComb p z x) = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (pos_of_ne_zero hne) hε1
      exact (hle n).not_gt hn
    exact sub_eq_zero.1 ((map_eq_zero w).1 h0)
  obtain ⟨μ, hμ, hwμ⟩ := hP₀.2 (max 1 (w y))
  have hμ1 : 1 ≤ w μ := hwμ ▸ le_max_left _ _
  have hμ0 : μ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hμ1
    exact absurd hμ1 (by norm_num)
  obtain ⟨c, hc, hyc⟩ := key (y / μ ^ p)
    (by rw [div_eq_mul_inv, ← inv_pow]; exact B.mul_mem hy (B.pow_mem (hB₀ _ (P₀.inv_mem hμ)) p))
    (by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos (lt_of_lt_of_le one_pos hμ1) p)]
      exact (hwμ ▸ le_max_right _ _ : w y ≤ w μ).trans (le_self_pow₀ hμ1 hp.ne_zero))
  refine ⟨fun I => μ * c I, fun I => B.mul_mem (hB₀ μ hμ) (hc I), ?_⟩
  rw [pComb_smul, ← hyc, mul_div_cancel₀ _ (pow_ne_zero p hμ0)]

end Expansion

section Orthonormal

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Field P] {w : Valuation P ℝ≥0}
  {s : ℕ} {B : Subring P} {z : Fin s → P}

/-- **Orthonormality.** If `B` contains a subfield `P₀` onto all values and sums `∑_I z^I c_I^p`
of absolute value less than `1` with `c_I` in the unit ball of `B` have all `|c_I| < 1`, then
`|c_J|^p ≤ |∑_I z^I c_I^p|` for all `c_I ∈ B`. -/
theorem pow_le_valuation_pComb {P₀ : Subfield P} (hP₀ : ∀ t : ℝ≥0, ∃ x ∈ P₀, w x = t)
    (hB₀ : ∀ x ∈ P₀, x ∈ B)
    (hind : ∀ c : (Fin s → Fin p) → P, (∀ I, c I ∈ B ∧ w (c I) ≤ 1) → w (pComb p z c) < 1 →
      ∀ I, w (c I) < 1)
    (c : (Fin s → Fin p) → P) (hc : ∀ I, c I ∈ B) (J : Fin s → Fin p) :
    w (c J) ^ p ≤ w (pComb p z c) := by
  have hp : p.Prime := Fact.out
  set t := univ.sup fun I => w (c I)
  have hle : ∀ I, w (c I) ≤ t := fun I => le_sup (f := fun I => w (c I)) (mem_univ I)
  rcases eq_zero_or_pos t with ht | ht
  · rw [le_antisymm ((hle J).trans ht.le) zero_le, zero_pow hp.ne_zero]
    exact zero_le
  obtain ⟨μ, hμ, hwμ⟩ := hP₀ t
  have hμ0 : μ ≠ 0 := fun h0 => ht.ne' (by rw [← hwμ, h0, map_zero])
  have hwc : ∀ I, w (μ⁻¹ * c I) = t⁻¹ * w (c I) := fun I => by rw [map_mul, map_inv₀, hwμ]
  have e : pComb p z c = μ ^ p * pComb p z fun I => μ⁻¹ * c I := by
    rw [← pComb_smul]
    congr 1
    funext I
    rw [mul_inv_cancel_left₀ hμ0]
  rw [e, map_mul, map_pow, hwμ]
  refine (pow_le_pow_left₀ zero_le (hle J) p).trans
    (le_mul_of_one_le_right zero_le (not_lt.1 fun hlt => ?_))
  have hall := hind _ (fun I => ⟨B.mul_mem (hB₀ _ (P₀.inv_mem hμ)) (hc I), by
    rw [hwc, inv_mul_le_iff₀ ht, mul_one]
    exact hle I⟩) hlt
  refine lt_irrefl t ((Finset.sup_lt_iff ht).2 fun I _ => ?_)
  have h := hall I
  rw [hwc] at h
  calc w (c I) = t * (t⁻¹ * w (c I)) := by rw [mul_inv_cancel_left₀ ht.ne']
    _ < t * 1 := mul_lt_mul_of_pos_left h ht
    _ = t := mul_one t

end Orthonormal

section Main

variable (p : ℕ) [Fact p.Prime]

/-- **Step 2 from step 1.** A ring `A` with an affinoid presentation over `K'` and a lift `D` of an
action has `f` with `|f| = 1` and `|D_m f| < 1` for `m > 0` such that the closure `B` of `A[1/f]`
has an orthonormal `p`-basis `z` in `A`. -/
theorem existsOrthonormalPBasisOfLocalization_of_pBasis
    (h : ExistsPBasisLocalizationOfGaAction.{u} p) :
    ExistsOrthonormalPBasisOfLocalization.{u} p := by
  intro P _ _ w hsc P₀ K' A r a j u D hP₀ hle _ hu hA hD
  have hp : p.Prime := Fact.out
  obtain ⟨f, s, z, hf1, hDf, hz, hind, hspan⟩ := exists_lift_of_pBasisLocalization h hu hA hD
  have hf0 : (f : P) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hf1
    exact zero_ne_one hf1
  let S0 : Subring P :=
    { carrier := {y | ∃ (x : A) (e : ℕ), y = x / (f : P) ^ e}
      zero_mem' := ⟨0, 0, by simp⟩
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨x, e, rfl⟩ ⟨x', e', rfl⟩
        refine ⟨x * f ^ e' + x' * f ^ e, e + e', ?_⟩
        push_cast
        field_simp
        ring
      neg_mem' := by
        rintro _ ⟨x, e, rfl⟩
        exact ⟨-x, e, by push_cast; ring⟩
      mul_mem' := by
        rintro _ _ ⟨x, e, rfl⟩ ⟨x', e', rfl⟩
        refine ⟨x * x', e + e', ?_⟩
        push_cast
        rw [pow_add]
        field_simp }
  let B := valuedClosureSubring w S0
  have hAB : ∀ x ∈ A, x ∈ B := fun x hx =>
    subset_valuedClosure (S0 : Set P) ⟨⟨x, hx⟩, 0, by simp⟩
  have hfiB : (f : P)⁻¹ ∈ B := subset_valuedClosure (S0 : Set P) ⟨1, 1, by simp⟩
  have hKB : ∀ x ∈ K', x ∈ B := fun x hx => hAB x (hA.2.2.1 hx)
  have hzB : ∀ i, z i ∈ B ∧ w (z i) ≤ 1 := fun i => ⟨hAB _ (hz i).1, (hz i).2⟩
  have hfk : ∀ k : ℕ, w (((f : P) ^ k)⁻¹) = 1 := fun k => by
    rw [map_inv₀, map_pow, hf1, one_pow, inv_one]
  have hfkB : ∀ k : ℕ, ((f : P) ^ k)⁻¹ ∈ B := fun k => by
    rw [← inv_pow]
    exact B.pow_mem hfiB k
  -- the generators are within `1` of sums over `p`-th powers
  have hgen : ∀ g ∈ A, w g ≤ 1 → ∃ c : (Fin s → Fin p) → P,
      (∀ I, c I ∈ B ∧ w (c I) ≤ 1) ∧ w (g - pComb p z c) < 1 := by
    intro g hg hg1
    obtain ⟨k, c, hc, hlt⟩ := hspan g hg hg1
    refine ⟨fun I => ((f : P) ^ k)⁻¹ * c I, fun I => ⟨B.mul_mem (hfkB k) (hAB _ (hc I).1), by
      rw [map_mul, hfk, one_mul]
      exact (hc I).2⟩, ?_⟩
    have e : g - pComb p z (fun I => ((f : P) ^ k)⁻¹ * c I) =
        (((f : P) ^ k)⁻¹) ^ p * ((f : P) ^ (p * k) * g - pComb p z c) := by
      rw [pComb_smul, mul_sub, ← mul_assoc, pow_mul', ← mul_pow,
        inv_mul_cancel₀ (pow_ne_zero k hf0), one_pow, one_mul]
    rw [e, map_mul, map_pow, hfk, one_pow, one_mul]
    exact hlt
  choose ca hca using fun ν => hgen (a ν) (hA.1 ν).1 (hA.1 ν).2
  have hu1 : ∀ i, w (u i : P) = 1 := fun i => hu.2 i
  choose cu hcu using fun i => hgen (u i) (hA.2.2.1 (u i).2) (hu1 i).le
  set δ : ℝ≥0 := max (1 / 2) (max (univ.sup fun ν => w (a ν - pComb p z (ca ν)))
    (univ.sup fun i => w ((u i : P) - pComb p z (cu i))))
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt (by norm_num)
    (max_lt ((Finset.sup_lt_iff one_pos).2 fun ν _ => (hca ν).2)
      ((Finset.sup_lt_iff one_pos).2 fun i _ => (hcu i).2))
  -- the unit ball of `B` is within `δ` of sums over `p`-th powers
  let T := approxSubring w p B z δ hzB
  have hTc : ∀ y t, w y ≤ 1 → t ∈ T → w (y - t) ≤ δ → y ∈ T := fun y t hy ht hyt =>
    mem_approxSubring_of_sub hy ht hyt
  have hTa : ∀ ν, a ν ∈ T := fun ν => mem_approxSubring.2 ⟨(hA.1 ν).2, ca ν,
    fun I => (hca ν).1 I, (le_sup (f := fun ν => w (a ν - pComb p z (ca ν))) (mem_univ ν)).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩
  have hTu : ∀ i, (u i : P) ∈ T := fun i => mem_approxSubring.2 ⟨(hu1 i).le, cu i,
    fun I => (hcu i).1 I,
    (le_sup (f := fun i => w ((u i : P) - pComb p z (cu i))) (mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩
  have hTK : ∀ k ∈ K', w k ≤ 1 → k ∈ T := by
    intro k hk hk1
    obtain ⟨b, hb, hbI⟩ := exists_eq_pComb_of_isOrthonormalPBasis hu ⟨k, hk⟩
    have hbe := congrArg K'.subtype hb
    rw [map_pComb] at hbe
    change k = pComb p (fun i => (u i : P)) (fun I => (b I : P)) at hbe
    rw [hbe]
    refine T.sum_mem fun I _ => T.mul_mem (T.prod_mem fun i _ => T.pow_mem (hTu i) _) ?_
    exact pow_mem_approxSubring hzB (hKB _ (b I).2)
      ((pow_le_one_iff hp.ne_zero).1 ((hbI I).trans hk1))
  have hTA : ∀ y ∈ A, w y ≤ 1 → y ∈ T := fun y hy hy1 =>
    mem_of_isAffinoidPresentation hA T hδ0 hTc hTK hTa hy hy1
  have hTf : (f : P)⁻¹ ∈ T := by
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    have e : (f : P)⁻¹ = (f : P) ^ q * ((f : P)⁻¹) ^ p := by
      rw [hq, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hf0, one_pow, one_mul]
    rw [e]
    exact T.mul_mem (T.pow_mem (hTA _ f.2 hf1.le) q)
      (pow_mem_approxSubring hzB hfiB (by rw [map_inv₀, hf1, inv_one]))
  have hTB : ∀ y ∈ B, w y ≤ 1 → ∃ c : (Fin s → Fin p) → P,
      (∀ I, c I ∈ B ∧ w (c I) ≤ 1) ∧ w (y - pComb p z c) ≤ δ := by
    intro y hy hy1
    obtain ⟨_, ⟨x, e, rfl⟩, hxy⟩ := (show y ∈ valuedClosure w (S0 : Set P) from hy) δ hδ0
    have hwx : w ((x : P) / (f : P) ^ e) = w (x : P) := by
      rw [map_div₀, map_pow, hf1, one_pow, div_one]
    have hx1 : w (x : P) ≤ 1 := by
      rw [← hwx, show (x : P) / (f : P) ^ e = y - (y - x / (f : P) ^ e) by ring]
      exact (w.map_sub _ _).trans (max_le hy1 (hxy.le.trans hδ1.le))
    have hxT : (x : P) / (f : P) ^ e ∈ T := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact T.mul_mem (hTA _ x.2 hx1) (T.pow_mem hTf e)
    exact (mem_approxSubring.1 (hTc y _ hy1 hxT hxy.le)).2
  refine ⟨f, B, s, z, hf1, hDf, rfl, fun i => (hz i).1, ?_⟩
  unfold IsOrthonormalPBasisOf
  refine ⟨hzB, fun y hy => ?_, fun c hc J => ?_⟩
  · exact exists_eq_pComb_of_approx hsc hP₀ (fun x hx => hKB x (hle hx))
      (valuedClosure_valuedClosure_subset w _) hzB hδ0 hδ1 hTB y hy
  refine pow_le_valuation_pComb hP₀.2 (fun x hx => hKB x (hle hx)) ?_ c hc J
  -- independence in `B` from independence in `A`, by density of `A[1/f]`
  intro c hc hlt I
  have happr : ∀ I, ∃ y' ∈ (S0 : Set P), w (c I - y') < 1 / 2 := fun I =>
    (show c I ∈ valuedClosure w (S0 : Set P) from (hc I).1) _ (by norm_num)
  choose y' hy' hcy using happr
  choose x e hxe using hy'
  set E := univ.sup e
  let x' : (Fin s → Fin p) → P := fun I => (x I : P) * (f : P) ^ (E - e I)
  have hy'x : ∀ I, y' I = ((f : P) ^ E)⁻¹ * x' I := fun I => by
    have hfE : (f : P) ^ E = (f : P) ^ (E - e I) * (f : P) ^ e I := by
      rw [← pow_add, Nat.sub_add_cancel (le_sup (f := e) (mem_univ I))]
    rw [hxe I, hfE]
    simp only [x']
    field_simp
  have hw' : ∀ I, w (y' I) ≤ 1 := fun I => by
    rw [show y' I = c I - (c I - y' I) by ring]
    exact (w.map_sub _ _).trans (max_le (hc I).2 ((hcy I).le.trans (by norm_num)))
  have hwx' : ∀ I, w (x' I) = w (y' I) := fun I => by
    rw [hy'x I, map_mul w ((f : P) ^ E)⁻¹, hfk, one_mul]
  have hlt' : w (pComb p z x') < 1 := by
    have e1 : pComb p z y' = (((f : P) ^ E)⁻¹) ^ p * pComb p z x' := by
      rw [← pComb_smul]
      congr 1
      funext I
      exact hy'x I
    have e2 : pComb p z y' = pComb p z c - pComb p z (c - y') := by
      rw [pComb_sub]
      ring
    have h2 : w (pComb p z (c - y')) < 1 :=
      (valuation_pComb_le p (fun i => (hz i).2) fun I => (hcy I).le).trans_lt
        (pow_lt_one₀ zero_le (by norm_num) hp.ne_zero)
    have h3 : w (pComb p z y') < 1 := by
      rw [e2]
      exact (w.map_sub _ _).trans_lt (max_lt hlt h2)
    rwa [e1, map_mul, map_pow, hfk, one_pow, one_mul] at h3
  have hall := hind x' (fun I => ⟨A.mul_mem (x I).2 (A.pow_mem f.2 _),
    (hwx' I).le.trans (hw' I)⟩) hlt' I
  rw [hwx'] at hall
  rw [show c I = y' I + (c I - y' I) by ring]
  exact (w.map_add _ _).trans_lt (max_lt hall ((hcy I).trans (by norm_num)))

/-- **Step 2.** The closure of an invariant localization of a ring with an affinoid presentation
and a lift of an action has an orthonormal `p`-basis. -/
theorem existsOrthonormalPBasisOfLocalization : ExistsOrthonormalPBasisOfLocalization.{u} p :=
  existsOrthonormalPBasisOfLocalization_of_pBasis p (existsPBasisLocalizationOfGaAction p)

end Main

end Arc

end Singularity
