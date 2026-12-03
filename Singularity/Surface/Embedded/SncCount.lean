/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.Multiplicity

/-!
# The count of the blowups that give normal crossings

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves the combinatorial part of Steps 3 and 4 of the proof of Volume 4, Theorem 3.1.8, part 2 of the handbook. It shows that the local rules of a blowup lower `τ` or the number of triple points, and that a finite configuration reaches the normal crossings state after finitely many blowups.

We model the singular points of the reduced total transform `D` by a finite multiset of points. A point `P = (r, L)` has `r` components of `D` through it, and `L` is the multiset of the contacts `ℓ_P = ℓ(𝒪_P/(a, b))` of the pairs of components through `P`. The count `τ` is the sum of `ℓ - 1` over all pairs at all points, and the number of triple points is the number of points with `r ≥ 3`. Then `τ = 0` and no triple points means that each point has at most two components and each pair has contact at most `1`.

The local rules of a blowup at a point `Q = (r, L)` are these.

* Step 3, the blowup of a point with a contact `ℓ ≥ 2`. The points of `D` other than `Q` do not change. A pair with contact `ℓ ≥ 2` gives a pair with contact `ℓ - 1` on the exceptional curve `E` (`Singularity.blowupChart_contact_step`). A pair with contact `1` is separated (`Singularity.blowupChart_strict_separated`). Each of the `r` strict transforms meets `E` with contact `1` (`Singularity.blowupChart_strict_isMaximal`). So the multiset of all the contacts at the new points is `{ℓ - 1 : ℓ ∈ L, ℓ ≥ 2} + {1, ..., 1}`, with `r` copies of `1`.
* Step 4, the blowup of a triple point when `τ = 0`. All pairs through `Q` have contact `1`, so the strict transforms are separated, and each meets `E` transversally at its own point. So `Q` is replaced by `r` points, each with `2` components and one pair of contact `1`.

## Main results

* `Singularity.sncTau_blowup_add_card`: under the rule of Step 3, `τ` goes down by the number of pairs at `Q` with contact at least `2`.
* `Singularity.sncTau_blowup_lt`: under the rule of Step 3, `τ` goes down.
* `Singularity.sncTau_blowup_triple`, `Singularity.sncTriple_blowup`: under the rule of Step 4, `τ` stays `0` and the number of triple points goes down by `1`.
* `Singularity.exists_iterate_snc_config`: if a blowup map follows the rule of Step 3 while `τ > 0` and the rule of Step 4 while `τ = 0` and there are triple points, then after at most `τ` blowups of the first kind and at most `t` blowups of the second kind, each point has at most two components and each pair has contact at most `1`.

## What is not proved

The geometric input is a hypothesis. The rules of Steps 3 and 4 above are assumed for the blowup map. The local algebra behind each rule is proved in the chart model in `Singularity/Surface/Embedded/ContactChart.lean` and `Singularity/Surface/Embedded/OtherPairs.lean`, but the facts that the blowup is an isomorphism away from `Q`, that the strict transforms meet `E` only at the points found in the two charts, and that the points of the two charts glue to the points of `E ≅ ℙ^1_k` are not proved. The model does not check that a point with `r` components has `r(r - 1)/2` pairs. The facts that `u, v` form a regular system of parameters and that `R/(v)` is a discrete valuation ring are hypotheses of the chart lemmas. The conclusion that the reduced total transform `D_n` has simple normal crossings in the sense of Definition 3.1.2 is not proved as a statement on schemes.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Section V.3.
-/

namespace Singularity

section Contacts

/-- The sum of `ℓ - 1` over a multiset of contacts is `0` if each contact is at most `1`. -/
theorem sum_map_pred_eq_zero {M : Multiset ℕ} (h : ∀ l ∈ M, l ≤ 1) :
    (M.map fun l => l - 1).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, Multiset.sum_zero]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons.mpr (Or.inl rfl))
    have hs := ih (fun l hl => h l (Multiset.mem_cons.mpr (Or.inr hl)))
    omega

/-- If the sum of `ℓ - 1` over a multiset of contacts is `0`, then each contact is at most `1`. -/
theorem le_one_of_sum_map_pred_eq_zero {M : Multiset ℕ} (h : (M.map fun l => l - 1).sum = 0) :
    ∀ l ∈ M, l ≤ 1 := by
  induction M using Multiset.induction_on with
  | empty =>
    intro l hl
    exact absurd hl (Multiset.notMem_zero l)
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at h
    intro l hl
    rcases Multiset.mem_cons.mp hl with rfl | hl
    · omega
    · exact ih (by omega) l hl

/-- The contacts `ℓ ≥ 2` each go down by `1`: the sum of `ℓ - 1` goes down by the number of contacts `ℓ ≥ 2`. -/
theorem sum_map_pred_filter_add_card (L : Multiset ℕ) :
    (((L.filter fun l => 2 ≤ l).map fun l => l - 1).map fun l => l - 1).sum +
      (L.filter fun l => 2 ≤ l).card = (L.map fun l => l - 1).sum := by
  induction L using Multiset.induction_on with
  | empty =>
    simp only [Multiset.filter_zero, Multiset.map_zero, Multiset.sum_zero, Multiset.card_zero,
      add_zero]
  | cons a s ih =>
    by_cases h : 2 ≤ a
    · simp only [Multiset.filter_cons_of_pos (p := fun l : ℕ => 2 ≤ l) s h, Multiset.map_cons,
        Multiset.sum_cons, Multiset.card_cons]
      omega
    · simp only [Multiset.filter_cons_of_neg (p := fun l : ℕ => 2 ≤ l) s h, Multiset.map_cons,
        Multiset.sum_cons]
      omega

end Contacts

section Config

/-- The count `τ` at one point `P = (r, L)`: the sum of `ℓ - 1` over the contacts `ℓ ∈ L` of the pairs of components through `P` (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
def sncPointTau (P : ℕ × Multiset ℕ) : ℕ :=
  (P.2.map fun l => l - 1).sum

/-- The count `τ` of a configuration of points (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). -/
def sncTau (c : Multiset (ℕ × Multiset ℕ)) : ℕ :=
  (c.map sncPointTau).sum

/-- The number of triple points of a configuration: the points with at least `3` components (Volume 4, Theorem 3.1.8, Step 4 of the proof, in the handbook). -/
def sncTriple (c : Multiset (ℕ × Multiset ℕ)) : ℕ :=
  (c.filter fun P => 3 ≤ P.1).card

theorem sncTau_zero : sncTau 0 = 0 := by
  show (Multiset.map sncPointTau 0).sum = 0
  rw [Multiset.map_zero, Multiset.sum_zero]

theorem sncTau_cons (Q : ℕ × Multiset ℕ) (c : Multiset (ℕ × Multiset ℕ)) :
    sncTau (Q ::ₘ c) = sncPointTau Q + sncTau c := by
  show (Multiset.map sncPointTau (Q ::ₘ c)).sum = sncPointTau Q + (Multiset.map sncPointTau c).sum
  rw [Multiset.map_cons, Multiset.sum_cons]

theorem sncTau_add (c d : Multiset (ℕ × Multiset ℕ)) :
    sncTau (c + d) = sncTau c + sncTau d := by
  show (Multiset.map sncPointTau (c + d)).sum =
    (Multiset.map sncPointTau c).sum + (Multiset.map sncPointTau d).sum
  rw [Multiset.map_add, Multiset.sum_add]

theorem sncTau_eq_add_erase {Q : ℕ × Multiset ℕ} {c : Multiset (ℕ × Multiset ℕ)} (hQ : Q ∈ c) :
    sncTau c = sncPointTau Q + sncTau (c.erase Q) := by
  have h := sncTau_cons Q (c.erase Q)
  rw [Multiset.cons_erase hQ] at h
  exact h

/-- The count `τ` of a configuration is the sum of `ℓ - 1` over all the contacts at all the points. -/
theorem sncTau_eq_sum_contacts (N : Multiset (ℕ × Multiset ℕ)) :
    sncTau N = (((N.map Prod.snd).sum).map fun l => l - 1).sum := by
  induction N using Multiset.induction_on with
  | empty => simp only [sncTau_zero, Multiset.map_zero, Multiset.sum_zero]
  | cons P N ih =>
    rw [sncTau_cons, ih, Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add,
      sncPointTau]

theorem sncTau_eq_zero_of_le_one {c : Multiset (ℕ × Multiset ℕ)}
    (h : ∀ P ∈ c, ∀ l ∈ P.2, l ≤ 1) : sncTau c = 0 := by
  induction c using Multiset.induction_on with
  | empty => exact sncTau_zero
  | cons Q c ih =>
    rw [sncTau_cons]
    have hQ : sncPointTau Q = 0 := sum_map_pred_eq_zero (h Q (Multiset.mem_cons.mpr (Or.inl rfl)))
    have hc := ih (fun P hP => h P (Multiset.mem_cons.mpr (Or.inr hP)))
    omega

theorem le_one_of_sncTau_eq_zero {c : Multiset (ℕ × Multiset ℕ)} (h : sncTau c = 0) :
    ∀ P ∈ c, ∀ l ∈ P.2, l ≤ 1 := by
  induction c using Multiset.induction_on with
  | empty =>
    intro P hP
    exact absurd hP (Multiset.notMem_zero P)
  | cons Q c ih =>
    rw [sncTau_cons] at h
    have hQ : sncPointTau Q = 0 := by omega
    intro P hP
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact le_one_of_sum_map_pred_eq_zero hQ
    · exact ih (by omega) P hP

theorem le_two_of_sncTriple_eq_zero {c : Multiset (ℕ × Multiset ℕ)} (h : sncTriple c = 0) :
    ∀ P ∈ c, P.1 ≤ 2 := by
  intro P hP
  by_contra hlt
  have h3 : 3 ≤ P.1 := by omega
  have hpos : 0 < (c.filter fun P => 3 ≤ P.1).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨P, Multiset.mem_filter.mpr ⟨hP, h3⟩⟩
  have h' : (c.filter fun P => 3 ≤ P.1).card = 0 := h
  omega

theorem sncTriple_add (c d : Multiset (ℕ × Multiset ℕ)) :
    sncTriple (c + d) = sncTriple c + sncTriple d := by
  show ((c + d).filter fun P => 3 ≤ P.1).card =
    (c.filter fun P => 3 ≤ P.1).card + (d.filter fun P => 3 ≤ P.1).card
  rw [Multiset.filter_add, Multiset.card_add]

theorem sncTriple_eq_add_erase {Q : ℕ × Multiset ℕ} {c : Multiset (ℕ × Multiset ℕ)} (hQ : Q ∈ c)
    (h3 : 3 ≤ Q.1) : sncTriple c = sncTriple (c.erase Q) + 1 := by
  have h : sncTriple (Q ::ₘ c.erase Q) = sncTriple (c.erase Q) + 1 := by
    show ((Q ::ₘ c.erase Q).filter fun P => 3 ≤ P.1).card =
      ((c.erase Q).filter fun P => 3 ≤ P.1).card + 1
    rw [Multiset.filter_cons_of_pos (p := fun P : ℕ × Multiset ℕ => 3 ≤ P.1) _ h3,
      Multiset.card_cons]
  rw [Multiset.cons_erase hQ] at h
  exact h

/-- The new points of Step 4 have `τ = 0`. -/
theorem sncTau_replicate (n : ℕ) :
    sncTau (Multiset.replicate n ((2, {1}) : ℕ × Multiset ℕ)) = 0 := by
  apply sncTau_eq_zero_of_le_one
  intro P hP l hl
  rw [Multiset.eq_of_mem_replicate hP] at hl
  have hl' : l ∈ ({1} : Multiset ℕ) := hl
  exact (Multiset.mem_singleton.mp hl').le

/-- The new points of Step 4 are not triple points. -/
theorem sncTriple_replicate (n : ℕ) :
    sncTriple (Multiset.replicate n ((2, {1}) : ℕ × Multiset ℕ)) = 0 := by
  show ((Multiset.replicate n ((2, {1}) : ℕ × Multiset ℕ)).filter fun P => 3 ≤ P.1).card = 0
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro P hP h3
  rw [Multiset.eq_of_mem_replicate hP] at h3
  exact absurd (h3 : 3 ≤ 2) (by decide)

/-- **The drop of `τ` in Step 3** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). Let `Q = (r, L)` be a point of the configuration `c`. Replace `Q` by new points `N` whose contacts are `{ℓ - 1 : ℓ ∈ L, ℓ ≥ 2}` together with `r` contacts `1`. Then `τ` goes down by the number of contacts `ℓ ≥ 2` in `L`. -/
theorem sncTau_blowup_add_card {Q : ℕ × Multiset ℕ} {c N : Multiset (ℕ × Multiset ℕ)}
    (hQ : Q ∈ c)
    (hN : (N.map Prod.snd).sum =
      ((Q.2.filter fun l => 2 ≤ l).map fun l => l - 1) + Multiset.replicate Q.1 1) :
    sncTau (c.erase Q + N) + (Q.2.filter fun l => 2 ≤ l).card = sncTau c := by
  have h1 := sum_map_pred_filter_add_card Q.2
  have h2 : ((Multiset.replicate Q.1 1).map fun l : ℕ => l - 1).sum = 0 :=
    sum_map_pred_eq_zero (fun l hl => (Multiset.eq_of_mem_replicate hl).le)
  have h3 := sncTau_eq_add_erase hQ
  have h4 : sncPointTau Q = (Q.2.map fun l => l - 1).sum := rfl
  have h5 : sncTau N =
      (((Q.2.filter fun l => 2 ≤ l).map fun l => l - 1).map fun l => l - 1).sum := by
    rw [sncTau_eq_sum_contacts, hN, Multiset.map_add, Multiset.sum_add, h2, add_zero]
  rw [sncTau_add]
  omega

/-- **Step 3 lowers `τ`** (Volume 4, Theorem 3.1.8, Step 3 of the proof, in the handbook). If the point `Q` has a contact `ℓ ≥ 2`, then the rule of Step 3 lowers `τ`. -/
theorem sncTau_blowup_lt {Q : ℕ × Multiset ℕ} {c N : Multiset (ℕ × Multiset ℕ)} (hQ : Q ∈ c)
    (hl : ∃ l ∈ Q.2, 2 ≤ l)
    (hN : (N.map Prod.snd).sum =
      ((Q.2.filter fun l => 2 ≤ l).map fun l => l - 1) + Multiset.replicate Q.1 1) :
    sncTau (c.erase Q + N) < sncTau c := by
  obtain ⟨l, hlQ, h2⟩ := hl
  have hpos : 0 < (Q.2.filter fun l => 2 ≤ l).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨l, Multiset.mem_filter.mpr ⟨hlQ, h2⟩⟩
  have h := sncTau_blowup_add_card hQ hN
  omega

/-- **Step 4 keeps `τ = 0`** (Volume 4, Theorem 3.1.8, Step 4 of the proof, in the handbook). If `τ = 0` and the point `Q = (r, L)` is replaced by `r` points with two components and contact `1`, then `τ` stays `0`. -/
theorem sncTau_blowup_triple {Q : ℕ × Multiset ℕ} {c : Multiset (ℕ × Multiset ℕ)} (hQ : Q ∈ c)
    (h0 : sncTau c = 0) :
    sncTau (c.erase Q + Multiset.replicate Q.1 ((2, {1}) : ℕ × Multiset ℕ)) = 0 := by
  have h := sncTau_eq_add_erase hQ
  rw [sncTau_add, sncTau_replicate]
  omega

/-- **Step 4 lowers the number of triple points** (Volume 4, Theorem 3.1.8, Step 4 of the proof, in the handbook). If the point `Q = (r, L)` has `r ≥ 3` and is replaced by `r` points with two components, then the number of triple points goes down by `1`. -/
theorem sncTriple_blowup {Q : ℕ × Multiset ℕ} {c : Multiset (ℕ × Multiset ℕ)} (hQ : Q ∈ c)
    (h3 : 3 ≤ Q.1) :
    sncTriple (c.erase Q + Multiset.replicate Q.1 ((2, {1}) : ℕ × Multiset ℕ)) < sncTriple c := by
  rw [sncTriple_add, sncTriple_replicate, sncTriple_eq_add_erase hQ h3]
  omega

/-- **Finitely many blowups give normal crossings** (Volume 4, Theorem 3.1.8, part 2, Steps 3 and 4 of the proof, in the handbook). Let `bl` be a blowup map on configurations. While `τ > 0`, let `bl` blow up a point `Q` with a contact `ℓ ≥ 2` and follow the rule of Step 3. While `τ = 0` and there are triple points, let `bl` blow up a triple point and follow the rule of Step 4. Then for each configuration `c` there are `n ≤ τ(c)` and `n' ≤ t(bl^[n] c)` such that after `n + n'` blowups each point has at most two components and each pair has contact at most `1`. -/
theorem exists_iterate_snc_config
    (bl : Multiset (ℕ × Multiset ℕ) → Multiset (ℕ × Multiset ℕ))
    (h₃ : ∀ c, 0 < sncTau c → ∃ Q ∈ c, (∃ l ∈ Q.2, 2 ≤ l) ∧ ∃ N, bl c = c.erase Q + N ∧
      (N.map Prod.snd).sum =
        ((Q.2.filter fun l => 2 ≤ l).map fun l => l - 1) + Multiset.replicate Q.1 1)
    (h₄ : ∀ c, sncTau c = 0 → 0 < sncTriple c → ∃ Q ∈ c, 3 ≤ Q.1 ∧
      bl c = c.erase Q + Multiset.replicate Q.1 ((2, {1}) : ℕ × Multiset ℕ))
    (c : Multiset (ℕ × Multiset ℕ)) :
    ∃ n ≤ sncTau c, ∃ n' ≤ sncTriple (bl^[n] c),
      ∀ P ∈ bl^[n' + n] c, P.1 ≤ 2 ∧ ∀ l ∈ P.2, l ≤ 1 := by
  have h₃' : ∀ c', 0 < sncTau c' → sncTau (bl c') < sncTau c' := by
    intro c' hc
    obtain ⟨Q, hQ, hl, N, hbl, hN⟩ := h₃ c' hc
    rw [hbl]
    exact sncTau_blowup_lt hQ hl hN
  have h₄' : ∀ c', sncTau c' = 0 → 0 < sncTriple c' →
      sncTau (bl c') = 0 ∧ sncTriple (bl c') < sncTriple c' := by
    intro c' h0 hc
    obtain ⟨Q, hQ, h3, hbl⟩ := h₄ c' h0 hc
    rw [hbl]
    exact ⟨sncTau_blowup_triple hQ h0, sncTriple_blowup hQ h3⟩
  obtain ⟨n, hn, -, n', hn', hτ, ht⟩ := exists_iterate_snc sncTau sncTriple bl bl h₃' h₄' c
  refine ⟨n, hn, n', hn', ?_⟩
  rw [Function.iterate_add_apply]
  intro P hP
  exact ⟨le_two_of_sncTriple_eq_zero ht P hP, le_one_of_sncTau_eq_zero hτ P hP⟩

end Config

end Singularity
