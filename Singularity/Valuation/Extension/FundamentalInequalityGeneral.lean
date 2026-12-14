/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.FundamentalInequalityOverring

/-!
# The fundamental inequality for finitely many extensions in each rank

This file proves Volume 3, Theorem 3.1.2 of the handbook (the fundamental inequality `∑ e_l f_l ≤ n`) in full: for finitely many distinct valuation rings `V_1, ..., V_g` of a finite extension `L/K` with the same intersection with `K`, in each rank and for each `g`. The earlier files prove the cases where the rings are pairwise independent (`Singularity.Valuation.Extension.FundamentalInequalityIndependent`) and where all the pairwise joins are one ring `W` (`Singularity.Valuation.FundamentalInequalityOverring`). Here the joins can be different.

Mathlib writes valuations multiplicatively, and the value group is the group of units `V.ValueGroupˣ`.

The proof is an induction on the number `g` of rings, in the general form with subgroups `H_l` and fields `F_l` of `Singularity.Valuation.Extension.FundamentalInequalityIndependent`.

1. The valuation rings of `L` that contain a valuation ring form a chain (`ValuationSubring.le_total_of_le`). So the relation `V_i ⊔ V_l ≠ L` is transitive (`ValuationSubring.sup_ne_top_of_sup_ne_top`). If no `V_l` is `L`, the rings fall into classes, and the joins `T_a` of the classes are proper and pairwise independent (`ValuationSubring.exists_le_ne_top_sup_eq_top`).
2. The independent case holds also when the rings `T_a` have different intersections with `K`, if one valuation ring `O` of `K` lies in each of these intersections. The proof of linear independence takes the coefficient with the largest value at `O` (`ValuationSubring.linearIndependent_sigma_of_valuation_of_le_comap`).
3. The reduction through a ring `W` that contains the `V_l` (`ValuationSubring.exists_sum_card_quotient_mul_finrank_le_of_le`): the inequality for the images of the `V_l` in the residue field `k_W` over the residue field of `W ∩ K` gives `∑ e_l f_l ≤ e(W) [k_W : k_{W ∩ K}]`. This uses the multiplicativity of `e` and `f` from `Singularity.Valuation.FundamentalInequalityOverring`.
4. Let `W` be the join of all the `V_l`. In `k_W` the join of the images of the `V_l` is `k_W`. So for `g ≥ 2` no image is `k_W`, and each class of step 1 has fewer than `g` rings. The induction hypothesis in the residue field of each class join `T_a` and step 3 give `∑_{l ∈ a} e_l f_l ≤ e(T_a) f(T_a)`. Step 2 gives `∑_a e(T_a) f(T_a) ≤ [k_W : k_{W ∩ K}]`. The case `g = 1` for `W` gives `e(W) [k_W : k_{W ∩ K}] ≤ n`.

## Main results

* `Singularity.ValuationSubring.le_total_of_le`: two valuation rings that contain one valuation ring are comparable.
* `Singularity.ValuationSubring.exists_le_ne_top_sup_eq_top`: the classes of rings with a proper join, and their pairwise independent joins.
* `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top_of_le_comap`: the independent case for rings whose intersections with `K` contain one valuation ring of `K`.
* `Singularity.ValuationSubring.exists_sum_card_quotient_mul_finrank_le_of_le`: the reduction through a common overring `W`.
* `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective`: Theorem 3.1.2 of the handbook, `∑ e_l f_l ≤ n`, for finitely many distinct extensions, in each rank.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI, Section 10 and Section 11.
* [EP05] A. J. Engler, A. Prestel, Valued Fields, Section 2.3 and Section 3.3.
-/

open IsLocalRing

namespace Singularity

/-- **A sum over classes** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook). Let `T` map each index into the finite set `ρ`, and let `s M` be the set of the indices `l` with `T l = M`. If the sum of `f` over each class `s a` is at most `b a`, then the sum of `f` over all the indices is at most the sum of the `b a`. -/
theorem sum_le_sum_of_forall_sum_fiber_le {σ α : Type*} [Fintype σ] [DecidableEq α]
    (f : σ → ℕ) (T : σ → α) (ρ : Finset α) (hρ : ∀ l, T l ∈ ρ) (s : α → Finset σ)
    (hs : ∀ M l, l ∈ s M ↔ T l = M) (b : ρ → ℕ) (hb : ∀ a : ρ, ∑ l : s a.1, f l ≤ b a) :
    ∑ l, f l ≤ ∑ a : ρ, b a := by
  calc ∑ l, f l = ∑ M ∈ ρ, ∑ l ∈ Finset.univ.filter (fun l => T l = M), f l :=
        (Finset.sum_fiberwise_of_maps_to (fun l _ => hρ l) f).symm
    _ = ∑ a : ρ, ∑ l : s a.1, f l := by
        rw [← Finset.sum_coe_sort ρ]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_coe_sort (s a.1) f]
        refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
        rw [Finset.mem_filter, hs]
        simp only [Finset.mem_univ, true_and]
    _ ≤ ∑ a : ρ, b a := Finset.sum_le_sum fun a _ => hb a

section Overrings

variable {K : Type*} [Field K]

/-- **The overrings of a valuation ring form a chain** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `C ⊆ A` and `C ⊆ B` be valuation rings of `K`. Then `A ⊆ B` or `B ⊆ A`. Take `a ∈ A` with `a ∉ B` and `b ∈ B`. If `a / b ∈ C`, then `a = (a / b) b ∈ B`, which is false. So `b / a ∈ C ⊆ A`, and `b = (b / a) a ∈ A`. -/
theorem ValuationSubring.le_total_of_le {A B C : ValuationSubring K} (hA : C ≤ A) (hB : C ≤ B) :
    A ≤ B ∨ B ≤ A := by
  by_cases hAB : A ≤ B
  · exact Or.inl hAB
  · right
    obtain ⟨a, haA, haB⟩ : ∃ a ∈ A, a ∉ B := by
      by_contra h
      exact hAB fun x hx => Classical.byContradiction fun hxB => h ⟨x, hx, hxB⟩
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0] at haB
      exact haB B.zero_mem
    intro b hb
    by_cases hb0 : b = 0
    · rw [hb0]
      exact A.zero_mem
    rcases C.mem_or_inv_mem (a * b⁻¹) with h | h
    · have hmem := B.mul_mem _ _ (hB h) hb
      rw [inv_mul_cancel_right₀ hb0] at hmem
      exact absurd hmem haB
    · have hmem := A.mul_mem _ _ (hA h) haA
      rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel₀ ha0, mul_one] at hmem
      exact hmem

/-- **A proper join is a transitive relation** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `A ⊔ B ≠ K` and `A ⊔ C ≠ K`. Then `B ⊔ C ≠ K`. The rings `A ⊔ B` and `A ⊔ C` contain `A`, so they are comparable, and the larger one contains `B ⊔ C`. -/
theorem ValuationSubring.sup_ne_top_of_sup_ne_top {A B C : ValuationSubring K} (hAB : A ⊔ B ≠ ⊤)
    (hAC : A ⊔ C ≠ ⊤) : B ⊔ C ≠ ⊤ := by
  intro hBC
  rcases ValuationSubring.le_total_of_le (le_sup_left : A ≤ A ⊔ B) (le_sup_left : A ≤ A ⊔ C)
    with h | h
  · apply hAC
    apply top_le_iff.mp
    rw [← hBC]
    exact sup_le ((le_sup_right : B ≤ A ⊔ B).trans h) le_sup_right
  · apply hAB
    apply top_le_iff.mp
    rw [← hBC]
    exact sup_le le_sup_right ((le_sup_right : C ≤ A ⊔ C).trans h)

/-- Let `B ≠ K` be a valuation ring, and let `s` be a finite set of indices with `B ⊔ V_m ≠ K` for each `m ∈ s`. Then there is a valuation ring `M ≠ K` that contains `B` and each `V_m` for `m ∈ s`. The rings `B ⊔ V_m` contain `B`, so they form a chain, and `M` is the largest one. -/
theorem ValuationSubring.exists_ne_top_le_forall_le {ι : Type*} (V : ι → ValuationSubring K)
    {B : ValuationSubring K} (hB : B ≠ ⊤) (s : Finset ι) (hs : ∀ m ∈ s, B ⊔ V m ≠ ⊤) :
    ∃ M : ValuationSubring K, M ≠ ⊤ ∧ B ≤ M ∧ ∀ m ∈ s, V m ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B, hB, le_rfl, fun m hm => absurd hm (Finset.notMem_empty m)⟩
  | insert m s hms ih =>
    obtain ⟨M, hMt, hBM, hM⟩ := ih fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hm := hs m (Finset.mem_insert_self m s)
    rcases ValuationSubring.le_total_of_le hBM (le_sup_left : B ≤ B ⊔ V m) with h | h
    · refine ⟨B ⊔ V m, hm, le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]
        exact le_sup_right
      · exact (hM j hj).trans h
    · refine ⟨M, hMt, hBM, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with hj | hj
      · rw [hj]
        exact (le_sup_right : V m ≤ B ⊔ V m).trans h
      · exact hM j hj

/-- **The classes of rings with a proper join** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `V_l` be finitely many valuation rings of `K`, none equal to `K`. Then there are valuation rings `T_l ≠ K` with `V_l ⊆ T_l` such that `T_i ⊔ T_l = K` whenever `T_i ≠ T_l`. Take for `T_l` the join of the rings `V_m` with `V_l ⊔ V_m ≠ K`. If `V_i ⊔ V_l ≠ K`, then `i` and `l` have the same class, so `T_i = T_l`. -/
theorem ValuationSubring.exists_le_ne_top_sup_eq_top {σ : Type*} [Fintype σ]
    (V : σ → ValuationSubring K) (hV : ∀ l, V l ≠ ⊤) :
    ∃ T : σ → ValuationSubring K, (∀ l, V l ≤ T l) ∧ (∀ l, T l ≠ ⊤) ∧
      ∀ i l, T i ≠ T l → T i ⊔ T l = ⊤ := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : σ → Finset σ, ∀ l m, m ∈ C l ↔ V l ⊔ V m ≠ ⊤ :=
    ⟨fun l => Finset.univ.filter fun m => V l ⊔ V m ≠ ⊤, fun l m => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  have hlC : ∀ l, l ∈ C l := fun l => (hC l l).mpr (by
    rw [sup_idem]
    exact hV l)
  have hCsub : ∀ i l, V i ⊔ V l ≠ ⊤ → C l ⊆ C i := by
    intro i l hil m hm
    have hli : V l ⊔ V i ≠ ⊤ := by
      rw [sup_comm]
      exact hil
    exact (hC i m).mpr (ValuationSubring.sup_ne_top_of_sup_ne_top hli ((hC l m).mp hm))
  have hTle : ∀ i l, C l ⊆ C i → (C l).sup' ⟨l, hlC l⟩ V ≤ (C i).sup' ⟨i, hlC i⟩ V :=
    fun i l h => Finset.sup'_le _ _ fun m hm => Finset.le_sup' V (h hm)
  refine ⟨fun l => (C l).sup' ⟨l, hlC l⟩ V, fun l => Finset.le_sup' V (hlC l), fun l => ?_,
    fun i l hil => ?_⟩
  · obtain ⟨M, hMt, -, hM⟩ := ValuationSubring.exists_ne_top_le_forall_le V (hV l) (C l)
      fun m hm => (hC l m).mp hm
    intro htop
    apply hMt
    apply top_le_iff.mp
    calc (⊤ : ValuationSubring K) = (C l).sup' ⟨l, hlC l⟩ V := htop.symm
      _ ≤ M := Finset.sup'_le _ _ hM
  · by_contra h
    apply hil
    have h' : V i ⊔ V l ≠ ⊤ := by
      intro htop
      apply h
      apply top_le_iff.mp
      rw [← htop]
      exact sup_le_sup (Finset.le_sup' V (hlC i)) (Finset.le_sup' V (hlC l))
    have h'' : V l ⊔ V i ≠ ⊤ := by
      rw [sup_comm]
      exact h'
    exact le_antisymm (hTle l i (hCsub l i h'')) (hTle i l (hCsub i l h'))

end Overrings

/-- The algebra structure on the residue field of `W` over the residue field of `W ∩ K`, given by `ValuationSubring.residueFieldComapMap`. -/
noncomputable def ValuationSubring.residueFieldComapAlgebra {K L : Type*} [Field K] [Field L]
    [Algebra K L] (W : ValuationSubring L) :
    Algebra (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
  (ValuationSubring.residueFieldComapMap K W).toAlgebra

attribute [local instance] ValuationSubring.residueFieldComapAlgebra

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

variable (K) in
/-- The residues of the elements of `W ∩ K` lie in the image of the residue field of `W ∩ K`. -/
theorem ValuationSubring.exists_residueFieldComapMap_eq (W : ValuationSubring L) (c : K)
    (hc : algebraMap K L c ∈ W) :
    ∃ f : ResidueField (W.comap (algebraMap K L)),
      algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) f =
        residue W ⟨algebraMap K L c, hc⟩ :=
  ⟨residue _ ⟨c, ValuationSubring.mem_comap.mpr hc⟩,
    ValuationSubring.residueFieldComapMap_residue W ⟨c, ValuationSubring.mem_comap.mpr hc⟩⟩

/-- The images in `k_W` of distinct valuation rings `V_l ⊆ W` are distinct. -/
theorem ValuationSubring.injective_reductionOfLE {σ : Type*} {V : σ → ValuationSubring L}
    (hV : Function.Injective V) {W : ValuationSubring L} (hVW : ∀ l, V l ≤ W) :
    Function.Injective fun l => ValuationSubring.reductionOfLE (hVW l) := fun i l hil =>
  hV (le_antisymm
    ((ValuationSubring.reductionOfLE_le_reductionOfLE_iff (hVW i) (hVW l)).mp hil.le)
    ((ValuationSubring.reductionOfLE_le_reductionOfLE_iff (hVW l) (hVW i)).mp hil.ge))

/-- Let `V_l ⊆ W` be valuation rings of `L` with the same intersection with `K`. Then their images in `k_W` have the same intersection with the residue field of `W ∩ K`. -/
theorem ValuationSubring.comap_reductionOfLE_eq_comap {σ : Type*} {V : σ → ValuationSubring L}
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    {W : ValuationSubring L} (hVW : ∀ l, V l ≤ W) (i l : σ) :
    (ValuationSubring.reductionOfLE (hVW i)).comap
        (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W)) =
      (ValuationSubring.reductionOfLE (hVW l)).comap
        (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W)) := by
  refine ValuationSubring.ext _ _ fun z => ?_
  obtain ⟨a, rfl⟩ := residue_surjective (R := W.comap (algebraMap K L)) z
  have hil : (a : K) ∈ (V i).comap (algebraMap K L) ↔ (a : K) ∈ (V l).comap (algebraMap K L) := by
    rw [hc i l]
  exact ((ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff (hVW i) a).trans
    hil).trans (ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff (hVW l) a).symm

/-- Let `W` be the smallest valuation ring of `L` that contains the rings `V_l`. Then the only valuation ring of `k_W` that contains the images of all the `V_l` is `k_W`. -/
theorem ValuationSubring.eq_top_of_forall_reductionOfLE_le {σ : Type*}
    {V : σ → ValuationSubring L} {W : ValuationSubring L} (hVW : ∀ l, V l ≤ W)
    (hW : ∀ M : ValuationSubring L, (∀ l, V l ≤ M) → W ≤ M) (M : ValuationSubring (ResidueField W))
    (hM : ∀ l, ValuationSubring.reductionOfLE (hVW l) ≤ M) : M = ⊤ := by
  have hj : ∀ l, V l ≤ ValuationSubring.liftResidue W M := by
    intro l
    refine (ValuationSubring.reductionOfLE_le_reductionOfLE_iff (hVW l)
      (ValuationSubring.liftResidue_le M)).mp ?_
    rw [ValuationSubring.reductionOfLE_liftResidue]
    exact hM l
  have hle : W ≤ ValuationSubring.liftResidue W M := hW _ hj
  refine top_le_iff.mp fun z _ => ?_
  obtain ⟨x, rfl⟩ := residue_surjective (R := W) z
  exact (ValuationSubring.coe_mem_liftResidue_iff x).mp (hle x.2)

/-- **Comparison of values of `K` through a ring of `K`** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook). Let `O` be a valuation ring of `K` with `O ⊆ W ∩ K`. Let `a, b ∈ K` with `b ≠ 0` and `v_O(a) ≤ v_O(b)`. Then `w_W(a) ≤ w_W(b)`. -/
theorem ValuationSubring.valuation_algebraMap_le_of_le_comap {O : ValuationSubring K}
    {W : ValuationSubring L} (hO : O ≤ W.comap (algebraMap K L)) {a b : K} (hb : b ≠ 0)
    (h : O.valuation a ≤ O.valuation b) :
    W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) := by
  have hbv : O.valuation b ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact hb
  have hO1 : O.valuation (a / b) ≤ 1 := by
    rw [map_div₀, div_eq_mul_inv]
    calc O.valuation a * (O.valuation b)⁻¹ ≤ O.valuation b * (O.valuation b)⁻¹ :=
          mul_le_mul' h le_rfl
      _ = 1 := mul_inv_cancel₀ hbv
  have hmem : a / b ∈ W.comap (algebraMap K L) := hO ((O.valuation_le_one_iff _).mp hO1)
  have hW : W.valuation (algebraMap K L (a / b)) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (ValuationSubring.mem_comap.mp hmem)
  calc W.valuation (algebraMap K L a)
      = W.valuation (algebraMap K L (a / b)) * W.valuation (algebraMap K L b) := by
        rw [← map_mul, ← map_mul, div_mul_cancel₀ a hb]
    _ ≤ 1 * W.valuation (algebraMap K L b) := mul_le_mul' hW le_rfl
    _ = W.valuation (algebraMap K L b) := one_mul _

/-- **Linear independence for several extensions through a ring of `K`** (Volume 3, proof of Theorem 3.1.2 of the handbook, for each rank). This is `ValuationSubring.linearIndependent_sigma_of_valuation` with a weaker hypothesis: the intersections `V_l ∩ K` can be different, but they all contain one valuation ring `O` of `K`. The proof takes the coefficient with the largest value at `O`. -/
theorem ValuationSubring.linearIndependent_sigma_of_valuation_of_le_comap {σ : Type*}
    [Fintype σ] (V : σ → ValuationSubring L) (O : ValuationSubring K)
    (hO : ∀ l, O ≤ (V l).comap (algebraMap K L))
    {ι κ : σ → Type*} [∀ l, Fintype (ι l)] [∀ l, Fintype (κ l)] {x : ∀ l, ι l → L}
    {y : ∀ l, κ l → L} (hx0 : ∀ l j, x l j ≠ 0)
    (hx : ∀ l j j', j ≠ j' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      (V l).valuation (algebraMap K L a * x l j) ≠ (V l).valuation (algebraMap K L a' * x l j'))
    (hy0 : ∀ l k, (V l).valuation (y l k) ≤ 1)
    (hy : ∀ l, ∀ d : κ l → K, (∀ k, (V l).valuation (algebraMap K L (d k)) ≤ 1) →
      (V l).valuation (∑ k, algebraMap K L (d k) * y l k) < 1 →
      ∀ k, (V l).valuation (algebraMap K L (d k)) < 1)
    {u : σ → L} (hu1 : ∀ l, (V l).valuation (u l) = 1)
    (hu : ∀ l i, i ≠ l → ∀ (q : ι l × κ l) (j : ι i),
      (V i).valuation (u l * (x l q.1 * y l q.2)) < (V i).valuation (x i j)) :
    LinearIndependent K fun p : (Σ l, ι l × κ l) => u p.1 * (x p.1 p.2.1 * y p.1 p.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p0
  by_contra hp0
  obtain ⟨⟨i, q0⟩, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => O.valuation (g p)) ⟨p0, Finset.mem_univ _⟩
  have hc0 : g ⟨i, q0⟩ ≠ 0 := by
    intro h0
    have h := hp p0 (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact hp0 h
  have hle : ∀ p l, (V l).valuation (algebraMap K L (g p)) ≤
      (V l).valuation (algebraMap K L (g ⟨i, q0⟩)) := fun p l =>
    ValuationSubring.valuation_algebraMap_le_of_le_comap (hO l) hc0 (hp p (Finset.mem_univ _))
  have hcpos : 0 < (V i).valuation (algebraMap K L (g ⟨i, q0⟩)) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact (map_ne_zero (algebraMap K L)).mpr hc0
  obtain ⟨S, hS⟩ : ∃ S : σ → L, ∀ l,
      S l = ∑ q : ι l × κ l, algebraMap K L (g ⟨l, q⟩) * (x l q.1 * y l q.2) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∑ l, u l * S l = 0 := by
    rw [← hg, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Algebra.smul_def]
    ring
  set R := (V i).valuation (algebraMap K L (g ⟨i, q0⟩) * x i q0.1) with hRdef
  have hR0 : R ≠ 0 := by
    rw [hRdef, map_mul]
    refine mul_ne_zero hcpos.ne' ?_
    rw [Valuation.ne_zero_iff]
    exact hx0 i q0.1
  have hRi : R ≤ (V i).valuation (u i * S i) := by
    have : Nonempty (ι i) := ⟨q0.1⟩
    have : Nonempty (κ i) := ⟨q0.2⟩
    obtain ⟨p', hp'eq, hp'max⟩ :=
      exists_valuation_sum_eq_max (V i) (hx i) (hy0 i) (hy i) (fun q => g ⟨i, q⟩)
    rw [map_mul, hu1 i, one_mul, hS, hp'eq]
    exact hp'max q0
  have hlt : ∀ l, l ≠ i → (V i).valuation (u l * S l) < R := by
    intro l hli
    have hexp : u l * S l =
        ∑ q : ι l × κ l, algebraMap K L (g ⟨l, q⟩) * (u l * (x l q.1 * y l q.2)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hexp]
    refine Valuation.map_sum_lt _ hR0 fun q _ => ?_
    rw [map_mul, hRdef, map_mul]
    calc (V i).valuation (algebraMap K L (g ⟨l, q⟩)) *
          (V i).valuation (u l * (x l q.1 * y l q.2))
        ≤ (V i).valuation (algebraMap K L (g ⟨i, q0⟩)) *
            (V i).valuation (u l * (x l q.1 * y l q.2)) :=
          mul_le_mul' (hle ⟨l, q⟩ i) le_rfl
      _ < (V i).valuation (algebraMap K L (g ⟨i, q0⟩)) * (V i).valuation (x i q0.1) :=
          mul_lt_mul_of_pos_left (hu l i (Ne.symm hli) q q0.1) hcpos
  have hrest : (V i).valuation (∑ l ∈ Finset.univ.erase i, u l * S l) < R :=
    Valuation.map_sum_lt _ hR0 fun l hl => hlt l (Finset.ne_of_mem_erase hl)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have hneg : u i * S i = -∑ l ∈ Finset.univ.erase i, u l * S l :=
    eq_neg_of_add_eq_zero_left hsum
  rw [hneg, Valuation.map_neg] at hRi
  exact absurd (lt_of_le_of_lt hRi hrest) (lt_irrefl R)

/-- **The count through a ring of `K`** (Volume 3, proof of Theorem 3.1.2 of the handbook, for each rank). With the hypotheses of `ValuationSubring.linearIndependent_sigma_of_valuation_of_le_comap`, the sum over `l` of the number of the `x_{lj}` times the number of the `y_{lk}` is at most `[L : K]`. -/
theorem ValuationSubring.sum_card_mul_card_le_finrank_of_valuation_of_le_comap
    [FiniteDimensional K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (O : ValuationSubring K) (hO : ∀ l, O ≤ (V l).comap (algebraMap K L))
    {ι κ : σ → Type*} [∀ l, Fintype (ι l)] [∀ l, Fintype (κ l)] {x : ∀ l, ι l → L}
    {y : ∀ l, κ l → L} (hx0 : ∀ l j, x l j ≠ 0)
    (hx : ∀ l j j', j ≠ j' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      (V l).valuation (algebraMap K L a * x l j) ≠ (V l).valuation (algebraMap K L a' * x l j'))
    (hy0 : ∀ l k, (V l).valuation (y l k) ≤ 1)
    (hy : ∀ l, ∀ d : κ l → K, (∀ k, (V l).valuation (algebraMap K L (d k)) ≤ 1) →
      (V l).valuation (∑ k, algebraMap K L (d k) * y l k) < 1 →
      ∀ k, (V l).valuation (algebraMap K L (d k)) < 1)
    {u : σ → L} (hu1 : ∀ l, (V l).valuation (u l) = 1)
    (hu : ∀ l i, i ≠ l → ∀ (q : ι l × κ l) (j : ι i),
      (V i).valuation (u l * (x l q.1 * y l q.2)) < (V i).valuation (x i j)) :
    ∑ l, Fintype.card (ι l) * Fintype.card (κ l) ≤ Module.finrank K L := by
  have h := (ValuationSubring.linearIndependent_sigma_of_valuation_of_le_comap V O hO hx0 hx hy0
    hy hu1 hu).fintype_card_le_finrank
  simp only [Fintype.card_sigma, Fintype.card_prod] at h
  exact h

/-- **The elements `u_l` for independent rings** (Volume 3, proof of Theorem 3.1.2 of the handbook, in each rank). Let `V_i` be finitely many pairwise incomparable valuation rings of `L` with `V_i ⊔ V_l = ⊤` for `i ≠ l`. Let `x_{ij} ∈ L^×` for each `i`, and let `b_t ∈ L` be finitely many elements. Then for each `l` there is `u ∈ L` with `w_l(u) = 1` and `w_i(u b_t) < w_i(x_{ij})` for each `i ≠ l` and all `t, j`. -/
theorem ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt_of_pairwise_sup_eq_top
    {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L) (hA : ∀ i l, V i ≤ V l → i = l)
    (hind : ∀ i l, i ≠ l → V i ⊔ V l = ⊤) {ι : σ → Type*} [∀ l, Fintype (ι l)]
    (x : ∀ l, ι l → L) (hx0 : ∀ l j, x l j ≠ 0) {τ : Type*} [Fintype τ] (b : τ → L)
    (l : σ) :
    ∃ u : L, (V l).valuation u = 1 ∧
      ∀ i, i ≠ l → ∀ (t : τ) (j : ι i),
        (V i).valuation (u * b t) < (V i).valuation (x i j) := by
  classical
  have hM0 : ∀ i t, max ((V i).valuation (b t)) 1 ≠ 0 := fun i t =>
    (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hθ : ∀ i (p : ι i × τ),
      (V i).valuation (x i p.1) * (max ((V i).valuation (b p.2)) 1)⁻¹ ≠ 0 := fun i p => by
    refine mul_ne_zero ?_ (inv_ne_zero (hM0 i p.2))
    rw [Valuation.ne_zero_iff]
    exact hx0 i p.1
  choose γ hγ0 hγ1 hγθ using fun i => exists_ne_zero_le_one_forall_le
    (fun p : ι i × τ => (V i).valuation (x i p.1) * (max ((V i).valuation (b p.2)) 1)⁻¹)
    (hθ i)
  obtain ⟨u, hu1, hu2⟩ :=
    ValuationSubring.exists_valuation_eq_one_forall_valuation_lt_of_sup_eq_top V hA hind l γ hγ0
      hγ1
  refine ⟨u, hu1, fun i hi t j => ?_⟩
  have hMpos : 0 < max ((V i).valuation (b t)) 1 := zero_lt_iff.mpr (hM0 i t)
  rw [map_mul]
  calc (V i).valuation u * (V i).valuation (b t)
      ≤ (V i).valuation u * max ((V i).valuation (b t)) 1 :=
        mul_le_mul' le_rfl (le_max_left _ _)
    _ < (V i).valuation (x i j) * (max ((V i).valuation (b t)) 1)⁻¹ *
          max ((V i).valuation (b t)) 1 :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le (hu2 i hi) (hγθ i (j, t))) hMpos
    _ = (V i).valuation (x i j) := inv_mul_cancel_right₀ (hM0 i t) _

/-- **The independent case through a ring of `K`** (Volume 3, proof of Theorem 3.1.2 of the handbook, in each rank). Let `L/K` be finite of degree `n`, and let `V_1, ..., V_g` be valuation rings of `L`, none equal to `L`, with `V_i ⊔ V_l = L` for `i ≠ l`. Let `O` be a valuation ring of `K` that lies in each `V_l ∩ K`. Let `H_l` and `F_l` be as in `ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top`. Then the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most `n`. The rings `V_l ∩ K` can be different. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top_of_le_comap
    [FiniteDimensional K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hV : ∀ l, V l ≠ ⊤) (hind : ∀ i l, i ≠ l → V i ⊔ V l = ⊤) (O : ValuationSubring K)
    (hO : ∀ l, O ≤ (V l).comap (algebraMap K L)) (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : σ → Type*} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) :
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L := by
  classical
  have hA : ∀ i l, V i ≤ V l → i = l := fun i l hil => by
    by_contra hne
    exact hV l ((sup_eq_right.mpr hil).symm.trans (hind i l hne))
  have hfin : ∀ l, Finite ((V l).ValueGroupˣ ⧸ H l) := fun l =>
    finite_quotient_valueGroup_of_finiteDimensional (V l) (H l) (hH l)
  let : ∀ l, Fintype ((V l).ValueGroupˣ ⧸ H l) := fun l => Fintype.ofFinite _
  have hfd : ∀ l, FiniteDimensional (F l) (ResidueField (V l)) := fun l =>
    finiteDimensional_residueField_of_finiteDimensional (V l) (hF l)
  choose y hyb using fun l (j : Fin (Module.finrank (F l) (ResidueField (V l)))) =>
    residue_surjective (R := V l) (Module.finBasis (F l) (ResidueField (V l)) j)
  choose x hxq using fun l (q : (V l).ValueGroupˣ ⧸ H l) =>
    (V l).valuation_surjective (q.out : (V l).ValueGroup)
  have hx0 : ∀ l q, x l q ≠ 0 := fun l q h0 => by
    have h := hxq l q
    rw [h0, map_zero] at h
    exact q.out.ne_zero h.symm
  have hinj : ∀ l, Function.Injective fun q : (V l).ValueGroupˣ ⧸ H l =>
      (QuotientGroup.mk q.out : (V l).ValueGroupˣ ⧸ H l) := fun l q q' h =>
    (QuotientGroup.out_eq' q).symm.trans (h.trans (QuotientGroup.out_eq' q'))
  have hli : ∀ l, LinearIndependent (F l) fun j => residue (V l) (y l j) := fun l => by
    simpa only [hyb] using (Module.finBasis (F l) (ResidueField (V l))).linearIndependent
  choose u hu1 hu using fun l =>
    ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt_of_pairwise_sup_eq_top V hA
      hind x hx0
      (fun q : ((V l).ValueGroupˣ ⧸ H l) × Fin (Module.finrank (F l) (ResidueField (V l))) =>
        x l q.1 * (y l q.2 : L)) l
  have hcard := ValuationSubring.sum_card_mul_card_le_finrank_of_valuation_of_le_comap V O hO
    (y := fun l (j : Fin (Module.finrank (F l) (ResidueField (V l)))) => (y l j : L))
    hx0
    (fun l => valuation_mul_ne_of_injective_mk (V l) (H l) (hH l) (γ := fun q => q.out)
      (hxq l) (hinj l))
    (fun l j => (V l).valuation_le_one (y l j))
    (fun l d hd hs j => valuation_lt_one_of_linearIndependent_residue (V l) (hF l) (hli l) d hd
      hs j)
    hu1 (fun l i hi q j => hu l i hi q j)
  calc ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l))
      = ∑ l, Fintype.card ((V l).ValueGroupˣ ⧸ H l) *
          Fintype.card (Fin (Module.finrank (F l) (ResidueField (V l)))) :=
        Finset.sum_congr rfl fun l _ => by rw [Fintype.card_fin, Nat.card_eq_fintype_card]
    _ ≤ Module.finrank K L := hcard

/-- **The reduction through a common overring** (Volume 3, proof of Theorem 3.1.2 of the handbook, in each rank). Let `L/K` be finite, and let `V_l` be finitely many valuation rings of `L` in one valuation ring `W`. Let `H_l` and `F_l` be as in `ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top`. Assume the fundamental inequality for the images `Ō_l` of the `V_l` in `k_W` over the residue field of `W ∩ K`, in the same general form. Then there is a subgroup `H_W` of the value group of `W` that contains the values of `K`, such that the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most the index of `H_W` times `[k_W : k_{W ∩ K}]`. This is the multiplicativity of `e` and `f` through `W`. -/
theorem ValuationSubring.exists_sum_card_quotient_mul_finrank_le_of_le [FiniteDimensional K L]
    {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L) (W : ValuationSubring L)
    (hVW : ∀ l, V l ≤ W) (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : σ → Type*} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩)
    (hIH : ∀ H' : ∀ l, Subgroup (ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ,
      (∀ l (c : ResidueField (W.comap (algebraMap K L)))
        (u : (ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ),
        (u : (ValuationSubring.reductionOfLE (hVW l)).ValueGroup) =
          (ValuationSubring.reductionOfLE (hVW l)).valuation
            (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c) →
          u ∈ H' l) →
      ∀ [inst : ∀ l, Algebra (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l)))],
      (∀ l (c : ResidueField (W.comap (algebraMap K L)))
        (hc : algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c ∈
          ValuationSubring.reductionOfLE (hVW l)),
        ∃ f : F l, algebraMap (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) f =
          residue (ValuationSubring.reductionOfLE (hVW l))
            ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c, hc⟩) →
      ∑ l, Nat.card ((ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ ⧸ H' l) *
          Module.finrank (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) ≤
        Module.finrank (ResidueField (W.comap (algebraMap K L))) (ResidueField W)) :
    ∃ HW : Subgroup W.ValueGroupˣ,
      (∀ (c : K) (u : W.ValueGroupˣ),
        (u : W.ValueGroup) = W.valuation (algebraMap K L c) → u ∈ HW) ∧
      ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
        Nat.card (W.ValueGroupˣ ⧸ HW) *
          Module.finrank (ResidueField (W.comap (algebraMap K L))) (ResidueField W) := by
  classical
  -- The data at `W`.
  let HW : Subgroup W.ValueGroupˣ :=
    ⨅ l, (H l).map (Units.map ((V l).mapOfLE W (hVW l)).toMonoidHom)
  have hHW : ∀ (c : K) (u : W.ValueGroupˣ),
      (u : W.ValueGroup) = W.valuation (algebraMap K L c) → u ∈ HW := fun c u hu =>
    Subgroup.mem_iInf.mpr fun l =>
      ValuationSubring.mem_map_unitsMap_mapOfLE (hVW l) (hH l) c u hu
  haveI : Finite (W.ValueGroupˣ ⧸ HW) := finite_quotient_valueGroup_of_finiteDimensional W HW hHW
  have hW0 : HW.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  -- The data at the residue field of `W`.
  let H' : ∀ l, Subgroup (ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ := fun l =>
    ValuationSubring.reductionSubgroup (hVW l) (H l)
  have hH' : ∀ l (c : ResidueField (W.comap (algebraMap K L)))
      (u : (ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ),
      (u : (ValuationSubring.reductionOfLE (hVW l)).ValueGroup) =
        (ValuationSubring.reductionOfLE (hVW l)).valuation
          (algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c) →
        u ∈ H' l :=
    fun l c u hu => ValuationSubring.mem_reductionSubgroup_of_eq (hVW l) (hH l) c u hu
  letI : ∀ l, Algebra (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) := fun l =>
    ((ValuationSubring.residueFieldEquivReductionOfLE (hVW l)).toRingHom.comp
      (algebraMap (F l) (ResidueField (V l)))).toAlgebra
  have hF' : ∀ l (c : ResidueField (W.comap (algebraMap K L)))
      (hc : algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c ∈
        ValuationSubring.reductionOfLE (hVW l)),
      ∃ f : F l, algebraMap (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) f =
        residue (ValuationSubring.reductionOfLE (hVW l))
          ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) c, hc⟩ := by
    intro l c hcl
    obtain ⟨a, rfl⟩ := residue_surjective (R := W.comap (algebraMap K L)) c
    have haV : algebraMap K L (a : K) ∈ V l :=
      (ValuationSubring.residueFieldComapMap_residue_mem_reductionOfLE_iff (hVW l) a).mp hcl
    obtain ⟨f, hf⟩ := hF l (a : K) haV
    have hXY : ValuationSubring.toReductionOfLE (hVW l) ⟨algebraMap K L (a : K), haV⟩ =
        ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W) (residue _ a),
          hcl⟩ := by
      apply Subtype.ext
      rw [ValuationSubring.coe_toReductionOfLE_apply]
      exact (ValuationSubring.residueFieldComapMap_residue W a).symm
    refine ⟨f, ?_⟩
    calc algebraMap (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) f
        = ValuationSubring.residueFieldEquivReductionOfLE (hVW l)
            (algebraMap (F l) (ResidueField (V l)) f) := rfl
      _ = ValuationSubring.residueFieldEquivReductionOfLE (hVW l)
            (residue (V l) ⟨algebraMap K L (a : K), haV⟩) := by rw [hf]
      _ = residue (ValuationSubring.reductionOfLE (hVW l))
            (ValuationSubring.toReductionOfLE (hVW l) ⟨algebraMap K L (a : K), haV⟩) :=
          ValuationSubring.residueFieldEquivReductionOfLE_residue (hVW l) _
      _ = residue (ValuationSubring.reductionOfLE (hVW l))
            ⟨algebraMap (ResidueField (W.comap (algebraMap K L))) (ResidueField W)
              (residue _ a), hcl⟩ := by rw [hXY]
  have hfr : ∀ l, Module.finrank (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) =
      Module.finrank (F l) (ResidueField (V l)) := by
    intro l
    let e : ResidueField (V l) ≃ₐ[F l] ResidueField (ValuationSubring.reductionOfLE (hVW l)) :=
      AlgEquiv.ofRingEquiv (f := ValuationSubring.residueFieldEquivReductionOfLE (hVW l))
        fun _ => rfl
    exact e.toLinearEquiv.finrank_eq.symm
  have he : ∀ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) ≤
      Nat.card ((ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ ⧸ H' l) *
        Nat.card (W.ValueGroupˣ ⧸ HW) := by
    intro l
    have hle : HW ≤ (H l).map (Units.map ((V l).mapOfLE W (hVW l)).toMonoidHom) :=
      iInf_le (fun l => (H l).map (Units.map ((V l).mapOfLE W (hVW l)).toMonoidHom)) l
    have hidx := ValuationSubring.index_eq_index_reductionSubgroup_mul_index_map (hVW l) (H l)
    show (H l).index ≤ (H' l).index * HW.index
    rw [hidx]
    exact Nat.mul_le_mul le_rfl
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hW0) (Subgroup.index_dvd_of_le hle))
  have hsum := hIH H' hH' hF'
  refine ⟨HW, hHW, ?_⟩
  calc ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l))
      ≤ ∑ l, Nat.card (W.ValueGroupˣ ⧸ HW) *
          (Nat.card ((ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ ⧸ H' l) *
            Module.finrank (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l)))) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [hfr l, ← mul_assoc, mul_comm (Nat.card (W.ValueGroupˣ ⧸ HW))]
        exact Nat.mul_le_mul (he l) le_rfl
    _ = Nat.card (W.ValueGroupˣ ⧸ HW) *
          ∑ l, Nat.card ((ValuationSubring.reductionOfLE (hVW l)).ValueGroupˣ ⧸ H' l) *
            Module.finrank (F l) (ResidueField (ValuationSubring.reductionOfLE (hVW l))) := by
        rw [Finset.mul_sum]
    _ ≤ Nat.card (W.ValueGroupˣ ⧸ HW) *
          Module.finrank (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
        Nat.mul_le_mul le_rfl hsum

end Extension

/-- The statement of Volume 3, Theorem 3.1.2 of the handbook for `n` distinct valuation rings with the same intersection with `K`, in the general form with the subgroups `H_l` and the fields `F_l` of `ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top`. It quantifies over the fields `K` and `L`, so that the proof by induction on `n` can apply it to residue fields. -/
def ValuationSubring.FundamentalInequalityStatement.{u, v, w, x} (n : ℕ) : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (σ : Type w) [Fintype σ] (V : σ → ValuationSubring L), Fintype.card σ = n →
    Function.Injective V →
    (∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L)) →
    ∀ H : ∀ l, Subgroup (V l).ValueGroupˣ,
    (∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l) →
    ∀ (F : σ → Type x) [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))],
    (∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) →
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L

/-- **The induction step when the join of the rings is `L`** (Volume 3, proof of Theorem 3.1.2 of the handbook, in each rank). Let `L/K` be finite, and let `V_1, ..., V_n` be `n ≥ 2` distinct valuation rings of `L` with the same intersection with `K`, such that the only valuation ring of `L` that contains all of them is `L`. Assume the fundamental inequality for fewer than `n` rings. Then it holds for the `V_l`. The rings fall into classes with pairwise independent joins `T_a ≠ L`. Each class has fewer than `n` rings, so the induction hypothesis in the residue field of `T_a` and the reduction through `T_a` bound the sum over the class by `e(T_a) f(T_a)`. The independent case for the rings `T_a` bounds the sum of these numbers by `n`. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_forall_le_eq_top.{u, v, w, x}
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {n : ℕ}
    (IH : ∀ m < n, ValuationSubring.FundamentalInequalityStatement.{u, v, w, x} m)
    (hn : 2 ≤ n) {σ : Type w} [Fintype σ] (V : σ → ValuationSubring L)
    (hcard : Fintype.card σ = n) (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    (htop : ∀ M : ValuationSubring L, (∀ l, V l ≤ M) → M = ⊤)
    (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : σ → Type x} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) :
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L := by
  classical
  have : Algebra.IsAlgebraic K L := inferInstance
  -- No ring is `L`.
  have hVt : ∀ l, V l ≠ ⊤ := by
    intro l hl
    haveI : Nontrivial σ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, hi⟩ := exists_ne l
    exact hi (ValuationSubring.eq_of_le_of_forall_comap_eq V hV hc i l (by
      rw [hl]
      exact le_top))
  haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨l0⟩ : Nonempty σ := inferInstance
  -- The classes and their joins.
  obtain ⟨T, hVT, hTt, hTind⟩ := ValuationSubring.exists_le_ne_top_sup_eq_top V hVt
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Finset (ValuationSubring L), ∀ M, M ∈ ρ ↔ ∃ l, T l = M :=
    ⟨Finset.univ.image T, fun M => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]⟩
  obtain ⟨s, hs⟩ : ∃ s : ValuationSubring L → Finset σ, ∀ M l, l ∈ s M ↔ T l = M :=
    ⟨fun M => Finset.univ.filter fun l => T l = M, fun M l => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  -- The bound for each class.
  have hclass : ∀ a : ρ, ∃ HWa : Subgroup a.1.ValueGroupˣ,
      (∀ (c : K) (u : a.1.ValueGroupˣ),
        (u : a.1.ValueGroup) = a.1.valuation (algebraMap K L c) → u ∈ HWa) ∧
      ∑ l : s a.1, Nat.card ((V l).ValueGroupˣ ⧸ H l) *
          Module.finrank (F l) (ResidueField (V l)) ≤
        Nat.card (a.1.ValueGroupˣ ⧸ HWa) *
          Module.finrank (ResidueField (a.1.comap (algebraMap K L))) (ResidueField a.1) := by
    intro a
    obtain ⟨l0, hl0⟩ := (hρ a.1).mp a.2
    have hlt : Fintype.card (s a.1) < n := by
      rw [Fintype.card_coe, ← hcard, ← Finset.card_univ]
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩)
      apply hTt l0
      rw [hl0]
      apply htop
      intro l
      have hl : l ∈ s a.1 := by
        rw [heq]
        exact Finset.mem_univ l
      exact (hVT l).trans_eq ((hs a.1 l).mp hl)
    haveI : FiniteDimensional (ResidueField (a.1.comap (algebraMap K L))) (ResidueField a.1) :=
      finiteDimensional_residueField_of_finiteDimensional a.1
        (ValuationSubring.exists_residueFieldComapMap_eq K a.1)
    have hle : ∀ l : s a.1, V l.1 ≤ a.1 := fun l => (hVT l.1).trans_eq ((hs a.1 l.1).mp l.2)
    exact ValuationSubring.exists_sum_card_quotient_mul_finrank_le_of_le
      (fun l : s a.1 => V l.1) a.1 hle (fun l => H l.1) (fun l => hH l.1)
      (F := fun l : s a.1 => F l.1) (fun l => hF l.1) (by
        intro H' hH' _ hF'
        exact IH (Fintype.card (s a.1)) hlt (ResidueField (a.1.comap (algebraMap K L)))
          (ResidueField a.1) (s a.1) (fun l => ValuationSubring.reductionOfLE (hle l)) rfl
          (ValuationSubring.injective_reductionOfLE (V := fun l : s a.1 => V l.1)
            (fun i l h => Subtype.ext (hV h)) hle)
          (ValuationSubring.comap_reductionOfLE_eq_comap (V := fun l : s a.1 => V l.1)
            (fun i l => hc i.1 l.1) hle)
          H' hH' (fun l : s a.1 => F l.1) hF')
  choose HW hHW hb using hclass
  -- The joins of the classes are independent.
  have hρtop : ∀ a : ρ, a.1 ≠ ⊤ := by
    intro a
    obtain ⟨l, hl⟩ := (hρ a.1).mp a.2
    rw [← hl]
    exact hTt l
  have hρind : ∀ a b : ρ, a ≠ b → a.1 ⊔ b.1 = ⊤ := by
    intro a b hab
    obtain ⟨i, hi⟩ := (hρ a.1).mp a.2
    obtain ⟨l, hl⟩ := (hρ b.1).mp b.2
    rw [← hi, ← hl]
    exact hTind i l fun h => hab (Subtype.ext (hi.symm.trans (h.trans hl)))
  have hρO : ∀ a : ρ, (V l0).comap (algebraMap K L) ≤ a.1.comap (algebraMap K L) := by
    intro a
    obtain ⟨l, hl⟩ := (hρ a.1).mp a.2
    rw [hc l0 l, ← hl]
    exact ValuationSubring.comap_algebraMap_le_comap (hVT l)
  have hρF : ∀ (a : ρ) (c : K) (hc : algebraMap K L c ∈ a.1),
      ∃ f : ResidueField (a.1.comap (algebraMap K L)),
        algebraMap (ResidueField (a.1.comap (algebraMap K L))) (ResidueField a.1) f =
          residue a.1 ⟨algebraMap K L c, hc⟩ := fun a =>
    ValuationSubring.exists_residueFieldComapMap_eq K a.1
  calc ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l))
      ≤ ∑ a : ρ, Nat.card (a.1.ValueGroupˣ ⧸ HW a) *
          Module.finrank (ResidueField (a.1.comap (algebraMap K L))) (ResidueField a.1) :=
        sum_le_sum_of_forall_sum_fiber_le
          (fun l => Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)))
          T ρ (fun l => (hρ (T l)).mpr ⟨l, rfl⟩) s hs
          (fun a => Nat.card (a.1.ValueGroupˣ ⧸ HW a) *
            Module.finrank (ResidueField (a.1.comap (algebraMap K L))) (ResidueField a.1)) hb
    _ ≤ Module.finrank K L :=
        ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top_of_le_comap
          (fun a : ρ => a.1) hρtop hρind ((V l0).comap (algebraMap K L)) hρO HW hHW
          (F := fun a : ρ => ResidueField (a.1.comap (algebraMap K L))) hρF

/-- **The fundamental inequality for `n` rings** (Volume 3, Theorem 3.1.2 of the handbook, in each rank). The statement `ValuationSubring.FundamentalInequalityStatement n` holds for each `n`. The proof is an induction on `n`. For `n ≤ 1` it is the case `g = 1`. For `n ≥ 2` let `W` be the join of the rings. The reduction through `W` and the induction step in the residue field of `W` give `∑ e_l f_l ≤ e(W) [k_W : k_{W ∩ K}]`, and the case `g = 1` for `W` bounds this by `n`. -/
theorem ValuationSubring.fundamentalInequalityStatement.{u, v, w, x} (n : ℕ) :
    ValuationSubring.FundamentalInequalityStatement.{u, v, w, x} n := by
  refine Nat.strong_induction_on n ?_
  intro n IH K L _ _ _ _ σ _ V hcard hV hc H hH F _ _ hF
  by_cases h1 : n ≤ 1
  · have h1' : Fintype.card σ ≤ 1 := by omega
    exact ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top V hV
      hc (fun i l hil => absurd (Fintype.card_le_one_iff.mp h1' i l) hil) H hH hF
  · have hn2 : 2 ≤ n := by omega
    haveI : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    let W : ValuationSubring L := Finset.univ.sup' Finset.univ_nonempty V
    have hVW : ∀ l, V l ≤ W := fun l => Finset.le_sup' V (Finset.mem_univ l)
    have hW : ∀ M : ValuationSubring L, (∀ l, V l ≤ M) → W ≤ M := fun M hM =>
      Finset.sup'_le _ _ fun l _ => hM l
    haveI : FiniteDimensional (ResidueField (W.comap (algebraMap K L))) (ResidueField W) :=
      finiteDimensional_residueField_of_finiteDimensional W
        (ValuationSubring.exists_residueFieldComapMap_eq K W)
    obtain ⟨HW, hHW, hb⟩ :=
      ValuationSubring.exists_sum_card_quotient_mul_finrank_le_of_le V W hVW H hH hF (by
        intro H' hH' _ hF'
        exact
          ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_forall_le_eq_top
            IH hn2 (fun l => ValuationSubring.reductionOfLE (hVW l)) hcard
            (ValuationSubring.injective_reductionOfLE hV hVW)
            (ValuationSubring.comap_reductionOfLE_eq_comap hc hVW)
            (ValuationSubring.eq_top_of_forall_reductionOfLE_le hVW hW) H' hH' hF')
    exact hb.trans (card_quotient_mul_finrank_residueField_le_finrank W HW hHW
      (ValuationSubring.exists_residueFieldComapMap_eq K W))

/-- **The fundamental inequality** (Volume 3, Theorem 3.1.2 of the handbook, in each rank and for each `g`). Let `L/K` be finite of degree `n`, and let `V_1, ..., V_g` be distinct valuation rings of `L` with the same intersection with `K`. For each `l`, let `H_l` be a subgroup of the units of the value group of `V_l` that contains the values of the nonzero elements of `K`, and let `F_l` be a field with a map to the residue field of `V_l` whose image contains the residues of the elements of `K ∩ V_l`. Then the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most `n`. For `H_l` the values of `K` and `F_l` the residue field of `K`, this is `∑ e_l f_l ≤ n`. There is no hypothesis on the rank and no hypothesis on the joins of the rings. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {σ : Type*}
    [Fintype σ] (V : σ → ValuationSubring L) (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : σ → Type*} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) :
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L :=
  ValuationSubring.fundamentalInequalityStatement (Fintype.card σ) K L σ V rfl hV hc H hH F hF

end Singularity
