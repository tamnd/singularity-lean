/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Topology.Algebra.Valued.ValuedField
import Singularity.Flows.Proof.Large.GaussFraction

/-!
# Residue fields of closures and independent residues

Let `v` be a valuation to `ℝ≥0` on a field. This file proves two facts about the residue fields `resSubfield v S` of
subfields `S`.

The first is that passing to the topological closure does not change the residue field
(`resSubfield_topologicalClosure`): an element `x` of the closure of `L` with `|x| ≤ 1` is within distance `< 1` of
some `y ∈ L`, and then `x` and `y` have the same residue. At a Gauss point `s` over `K'` with `|s_i| ≤ 1`, the residue
field of the closure of `K'(s)` is therefore the field generated over the residues of `K'` by the residues of the
`s_i` (`resSubfield_closure_eq_adjoin`).

The second is that elements `y_1, …, y_n` of absolute value at most `1` whose residues are linearly independent over
the residue field of a subfield `K` are orthonormal over `K`: `|∑ c_i y_i| = max |c_i|` for `c_i ∈ K`
(`valuation_sum_eq_sup_of_res_linearIndependent`). To see this, divide by a coefficient `c_j` of largest absolute
value. The quotients have absolute value at most `1`, the `j`-th one is `1`, so the residue of the new sum is a
nontrivial combination of the residues of the `y_i` and is not zero. Hence the `y_i` are linearly independent over `K`,
and for a finite extension `L` of `K` the residue field of `L` has degree at most `[L : K]` over the residue field of
`K` (`finrank_res_le`).

Example: for `K = ℚ` with the `p`-adic valuation and `L = ℚ(i)` with `p ≡ 3 mod 4`, the residues of `1` and `i` are
`1` and a square root of `-1` in `𝔽_{p^2}`, independent over `𝔽_p`, so `|a + b i| = max (|a|, |b|)` for `a, b ∈ ℚ`.

## Source

The comparison of the residue field of the closure with the residue function field, and the bound of the residue
degree by the degree, follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and
János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity.LargeField.Stab

section Approximation

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0}

/-- **Approximation does not change the residue field.** If every element of `T` of absolute value at most `1` is
within distance `< 1` of the subfield `S ≤ T`, then `S` and `T` have the same residue field. -/
theorem resSubfield_eq_of_forall_exists_valuation_sub_lt {S T : Subfield P} (hST : S ≤ T)
    (h : ∀ x ∈ T, v x ≤ 1 → ∃ y ∈ S, v (x - y) < 1) : resSubfield v T = resSubfield v S := by
  refine le_antisymm ?_ (resSubfield_mono hST)
  rintro _ ⟨x, hx, hx1, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h x hx hx1
  have hy1 : v y ≤ 1 := by
    have h' := v.map_sub x (x - y)
    rw [sub_sub_cancel] at h'
    exact h'.trans (max_le hx1 hxy.le)
  exact ⟨y, hy, hy1, ((res_eq_res_iff hx1 hy1).2 hxy).symm⟩

end Approximation

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- An element of the closure of a subfield `L` is within distance `< 1` of an element of `L`. -/
theorem exists_mem_sub_lt_one_of_mem_topologicalClosure {L : Subfield Ω} {x : Ω}
    (hx : x ∈ L.topologicalClosure) : ∃ y ∈ L, Valued.v (x - y) < 1 := by
  have hU : {y : Ω | Valued.v (y - x) < 1} ∈ nhds x := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy => (Valued.v : Valuation Ω ℝ≥0).restrict_lt_one_iff.1 hy⟩
  obtain ⟨y, hyU, hyL⟩ := mem_closure_iff_nhds.1 hx _ hU
  exact ⟨y, hyL, by rw [Valuation.map_sub_swap]; exact hyU⟩

/-- **The residue field of the closure.** A subfield and its closure have the same residue field. -/
theorem resSubfield_topologicalClosure (L : Subfield Ω) :
    resSubfield Valued.v L.topologicalClosure = resSubfield Valued.v L :=
  resSubfield_eq_of_forall_exists_valuation_sub_lt L.le_topologicalClosure fun _ hx _ =>
    exists_mem_sub_lt_one_of_mem_topologicalClosure hx

/-- **The residue field of the closure of `K'(s)`.** At a Gauss point `s` over `K'` with `|s_i| ≤ 1`, the residue
field of the closure of `K'(s)` is the field generated over the residue field of `K'` by the residues of the `s_i`. -/
theorem resSubfield_closure_eq_adjoin {K' : Subfield Ω} {e : ℕ} {s : Fin e → Ω}
    (H : IsGaussPoint Valued.v K' s) (hs : ∀ i, Valued.v (s i) ≤ 1) :
    resSubfield Valued.v (K' ⊔ Subfield.closure (Set.range s)).topologicalClosure =
      (IntermediateField.adjoin (resSubfield Valued.v K')
        (Set.range fun i => res Valued.v (s i))).toSubfield := by
  rw [resSubfield_topologicalClosure]
  refine le_antisymm ?_ (adjoin_res_le_resSubfield hs)
  rintro _ ⟨x, hx, hx1, rfl⟩
  exact H.res_mem_adjoin hs hx hx1

end Closure

section Independence

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0} {K : Subfield P} {ι : Type*} [Fintype ι]
  {y : ι → P}

omit [Fintype ι] in
/-- Elements of absolute value at most `1` with independent residues have absolute value `1`. -/
theorem valuation_eq_one_of_res_linearIndependent (hy : ∀ i, v (y i) ≤ 1)
    (hli : LinearIndependent (resSubfield v K) fun i => res v (y i)) (i : ι) : v (y i) = 1 :=
  (res_ne_zero_iff (hy i)).1 (hli.ne_zero i)

/-- **Independent residues give an orthonormal family.** If `|y_i| ≤ 1` and the residues of the `y_i` are linearly
independent over the residue field of `K`, then `|∑ c_i y_i| = max |c_i|` for `c_i ∈ K`. -/
theorem valuation_sum_eq_sup_of_res_linearIndependent (hy : ∀ i, v (y i) ≤ 1)
    (hli : LinearIndependent (resSubfield v K) fun i => res v (y i)) (c : ι → K) :
    v (∑ i, (c i : P) * y i) = Finset.univ.sup fun i => v (c i : P) := by
  classical
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with h | hne
  · rw [h]
    simp
  obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => v (c i : P)) hne
  have hsup : (Finset.univ.sup fun i => v (c i : P)) = v (c j : P) :=
    le_antisymm (Finset.sup_le fun i _ => hmax i (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => v (c i : P)) (Finset.mem_univ j))
  rw [hsup]
  by_cases h0 : (c j : P) = 0
  · have hc : ∀ i, (c i : P) = 0 := fun i =>
      (map_eq_zero v).1 (le_antisymm ((hmax i (Finset.mem_univ i)).trans (by rw [h0, map_zero])) zero_le)
    simp [hc]
  set d : ι → K := fun i => c i / c j with hd
  have hdc : ∀ i, (d i : P) = (c i : P) / c j := fun i => by simp [hd]
  have hd1 : ∀ i, v (d i : P) ≤ 1 := fun i => by
    rw [hdc, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 h0))]
    exact hmax i (Finset.mem_univ i)
  have hsum : ∑ i, (c i : P) * y i = (c j : P) * ∑ i, (d i : P) * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdc, ← mul_assoc, mul_div_cancel₀ _ h0]
  have hterm : ∀ i, v ((d i : P) * y i) ≤ 1 := fun i => by
    rw [map_mul]
    exact mul_le_one' (hd1 i) (hy i)
  have hres : res v (∑ i, (d i : P) * y i) ≠ 0 := by
    rw [res_sum _ fun i _ => hterm i]
    let g : ι → resSubfield v K := fun i => ⟨res v (d i : P), d i, (d i).2, hd1 i, rfl⟩
    have hg : ∀ i, res v ((d i : P) * y i) = g i • res v (y i) := fun i => res_mul (hd1 i) (hy i)
    simp_rw [hg]
    intro hzero
    have hgj := Fintype.linearIndependent_iff.1 hli g hzero j
    have hdj : (d j : P) = 1 := by rw [hdc, div_self h0]
    have : res v (d j : P) = 0 := congrArg Subtype.val hgj
    rw [hdj, res_one] at this
    exact one_ne_zero this
  rw [hsum, map_mul, (res_ne_zero_iff (Valuation.map_sum_le _ fun i _ => hterm i)).1 hres, mul_one]

/-- Elements of absolute value at most `1` whose residues are independent over the residue field of `K` are linearly
independent over `K`. -/
theorem linearIndependent_subfield_of_res (hy : ∀ i, v (y i) ≤ 1)
    (hli : LinearIndependent (resSubfield v K) fun i => res v (y i)) : LinearIndependent K y := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := valuation_sum_eq_sup_of_res_linearIndependent hy hli c
  rw [show ∑ i, (c i : P) * y i = 0 from hc, map_zero] at h
  have hi := Finset.le_sup (f := fun i => v (c i : P)) (Finset.mem_univ i)
  rw [← h, nonpos_iff_eq_zero, map_eq_zero] at hi
  exact_mod_cast hi

/-- **Residue degree at most the degree**, for families: at most `[L : K]` elements of `L` of absolute value at most
`1` have residues independent over the residue field of `K`. -/
theorem card_le_finrank_of_res_linearIndependent (L : IntermediateField K P) [FiniteDimensional K L]
    (hyL : ∀ i, y i ∈ L) (hy : ∀ i, v (y i) ≤ 1)
    (hli : LinearIndependent (resSubfield v K) fun i => res v (y i)) :
    Fintype.card ι ≤ Module.finrank K L := by
  have h : LinearIndependent K fun i => (⟨y i, hyL i⟩ : L) :=
    LinearIndependent.of_comp L.val.toLinearMap (linearIndependent_subfield_of_res hy hli)
  exact h.fintype_card_le_finrank

variable (v) in
/-- The residue field of an intermediate field `L` of `P / K`, as an intermediate field of the residue field of `P`
over the residue field of `K`. -/
noncomputable def resIntermediateField (L : IntermediateField K P) :
    IntermediateField (resSubfield v K) (ResidueField v) :=
  (resSubfield v L.toSubfield).toIntermediateField fun x =>
    resSubfield_mono (fun z hz => L.algebraMap_mem ⟨z, hz⟩) x.2

theorem mem_resIntermediateField {L : IntermediateField K P} {c : ResidueField v} :
    c ∈ resIntermediateField v L ↔ ∃ e ∈ L, v e ≤ 1 ∧ res v e = c :=
  Iff.rfl

/-- **The residue degree is at most the degree.** For a finite extension `L` of `K`, the residue field of `L` is
finite over the residue field of `K`, of degree at most `[L : K]`. -/
theorem finrank_res_le (L : IntermediateField K P) [FiniteDimensional K L] :
    FiniteDimensional (resSubfield v K) (resIntermediateField v L) ∧
      Module.finrank (resSubfield v K) (resIntermediateField v L) ≤ Module.finrank K L := by
  have hrank : Module.rank (resSubfield v K) (resIntermediateField v L) ≤ Module.finrank K L := by
    refine rank_le fun t ht => ?_
    have hlift : ∀ c : t, ∃ e ∈ L, v e ≤ 1 ∧ res v e = ((c : resIntermediateField v L) : ResidueField v) :=
      fun c => mem_resIntermediateField.1 (c : resIntermediateField v L).2
    choose e heL he1 hres using hlift
    have hli : LinearIndependent (resSubfield v K) fun c : t => res v (e c) := by
      have h := ht.map' (resIntermediateField v L).val.toLinearMap
        (LinearMap.ker_eq_bot.2 (resIntermediateField v L).val.injective)
      convert h using 1
      funext c
      exact hres c
    simpa using card_le_finrank_of_res_linearIndependent L heL he1 hli
  have hfin : FiniteDimensional (resSubfield v K) (resIntermediateField v L) :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  exact ⟨hfin, Module.finrank_le_of_rank_le hrank⟩

end Independence

end Singularity.LargeField.Stab
