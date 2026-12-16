/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.ResidueField

/-!
# Trivially valued constants

Lemmas for the special case of Theorem 13.4.3 of Volume 10 of the handbook that the book uses in Corollary 13.4.4. There `F` is a trivially valued subfield of `Ω`, and the proof adjoins to the fields over `F` a trivially valued field `S ⊇ F` of constants, the algebraic closure of `F` in `Ω`. This file collects the facts about such an adjunction.

Let `t ⊆ S` be finite and linearly independent over `F`. A combination of the elements of `t` with coefficients in `F` lies in `S`, so it is `0` or has absolute value `1`. Hence the residues of `t` are linearly independent over the residue field of `F`. If `E` is a subfield of `Ω` whose residues lie in the residue field of `F`, then the absolute value of `∑ d_β β`, with `d_β ∈ E`, is the largest of the `|d_β|`. So a combination `y` of elements of `S` with coefficients in `E` has the value of an element of `E`, and for `|y| = 1` its residue is that of a combination with coefficients in a field `G` that has the residues of `E`. An element of `E` that is such a combination with coefficients in a subfield `H ⊇ F` of `E` lies in `H`, since `t` can be chosen with `1 ∈ t`.

## Main results

* `absVal_le_absVal_sum`: `|d_b| ≤ |∑ d_β β|` when the residues of the `β` are independent over a field that contains the residues of the `d_β`.
* `linearIndepOn_residue_of_trivial`: the residues of elements of `S` independent over `F` are independent over the residue field of `F`.
* `exists_sum_eq_of_mem_span`: a combination of elements of `S` with coefficients in `E ⊇ F` is a combination of elements `t ∋ 1` of `S` independent over `F`.
* `exists_absVal_eq_of_mem_span` and `exists_absVal_sub_lt_one_of_mem_span`: such a combination has the value of an element of `E`, and the residue of a combination with coefficients in `G`.
* `mem_of_mem_span_of_trivial`: an element of `E` that is a combination of elements of `S` with coefficients in `H` lies in `H`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

section Algebraic

variable {Ω : Type*} [Field Ω]

/-- If `φ : F → E` is compatible with the maps to `Ω`, then an element of `Ω` algebraic over `F` is algebraic over `E`. -/
theorem isAlgebraic_of_comp {F E : Type*} [Field F] [Field E] [Algebra F Ω] [Algebra E Ω]
    (φ : F →+* E) (hφ : (algebraMap E Ω).comp φ = algebraMap F Ω) {z : Ω} (hz : IsAlgebraic F z) :
    IsAlgebraic E z := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower F E Ω :=
    IsScalarTower.of_algebraMap_eq fun c => (RingHom.congr_fun hφ c).symm
  exact hz.tower_top E

/-- If the image of `F` in `Ω` lies in the intermediate field `E`, then an element of `Ω` algebraic over `F` is algebraic over `E`. -/
theorem isAlgebraic_of_algebraMap_mem {K F : Type*} [Field K] [Field F] [Algebra K Ω]
    [Algebra F Ω] {E : IntermediateField K Ω} (h : ∀ c : F, algebraMap F Ω c ∈ E) {z : Ω}
    (hz : IsAlgebraic F z) : IsAlgebraic E z :=
  isAlgebraic_of_comp ((algebraMap F Ω).codRestrict E h) (RingHom.ext fun _ => rfl) hz

/-- If every element of the subfield `S` is algebraic over `E`, then the field `E(S)` is the span of `S` over `E`. -/
theorem mem_span_of_mem_adjoin {E : Type*} [Field E] [Algebra E Ω] {S : Subfield Ω}
    (hS : ∀ y ∈ S, IsAlgebraic E y) {z : Ω} (hz : z ∈ IntermediateField.adjoin E (S : Set Ω)) :
    z ∈ Submodule.span E (S : Set Ω) := by
  have h1 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin E (S : Set Ω)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hS]
    exact hz
  rw [Algebra.adjoin_eq_span] at h1
  have h2 : Submonoid.closure (S : Set Ω) = S.toSubmonoid := Submonoid.closure_eq S.toSubmonoid
  rw [h2] at h1
  exact h1

end Algebraic

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- An element of a trivially valued subfield `S` of `Ω` has absolute value at most `1`. -/
theorem absVal_le_one_of_mem_trivial {S : Subfield (HahnSeries ℝ κ)}
    (hS : ∀ c ∈ S, c ≠ 0 → absVal c = 1) {c : HahnSeries ℝ κ} (hc : c ∈ S) : absVal c ≤ 1 := by
  by_cases hc0 : c = 0
  · rw [hc0, map_zero]
    exact zero_le
  · exact (hS c hc hc0).le

/-- If the subfield `G` and the subfield `S` lie in the subfield `T`, then so does the span of `S` over `G`. -/
theorem mem_of_mem_span_subfield {G : IntermediateField k (HahnSeries ℝ κ)}
    {S T : Subfield (HahnSeries ℝ κ)} (hG : ∀ c ∈ G, c ∈ T) (hS : ∀ c ∈ S, c ∈ T)
    {z : HahnSeries ℝ κ} (hz : z ∈ Submodule.span G (S : Set (HahnSeries ℝ κ))) : z ∈ T :=
  Submodule.span_induction (fun y hy => hS y hy) (zero_mem T) (fun _ _ _ _ => add_mem)
    (fun g _ _ h => mul_mem (hG g g.2) h) hz

/-- Let `C ⊆ κ` contain the residues of the elements `f ∈ E` with `|f| ≤ 1`, and let `t ⊆ Ω` be finite with `|β| ≤ 1` for `β ∈ t` and residues linearly independent over `C`. Then `|d_b| ≤ |∑_{β ∈ t} d_β β|` for `d_β ∈ E` and `b ∈ t`. Divide by a coefficient `d_j` of largest absolute value: the residue of `∑ (d_β / d_j) β` is a combination of the residues of `t` with coefficient `1` at `j`, so it is not `0`. -/
theorem absVal_le_absVal_sum {E : IntermediateField k (HahnSeries ℝ κ)}
    {C : IntermediateField k κ} (hEC : residueSet E ⊆ C) {t : Finset (HahnSeries ℝ κ)}
    (ht : ∀ β ∈ t, absVal β ≤ 1) (hres : LinearIndepOn C residue (t : Set (HahnSeries ℝ κ)))
    {d : HahnSeries ℝ κ → HahnSeries ℝ κ} (hd : ∀ β ∈ t, d β ∈ E) {b : HahnSeries ℝ κ}
    (hb : b ∈ t) : absVal (d b) ≤ absVal (∑ β ∈ t, d β * β) := by
  classical
  obtain ⟨j, hj, hmax⟩ := t.exists_max_image (fun β => absVal (d β)) ⟨b, hb⟩
  refine (hmax b hb).trans ?_
  by_cases hdj : d j = 0
  · rw [hdj, map_zero]
    exact zero_le
  have hh1 (β : HahnSeries ℝ κ) (hβ : β ∈ t) : absVal (d β / d j) ≤ 1 := by
    rw [map_div₀]
    exact div_le_one_of_le₀ (hmax β hβ) zero_le
  have hsum : ∑ β ∈ t, d β * β = d j * ∑ β ∈ t, d β / d j * β := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hdj]
  -- The residue of `∑ (d_β / d_j) β` is a relation over `C` with coefficient `1` at `j`.
  have hS : residue (∑ β ∈ t, d β / d j * β) ≠ 0 := by
    set c : HahnSeries ℝ κ → C := fun β => if hβ : β ∈ t then
      ⟨residue (d β / d j), hEC ⟨d β / d j, ⟨div_mem (hd β hβ) (hd j hj), hh1 β hβ⟩, rfl⟩⟩
      else 0
    intro h0
    have hc : ∑ β ∈ t, c β • residue β = 0 := by
      rw [← h0, residue_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [residue_mul (hh1 β hβ) (ht β hβ)]
      simp only [c, hβ, ↓reduceDIte]
      rfl
    have hcj := linearIndepOn_finset_iff.1 hres c hc j hj
    simp only [c, hj, ↓reduceDIte, div_self hdj] at hcj
    have := congrArg Subtype.val hcj
    simp only [ZeroMemClass.coe_zero] at this
    exact one_ne_zero ((show (1 : κ) = residue (1 : HahnSeries ℝ κ) by
      simpa using (residue_C (1 : κ)).symm).trans this)
  have hS1 : 1 ≤ absVal (∑ β ∈ t, d β / d j * β) :=
    not_lt.1 fun hlt => hS (residue_eq_zero_of_absVal_lt_one hlt)
  rw [hsum, map_mul]
  exact le_mul_of_one_le_right zero_le hS1

variable {F E : IntermediateField k (HahnSeries ℝ κ)} {S : Subfield (HahnSeries ℝ κ)}
  (hS : ∀ c ∈ S, c ≠ 0 → absVal c = 1) (hFS : ∀ c ∈ F, c ∈ S)
include hS hFS

/-- Let `S` be a trivially valued subfield of `Ω` that contains `F`. Elements of `S` that are linearly independent over `F` have residues linearly independent over the residue field of `F`. A relation `∑ c̄_β β̄ = 0` with `c_β ∈ F` says that `∑ c_β β ∈ S` has absolute value less than `1`, so it is `0`. -/
theorem linearIndepOn_residue_of_trivial {t : Finset (HahnSeries ℝ κ)}
    (htS : (t : Set (HahnSeries ℝ κ)) ⊆ S) (hind : LinearIndepOn F id (t : Set (HahnSeries ℝ κ))) :
    LinearIndepOn (residueField F) residue (t : Set (HahnSeries ℝ κ)) := by
  classical
  rw [linearIndepOn_finset_iff] at hind ⊢
  intro f hf β hβ
  choose g hg using fun γ => mem_residueField_iff.1 (f γ).2
  have hgS (γ : HahnSeries ℝ κ) : g γ ∈ S := hFS _ (hg γ).1.1
  have hle : absVal (∑ γ ∈ t, g γ * γ) ≤ 1 := Valuation.map_sum_le _ fun γ hγ => by
    rw [map_mul]
    exact mul_le_one' (hg γ).1.2 (absVal_le_one_of_mem_trivial hS (htS hγ))
  have hres : residue (∑ γ ∈ t, g γ * γ) = 0 := by
    rw [residue_sum, ← hf]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [residue_mul (hg γ).1.2 (absVal_le_one_of_mem_trivial hS (htS hγ)), (hg γ).2]
    rfl
  have hlt : absVal (∑ γ ∈ t, g γ * γ) < 1 :=
    lt_of_le_of_ne hle fun h1 => residue_ne_zero_of_absVal_eq_one h1 hres
  have hmem : ∑ γ ∈ t, g γ * γ ∈ S :=
    sum_mem fun γ hγ => mul_mem (hgS γ) (htS hγ)
  have h0 : ∑ γ ∈ t, g γ * γ = 0 := by
    by_contra h0
    rw [hS _ hmem h0] at hlt
    exact lt_irrefl _ hlt
  have hgβ := hind (fun γ => ⟨g γ, (hg γ).1.1⟩) (by rw [← h0]; rfl) β hβ
  have hgβ' : g β = 0 := congrArg Subtype.val hgβ
  refine Subtype.ext ?_
  rw [← (hg β).2, hgβ']
  exact HahnSeries.coeff_zero

/-- Let `S` be a trivially valued subfield of `Ω` that contains `F`, and let the residues of `E` lie in the residue field of `F`. For `t ⊆ S` finite and linearly independent over `F`, and `d_β ∈ E`, the absolute value of `∑ d_β β` is at least each `|d_β|`. -/
theorem absVal_le_absVal_sum_of_trivial (hEF : residueSet E ⊆ residueField F)
    {t : Finset (HahnSeries ℝ κ)} (htS : (t : Set (HahnSeries ℝ κ)) ⊆ S)
    (hind : LinearIndepOn F id (t : Set (HahnSeries ℝ κ)))
    {d : HahnSeries ℝ κ → HahnSeries ℝ κ} (hd : ∀ β ∈ t, d β ∈ E) {b : HahnSeries ℝ κ}
    (hb : b ∈ t) : absVal (d b) ≤ absVal (∑ β ∈ t, d β * β) :=
  absVal_le_absVal_sum hEF (fun _ hβ => absVal_le_one_of_mem_trivial hS (htS hβ))
    (linearIndepOn_residue_of_trivial hS hFS htS hind) hd hb

omit hS hFS in
/-- Let `F ⊆ E` and `1 ∈ S`. An element of the span of `S` over `E` is `∑_{β ∈ t} d_β β` with `d_β ∈ E`, for a finite `t ⊆ S` with `1 ∈ t` that is linearly independent over `F`. Extend `{1}` to a basis over `F` of the span of the finitely many elements of `S` that are used. -/
theorem exists_sum_eq_of_mem_span (hFE : F ≤ E) {S : Set (HahnSeries ℝ κ)}
    (h1 : (1 : HahnSeries ℝ κ) ∈ S) {z : HahnSeries ℝ κ} (hz : z ∈ Submodule.span E S) :
    ∃ t : Finset (HahnSeries ℝ κ), (t : Set (HahnSeries ℝ κ)) ⊆ S ∧ (1 : HahnSeries ℝ κ) ∈ t ∧
      LinearIndepOn F id (t : Set (HahnSeries ℝ κ)) ∧
      ∃ d : HahnSeries ℝ κ → HahnSeries ℝ κ, (∀ β, d β ∈ E) ∧ z = ∑ β ∈ t, d β * β := by
  classical
  obtain ⟨T, hTS, hzT⟩ := Submodule.mem_span_finite_of_mem_span hz
  obtain ⟨b, hbT, h1b, hspan, hb⟩ := exists_linearIndepOn_extension (K := F)
    (v := (id : HahnSeries ℝ κ → HahnSeries ℝ κ)) (s := {(1 : HahnSeries ℝ κ)})
    (t := ((insert 1 T : Finset (HahnSeries ℝ κ)) : Set (HahnSeries ℝ κ)))
    ((linearIndepOn_singleton_iff F).2 one_ne_zero) (by simp)
  rw [Set.image_id, Set.image_id] at hspan
  have hfin : b.Finite := (insert 1 T).finite_toSet.subset hbT
  have hTt : Submodule.span E (T : Set (HahnSeries ℝ κ)) ≤
      Submodule.span E (hfin.toFinset : Set (HahnSeries ℝ κ)) := by
    refine Submodule.span_le.2 fun β hβ => ?_
    have hβ' : β ∈ Submodule.span F (hfin.toFinset : Set (HahnSeries ℝ κ)) := by
      rw [hfin.coe_toFinset]
      exact hspan (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hβ)))
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hβ'
    rw [← hf]
    refine Submodule.sum_mem _ fun γ hγ => ?_
    rw [show f γ • γ = (⟨(f γ : HahnSeries ℝ κ), hFE (f γ).2⟩ : E) • γ from rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2 hγ))
  obtain ⟨d, -, hd⟩ := Submodule.mem_span_finset.1 (hTt hzT)
  refine ⟨hfin.toFinset, ?_, hfin.mem_toFinset.2 (h1b rfl), ?_, fun β => d β,
    fun β => (d β).2, ?_⟩
  · rw [hfin.coe_toFinset]
    refine hbT.trans ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset h1 hTS
  · rw [hfin.coe_toFinset]
    exact hb
  · rw [← hd]
    rfl

/-- Let `S` be a trivially valued subfield of `Ω` with `F ⊆ E`, and let the residues of `E` lie in the residue field of `F`. A nonzero element of the span of `S` over `E` has the absolute value of an element of `E`. -/
theorem exists_absVal_eq_of_mem_span (hFE : F ≤ E) (hEF : residueSet E ⊆ residueField F)
    {y : HahnSeries ℝ κ} (hy : y ∈ Submodule.span E (S : Set (HahnSeries ℝ κ))) (hy0 : y ≠ 0) :
    ∃ e ∈ E, absVal y = absVal e := by
  obtain ⟨t, htS, -, hind, d, hd, rfl⟩ := exists_sum_eq_of_mem_span hFE (one_mem S) hy
  have hne : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hy0 Finset.sum_empty
  obtain ⟨j, hj, hmax⟩ := t.exists_max_image (fun β => absVal (d β)) hne
  refine ⟨d j, hd j, le_antisymm ?_
    (absVal_le_absVal_sum_of_trivial hS hFS hEF htS hind (fun β _ => hd β) hj)⟩
  refine Valuation.map_sum_le _ fun β hβ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (absVal_le_one_of_mem_trivial hS (htS hβ))).trans
    (hmax β hβ)

/-- Let `S` be a trivially valued subfield of `Ω` with `F ⊆ E`, let the residues of `E` lie in the residue field of `F`, and let `G` have the residues of `E`. An element `y` of the span of `S` over `E` with `|y| = 1` has an element `c` of the span of `S` over `G` with `|y - c| < 1`. -/
theorem exists_absVal_sub_lt_one_of_mem_span (hFE : F ≤ E) (hEF : residueSet E ⊆ residueField F)
    {G : IntermediateField k (HahnSeries ℝ κ)} (hEG : residueSet E ⊆ residueSet G)
    {y : HahnSeries ℝ κ} (hy : y ∈ Submodule.span E (S : Set (HahnSeries ℝ κ)))
    (hy1 : absVal y = 1) :
    ∃ c ∈ Submodule.span G (S : Set (HahnSeries ℝ κ)), absVal (y - c) < 1 := by
  classical
  obtain ⟨t, htS, -, hind, d, hd, rfl⟩ := exists_sum_eq_of_mem_span hFE (one_mem S) hy
  have hd1 (β : HahnSeries ℝ κ) (hβ : β ∈ t) : absVal (d β) ≤ 1 :=
    hy1 ▸ absVal_le_absVal_sum_of_trivial hS hFS hEF htS hind (fun β _ => hd β) hβ
  have hres (β : HahnSeries ℝ κ) (hβ : β ∈ t) :
      ∃ g, (g ∈ G ∧ absVal g ≤ 1) ∧ residue g = residue (d β) :=
    hEG ⟨d β, ⟨hd β, hd1 β hβ⟩, rfl⟩
  choose! g hg using hres
  refine ⟨∑ β ∈ t, g β * β, Submodule.sum_mem _ fun β hβ => ?_, ?_⟩
  · rw [show g β * β = (⟨g β, (hg β hβ).1.1⟩ : G) • β from rfl]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (htS hβ))
  rw [← Finset.sum_sub_distrib]
  have hle : absVal (∑ β ∈ t, (d β * β - g β * β)) ≤ 1 :=
    Valuation.map_sum_le _ fun β hβ => by
      rw [← sub_mul, map_mul]
      exact mul_le_one' ((Valuation.map_sub _ _ _).trans (max_le (hd1 β hβ) (hg β hβ).1.2))
        (absVal_le_one_of_mem_trivial hS (htS hβ))
  refine lt_of_le_of_ne hle fun h1 => residue_ne_zero_of_absVal_eq_one h1 ?_
  rw [residue_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hsub : residue (d β - g β) = 0 := by
    have h := residue_add (d β - g β) (g β)
    rw [sub_add_cancel, (hg β hβ).2] at h
    linear_combination -h
  rw [← sub_mul, residue_mul ((Valuation.map_sub _ _ _).trans (max_le (hd1 β hβ) (hg β hβ).1.2))
    (absVal_le_one_of_mem_trivial hS (htS hβ)), hsub, zero_mul]

/-- Let `S` be a trivially valued subfield of `Ω` with `F ⊆ H ⊆ E`, and let the residues of `E` lie in the residue field of `F`. An element of `E` in the span of `S` over `H` lies in `H`. Write `a = ∑_{β ∈ t} h_β β` with `1 ∈ t`. Then `∑_β (h_β - δ_{β1} a) β = 0` with coefficients in `E`, so each coefficient is `0` and `a = h_1`. -/
theorem mem_of_mem_span_of_trivial {H : IntermediateField k (HahnSeries ℝ κ)} (hFH : F ≤ H)
    (hHE : H ≤ E) (hEF : residueSet E ⊆ residueField F) {a : HahnSeries ℝ κ} (haE : a ∈ E)
    (ha : a ∈ Submodule.span H (S : Set (HahnSeries ℝ κ))) : a ∈ H := by
  classical
  obtain ⟨t, htS, h1t, hind, d, hd, hz⟩ := exists_sum_eq_of_mem_span hFH (one_mem S) ha
  set e : HahnSeries ℝ κ → HahnSeries ℝ κ := fun β => d β - if β = 1 then a else 0 with he
  have he0 : ∑ β ∈ t, e β * β = 0 := by
    simp only [he, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      h1t, ↓reduceIte, mul_one, ← hz, sub_self]
  have hle := absVal_le_absVal_sum_of_trivial hS hFS hEF htS hind
    (d := e) (fun β _ => sub_mem (hHE (hd β)) (by split_ifs; exacts [haE, zero_mem E])) h1t
  rw [he0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at hle
  have h1 : d 1 = a := by simpa [he, sub_eq_zero] using hle
  exact h1 ▸ hd 1

end Singularity.Monomialization
