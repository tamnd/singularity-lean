/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.CompleteExtension
import Singularity.Flows.Proof.Large.KrasnerDense
import Singularity.Flows.Proof.Level.HullDefs
import Singularity.Valuation.T3ClosurePDegree
import Singularity.Valuation.T3DenseGenerator

/-!
# A separable generator with coefficients in a dense subfield

Let `w` be a sequentially complete valuation of `Kb` with values in `ℝ≥0`, `L` a subfield of `Kb`
on which `w` is not trivial, and `Kc` the closure of `L`. For `θ₀` separable over `Kc`, some
monic `G` with coefficients in `L` has a root `t`, separable over `L`, with
`Kc (t) = Kc (θ₀)` (`Singularity.LargeField.exists_separable_generator_coeff_mem`).

## The proof

The field `Kb` need not be algebraically closed, so embed it, keeping the values, in an
algebraically closed field `N` with a sequentially complete valuation
(`Singularity.Hensel.exists_isSequentiallyComplete_isAlgClosed_extension`). The image of a closure
for `w` is the closure of the image (`valuedClosure_image_eq`), so the image of `Kc` is the
topological closure of the image of `L`. This closure is closed in the complete field `N`, hence
henselian, and Krasner's lemma over the closure (`exists_monic_coeff_mem_adjoin_eq`) gives `G`
and `t`. The root `t` lies in the image of `Kc (θ₀)`, so everything pulls back to `Kb`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial IntermediateField

namespace Singularity.LargeField

open Polydisc

universe u

/-- **The closure of an isometric image.** Let `j` keep the values of a sequentially complete
`w`. Then the closure of the image of a set `S` is the image of the closure of `S`. -/
theorem valuedClosure_image_eq {Kb N : Type*} [Field Kb] [Field N] {w : Valuation Kb ℝ≥0}
    {v : Valuation N ℝ≥0} (hw : IsSequentiallyComplete w) (j : Kb →+* N)
    (hj : ∀ a, v (j a) = w a) (S : Set Kb) :
    valuedClosure v (j '' S) = j '' valuedClosure w S := by
  refine Set.Subset.antisymm (fun x hx => ?_) ?_
  · set e : ℕ → ℝ≥0 := fun n => (2⁻¹ : ℝ≥0) ^ n
    have hc : (2⁻¹ : ℝ≥0) < 1 := by norm_num
    choose y' hyS' hy' using fun n => hx (e n) (pow_pos (by norm_num) n)
    choose y hyS hyj using fun n => (Set.mem_image _ _ _).1 (hyS' n)
    have hy : ∀ n, v (x - j (y n)) < e n := fun n => by rw [hyj]; exact hy' n
    have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → e n < ε := fun ε hε => by
      obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hε hc
      exact ⟨N, fun n hn => (pow_le_pow_right_of_le_one' hc.le hn).trans_lt hN⟩
    have hjy : ∀ a b, w (y a - y b) = v ((j (y a) - x) + (x - j (y b))) := fun a b => by
      rw [sub_add_sub_cancel, ← map_sub, hj]
    obtain ⟨z, hz⟩ := hw y fun ε hε => by
      obtain ⟨N, hN⟩ := hsmall ε hε
      refine ⟨N, fun a b ha hb => ?_⟩
      rw [hjy]
      exact v.map_add_lt (by rw [Valuation.map_sub_swap]; exact (hy a).trans (hN a ha))
        ((hy b).trans (hN b hb))
    have hxz : x = j z := by
      by_contra hne
      have hδ : 0 < v (x - j z) := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (sub_ne_zero.2 hne))
      obtain ⟨N₁, hN₁⟩ := hsmall _ hδ
      obtain ⟨N₂, hN₂⟩ := hz _ (show 0 < v (x - j z) by exact hδ)
      set n := max N₁ N₂
      have h1 : v (x - j (y n)) < v (x - j z) := (hy n).trans (hN₁ n (le_max_left _ _))
      have h2 : v (j (y n) - j z) < v (x - j z) := by
        rw [← map_sub, hj]; exact hN₂ n (le_max_right _ _)
      have := v.map_add_lt h1 h2
      rw [sub_add_sub_cancel] at this
      exact lt_irrefl _ this
    refine ⟨z, fun ε hε => ?_, hxz.symm⟩
    obtain ⟨N, hN⟩ := hz ε hε
    exact ⟨y N, hyS N, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε hε
    exact ⟨j y, ⟨y, hy, rfl⟩, by rw [← map_sub, hj]; exact hxy⟩

/-- **The topological closure is the closure for the valuation.** -/
theorem coe_topologicalClosure_eq_valuedClosure {P : Type*} [Field P] [Valued P ℝ≥0]
    [(Valued.v : Valuation P ℝ≥0).IsNontrivial] (C : Subfield P) :
    (C.topologicalClosure : Set P) = valuedClosure Valued.v (C : Set P) := by
  ext x
  exact T3PDegreeAtMostM.mem_closure_iff_valuation

/-- **A separable generator with coefficients in a dense subfield.** Let `w` be sequentially
complete, `L` a subfield on which `w` is not trivial, and `Kc` the closure of `L`. For `θ₀`
separable over `Kc`, some monic `G` with coefficients in `L` has a root `t`, separable over `L`,
with `Kc (t) = Kc (θ₀)`, and `G` is the minimal polynomial of `t` over `Kc`. -/
theorem exists_separable_generator_coeff_mem {Kb : Type u} [Field Kb] {w : Valuation Kb ℝ≥0}
    (hw : IsSequentiallyComplete w) {L Kc : Subfield Kb} (hL : ∃ x ∈ L, w x ≠ 0 ∧ w x ≠ 1)
    (hKc : (Kc : Set Kb) = valuedClosure w (L : Set Kb)) {θ₀ : Kb} (hθ₀ : IsSeparable Kc θ₀) :
    ∃ (G : Kb[X]) (t : Kb), G.Monic ∧ (∀ i, G.coeff i ∈ L) ∧ G.IsRoot t ∧
      Kc ⊔ Subfield.closure {t} = Kc ⊔ Subfield.closure {θ₀} ∧ IsSeparable L t ∧
      (minpoly Kc t).map (algebraMap Kc Kb) = G := by
  obtain ⟨N, _, _, v, j, hv, hj⟩ := Hensel.exists_isSequentiallyComplete_isAlgClosed_extension w
  let : Valued N ℝ≥0 := Valued.mk' v
  obtain ⟨x₁, hx₁L, hx₁⟩ := hL
  have : (Valued.v : Valuation N ℝ≥0).IsNontrivial := ⟨⟨j x₁, by rw [← hj] at hx₁; exact hx₁⟩⟩
  have : CompleteSpace N := T3DenseGenerator.completeSpace_of_isSequentiallyComplete hv
  set C := L.map j
  set H := C.topologicalClosure
  have hH : (H : Set N) = j '' Kc := by
    rw [coe_topologicalClosure_eq_valuedClosure, Subfield.coe_map, hKc]
    exact valuedClosure_image_eq hw j hj _
  have hHK : H = Kc.map j := SetLike.ext' (by rw [hH, Subfield.coe_map])
  have hHc : T3AxSenTate.IsHenselianIn H :=
    T3ClosurePDegree.isHenselianIn_of_isClosed (Subfield.isClosed_topologicalClosure C)
      ⟨j x₁, C.le_topologicalClosure (Subfield.mem_map.2 ⟨x₁, hx₁L, rfl⟩),
        by rw [← hj] at hx₁; exact hx₁⟩
  -- The map `Kc → H` given by `j`.
  let φ : Kc →+* H := (j.comp Kc.subtype).codRestrict H fun c => by
    rw [← SetLike.mem_coe, hH]; exact ⟨c, c.2, rfl⟩
  have hφ : (algebraMap H N).comp φ = j.comp (algebraMap Kc Kb) := rfl
  have hφs : ∀ h : H, ∃ c, φ c = h := fun h => by
    obtain ⟨a, ha, e⟩ := (Set.ext_iff.1 hH (h : N)).1 h.2
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  have hev : ∀ (q : Kc[X]) (y : Kb), aeval (j y) (q.map φ) = j (aeval y q) := fun q y => by
    rw [aeval_def, eval₂_map, hφ, aeval_def, hom_eval₂]
  have hθ : IsSeparable H (j θ₀) :=
    (Polynomial.Separable.map (f := φ) hθ₀).of_dvd
      (minpoly.dvd H _ (by rw [hev, minpoly.aeval, map_zero]))
  obtain ⟨G, hG, hGC, t, ht, hadj, hmin⟩ := exists_monic_coeff_mem_adjoin_eq C hHc hθ
  -- The root `t` is the image of some `t₀`, separable over `H`.
  have htmem : t ∈ H⟮j θ₀⟯ := hadj ▸ mem_adjoin_simple_self H t
  have := (isSeparable_adjoin_simple_iff_isSeparable H N).2 hθ
  have hts : IsSeparable H t := isSeparable_of_mem_isSeparable H N htmem
  have hrange : (H⟮j θ₀⟯).toSubfield ≤ j.fieldRange := by
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | rfl)
    · obtain ⟨a, -, ha⟩ := (Set.ext_iff.1 hH (c : N)).1 c.2
      exact ⟨a, ha⟩
    · exact ⟨θ₀, rfl⟩
  obtain ⟨t₀, rfl⟩ : ∃ t₀, j t₀ = t := hrange htmem
  -- The polynomial `G` is the image of `G₀` with coefficients in `L`.
  have hGl : G ∈ lifts j := (lifts_iff_coeff_lifts G).2 fun n => by
    obtain ⟨a, -, ha⟩ := Subfield.mem_map.1 (hGC n)
    exact ⟨a, ha⟩
  obtain ⟨G₀, hG₀, -, hG₀m⟩ := lifts_and_natDegree_eq_and_monic hGl hG
  have hG₀L : ∀ n, G₀.coeff n ∈ L := fun n => by
    obtain ⟨a, haL, ha⟩ := Subfield.mem_map.1 (hGC n)
    rw [← hG₀, coeff_map] at ha
    exact j.injective ha ▸ haL
  have hG₀t : G₀.IsRoot t₀ := by
    apply j.injective
    rw [map_zero, ← eval₂_at_apply, ← eval_map, hG₀]
    exact ht
  -- The minimal polynomial of `t₀` over `Kc` maps to that of `t` over `H`.
  have hrl : minpoly H (j t₀) ∈ lifts φ := (lifts_iff_coeff_lifts _).2 fun n => hφs _
  obtain ⟨r, hr, hrdeg, hrm⟩ := lifts_and_natDegree_eq_and_monic hrl (minpoly.monic hts.isIntegral)
  have hr0 : aeval t₀ r = 0 := j.injective (by rw [← hev, hr, minpoly.aeval, map_zero])
  have hti : IsIntegral Kc t₀ := ⟨r, hrm, by rwa [aeval_def] at hr0⟩
  have heqm : (minpoly Kc t₀).map φ = minpoly H (j t₀) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hts.isIntegral) ((minpoly.monic hti).map φ)
      (minpoly.dvd H _ (by rw [hev, minpoly.aeval, map_zero]))
      (by
        rw [natDegree_map, ← hrdeg]
        exact natDegree_le_of_dvd (minpoly.dvd Kc t₀ hr0) hrm.ne_zero)
  have hGq : (minpoly Kc t₀).map (algebraMap Kc Kb) = G₀ :=
    map_injective j j.injective
      (by rw [hG₀, ← hmin, ← heqm, Polynomial.map_map, Polynomial.map_map, hφ])
  -- The fields over `H`, as subfields.
  have hsup : ∀ y, H ⊔ Subfield.closure {y} = (H⟮y⟯).toSubfield := fun y => by
    rw [adjoin_toSubfield, Subfield.closure_union]
    congr 1
    rw [show Set.range (algebraMap H N) = (H : Set N) from Subtype.range_coe, Subfield.closure_eq]
  have hmapsup : ∀ y, (Kc ⊔ Subfield.closure {y}).map j = H ⊔ Subfield.closure {j y} := fun y => by
    rw [Subfield.map_sup, RingHom.map_field_closure, Set.image_singleton, hHK]
  refine ⟨G₀, t₀, hG₀m, hG₀L, hG₀t, ?_, ?_, hGq⟩
  · rw [← Subfield.comap_map j (Kc ⊔ _), ← Subfield.comap_map j (Kc ⊔ Subfield.closure {θ₀}),
      hmapsup, hmapsup, hsup, hsup, hadj]
  · -- Separability over `L`.
    have hG₀s : G₀.Separable := by
      rw [← separable_map j, hG₀, ← hmin]
      exact Polynomial.Separable.map hts
    obtain ⟨G₁, hG₁⟩ := (mem_lifts G₀).1 ((lifts_iff_coeff_lifts G₀).2 fun n =>
      ⟨(⟨_, hG₀L n⟩ : L), rfl⟩ : G₀ ∈ lifts L.subtype)
    have h1 : aeval t₀ G₁ = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (congrArg (fun q => q.eval t₀) hG₁).trans hG₀t.eq_zero
    have hG₁s : G₁.Separable := by
      rw [← separable_map L.subtype, hG₁]; exact hG₀s
    exact hG₁s.of_dvd (minpoly.dvd L t₀ h1)

end Singularity.LargeField
