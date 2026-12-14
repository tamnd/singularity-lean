/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeReduction
import Singularity.Frames.BallTubeVisibleWitness
import Singularity.Frames.CodimWitnessPER

/-!
# The codimension drops on a ball tube

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432 (PR 10b of the step 3 core). Let `C` be a ball tube over `A` (`Singularity.LinkFrame.BallTube`) and `z` a point of `C` on the boundary. If the codimension of `A` at the image of `z` is at most `m`, and the ball is visible at `z` whenever the amount `T` of the ball vanishes there, then the codimension of `C` at `z` is at most `m - 1`.

## Main results

* `Singularity.LinkFrame.BallTube.codimLEAtPoint` (CORE): where `T` is a unit this is `codimLEAtPoint_of_isUnit`. Otherwise the witnesses of `A` are carried to `C` (`old_witness`, with PER on the frame `C` without its ball), and the visible witness and the `q + 1` cube witnesses are put in front (`HomResidueIndep.append`). They count `ρ + q + 2` quotients, against `trdeg_k K_C = trdeg_k K_A + q + 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

attribute [local instance] LinkFrame.algebraFunctionField

namespace BallTube

variable {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP A.X.functionField p]
  [CharP C.X.functionField p] (Tb : A.BallTube C p)

section Lift

variable {σ R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- A family of series whose coefficients come from `R` lifts to series over `R`. -/
private theorem exists_lift_family {ρ : ℕ} (F : Fin ρ → MvPowerSeries σ K)
    (h : ∀ i d, ∃ g : R, algebraMap R K g = MvPowerSeries.coeff d (F i)) :
    ∃ F₀ : Fin ρ → MvPowerSeries σ R, ∀ i, MvPowerSeries.map (algebraMap R K) (F₀ i) = F i := by
  choose g hg using h
  exact ⟨fun i => g i, fun i => MvPowerSeries.ext fun d => hg i d⟩

variable (hinj : Function.Injective (algebraMap R K)) {F P : MvPowerSeries σ K}
  {F₀ P₀ : MvPowerSeries σ R} (hF : MvPowerSeries.map (algebraMap R K) F₀ = F)
include hinj hF

private theorem coeff_eq_zero_of_lift {d : σ →₀ ℕ} (h : MvPowerSeries.coeff d F = 0) :
    MvPowerSeries.coeff d F₀ = 0 :=
  hinj (by rw [map_zero, ← h, ← hF, MvPowerSeries.coeff_map])

private theorem isUnit_coeff_of_lift {d : σ →₀ ℕ} {g : R} (hg : IsUnit g)
    (h : algebraMap R K g = MvPowerSeries.coeff d F) : IsUnit (MvPowerSeries.coeff d F₀) := by
  have e : g = MvPowerSeries.coeff d F₀ := hinj (by rw [h, ← hF, MvPowerSeries.coeff_map])
  exact e ▸ hg

private theorem coeff_sub_mem_of_lift [IsLocalRing R] (hP : MvPowerSeries.map (algebraMap R K) P₀ = P)
    {d : σ →₀ ℕ} (h : ∃ y ∈ maximalIdeal R, algebraMap R K y =
      MvPowerSeries.coeff d F - MvPowerSeries.coeff d P) :
    MvPowerSeries.coeff d (F₀ - P₀) ∈ maximalIdeal R := by
  obtain ⟨y, hy, hye⟩ := h
  convert hy using 1
  apply hinj
  rw [hye, ← hF, ← hP]
  simp only [map_sub, MvPowerSeries.coeff_map]

end Lift

/-- **CORE, the codimension drops on a ball tube.** Let `z` be a point of `C` on the boundary. If the codimension of `A` at the image of `z` is at most `m`, and the ball is visible at `z` whenever `T` vanishes there, then the codimension of `C` at `z` is at most `m - 1`. Where `T` is a unit this is `codimLEAtPoint_of_isUnit`. Otherwise the visible witness and the `q + 1` cube witnesses go in front of the old witnesses: each has a unit coefficient at a monomial in its own variables (the ball variables, then `t_w`), where the old witnesses and the later cube witnesses have coefficients in the maximal ideal (`HomResidueIndep.append`). -/
theorem codimLEAtPoint (hA : A.ChainConditions) (hC : C.ChainConditions) [CharP k p]
    (hk : IsFFiniteField k p) {z : C.X}
    (hz : stalkIdeal C.boundary z ≤ maximalIdeal (C.X.presheaf.stalk z)) {m : ℕ}
    (hcod : A.CodimLEAtPoint (Tb.base z) m)
    (hvis : Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z) → Tb.BallVisible z) :
    C.CodimLEAtPoint z (m - 1) := by
  classical
  by_cases hT : IsUnit (Tb.TGerm z)
  · exact (Tb.codimLEAtPoint_of_isUnit hC hk hT).mono (Nat.zero_le _)
  have hTm : Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z) :=
    (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hT)
  obtain ⟨τA, a, ρ, n, n', u, u', hτA, ha, htr, hn, hu, hind⟩ := hcod
  obtain ⟨τ, hτ⟩ := C.exists_isTorusExpansion
  set φ := (Tb.base.stalkMap z).hom with hφ
  have haC : stalkIdeal C.boundary z = Ideal.span {φ a} := by
    rw [Tb.boundary z, ha, Ideal.map_span, Set.image_singleton]
  have hinj := IsFractionRing.injective (C.X.presheaf.stalk z) C.X.functionField
  obtain ⟨r, hr, dV, ⟨jV, hjV⟩, gV, hgV, hgVe⟩ := Tb.visible_witness hC hτ haC (hvis hTm)
  have hcube := Tb.cube_witness hC hτ haC
  have hO := fun i => Tb.old_witness hA hC hτA hτ hz hTm ha (hn i).1 (hu i).1
  have hO' := fun i => Tb.old_witness hA hC hτA hτ hz hTm ha (hn i).2 (hu i).2
  have hP : C.ResidueIndep z (fun i => MvPowerSeries.rename Tb.eOld
        (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a (n i) (u i))))
      (fun i => MvPowerSeries.rename Tb.eOld
        (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a (n' i) (u' i)))) :=
    (Tb.witnessMap z).residueIndep (fun i => (hu i).1) (fun i => (hu i).2) hind
  obtain ⟨F₀, hF₀⟩ := exists_lift_family (R := C.X.presheaf.stalk z) _ fun i => (hO i).1.1
  obtain ⟨G₀, hG₀⟩ := exists_lift_family (R := C.X.presheaf.stalk z) _ fun i => (hO' i).1.1
  obtain ⟨P₀, hP₀⟩ := exists_lift_family (R := C.X.presheaf.stalk z) (fun i =>
    MvPowerSeries.rename Tb.eOld (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a (n i) (u i))))
    fun i d => by
      obtain ⟨g, hg⟩ := (hO i).1.1 d
      obtain ⟨y, -, hy⟩ := (hO i).2 d
      exact ⟨g - y, by rw [map_sub, hg, hy, sub_sub_cancel]⟩
  obtain ⟨Q₀, hQ₀⟩ := exists_lift_family (R := C.X.presheaf.stalk z) (fun i =>
    MvPowerSeries.rename Tb.eOld (MvPowerSeries.map Tb.ι (A.normalizedExpansion τA a (n' i) (u' i))))
    fun i d => by
      obtain ⟨g, hg⟩ := (hO' i).1.1 d
      obtain ⟨y, -, hy⟩ := (hO' i).2 d
      exact ⟨g - y, by rw [map_sub, hg, hy, sub_sub_cancel]⟩
  have hNU : ∀ l : Fin (Tb.q + 1 + 1), C.IsUnitSeriesAt z (C.normalizedExpansion τ (φ a)
      (Fin.cons (α := fun _ => C.X.presheaf.stalk z) 1 (Tb.tGerm z) l)
      (Fin.cons (α := fun _ => C.X.presheaf.stalk z) r 1 l)) := by
    refine Fin.cases ?_ fun w => ?_
    · simpa only [Fin.cons_zero] using hr
    · simpa only [Fin.cons_succ, Pi.one_apply] using (hcube w).1
  obtain ⟨H₀, hH₀⟩ := exists_lift_family (R := C.X.presheaf.stalk z) _ fun l => (hNU l).1
  let V : Fin (Tb.q + 1 + 1) → Fin C.rank ⊕ Fin C.chainLength → Prop :=
    Fin.cons (α := fun _ => Fin C.rank ⊕ Fin C.chainLength → Prop)
      (fun s => ∃ j, s = Sum.inr (ballIdx Tb.hlen j)) fun w s => s = Sum.inl (Tb.eT w)
  have hV : ∀ l x, V l x → x ∉ Set.range Tb.eOld := by
    rintro l x hx ⟨y, hy⟩
    induction l using Fin.cases with
    | zero =>
      simp only [V, Fin.cons_zero] at hx
      obtain ⟨j, rfl⟩ := hx
      rcases y with b | i
      · exact Sum.inl_ne_inr hy
      · have h' : (i : ℕ) = A.chainLength + (Tb.q + 1) + j := congrArg Fin.val (Sum.inr_injective hy)
        omega
    | succ w =>
      simp only [V, Fin.cons_succ] at hx
      subst hx
      rcases y with b | i
      · exact Set.disjoint_left.1 Tb.hdisj ⟨b, rfl⟩ ⟨w, (Sum.inl_injective hy).symm⟩
      · exact Sum.inr_ne_inl hy
  have hold : ∀ (S : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField) l
      (d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ), (∃ x, V l x ∧ d x ≠ 0) →
        MvPowerSeries.coeff d (MvPowerSeries.rename Tb.eOld (MvPowerSeries.map Tb.ι S)) = 0 := by
    rintro S l d ⟨x, hx, hd⟩
    refine MvPowerSeries.coeff_rename_eq_zero _ (MvPowerSeries.map Tb.ι S) ?_
    rintro ⟨d', rfl⟩
    exact hd (Finsupp.mapDomain_of_notMem_range _ _ (hV l x hx))
  have hc1 : ∀ l, ∃ d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ, (∃ x, V l x ∧ d x ≠ 0) ∧
      IsUnit (MvPowerSeries.coeff d (H₀ l)) := by
    refine Fin.cases ?_ fun w => ?_
    · refine ⟨dV, ⟨_, ?_, hjV⟩, isUnit_coeff_of_lift hinj (hH₀ 0) hgV ?_⟩
      · simp only [V, Fin.cons_zero]
        exact ⟨jV, rfl⟩
      · simpa only [Fin.cons_zero] using hgVe
    · refine ⟨Finsupp.single (Sum.inl (Tb.eT w)) 1, ⟨Sum.inl (Tb.eT w), ?_, by simp⟩,
        isUnit_coeff_of_lift hinj (hH₀ w.succ) isUnit_one ?_⟩
      · simp only [V, Fin.cons_succ]
      · simp only [Fin.cons_succ, Pi.one_apply, map_one]
        exact (hcube w).2.1.symm
  have hc2 : ∀ l l' : Fin (Tb.q + 1 + 1), l < l' → ∀ d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ,
      (∃ x, V l x ∧ d x ≠ 0) → MvPowerSeries.coeff d (H₀ l') ∈ maximalIdeal _ := by
    rintro l l' hl d ⟨x, hx, hd⟩
    obtain ⟨w', rfl⟩ := Fin.exists_succ_eq.2 (show l' ≠ 0 by rintro rfl; exact absurd hl (Fin.not_lt_zero l))
    rw [coeff_eq_zero_of_lift hinj (hH₀ w'.succ) ?_]
    · exact zero_mem _
    simp only [Fin.cons_succ, Pi.one_apply]
    refine (hcube w').2.2 d ?_
    induction l using Fin.cases with
    | zero =>
      simp only [V, Fin.cons_zero] at hx
      obtain ⟨j, rfl⟩ := hx
      exact Or.inr ⟨j, hd⟩
    | succ w =>
      simp only [V, Fin.cons_succ] at hx
      subst hx
      exact Or.inl ⟨Tb.eT w, fun h => (Fin.succ_lt_succ_iff.1 hl).ne (Tb.eT.injective h), hd⟩
  have hc3 : ∀ l i (d : Fin C.rank ⊕ Fin C.chainLength →₀ ℕ), (∃ x, V l x ∧ d x ≠ 0) →
      MvPowerSeries.coeff d (P₀ i) ∈ maximalIdeal _ ∧ MvPowerSeries.coeff d (Q₀ i) ∈ maximalIdeal _ := by
    intro l i d hd
    rw [coeff_eq_zero_of_lift hinj (hP₀ i) (hold _ l d hd),
      coeff_eq_zero_of_lift hinj (hQ₀ i) (hold _ l d hd)]
    exact ⟨zero_mem _, zero_mem _⟩
  have h2 : MvPowerSeries.HomResidueIndep (Fin.append H₀ F₀) (Fin.append (fun _ => 1) G₀) := by
    refine (((residueIndep_iff hP₀ hQ₀).1 hP).append H₀ V hc1 hc2 hc3).of_sub_mem
      (fun i d => ?_) (fun i d => ?_)
    · induction i using Fin.addCases with
      | left l =>
        simp only [Fin.append_left, sub_self, map_zero]
        exact zero_mem _
      | right i =>
        simp only [Fin.append_right]
        exact coeff_sub_mem_of_lift hinj (hF₀ i) (hP₀ i) ((hO i).2 d)
    · induction i using Fin.addCases with
      | left l =>
        simp only [Fin.append_left, sub_self, map_zero]
        exact zero_mem _
      | right i =>
        simp only [Fin.append_right]
        exact coeff_sub_mem_of_lift hinj (hG₀ i) (hQ₀ i) ((hO' i).2 d)
  refine ⟨τ, φ a, Tb.q + 1 + 1 + ρ,
    Fin.append (Fin.cons (α := fun _ => C.X.presheaf.stalk z) 1 (Tb.tGerm z)) (fun i => φ (n i)),
    Fin.append (fun _ => 1) (fun i => φ (n' i)),
    Fin.append (Fin.cons (α := fun _ => C.X.presheaf.stalk z) r 1) (fun i => φ (u i)),
    Fin.append (fun _ => 1) (fun i => φ (u' i)), hτ, haC, ?_, fun i => ⟨?_, ?_⟩,
    fun i => ⟨?_, ?_⟩, (residueIndep_iff (fun i => ?_) (fun i => ?_)).2 h2⟩
  · rw [Tb.trdeg]
    omega
  · induction i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      induction l using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact isBoundaryMonomialAt_one z
      | succ w =>
        simp only [Fin.cons_succ]
        exact Tb.t_monomial z _ w (Tb.algebraMap_tGerm z w)
    | right i =>
      simp only [Fin.append_right]
      exact Tb.monomial z _ (hn i).1
  · induction i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact isBoundaryMonomialAt_one z
    | right i =>
      simp only [Fin.append_right]
      exact Tb.monomial z _ (hn i).2
  · induction i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact hNU l
    | right i =>
      simp only [Fin.append_right]
      exact (hO i).1
  · induction i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left, normalizedExpansion_one_one]
      exact isUnitSeriesAt_one z
    | right i =>
      simp only [Fin.append_right]
      exact (hO' i).1
  · induction i using Fin.addCases with
    | left l =>
      simp only [Fin.append_left]
      exact hH₀ l
    | right i =>
      simp only [Fin.append_right]
      exact hF₀ i
  · induction i using Fin.addCases with
    | left l => simp only [Fin.append_left, map_one, normalizedExpansion_one_one]
    | right i =>
      simp only [Fin.append_right]
      exact hG₀ i

end BallTube

end LinkFrame

end Singularity
