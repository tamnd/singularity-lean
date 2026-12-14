/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent

/-!
# The shape of the charts of Theorem 20.4.1

Theorem 20.4.1 of Volume 10 of the handbook gives, after adjoining a Gauss tuple `b` to a field `L` with LM, charts of `L(b)` with property (P): the ring is the localization at its centre of a ring `D = R_0[ξ_1, …, ξ_M]`, where `R_0` is the ring of a monomial chart of `L`, and each `ξ_l` and each monomial coordinate has the form `λ b^β` with `λ ∈ L^×` and `β ∈ ℤ^N`. This file sets up property (P) (`Charts.HasGaussShape`) and the facts of the proof that do not depend on the chart constructions.

Step 2 of the proof, localization at the centre: for subalgebras `D ≤ T ≤ R_D` the local rings `R_T` and `R_D` agree (`Charts.localRing_eq_of_le`). So adjoining elements to `R_D` and localizing at the centre is the same as adjoining them to `D` and localizing (`Charts.localRing_adjoin_localRing_union`). Two consequences are used in the proof: a chart of `L` has property (P) with `D = R_0` and `M = 0`, which starts the induction of Step 1 (`Charts.hasGaussShape_self`), and a chart whose ring is the local ring of a model of a chart with property (P) with finitely many elements of the form `λ b^β` adjoined has property (P) (`Charts.HasGaussShape.of_adjoin`).

The elements of the form `λ b^β` are closed under products and integer powers when the `b_i` are non-zero (`Charts.IsLaurentIn.mul`, `Charts.IsLaurentIn.zpow`). So the charts that the proofs of Proposition 13.2.4 and Lemma 13.2.5 build keep property (P): the toric refinement of Proposition 13.2.2(b) (`Charts.HasGaussShape.toricChart`), and the charts of Cases 1 and 2 of Proposition 13.2.4 when the adjoined element has the form `λ b^β` (`Charts.HasGaussShape.gaussChart`, `Charts.HasGaussShape.gaussChartTwo`). Property (P) for the first entries of `b` gives it for `b` (`Charts.HasGaussShape.of_comp_some`).

Theorem 20.4.1 with property (P) follows by Step 1, adjoining the entries of `b` one at a time: `L(b)` has LM with charts having property (P) relative to the ring of a monomial chart of `L` (`Charts.hasLMWith_gaussExtension`), through Lemma 13.2.5 and Proposition 13.2.4 in the forms that keep a property of the charts (`Monomialization.HasLMWith`).
-/

universe u v

namespace Singularity

namespace Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section LocalRing

/-- The local ring at the centre is monotone in the ring. -/
theorem localRing_mono {A B : Subalgebra k (HahnSeries ℝ κ)} (h : A ≤ B) :
    localRing A ≤ localRing B := by
  rintro _ ⟨a, ha, s, hs, hs1, rfl⟩
  exact ⟨a, h ha, s, h hs, hs1, rfl⟩

/-- Step 2 of the proof of Theorem 20.4.1 of Volume 10: if `D ≤ T ≤ R_D`, then `R_T = R_D`. An element `t / s` of `R_T` with `t = a / u` and `s = c / v` for `a, u, c, v ∈ D` and `|u| = |v| = 1` has `|c| = 1`, and it is `a v / (u c)`. -/
theorem localRing_eq_of_le {D T : Subalgebra k (HahnSeries ℝ κ)} (h1 : D ≤ T)
    (h2 : T ≤ localRing D) : localRing T = localRing D := by
  refine le_antisymm ?_ (localRing_mono h1)
  rintro _ ⟨t, ht, s, hs, hs1, rfl⟩
  obtain ⟨a, ha, u, hu, hu1, rfl⟩ := h2 ht
  obtain ⟨c, hc, v, hv, hv1, rfl⟩ := h2 hs
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv1
  have hc1 : absVal c = 1 := by rwa [map_div₀, hv1, div_one] at hs1
  have hc0 : c ≠ 0 := fun h => by simp [h] at hc1
  refine ⟨a * v, mul_mem ha hv, u * c, mul_mem hu hc, by rw [map_mul, hu1, hc1, one_mul], ?_⟩
  field_simp

/-- The local ring of a local ring at the centre is itself. -/
theorem localRing_localRing (A : Subalgebra k (HahnSeries ℝ κ)) :
    localRing (localRing A) = localRing A :=
  localRing_eq_of_le (fun _ => mem_localRing_of_mem) le_rfl

/-- Step 2 of the proof of Theorem 20.4.1 of Volume 10, in the form it is used: adjoining a set `E` to `R_D` and localizing at the centre is the same as adjoining `E` to `D` and localizing. -/
theorem localRing_adjoin_localRing_union (D : Subalgebra k (HahnSeries ℝ κ))
    (E : Set (HahnSeries ℝ κ)) :
    localRing (Algebra.adjoin k ((localRing D : Set (HahnSeries ℝ κ)) ∪ E)) =
      localRing (Algebra.adjoin k ((D : Set (HahnSeries ℝ κ)) ∪ E)) :=
  localRing_eq_of_le
    (Algebra.adjoin_mono (Set.union_subset_union_left _ fun _ => mem_localRing_of_mem))
    (Algebra.adjoin_le (Set.union_subset
      (localRing_mono fun _ hx => Algebra.subset_adjoin (Or.inl hx))
      (Set.subset_union_right.trans (Algebra.subset_adjoin.trans fun _ => mem_localRing_of_mem))))

end LocalRing

section Shape

variable {ι : Type*} [Fintype ι]

/-- The element `f` has the form `λ b^β` with `λ ∈ L^×` and `β ∈ ℤ^ι`, as in property (P) of Theorem 20.4.1 of Volume 10. -/
def IsLaurentIn (L : IntermediateField k (HahnSeries ℝ κ)) (b : ι → HahnSeries ℝ κ)
    (f : HahnSeries ℝ κ) : Prop :=
  ∃ c ∈ L, c ≠ 0 ∧ ∃ β : ι → ℤ, f = c * ∏ i, b i ^ β i

/-- Property (P) of Theorem 20.4.1 of Volume 10 for a chart `C`, relative to a subfield `L`, a ring `R_0` and a tuple `b`: the ring of `C` is the local ring at the centre of `D = R_0[ξ]` for a finite set `ξ` of elements of the form `λ b^β` with `λ ∈ L^×`, and each monomial coordinate of `C` has this form. In the theorem `R_0` is the ring of a monomial chart of `L`. -/
def HasGaussShape (L : IntermediateField k (HahnSeries ℝ κ)) (R₀ : Subalgebra k (HahnSeries ℝ κ))
    (b : ι → HahnSeries ℝ κ) (C : Chart k κ) : Prop :=
  ∃ Ξ : Finset (HahnSeries ℝ κ), (∀ ξ ∈ Ξ, IsLaurentIn L b ξ) ∧ (∀ i, IsLaurentIn L b (C.z i)) ∧
    C.ring = localRing (Algebra.adjoin k ((R₀ : Set (HahnSeries ℝ κ)) ∪ Ξ))

variable {L : IntermediateField k (HahnSeries ℝ κ)} {b : ι → HahnSeries ℝ κ}

/-- The start of the induction in Step 1 of the proof of Theorem 20.4.1 of Volume 10: a regular local chart of `L` has property (P) with `R_0` its own ring, `D = R_0` and no `ξ`, and each monomial coordinate `z_i = z_i b^0`. -/
theorem hasGaussShape_self {C : Chart k κ} (hC : IsRegularLocalChart L C) :
    HasGaussShape L C.ring b C := by
  refine ⟨∅, by simp, fun i => ⟨C.z i, hC.model.localRing_subset (hC.z_mem i), hC.z_ne_zero i,
    0, by simp⟩, ?_⟩
  rw [Finset.coe_empty, Set.union_empty, Algebra.adjoin_eq]
  exact (localRing_localRing _).symm

/-- Step 2 of the proof of Theorem 20.4.1 of Volume 10 applied to the charts of the proof: if `C` has property (P), and `C'` has as ring the local ring at the centre of the model of `C` with a finite set `H` of elements of the form `λ b^β` adjoined, and its monomial coordinates have this form, then `C'` has property (P), with `ξ` enlarged by `H`. -/
theorem HasGaussShape.of_adjoin {R₀ : Subalgebra k (HahnSeries ℝ κ)} {C C' : Chart k κ}
    (hC : HasGaussShape L R₀ b C) (H : Finset (HahnSeries ℝ κ))
    (hH : ∀ η ∈ H, IsLaurentIn L b η) (hz : ∀ i, IsLaurentIn L b (C'.z i))
    (hR : C'.ring = localRing (Algebra.adjoin k ((C.model : Set (HahnSeries ℝ κ)) ∪ H))) :
    HasGaussShape L R₀ b C' := by
  classical
  obtain ⟨Ξ, hΞ, -, hCR⟩ := hC
  refine ⟨Ξ ∪ H, fun ξ hξ => (Finset.mem_union.1 hξ).elim (hΞ ξ) (hH ξ), hz, ?_⟩
  have hadj : Algebra.adjoin k
      ((Algebra.adjoin k ((R₀ : Set (HahnSeries ℝ κ)) ∪ Ξ) : Set (HahnSeries ℝ κ)) ∪ H) =
      Algebra.adjoin k ((R₀ : Set (HahnSeries ℝ κ)) ∪ ↑(Ξ ∪ H)) := by
    rw [Finset.coe_union, ← Set.union_assoc]
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset
      (SetLike.coe_subset_coe.2 (Algebra.adjoin_mono Set.subset_union_left))
      (Set.subset_union_right.trans Algebra.subset_adjoin)))
      (Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin))
  rw [hR, ← localRing_adjoin_localRing_union, show localRing C.model = C.ring from rfl, hCR,
    localRing_adjoin_localRing_union, hadj]

namespace IsLaurentIn

/-- A non-zero element of `L` has the form `λ b^0`. -/
theorem of_mem {f : HahnSeries ℝ κ} (hf : f ∈ L) (hf0 : f ≠ 0) : IsLaurentIn L b f :=
  ⟨f, hf, hf0, 0, by simp⟩

/-- Each entry `b_i = 1 · b^{e_i}` has the form `λ b^β`. -/
theorem self (i : ι) : IsLaurentIn L b (b i) := by
  classical
  refine ⟨1, one_mem L, one_ne_zero, Pi.single i 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [hj])
    (by simp)]
  simp

/-- Elements of the form `λ b^β` are closed under products, when the `b_i` are non-zero. -/
theorem mul (hb : ∀ i, b i ≠ 0) {f g : HahnSeries ℝ κ} (hf : IsLaurentIn L b f)
    (hg : IsLaurentIn L b g) : IsLaurentIn L b (f * g) := by
  obtain ⟨c, hc, hc0, β, rfl⟩ := hf
  obtain ⟨d, hd, hd0, γ, rfl⟩ := hg
  refine ⟨c * d, mul_mem hc hd, mul_ne_zero hc0 hd0, β + γ, ?_⟩
  simp only [Pi.add_apply, zpow_add₀ (hb _), Finset.prod_mul_distrib]
  ring

/-- Elements of the form `λ b^β` are closed under integer powers. -/
theorem zpow {f : HahnSeries ℝ κ} (hf : IsLaurentIn L b f) (n : ℤ) :
    IsLaurentIn L b (f ^ n) := by
  obtain ⟨c, hc, hc0, β, rfl⟩ := hf
  refine ⟨c ^ n, zpow_mem hc n, zpow_ne_zero n hc0, fun i => β i * n, ?_⟩
  rw [mul_zpow, ← Finset.prod_zpow]
  simp_rw [zpow_mul]

/-- Elements of the form `λ b^β` are closed under finite products, when the `b_i` are non-zero. -/
theorem prod (hb : ∀ i, b i ≠ 0) {α : Type*} (s : Finset α) {f : α → HahnSeries ℝ κ}
    (hf : ∀ a ∈ s, IsLaurentIn L b (f a)) : IsLaurentIn L b (∏ a ∈ s, f a) :=
  Finset.prod_induction f _ (fun _ _ => mul hb) (of_mem (one_mem L) one_ne_zero) hf

/-- An element `λ b'^β` for the tuple `b' = (b_1, …, b_{N-1})` of the first entries, indexed by `some`, has the form `λ b^β`. -/
theorem of_comp_some {b : Option ι → HahnSeries ℝ κ} {f : HahnSeries ℝ κ}
    (hf : IsLaurentIn L (b ∘ some) f) : IsLaurentIn L b f := by
  obtain ⟨c, hc, hc0, β, rfl⟩ := hf
  exact ⟨c, hc, hc0, fun o => o.elim 0 β, by simp [Fintype.prod_option]⟩

/-- An element `λ (b ∘ e)^β`, for an equivalence `e`, has the form `λ b^β`. -/
theorem of_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι) {f : HahnSeries ℝ κ}
    (hf : IsLaurentIn L (b ∘ e) f) : IsLaurentIn L b f := by
  obtain ⟨c, hc, hc0, β, rfl⟩ := hf
  exact ⟨c, hc, hc0, β ∘ e.symm, congrArg (c * ·) (Fintype.prod_equiv e _ _ fun i => by simp)⟩

end IsLaurentIn

/-- Property (P) for the tuple `b ∘ e`, for an equivalence `e`, gives property (P) for `b`. -/
theorem HasGaussShape.of_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    {R₀ : Subalgebra k (HahnSeries ℝ κ)} {C : Chart k κ} (hC : HasGaussShape L R₀ (b ∘ e) C) :
    HasGaussShape L R₀ b C := by
  obtain ⟨Ξ, hΞ, hz, hR⟩ := hC
  exact ⟨Ξ, fun ξ hξ => (hΞ ξ hξ).of_comp_equiv e, fun i => (hz i).of_comp_equiv e, hR⟩

/-- Property (P) for the first entries of `b`, indexed by `some`, gives property (P) for `b`. -/
theorem HasGaussShape.of_comp_some {b : Option ι → HahnSeries ℝ κ}
    {R₀ : Subalgebra k (HahnSeries ℝ κ)} {C : Chart k κ} (hC : HasGaussShape L R₀ (b ∘ some) C) :
    HasGaussShape L R₀ b C := by
  obtain ⟨Ξ, hΞ, hz, hR⟩ := hC
  exact ⟨Ξ, fun ξ hξ => (hΞ ξ hξ).of_comp_some, fun i => (hz i).of_comp_some, hR⟩

variable {R₀ : Subalgebra k (HahnSeries ℝ κ)}

/-- The monomial coordinates of a chart with property (P) have the form `λ b^β`. -/
theorem HasGaussShape.isLaurentIn_z {C : Chart k κ} (hC : HasGaussShape L R₀ b C) (i : Fin C.r) :
    IsLaurentIn L b (C.z i) :=
  let ⟨_, _, hz, _⟩ := hC
  hz i

/-- The toric refinement `toricChart C B` of Proposition 13.2.2(b) keeps property (P): its ring is the local ring of the model of `C` with the Laurent monomials `x'_j = x^{B_j}` adjoined, and these have the form `λ b^β` when the `x_i` have (Step 5 of the proof of Theorem 20.4.1). -/
theorem HasGaussShape.toricChart (hb : ∀ i, b i ≠ 0) {C : Chart k κ}
    (hC : HasGaussShape L R₀ b C) (B : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ)) :
    HasGaussShape L R₀ b (toricChart C B) := by
  classical
  have hz : ∀ j, IsLaurentIn L b (zMonomial C (B j)) := fun j =>
    IsLaurentIn.prod hb _ fun i _ => (hC.isLaurentIn_z i).zpow _
  refine hC.of_adjoin (Finset.univ.image fun j => zMonomial C (B j))
    (fun η hη => ?_) hz ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    exact hz j
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl

/-- The chart `gaussChart S a` of Case 1 of Proposition 13.2.4 keeps property (P) when `a` has the form `λ b^β`: its ring is the local ring of the model of `S` with `x` and `a` adjoined (Step 4 of the proof of Theorem 20.4.1). -/
theorem HasGaussShape.gaussChart {S : Chart k κ} {a : HahnSeries ℝ κ}
    (hS : HasGaussShape L R₀ b S) (ha : IsLaurentIn L b a) :
    HasGaussShape L R₀ b (gaussChart S a) := by
  classical
  have hz : ∀ j, IsLaurentIn L b ((snocChart S a).z j) := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rwa [snocChart_z_last]
    · rw [snocChart_z_castSucc]
      exact hS.isLaurentIn_z i
  refine hS.of_adjoin (Finset.univ.image (snocChart S a).z) (fun η hη => ?_) hz ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    exact hz j
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl

/-- The chart `gaussChartTwo S a B` of Case 2 of Proposition 13.2.4 keeps property (P) when `a` has the form `λ b^β` and the `b_i` are non-zero: its ring is the local ring of the model of `S` with `x'`, `ζ` and `ζ^{-1}` adjoined, Laurent monomials in `a` and `x` (Step 4 of the proof of Theorem 20.4.1). -/
theorem HasGaussShape.gaussChartTwo (hb : ∀ i, b i ≠ 0) {S : Chart k κ} {a : HahnSeries ℝ κ}
    (hS : HasGaussShape L R₀ b S) (ha : IsLaurentIn L b a)
    (B : Module.Basis (Option (Fin S.r)) ℤ (ℤ × (Fin S.r → ℤ))) :
    HasGaussShape L R₀ b (gaussChartTwo S a B) := by
  classical
  have hm : ∀ e, IsLaurentIn L b (adjMonomial S a e) := fun e =>
    (ha.zpow _).mul hb (IsLaurentIn.prod hb _ fun i _ => (hS.isLaurentIn_z i).zpow _)
  refine hS.of_adjoin (insert (adjMonomial S a (B none)) (insert (adjMonomial S a (B none))⁻¹
    (Finset.univ.image fun j => adjMonomial S a (B (some j))))) (fun η hη => ?_)
    (fun j => hm _) ?_
  · rcases Finset.mem_insert.1 hη with rfl | hη
    · exact hm _
    rcases Finset.mem_insert.1 hη with rfl | hη
    · rw [← zpow_neg_one]
      exact (hm _).zpow _
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hη
    exact hm _
  · refine congrArg (fun s => localRing (Algebra.adjoin k s)) ?_
    ext x
    simp only [Set.mem_insert_iff, Set.mem_union, Finset.coe_insert, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range, SetLike.mem_coe]
    tauto

end Shape

section Gauss

/-- Theorem 20.4.1 of Volume 10 with property (P): if `L` is finitely generated over `k` and has LM, and `b` is a finite Gauss tuple over `L` of radii `c > 0`, then `L(b)` has LM with charts having property (P), relative to the ring of a monomial chart of `L` and the tuple `b`. Step 1 of the proof, adjoining the entries one at a time as in `hasLM_gaussExtension`: a chart of `L` has property (P) with `D = R_0` (`hasGaussShape_self`), and Proposition 13.2.4 in the form `Monomialization.hasLMWith_adjoinOne_of_isGaussTuple` keeps property (P), since the charts of its two cases built from `a = b_N` or `a = b_N^{-1}` and the toric refinements keep it (`HasGaussShape.gaussChart`, `HasGaussShape.gaussChartTwo`, `HasGaussShape.toricChart`). -/
theorem hasLMWith_gaussExtension {L : IntermediateField k (HahnSeries ℝ κ)} (hL : HasLM L)
    (hLfg : L.FG) {ι : Type v} [Fintype ι] {b : ι → HahnSeries ℝ κ} {c : ι → NNReal}
    (hG : IsGaussTuple L b c) (hc : ∀ i, 0 < c i) :
    HasLMWith (adjoinTuple L b) fun C =>
      ∃ C₀ : Chart k κ, IsMonomialChart L C₀ ∧ HasGaussShape L C₀.ring b C := by
  suffices key : ∀ (ι : Type v) [Finite ι] [Fintype ι] (b : ι → HahnSeries ℝ κ)
      (c : ι → NNReal), IsGaussTuple L b c → (∀ i, 0 < c i) →
      HasLMWith (adjoinTuple L b) fun C =>
        ∃ C₀ : Chart k κ, IsMonomialChart L C₀ ∧ HasGaussShape L C₀.ring b C from
    key ι b c hG hc
  intro ι _
  induction ι using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    intro _ b c hG hc
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have h := ih (b ∘ e) (c ∘ e) (hG.comp e.injective) fun i => hc (e i)
    rw [show adjoinTuple L (b ∘ e) = adjoinTuple L b by
      simp only [adjoinTuple, e.surjective.range_comp]] at h
    exact h.mono fun C ⟨C₀, hC₀, hC⟩ => ⟨C₀, hC₀, hC.of_comp_equiv e⟩
  | h_empty =>
    intro _ b c _ _
    rw [adjoinTuple_of_isEmpty]
    exact fun A hA Ψ hΨ => (hL A hA Ψ hΨ).imp fun C hC =>
      ⟨hC.1, hC.2.1, hC.2.2, C, hC.1, hasGaussShape_self hC.1.toIsRegularLocalChart⟩
  | @h_option α _ ih =>
    intro inst b c hG hc
    obtain rfl : inst = instFintypeOption := Subsingleton.elim _ _
    have hb : ∀ i, b i ≠ 0 := fun i h => (hc i).ne' (by rw [← hG.absVal_eq i, h, map_zero])
    rw [adjoinTuple_option]
    refine hasLMWith_adjoinOne_of_isGaussTuple
      (ih (b ∘ some) (c ∘ some) (hG.comp (Option.some_injective α)) fun i => hc (some i)) ?_ ?_
      (fg_adjoinTuple hLfg _) (isGaussTuple_adjoinTuple_some hG) (hb none)
    · rintro a ha S ⟨C₀, hC₀, hS⟩
      have ha' : IsLaurentIn L b a := by
        rcases ha with rfl | rfl
        · exact IsLaurentIn.self none
        · simpa using (IsLaurentIn.self (L := L) (b := b) none).zpow (-1)
      exact ⟨⟨C₀, hC₀, hS.of_comp_some.gaussChart ha'⟩,
        fun B => ⟨C₀, hC₀, hS.of_comp_some.gaussChartTwo hb ha' B⟩⟩
    · rintro C B ⟨C₀, hC₀, hC⟩
      exact ⟨C₀, hC₀, hC.toricChart hb B⟩

end Gauss

end Charts

end Singularity
