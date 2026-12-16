/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.ConeComplexExponents
import Singularity.Frames.Toric.ConeComplexStar
import Singularity.Frames.Toric.ConeComplexSupport
import Singularity.Frames.Toric.RegularFan
import Singularity.Frames.Toric.Termination

/-!
# Regular projective subdivisions of a complex of toric monoids

The toric step of Theorem 12.1.3 of Volume 10 of the handbook needs a regular subdivision of a finite complex of toric monoids (`ConeComplex`) that is projective and compatible with the face maps. This file builds one (`ConeComplex.exists_regular_subdivision`) by star subdivisions (`ConeComplex.Subdivision.exists_starFan`), porting the proof of Theorem 6.5.3(3) for fans (`IsStarSequence.exists_isRegularFan_of_isFan`).

## The proof

Call a cell `t` done when the fans `Σ_s` of all cells `s ≤ t` are regular, and take a cell `c` that is not done but whose cells `w < c` all are. Then `Σ_c` is not regular, and a cone `ρ` of `Σ_c` that is not regular lies in no image `incl(σ_w)` with `w < c`: such a cone would be the image of a cone of the regular fan `Σ_w`, and the face map keeps regular cones regular (`ConeComplex.isRegular_map_incl`).

So the star subdivisions of the fan case can be done at `c` (`ConeComplex.Subdivision.exists_isRegularFan_at`). First, as long as `Σ_c` has a cone that is not simplicial, subdivide at a primitive vector in the relative interior of one of least dimension; the multiset of keys `fanKey` drops. Then, as long as the simplicial fan `Σ_c` is not regular, subdivide at a lattice point `Σ γ_w w` with `0 < γ_w < 1` of a cone that is not regular; the multiset of multiplicities `fanMult` drops (`ConeComplex.Subdivision.exists_isRegularFan_of_isSimplicialFan`). A star subdivision at a vector of `σ_c` changes only the fans of the cells `t ≥ c`, so the cells that were done stay done, and at the end `c` is done too. Induction on the number of cells that are not done ends the proof.

## Main results

* `ConeComplex.isRegular_map_incl`: the face maps keep regular cones regular.
* `ConeComplex.Subdivision.exists_isRegularFan_at`: a projective subdivision can be refined to one with `Σ_c` regular, keeping `Σ_t` for `t` not above `c`, when all `Σ_w` with `w < c` are regular.
* `ConeComplex.exists_regular_subdivision`: a complex of toric monoids has a projective subdivision by regular fans.
* `ConeComplex.hasRegularSupport`, `ConeComplex.hasRegularExponents`: so it has a regular integral support function (`ConeComplex.Subdivision.hasRegularSupport`), and compatible exponents with regular normal fans (`ConeComplex.HasRegularSupport.hasRegularExponents`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix

universe u

namespace Singularity

open Toric

namespace ConeComplex

variable {K : ConeComplex.{u}}

/-! ### The face maps keep regular cones regular -/

section Regular

variable {s t : K.Cell}

theorem inclZ_injective (h : s ≤ t) : Function.Injective (inclZ h) := fun x y e =>
  toReal_injective (incl_injective h (by rw [← toReal_inclZ, ← toReal_inclZ, e]))

theorem inclZ_zero (h : s ≤ t) : inclZ h 0 = 0 := by
  have h0 : ∀ {r : ℕ}, toReal (0 : Fin r → ℤ) = 0 := funext fun i => by simp [toReal]
  exact toReal_injective (by rw [toReal_inclZ, h0, map_zero, h0])

theorem inclZ_refl (c : K.Cell) (v : Fin (K.rank c) → ℤ) : inclZ (le_refl c) v = v :=
  toReal_injective (by rw [toReal_inclZ, incl_refl])

/-- The face map `incl : ℝ^{r_s} → ℝ^{r_t}` carries a regular cone to a regular cone: it carries primitive linearly independent generators `B` of the cone to primitive linearly independent generators of the image, and a lattice point `Σ a_w incl(w)` with `0 ≤ a_w < 1` is the image of the lattice point `Σ a_w w`. -/
theorem isRegular_map_incl (h : s ≤ t) {ρ : PointedCone ℝ (Fin (K.rank s) → ℝ)}
    (hρ : Toric.IsRegular ρ) : Toric.IsRegular (ρ.map (incl h)) := by
  classical
  obtain ⟨B, hBp, hBi, rfl⟩ := hρ.isSimplicial.exists_isPrimGens
  have hB0 : latticePoints B = {0} := (isRegular_cone_iff ⟨hBp, hBi, rfl⟩).1 hρ
  have hc : (Toric.cone B).map (incl h) = Toric.cone (B.image (inclZ h)) := by
    simp only [Toric.cone, PointedCone.map, Submodule.map_span, Finset.coe_image, Set.image_image,
      toReal_inclZ]
    rfl
  have hgens : IsPrimGens (B.image (inclZ h)) (Toric.cone (B.image (inclZ h))) := by
    refine ⟨fun w hw => ?_, ?_, rfl⟩
    · obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.1 hw
      exact isPrimitive_inclZ h (hBp w₀ hw₀)
    · rw [Finset.coe_image]
      refine LinearIndepOn.image_of_comp _ _ ?_
      have e : toReal ∘ inclZ h = incl h ∘ toReal := funext fun w => toReal_inclZ h w
      rw [e]
      exact hBi.map_injOn (incl h) (incl_injective h).injOn
  rw [hc, isRegular_cone_iff hgens]
  ext y
  refine ⟨fun ⟨a, ha, hy⟩ => ?_, fun hy => hy ▸ zero_mem_latticePoints _⟩
  rw [Finset.sum_image fun x _ z _ e => inclZ_injective h e] at hy
  simp only [toReal_inclZ, ← map_smul, ← map_sum] at hy
  obtain ⟨y', hy', rfl⟩ := exists_inclZ_eq h hy.symm
  have hmem : y' ∈ latticePoints B :=
    ⟨fun w => a (inclZ h w), fun w hw => ha _ (Finset.mem_image_of_mem _ hw), hy'⟩
  rw [hB0, Set.mem_singleton_iff] at hmem
  rw [hmem, inclZ_zero, Set.mem_singleton_iff]

end Regular

namespace Subdivision

variable (S : K.Subdivision)

/-- If the fans of all cells `w < c` are regular, a cone of `Σ_c` that is not regular lies in no image `incl(σ_w)` with `w < c`. -/
theorem carried_of_not_isRegular {c : K.Cell} (hlow : ∀ w < c, IsRegularFan (S.fan w))
    {ρ : PointedCone ℝ (Fin (K.rank c) → ℝ)} (hρ : ρ ∈ S.fan c) (hns : ¬Toric.IsRegular ρ) :
    ∀ w (h : w ≤ c), ρ ≤ (K.cone w).map (incl h) → w = c := by
  intro w h hle
  by_contra hwc
  obtain ⟨ρ', hρ', rfl⟩ := S.exists_eq_map h hρ hle
  exact hns (isRegular_map_incl h (hlow w (lt_of_le_of_ne h hwc) ρ' hρ'))

/-- A star subdivision at a primitive vector `v` of a cone of `Σ_c` that is not regular, when the fans of all cells `w < c` are regular: the new fan of `c` is `Σ_c^*(v)` and the fans of the cells not above `c` do not change. -/
theorem exists_star_step {c : K.Cell} (hlow : ∀ w < c, IsRegularFan (S.fan w))
    {ρ : PointedCone ℝ (Fin (K.rank c) → ℝ)} (hρ : ρ ∈ S.fan c) (hns : ¬Toric.IsRegular ρ)
    {v : Fin (K.rank c) → ℤ} (hv : IsPrimitive v)
    (hvρ : toReal v ∈ intrinsicInterior ℝ (ρ : Set (Fin (K.rank c) → ℝ))) :
    ∃ S' : K.Subdivision, S'.fan c = starSubdivision (S.fan c) v ∧
      (∀ t, ¬c ≤ t → S'.fan t = S.fan t) ∧ ∀ w < c, IsRegularFan (S'.fan w) := by
  obtain ⟨S', hS'⟩ := S.exists_starFan hρ hv hvρ (S.carried_of_not_isRegular hlow hρ hns)
  have hoff : ∀ t, ¬c ≤ t → S'.fan t = S.fan t := fun t ht => by
    rw [hS', S.starFan_of_not_le v ht]
  refine ⟨S', by rw [hS', S.starFan_of_le v le_rfl, inclZ_refl], hoff, fun w hw => ?_⟩
  rw [hoff w fun hcw => lt_irrefl _ (hw.trans_le hcw)]
  exact hlow w hw

/-- If the fans of all cells `w < c` are regular and `Σ_c` is simplicial, star subdivisions at lattice points of cones of `Σ_c` that are not regular make `Σ_c` regular, keeping the fans of the cells not above `c`. The multiset of multiplicities of `Σ_c` drops at each step. -/
theorem exists_isRegularFan_of_isSimplicialFan {c : K.Cell}
    (hlow : ∀ w < c, IsRegularFan (S.fan w)) (hS : IsSimplicialFan (S.fan c)) :
    ∃ S' : K.Subdivision, (∀ t, ¬c ≤ t → S'.fan t = S.fan t) ∧ IsRegularFan (S'.fan c) := by
  classical
  have wf : WellFounded fun S' S : K.Subdivision =>
      Multiset.IsDershowitzMannaLT (fanMult (S'.fan c)) (fanMult (S.fan c)) :=
    InvImage.wf (fun S : K.Subdivision => fanMult (S.fan c))
      Multiset.wellFounded_isDershowitzMannaLT
  refine wf.induction (C := fun S : K.Subdivision => (∀ w < c, IsRegularFan (S.fan w)) →
    IsSimplicialFan (S.fan c) → ∃ S' : K.Subdivision, (∀ t, ¬c ≤ t → S'.fan t = S.fan t) ∧
      IsRegularFan (S'.fan c)) S (fun S ih hlow hS => ?_) hlow hS
  by_cases hreg : IsRegularFan (S.fan c)
  · exact ⟨S, fun _ _ => rfl, hreg⟩
  obtain ⟨v, B, γ, hv, hB, hBg, hγ, hvB⟩ := exists_star_vector hS hreg
  have hvi : toReal v ∈ intrinsicInterior ℝ (Toric.cone B : Set (Fin (K.rank c) → ℝ)) :=
    hvB ▸ sum_mem_intrinsicInterior hBg.2.1 fun w hw => (hγ w hw).1
  have hvF : toReal v ∈ support (S.fan c) :=
    Set.mem_iUnion₂.mpr ⟨Toric.cone B, hB, intrinsicInterior_subset hvi⟩
  obtain ⟨S', hc, hoff, hlow'⟩ :=
    S.exists_star_step hlow hB (not_isRegular_of_sum hBg hv hγ hvB) hv hvi
  obtain ⟨hF', -⟩ := StarSubdivisionIsFan.simplicial hS hv hvF
  obtain ⟨S'', hoff', hreg''⟩ := ih S'
    (show Multiset.IsDershowitzMannaLT (fanMult (S'.fan c)) (fanMult (S.fan c)) by
      rw [hc]
      exact fanMult_lt hS hv hB hBg hγ hvB hF'.1.1)
    hlow' (by rw [hc]; exact hF')
  exact ⟨S'', fun t ht => (hoff' t ht).trans (hoff t ht), hreg''⟩

/-- If the fans of all cells `w < c` are regular, star subdivisions at vectors of cones of `Σ_c` make `Σ_c` regular, keeping the fans of the cells not above `c`. First the cones that are not simplicial are removed, least dimension first, as for fans (`IsStarSequence.exists_isRegularFan_of_isFan`); then `exists_isRegularFan_of_isSimplicialFan` applies. -/
theorem exists_isRegularFan_at {c : K.Cell} (hlow : ∀ w < c, IsRegularFan (S.fan w)) :
    ∃ S' : K.Subdivision, (∀ t, ¬c ≤ t → S'.fan t = S.fan t) ∧ IsRegularFan (S'.fan c) := by
  classical
  have wf : WellFounded fun S' S : K.Subdivision =>
      Multiset.IsDershowitzMannaLT (fanKey (S'.fan c)) (fanKey (S.fan c)) :=
    InvImage.wf (fun S : K.Subdivision => fanKey (S.fan c))
      Multiset.wellFounded_isDershowitzMannaLT
  refine wf.induction (C := fun S : K.Subdivision => (∀ w < c, IsRegularFan (S.fan w)) →
    ∃ S' : K.Subdivision, (∀ t, ¬c ≤ t → S'.fan t = S.fan t) ∧
      IsRegularFan (S'.fan c)) S (fun S ih hlow => ?_) hlow
  by_cases hs : ∀ σ ∈ S.fan c, IsSimplicial σ
  · exact S.exists_isRegularFan_of_isSimplicialFan hlow ⟨S.isFan c, hs⟩
  have hex : ∃ d, ∃ σ ∈ S.fan c, ¬IsSimplicial σ ∧ coneDim σ = d := by
    push Not at hs
    obtain ⟨σ, hσ, hns⟩ := hs
    exact ⟨_, σ, hσ, hns, rfl⟩
  obtain ⟨τ, hτ, hτns, hτd⟩ := Nat.find_spec hex
  have hmin : ∀ σ ∈ S.fan c, ¬IsSimplicial σ → coneDim τ ≤ coneDim σ := fun σ hσ hns => by
    rw [hτd]
    exact Nat.find_min' hex ⟨σ, hσ, hns, rfl⟩
  obtain ⟨v, hv, hvi⟩ := exists_primitive_mem_intrinsicInterior ((S.isFan c).2.1 τ hτ) hτns
  obtain ⟨S', hc, hoff, hlow'⟩ :=
    S.exists_star_step hlow hτ (fun h => hτns h.isSimplicial) hv hvi
  have hfin : (starSubdivision (S.fan c) v).Finite := hc ▸ (S'.isFan c).1
  obtain ⟨S'', hoff', hreg''⟩ := ih S'
    (show Multiset.IsDershowitzMannaLT (fanKey (S'.fan c)) (fanKey (S.fan c)) by
      rw [hc]
      exact fanKey_lt (S.isFan c) hτ hτns hmin (intrinsicInterior_subset hvi) hfin)
    hlow'
  exact ⟨S'', fun t ht => (hoff' t ht).trans (hoff t ht), hreg''⟩

end Subdivision

variable (K) in
/-- **A regular projective subdivision that keeps the regular cells.** A finite complex of toric monoids has a projective subdivision by regular fans: fans `Σ_t` of regular cones subdividing the faces of the cones `σ_t`, compatible with the face maps, with support functions `φ_t` such that `φ_s = φ_t ∘ incl` on `σ_s`. Moreover `Σ_t` is the fan of faces of `σ_t` for every cell `t` such that `σ_s` is regular for all `s ≤ t`.

Call such a cell good. The faces of a regular cone are regular (`Toric.IsRegular.of_isFace`), so at a good cell the fans of the trivial subdivision are regular, and the cell `c` chosen in each step below is not good. The cells below a good cell are good, so the cells `t ≥ c`, the only ones whose fans change, are not good, and the fans of the good cells stay the fans of faces. -/
theorem exists_regular_subdivision_faces : ∃ S : K.Subdivision, (∀ t, IsRegularFan (S.fan t)) ∧
    ∀ t, (∀ s ≤ t, Toric.IsRegular (K.cone s)) → S.fan t = K.faces t := by
  classical
  let bad : K.Subdivision → Set K.Cell := fun S => {t | ¬∀ s ≤ t, IsRegularFan (S.fan s)}
  let good : Set K.Cell := {t | ∀ s ≤ t, Toric.IsRegular (K.cone s)}
  let keeps : K.Subdivision → Prop := fun S => ∀ t ∈ good, S.fan t = K.faces t
  have step : ∀ S : K.Subdivision, keeps S →
      (∀ t, IsRegularFan (S.fan t)) ∨ ∃ S' : K.Subdivision, keeps S' ∧ bad S' ⊂ bad S := by
    intro S hkeep
    by_cases hall : ∀ t, IsRegularFan (S.fan t)
    · exact Or.inl hall
    right
    push Not at hall
    obtain ⟨t₀, ht₀⟩ := hall
    obtain ⟨c, hc, hcmin⟩ := wellFounded_lt.has_min (bad S)
      ⟨t₀, fun h => ht₀ (h t₀ le_rfl)⟩
    have hlow : ∀ w < c, IsRegularFan (S.fan w) := fun w hw =>
      by_contra fun hreg => hcmin w (fun h => hreg (h w le_rfl)) hw
    obtain ⟨S', hoff, hreg⟩ := S.exists_isRegularFan_at hlow
    have hnc : ∀ t, (∀ s ≤ t, IsRegularFan (S.fan s)) → ¬c ≤ t := fun t hall hct =>
      hc fun s hs => hall s (hs.trans hct)
    have hsub : bad S' ⊆ bad S := fun t ht hall => ht fun s hs => by
      rw [hoff s fun hcs => hnc t hall (hcs.trans hs)]
      exact hall s hs
    have hcS' : c ∉ bad S' := fun h => h fun s hs => by
      rcases hs.lt_or_eq with hlt | rfl
      · rw [hoff s fun hcs => lt_irrefl _ (hlt.trans_le hcs)]
        exact hlow s hlt
      · exact hreg
    have hcg : c ∉ good := fun hcg => hc fun s hs => by
      rw [hkeep s fun w hw => hcg w (hw.trans hs)]
      exact fun τ hτ => (hcg s hs).of_isFace hτ
    have hkeep' : keeps S' := fun t ht => by
      rw [hoff t fun hct => hcg fun s hs => ht s (hs.trans hct)]
      exact hkeep t ht
    exact ⟨S', hkeep', (Set.ssubset_iff_of_subset hsub).2 ⟨c, hc, hcS'⟩⟩
  suffices h : ∀ n : ℕ, ∀ S : K.Subdivision, keeps S → (bad S).ncard ≤ n →
      ∃ S' : K.Subdivision, (∀ t, IsRegularFan (S'.fan t)) ∧ keeps S' from
    h _ (faceSubdivision K) (fun _ _ => rfl) le_rfl
  intro n
  induction n with
  | zero =>
    intro S hk hS
    rcases step S hk with h | ⟨S', -, hss⟩
    · exact ⟨S, h, hk⟩
    · have := Set.ncard_lt_ncard hss (Set.toFinite _)
      omega
  | succ n ih =>
    intro S hk hS
    rcases step S hk with h | ⟨S', hk', hss⟩
    · exact ⟨S, h, hk⟩
    · have := Set.ncard_lt_ncard hss (Set.toFinite _)
      exact ih S' hk' (by omega)

variable (K) in
/-- A finite complex of toric monoids has a projective subdivision by regular fans: fans `Σ_t` of regular cones subdividing the faces of the cones `σ_t`, compatible with the face maps, with support functions `φ_t` such that `φ_s = φ_t ∘ incl` on `σ_s` (`ConeComplex.exists_regular_subdivision_faces`). -/
theorem exists_regular_subdivision : ∃ S : K.Subdivision, ∀ t, IsRegularFan (S.fan t) :=
  let ⟨S, hS, _⟩ := K.exists_regular_subdivision_faces
  ⟨S, hS⟩

variable (K) in
/-- A finite complex of toric monoids has a regular integral support function: the support function of a regular projective subdivision (`exists_regular_subdivision`, `Subdivision.hasRegularSupport`). -/
theorem hasRegularSupport : K.HasRegularSupport :=
  let ⟨S, hS⟩ := K.exists_regular_subdivision
  S.hasRegularSupport hS

variable (K) in
/-- A finite complex of toric monoids has compatible exponents whose normal fans are regular. -/
theorem hasRegularExponents : K.HasRegularExponents :=
  K.hasRegularSupport.hasRegularExponents

end ConeComplex

end Singularity
