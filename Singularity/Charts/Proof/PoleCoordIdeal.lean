/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.CoordinateIdeals
import Singularity.Monomialization.Chart.LocalStructure
import Singularity.Monomialization.Chart.StandardEtale

/-!
# The kernel of a point that kills one coordinate

Let `C` be a regular local chart with ring `R` and let `Q : R → Ω` be a `k`-algebra map with
`Q z_i = 0` that fixes every other coordinate of `C`. Then the kernel of `Q` is the ideal `z_i R`:
every `h ∈ R` with `Q h = 0` is `z_i g` for some `g ∈ R`.

The proof writes `R` as the local ring of `A = k[θ, z, y, w]`, where `θ` is a root of a monic
polynomial over `S = k[z, y, w]` (`exists_monic_root`). Every element of `S` is `a + z_i t` with
`a, t ∈ S` and `Q a = a`, so an element of `S` killed by `Q` lies in `z_i R`. Write `h = g / s`
with `g, s ∈ A` and `|s| = 1`. Then `Q g = 0`, and `g` is a root of a monic polynomial `P` over
`S`. If `g ∉ z_i R`, then since `z_i R` is prime (`isPrime_span_coords`), peeling off the constant
term of `P` one step at a time puts every coefficient of `P` in `z_i R`, and the leading
coefficient `1` gives a contradiction.

## Main results

* `Charts.IsRegularLocalChart.exists_eq_z_mul_of_map_eq_zero`: the kernel of such a point `Q`
  is `z_i R`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- Let `I` be a prime ideal of `R`, `g ∉ I` and `Q` a map that kills `g` and `I`, such that
every element of the image of `ι : S → R` killed by `Q` lies in `I`. If `P(g) ∈ I` for a
polynomial `P` over `S`, then every coefficient of `P` maps into `I`. -/
private theorem coeff_mem_of_eval₂_mem {S R T : Type*} [CommRing S] [CommRing R] [CommRing T]
    (ι : S →+* R) (Q : R →+* T) {I : Ideal R} (hI : I.IsPrime) {g : R} (hg : g ∉ I)
    (hQg : Q g = 0) (hIQ : ∀ x ∈ I, Q x = 0) (hK : ∀ s, Q (ι s) = 0 → ι s ∈ I) (n : ℕ) :
    ∀ P : S[X], P.eval₂ ι g ∈ I → ι (P.coeff n) ∈ I := by
  have h0 : ∀ P : S[X], P.eval₂ ι g ∈ I → ι (P.coeff 0) ∈ I := fun P hP =>
    hK _ (by simpa [hom_eval₂, hQg, eval₂_at_zero] using hIQ _ hP)
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro P hP
    have hc := h0 P hP
    rw [← coeff_divX]
    refine ih _ ((hI.mem_or_mem ?_).resolve_right hg)
    rw [← divX_mul_X_add P, eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at hP
    exact (I.add_mem_iff_left hc).1 hP

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- Every element of `S = k[z, y, w]` is `a + z_i t` with `a, t ∈ S` and `Q a = a`, when `Q`
fixes every coordinate other than `z_i`. -/
private theorem exists_eq_add_z_mul (hC : IsRegularLocalChart L C) (i : Fin C.r)
    (Q : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ : ∀ l (hl : C.coord l ∈ C.ring), l ≠ Sum.inl i → Q ⟨C.coord l, hl⟩ = C.coord l)
    {x : Ω} (hx : x ∈ Algebra.adjoin k (Set.range C.coord)) :
    ∃ a ∈ Algebra.adjoin k (Set.range C.coord), ∃ t ∈ Algebra.adjoin k (Set.range C.coord),
      (∀ ha : a ∈ C.ring, Q ⟨a, ha⟩ = a) ∧ x = a + C.z i * t := by
  have hSR := Monomialization.IsRegularLocalChart.adjoin_coord_le hC
  have hzS : C.z i ∈ Algebra.adjoin k (Set.range C.coord) :=
    Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    by_cases hl : l = Sum.inl i
    · subst hl
      exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, fun _ => map_zero Q, by
        rw [zero_add, mul_one]; rfl⟩
    · exact ⟨C.coord l, Algebra.subset_adjoin ⟨l, rfl⟩, 0, Subalgebra.zero_mem _,
        fun ha => hQ l ha hl, by rw [mul_zero, add_zero]⟩
  | algebraMap c =>
    exact ⟨algebraMap k Ω c, Subalgebra.algebraMap_mem _ c, 0, Subalgebra.zero_mem _,
      fun _ => Q.commutes c, by rw [mul_zero, add_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, haS, t, htS, hQa, rfl⟩ := hx
    obtain ⟨b, hbS, u, huS, hQb, rfl⟩ := hy
    refine ⟨a + b, Subalgebra.add_mem _ haS hbS, t + u, Subalgebra.add_mem _ htS huS,
      fun _ => ?_, by ring⟩
    have h := map_add Q ⟨a, hSR haS⟩ ⟨b, hSR hbS⟩
    rw [hQa, hQb] at h
    exact h
  | mul x y _ _ hx hy =>
    obtain ⟨a, haS, t, htS, hQa, rfl⟩ := hx
    obtain ⟨b, hbS, u, huS, hQb, rfl⟩ := hy
    refine ⟨a * b, Subalgebra.mul_mem _ haS hbS, t * b + a * u + C.z i * t * u,
      Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ htS hbS)
        (Subalgebra.mul_mem _ haS huS))
        (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hzS htS) huS), fun _ => ?_, by ring⟩
    have h := map_mul Q ⟨a, hSR haS⟩ ⟨b, hSR hbS⟩
    rw [hQa, hQb] at h
    exact h

/-- An element of `S = k[z, y, w]` killed by `Q` is `z_i t` with `t ∈ S`. -/
private theorem exists_eq_z_mul_of_mem_adjoin (hC : IsRegularLocalChart L C) (i : Fin C.r)
    (Q : C.ring →ₐ[k] HahnSeries ℝ κ) (hQi : Q ⟨C.z i, hC.z_mem i⟩ = 0)
    (hQ : ∀ l (hl : C.coord l ∈ C.ring), l ≠ Sum.inl i → Q ⟨C.coord l, hl⟩ = C.coord l)
    {s : Ω} (hs : s ∈ Algebra.adjoin k (Set.range C.coord))
    (hsQ : Q ⟨s, Monomialization.IsRegularLocalChart.adjoin_coord_le hC hs⟩ = 0) :
    ∃ t ∈ Algebra.adjoin k (Set.range C.coord), s = C.z i * t := by
  have hSR := Monomialization.IsRegularLocalChart.adjoin_coord_le hC
  obtain ⟨a, haS, t, htS, hQa, rfl⟩ := exists_eq_add_z_mul hC i Q hQ hs
  have h1 : Q ⟨a + C.z i * t, hSR hs⟩ =
      Q ⟨a, hSR haS⟩ + Q ⟨C.z i, hC.z_mem i⟩ * Q ⟨t, hSR htS⟩ := by
    rw [← map_mul, ← map_add]; rfl
  rw [h1, hQa, hQi, zero_mul, add_zero] at hsQ
  exact ⟨t, htS, by rw [hsQ, zero_add]⟩

/-- **Kernel of a coordinate point.** Let `C` be a regular local chart with ring `R` and `Q` a
point of `R` with `Q z_i = 0` that fixes every other coordinate. Then every `h ∈ R` with
`Q h = 0` is a multiple `z_i g` with `g ∈ R`. -/
theorem exists_eq_z_mul_of_map_eq_zero (hC : IsRegularLocalChart L C) (i : Fin C.r)
    (Q : C.ring →ₐ[k] HahnSeries ℝ κ) (hQi : Q ⟨C.z i, hC.z_mem i⟩ = 0)
    (hQ : ∀ l (hl : C.coord l ∈ C.ring), l ≠ Sum.inl i → Q ⟨C.coord l, hl⟩ = C.coord l)
    {h : HahnSeries ℝ κ} (hh : h ∈ C.ring) (hQh : Q ⟨h, hh⟩ = 0) :
    ∃ g ∈ C.ring, h = C.z i * g := by
  obtain ⟨θ, hθR, f, hfm, hf0, -, hReq⟩ :=
    Monomialization.IsRegularLocalChart.exists_monic_root hC
  have hSR := Monomialization.IsRegularLocalChart.adjoin_coord_le hC
  have hAR : Algebra.adjoin k (insert θ (Set.range C.coord)) ≤ C.ring :=
    Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hθR, fun _ hx => hSR (Algebra.subset_adjoin hx)⟩)
  -- every element of `A` is integral over `S = k[z, y, w]`
  have hint : ∀ x ∈ Algebra.adjoin k (insert θ (Set.range C.coord)),
      IsIntegral (Algebra.adjoin k (Set.range C.coord)) x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨l, rfl⟩
      · exact ⟨f, hfm, by rwa [← aeval_def]⟩
      · exact isIntegral_algebraMap (A := Ω)
          (x := (⟨C.coord l, Algebra.subset_adjoin ⟨l, rfl⟩⟩ :
            Algebra.adjoin k (Set.range C.coord)))
    | algebraMap c =>
      exact isIntegral_algebraMap (A := Ω)
        (x := algebraMap k (Algebra.adjoin k (Set.range C.coord)) c)
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  -- the prime ideal `z_i R`
  set z : C.ring := ⟨C.z i, hC.z_mem i⟩
  have hI : (Ideal.span {z}).IsPrime := by
    have := Monomialization.IsRegularLocalChart.isPrime_span_coords hC {Sum.inl i}
    have hc : Monomialization.IsRegularLocalChart.coords hC (Sum.inl i) = z :=
      Subtype.ext (Monomialization.IsRegularLocalChart.coe_coords hC _)
    rwa [Finset.coe_singleton, Set.image_singleton, hc] at this
  have hIQ : ∀ x ∈ Ideal.span {z}, Q x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hx
    rw [map_mul, hQi, zero_mul]
  -- write `h = g / s` with `g, s ∈ A` and `|s| = 1`
  have hh' : h ∈ localRing (Algebra.adjoin k (insert θ (Set.range C.coord))) := hReq ▸ hh
  obtain ⟨g, hg, s, hs, hs1, rfl⟩ := hh'
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs1
  have hgR := hAR hg
  have hQg : Q ⟨g, hgR⟩ = 0 := by
    have : (⟨g, hgR⟩ : C.ring) = ⟨g / s, hh⟩ * ⟨s, hAR hs⟩ :=
      Subtype.ext (div_mul_cancel₀ g hs0).symm
    rw [this, map_mul, hQh, zero_mul]
  obtain ⟨P, hPm, hP0⟩ := hint g hg
  let ι : Algebra.adjoin k (Set.range C.coord) →+* C.ring := (Subalgebra.inclusion hSR).toRingHom
  have hPR : P.eval₂ ι ⟨g, hgR⟩ = 0 := by
    apply Subtype.ext
    have hcomp : C.ring.val.toRingHom.comp ι =
        algebraMap (Algebra.adjoin k (Set.range C.coord)) Ω := RingHom.ext fun _ => rfl
    rw [show ((P.eval₂ ι ⟨g, hgR⟩ : C.ring) : Ω) = C.ring.val.toRingHom (P.eval₂ ι ⟨g, hgR⟩)
      from rfl, hom_eval₂, hcomp]
    exact hP0
  -- `g ∈ z_i R`, else every coefficient of `P` is in `z_i R`, including the leading `1`
  have hgI : (⟨g, hgR⟩ : C.ring) ∈ Ideal.span {z} := by
    by_contra hgI
    have hK : ∀ t, Q.toRingHom (ι t) = 0 → ι t ∈ Ideal.span {z} := by
      intro t htQ
      obtain ⟨u, huS, hu⟩ := exists_eq_z_mul_of_mem_adjoin hC i Q hQi hQ t.2 htQ
      exact Ideal.mem_span_singleton.2 ⟨⟨u, hSR huS⟩, Subtype.ext hu⟩
    have := coeff_mem_of_eval₂_mem ι Q.toRingHom hI hgI hQg hIQ hK P.natDegree P
      (by rw [hPR]; exact Ideal.zero_mem _)
    rw [hPm.coeff_natDegree, map_one] at this
    exact hI.ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 hgI
  have hsinv : s⁻¹ ∈ C.ring := by
    rw [hReq]
    exact inv_mem_localRing ⟨s, hs, 1, Subalgebra.one_mem _, map_one _, (div_one s).symm⟩ hs1
  refine ⟨c * s⁻¹, Subalgebra.mul_mem _ c.2 hsinv, ?_⟩
  rw [div_eq_mul_inv, show g = C.z i * c from congrArg Subtype.val hc, mul_assoc]

end IsRegularLocalChart

end Singularity.Charts
