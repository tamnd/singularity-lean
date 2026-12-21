/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallCriterion
import Singularity.Charts.Proof.DescentChartLift
import Singularity.Charts.Proof.TorusRefine

/-!
# Stable toric refinements from ball bounds on `H(C, a)`

Item: the stable flows at the descent chart (C-S11, step N3a, second part).

Let `C` be a monomial chart of `L`, `a` a Gauss tuple of radius `1` over `L` and `H` a finite set
of isometric automorphisms of `Ω`, closed under inverses, that map a ring `A` of denominators of
`C` into the Henselian chart ring `H(C, a)`. Suppose every ball point of `H(C, a)` with the
coordinates of `C` sees `h(μ)` with the absolute value of `μ`, for each monomial `μ ∈ A`, and
sees `h(m)` with absolute value at most `|μ|` when `m / μ` lies in the ring of `C`. Then one toric
refinement `C'` of `C` makes every `h ∈ H` stable at `C'`.

## Main results

* `Charts.IsMonomialChart.exists_toricRefinement_of_ballBound`: finitely many elements `x` of
  `H(C, a)` with `|π(x)| ≤ |z^β|` at all ball points of `H(C, a)` become multiples of `z^β` in
  `H(C', a)` for one toric refinement `C'`.
* `Charts.IsMonomialChart.exists_toricRefinement_isStableAt`: the stable toric refinement.

## The proofs

* The ball criterion `Charts.IsMonomialChart.exists_toricRefinement_of_ballPoint` runs on the
  chart `Ĉ` of `Charts.IsMonomialChart.exists_chart_of_finset_chartHensel`, whose ball points
  come from those of `H(C, a)`. Its toric refinement descends to `C` by
  `Charts.IsToricRefinement.descend`.
* For a generator `f` of the model of `C` or a coordinate `z_i`, pick a monomial denominator
  `μ = e z^α ∈ A` with `f μ ∈ A`. Then `h(μ) / z^α` has absolute value `1` and lies in
  `H(C', a)`, and so does `h(f μ) / z^α`, so `h(f)` is their quotient. With `z_i μ = e z^{α + e_i}`
  the same quotient gives `h(z_i) / z_i`.
* `Charts.map_mem_of_mem_localRing` carries `h` from the generators to the ring of `C`, and
  `Charts.IsToricRefinement.isStableAt` gives stability.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

/-- **Ball bounds give a toric refinement.** Let `C` be a monomial chart of `L` and `a` a Gauss
tuple of radius `1` over `L`, with `κ` infinite. Let `H` be a finite set of automorphisms of `Ω`
and `W` a finite set of pairs `(y, β)` such that `h(y) ∈ H(C, a)` and `|π(h(y))| ≤ |z^β|` at
every ball point `π` of `H(C, a)` with the coordinates of `C` and bound `0`. Then some toric
refinement `C'` of `C` has `h(y) / z^β ∈ H(C', a)` for all `h ∈ H` and `(y, β) ∈ W`. -/
theorem IsMonomialChart.exists_toricRefinement_of_ballBound [Infinite κ]
    (hC : IsMonomialChart L C) (ha : IsGaussTuple L a fun _ => 1)
    (H : Finset (Ω ≃+* Ω)) (W : Finset (Ω × (Fin C.r → ℤ)))
    (hW : ∀ h ∈ H, ∀ p ∈ W, h p.1 ∈ chartHensel C a)
    (hb : ∀ h ∈ H, ∀ p ∈ W, ∀ π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z 0 π →
      ∀ x : chartHenselSubring C a, (x : Ω) = h p.1 → absVal (π x) ≤ absVal (zMonomial C p.2)) :
    ∃ (z' : Fin C.r → Ω) (w' : Fin C.s → Ω) (M : Matrix (Fin C.r) (Fin C.r) ℕ),
      IsToricRefinement L C z' w' M ∧
        ∀ h ∈ H, ∀ p ∈ W, h p.1 / zMonomial C p.2 ∈ chartHensel (C.refine z' w') a := by
  classical
  obtain ⟨L₁, Ĉ, e, hĈ, he, hs, hH⟩ := hC.exists_chart_of_finset_chartHensel ha
    ((H ×ˢ W).image fun q => q.1 q.2.1) (fun x hx => by
      obtain ⟨⟨h, p⟩, hq, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hh, hp⟩ := Finset.mem_product.1 hq
      exact hW h hh p hp)
  have hzĈ : ∀ i, C.z i ∈ Ĉ.ring := fun i => he i ▸ hĈ.z_mem (e i)
  have hx : ∀ h ∈ H, ∀ p ∈ W, h p.1 ∈ Ĉ.ring := fun h hh p hp =>
    hs _ (Finset.mem_image.2 ⟨(h, p), Finset.mem_product.2 ⟨hh, hp⟩, rfl⟩)
  have hprod : ∀ n : Fin C.r → ℕ, ∏ j, Ĉ.z j ^ n (e.symm j) = ∏ i, C.z i ^ n i := fun n =>
    (Fintype.prod_equiv e (fun i => C.z i ^ n i) (fun j => Ĉ.z j ^ n (e.symm j))
      fun i => by simp [he]).symm
  have hS : ∀ i, C.z i ∈ chartHenselSubring C a := fun i =>
    mem_chartHenselSubring_of_mem_ring (hC.z_mem i)
  let f₂ : (Ω ≃+* Ω) × (Ω × (Fin C.r → ℤ)) → Ω × (Fin Ĉ.r → ℕ) := fun q =>
    (q.1 q.2.1 * ∏ i, C.z i ^ (-q.2.2 i).toNat, fun j => (q.2.2 (e.symm j)).toNat)
  have hs₂ : ∀ p ∈ (H ×ˢ W).image f₂, ∃ hm : p.1 ∈ Ĉ.ring, ∀ π₀ : Ĉ.ring.toSubring →+* Ω,
      IsBallPoint k Ĉ.ring.toSubring Ĉ.z 0 π₀ →
        absVal (π₀ ⟨p.1, hm⟩) ≤ absVal (∏ i, Ĉ.z i ^ p.2 i) := by
    intro p hp
    obtain ⟨⟨h, q⟩, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hh, hq⟩ := Finset.mem_product.1 hq
    refine ⟨mul_mem (hx h hh q hq) (prod_mem fun i _ => pow_mem (hzĈ i) _), fun π₀ hπ₀ => ?_⟩
    obtain ⟨π, hπ, hag⟩ :=
      IsBallPoint.exists_chartHensel_of_eq hĈ.toIsRegularLocalChart hH e he π₀ hπ₀
    rw [← hag]
    have hp2 : ∏ j, Ĉ.z j ^ (q.2 (e.symm j)).toNat = ∏ i, C.z i ^ (q.2 i).toNat :=
      hprod fun i => (q.2 i).toNat
    have hxS : h q.1 ∈ chartHenselSubring C a := hW h hh q hq
    show absVal (π ⟨h q.1 * ∏ i, C.z i ^ (-q.2 i).toNat, _⟩) ≤
      absVal (∏ j, Ĉ.z j ^ (q.2 (e.symm j)).toNat)
    rw [hp2]
    exact hπ.absVal_map_mul_prod_le hS hC.z_ne_zero (h q.1) hxS q.2 (hb h hh q hq π hπ _ rfl) _
  obtain ⟨z'', w'', M, hT, -, h2⟩ :=
    hĈ.exists_toricRefinement_of_ballPoint ∅ (fun w hw => by simp at hw) _ hs₂
  refine ⟨z'' ∘ e, C.w, M.submatrix e e,
    hT.descend hC.toIsRegularLocalChart hĈ.toIsRegularLocalChart e he, fun h hh p hp => ?_⟩
  have hm := ring_refine_le_chartHenselSubring (fun f hf => ring_le_chartHenselSubring_of_eq hH hf)
    e z'' w'' C.w (h2 (f₂ (h, p)) (Finset.mem_image.2 ⟨(h, p), Finset.mem_product.2 ⟨hh, hp⟩, rfl⟩))
  have hp2 : ∏ j, Ĉ.z j ^ (p.2 (e.symm j)).toNat = ∏ i, C.z i ^ (p.2 i).toNat :=
    hprod fun i => (p.2 i).toNat
  have hkey : h p.1 / zMonomial C p.2 =
      (h p.1 * ∏ i, C.z i ^ (-p.2 i).toNat) / ∏ j, Ĉ.z j ^ (p.2 (e.symm j)).toNat := by
    rw [hp2, zMonomial, prod_zpow_eq_div Finset.univ hC.z_ne_zero, div_div_eq_mul_div]
  rw [hkey]
  exact hm

/-- A unit of the ring of a regular local chart has absolute value `1`. -/
theorem IsRegularLocalChart.absVal_eq_one_of_isUnitIn (hC : IsRegularLocalChart L C) {e : Ω}
    (he : IsUnitIn C.ring e) : absVal e = 1 := by
  have h1 := hC.model.absVal_le_one he.1
  have h2 := hC.model.absVal_le_one he.2.2
  have h3 : absVal e * absVal e⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ he.2.1, map_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = absVal e * absVal e⁻¹ := h3.symm
    _ ≤ absVal e * 1 := by gcongr
    _ = absVal e := mul_one _

/-- **Stable toric refinements from ball bounds.** Let `C` be a monomial chart of `L`, `a` a Gauss
tuple of radius `1` over `L`, `κ` infinite, and `A` a `k`-algebra over which `C` has monomial
denominators. Let `H` be a finite set of isometric automorphisms of `Ω`, closed under inverses,
that map `A` and `a` into `H(C, a)`. Suppose that at every ball point `π` of `H(C, a)` with the
coordinates of `C` and bound `0`, `|π(h(μ))| = |μ|` for every monomial `μ ∈ A` of `C`, and
`|π(h(m))| ≤ |μ|` for every such `μ` and `m ∈ A` with `m / μ` in the ring of `C`. Then some toric
refinement of `C` has every `h ∈ H` stable at it. -/
theorem IsMonomialChart.exists_toricRefinement_isStableAt [Infinite κ]
    (hC : IsMonomialChart L C) (ha : IsGaussTuple L a fun _ => 1) {A : Subalgebra k Ω}
    (hden : HasMonomialDenominators C A) (H : Finset (Ω ≃+* Ω)) (hHs : ∀ h ∈ H, h.symm ∈ H)
    (hiso : ∀ h ∈ H, IsIsometric h) (hA : ∀ h ∈ H, ∀ x ∈ A, h x ∈ chartHensel C a)
    (hAa : ∀ h ∈ H, ∀ i, h (a i) ∈ chartHensel C a)
    (hμ : ∀ h ∈ H, ∀ π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z 0 π →
      ∀ μ ∈ A, IsMonomial C μ → ∀ x : chartHenselSubring C a, (x : Ω) = h μ →
        absVal (π x) = absVal μ)
    (hm : ∀ h ∈ H, ∀ π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z 0 π →
      ∀ μ ∈ A, IsMonomial C μ → ∀ m ∈ A, m / μ ∈ C.ring → ∀ x : chartHenselSubring C a,
        (x : Ω) = h m → absVal (π x) ≤ absVal μ) :
    ∃ (z' : Fin C.r → Ω) (w' : Fin C.s → Ω) (M : Matrix (Fin C.r) (Fin C.r) ℕ),
      IsToricRefinement L C z' w' M ∧ ∀ h ∈ H, IsStableAt (C.refine z' w') a h := by
  classical
  have hz := hC.z_ne_zero
  obtain ⟨T, hTm⟩ := hC.model.1
  let F : Finset Ω := T ∪ Finset.univ.image C.z
  have hFR : ∀ f ∈ F, f ∈ C.ring := by
    intro f hf
    rcases Finset.mem_union.1 hf with hf | hf
    · have hfm : f ∈ C.model := by
        rw [← hTm]
        exact Algebra.subset_adjoin hf
      exact mem_localRing_of_mem hfm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
      exact hC.z_mem i
  choose! μ hμA hμM hfμ using hden.2
  choose! u hu α hα using fun ν (h : IsMonomial C ν) =>
    (h : ∃ e, IsUnitIn C.ring e ∧ ∃ m : Fin C.r → ℤ, ν = e * ∏ i, C.z i ^ m i)
  have habs : ∀ ν, IsMonomial C ν → absVal ν = absVal (zMonomial C (α ν)) := fun ν hν => by
    conv_lhs => rw [hα ν hν]
    rw [map_mul, hC.absVal_eq_one_of_isUnitIn (hu ν hν), one_mul]
    rfl
  have hzM : ∀ β, zMonomial C β ≠ 0 := fun β =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i)
  have hμ0 : ∀ f ∈ C.ring, μ f ≠ 0 := fun f hf => (hμM f hf).ne_zero hz
  have hzμ : ∀ i, IsMonomial C (C.z i * μ (C.z i)) := fun i =>
    isMonomial_mul hz (isMonomial_z i) (hμM _ (hC.z_mem i))
  let W : Finset (Ω × (Fin C.r → ℤ)) :=
    F.image (fun f => (μ f, α (μ f))) ∪ F.image (fun f => (f * μ f, α (μ f))) ∪
      Finset.univ.image fun i => (C.z i * μ (C.z i), α (μ (C.z i)) + Pi.single i 1)
  have hWA : ∀ p ∈ W, p.1 ∈ A := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hp
      · exact hμA f (hFR f hf)
      · exact hfμ f (hFR f hf)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact hfμ _ (hC.z_mem i)
  have hb : ∀ h ∈ H, ∀ p ∈ W, ∀ π : chartHenselSubring C a →+* Ω, IsBallPoint k _ C.z 0 π →
      ∀ x : chartHenselSubring C a, (x : Ω) = h p.1 →
        absVal (π x) ≤ absVal (zMonomial C p.2) := by
    intro h hh p hp π hπ x hx
    rcases Finset.mem_union.1 hp with hp | hp
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hp <;>
        dsimp only at hx ⊢
      · rw [hμ h hh π hπ _ (hμA f (hFR f hf)) (hμM f (hFR f hf)) x hx,
          habs _ (hμM f (hFR f hf))]
      · rw [← habs _ (hμM f (hFR f hf))]
        refine hm h hh π hπ _ (hμA f (hFR f hf)) (hμM f (hFR f hf)) _ (hfμ f (hFR f hf)) ?_ x hx
        rw [mul_div_cancel_right₀ _ (hμ0 f (hFR f hf))]
        exact hFR f hf
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      dsimp only at hx ⊢
      rw [hμ h hh π hπ _ (hfμ _ (hC.z_mem i)) (hzμ i) x hx, map_mul,
        habs _ (hμM _ (hC.z_mem i)), zMonomial_add hz, zMonomial_single, map_mul]
      exact le_of_eq (mul_comm _ _)
  obtain ⟨z', w', M, hT, hq⟩ := hC.exists_toricRefinement_of_ballBound ha H W
    (fun h hh p hp => hA h hh _ (hWA p hp)) hb
  have hHc : IsHenselClosed (chartHenselSubring (C.refine z' w') a) :=
    isHenselClosed_hensClosure _
  have hmono := chartHenselSubring_mono (C.ring_subset_refine z' w') a
  -- `h(μ) / z^α` has absolute value `1` and lies in `H(C', a)`
  have hX : ∀ h ∈ H, ∀ ν, IsMonomial C ν → ∀ β, absVal ν = absVal (zMonomial C β) →
      h ν / zMonomial C β ∈ chartHenselSubring (C.refine z' w') a →
        (h ν / zMonomial C β)⁻¹ ∈ chartHenselSubring (C.refine z' w') a := by
    intro h hh ν hν β hβ hmem
    refine hHc.1 _ hmem ?_
    rw [map_div₀, hiso h hh, hβ, div_self ((Valuation.ne_zero_iff _).2 (hzM β))]
  have hmemW : ∀ h ∈ H, ∀ p ∈ W, h p.1 / zMonomial C p.2 ∈ chartHenselSubring (C.refine z' w') a :=
    hq
  have hfF : ∀ h ∈ H, ∀ f ∈ F, h f ∈ chartHenselSubring (C.refine z' w') a := by
    intro h hh f hf
    have hfR := hFR f hf
    have h1 := hmemW h hh _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun f => (μ f, α (μ f))) hf)))
    have h2 := hmemW h hh _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun f => (f * μ f, α (μ f))) hf)))
    have h3 := hX h hh _ (hμM f hfR) _ (habs _ (hμM f hfR)) h1
    have hhμ : h (μ f) ≠ 0 := (map_ne_zero h).2 (hμ0 f hfR)
    have heq : h f = h (f * μ f) / zMonomial C (α (μ f)) *
        (h (μ f) / zMonomial C (α (μ f)))⁻¹ := by
      rw [map_mul, inv_div]
      field_simp [hzM (α (μ f))]
    rw [heq]
    exact mul_mem h2 h3
  have hzq : ∀ h ∈ H, ∀ i, h (C.z i) / C.z i ∈ chartHenselSubring (C.refine z' w') a := by
    intro h hh i
    have hiF : C.z i ∈ F := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hfR := hC.z_mem i
    have h1 := hmemW h hh _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun f => (μ f, α (μ f))) hiF)))
    have h3 := hX h hh _ (hμM _ hfR) _ (habs _ (hμM _ hfR)) h1
    have h4 := hmemW h hh _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun i => (C.z i * μ (C.z i), α (μ (C.z i)) + Pi.single i 1)) (Finset.mem_univ i)))
    have hhμ : h (μ (C.z i)) ≠ 0 := (map_ne_zero h).2 (hμ0 _ hfR)
    have heq : h (C.z i) / C.z i =
        h (C.z i * μ (C.z i)) / zMonomial C (α (μ (C.z i)) + Pi.single i 1) *
          (h (μ (C.z i)) / zMonomial C (α (μ (C.z i))))⁻¹ := by
      rw [map_mul, inv_div, zMonomial_add hz, zMonomial_single]
      field_simp [hzM (α (μ (C.z i))), hz i]
    rw [heq]
    exact mul_mem h4 h3
  have hR : ∀ h ∈ H, ∀ f ∈ (C.ring : Set Ω) ∪ Set.range a,
      h f ∈ chartHensel (C.refine z' w') a := by
    intro h hh f hf
    rcases hf with hf | ⟨i, rfl⟩
    · refine map_mem_of_mem_localRing (hiso h hh) hHc (fun x hx => ?_) hf
      rw [← hTm] at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx => exact hfF h hh x (Finset.mem_union_left _ (Finset.mem_coe.1 hx))
      | algebraMap c => exact hmono (hA h hh _ (A.algebraMap_mem c))
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    · exact hmono (hAa h hh i)
  refine ⟨z', w', M, hT, fun h hh => hT.isStableAt hz (hiso h hh) (hR h hh)
    (hR h.symm (hHs h hh)) (hzq h hh) (hzq h.symm (hHs h hh))⟩

end Singularity.Charts
