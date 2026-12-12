/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartExchangeChart
import Singularity.Charts.Proof.StableGenerators

/-!
# Stability at a level coordinate (Lemma TS, pointwise form)

Item SC-S of the plan of Statement C (issue #1435), the pointwise form of Lemma TS of route R1. Let `g` be an isometric automorphism of `Ω` that fixes `k` and every `a_i` and is stable at the chart `C`. Take an element `u` of `Ω`, a level `m ≠ 0` and an `l ∈ H(C, a)`, and extend `C` by the non-monomial coordinate `θ = u / m - l`: the chart `C.exchangeBase θ θ`, with model `A[θ]`. In route R1, `u` is the value `Q(x)` of a key polynomial, `m` is a monomial of the same absolute value and `l` is a residue lift.

* `Charts.map_div_sub_mem_chartHensel_exchangeBase`: if `h` is `g` or `g⁻¹`, so that `h` maps `H(C, a)` into itself, and `h(m) / m` and `(h(u) - u) / m` lie in `H(C, a)`, then `h(θ)` lies in `H(C♯, a)` for `C♯ = C.exchangeBase θ θ`.
* `Charts.isStableAt_exchangeBase_of_div_mem`: if `g(m) / m` and `(g(u) - u) / m` lie in `H(C, a)`, then `g` is stable at `C♯`.
* `Charts.isStableAt_exchangeBase_zMonomial_of_div_mem`: the same for the monomial level `m = z^ν`, where `g(m) / m ∈ H(C, a)` follows from the stability of `g` at `C`.

## The proofs

Write `q = h(m) / m` and `D = (h(u) - u) / m`. Since `h` is isometric, `|q| = 1`, so `q⁻¹ ∈ H(C, a)`, as `H(C, a)` is Hensel closed. Then `h(u) = u + D m` and `h(m) = q m`, so `h(θ) = (θ + l + D) q⁻¹ - h(l)`. Each factor lies in `H(C♯, a)`, since `R ⊆ R♯` and `θ ∈ R♯`. For `g⁻¹`, the hypotheses follow from those for `g`: `g⁻¹(m) / m = g⁻¹(q⁻¹)` and `(g⁻¹(u) - u) / m = -g⁻¹(D) g⁻¹(q⁻¹)`. Stability then follows from `isStableAt_of_generators` with generators `S = A ∪ {θ}`, no Hensel roots, and the monomial coordinates of `C`.

## The choices

The displacement hypothesis asks for membership in `H(C, a)`, not for the bound `|g(u) - u| < |m|`. The two agree only when the local ring of `C[a]` is a discrete valuation ring. For two or more monomial coordinates, a bound on norms does not give membership, so the terminal segment of Lemma TS needs the displacements to be divisible by the level monomials. This file supplies the step from that divisibility to stability, for every key polynomial degree.
-/

universe u

namespace Singularity

namespace Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {C : Chart k κ} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- `H(C, a) ⊆ H(C.exchangeBase ϖ Y, a)`. -/
theorem chartHensel_subset_exchangeBase (ϖ Y : HahnSeries ℝ κ) :
    chartHensel C a ⊆ chartHensel (C.exchangeBase ϖ Y) a :=
  hensClosure_mono (Subring.closure_mono (Set.union_subset_union_left _
    (Chart.ring_le_exchangeBase (C := C) (ϖ := ϖ) (Y := Y))))

/-- `ϖ ∈ H(C.exchangeBase ϖ Y, a)`. -/
theorem mem_chartHensel_exchangeBase (ϖ Y : HahnSeries ℝ κ) :
    ϖ ∈ chartHensel (C.exchangeBase ϖ Y) a :=
  le_hensClosure _ (Subring.subset_closure (Or.inl (mem_localRing_of_mem
    (Chart.mem_exchangeBase_model (C := C) (ϖ := ϖ) (Y := Y)))))

/-- **The level coordinate under one automorphism.** Let `h` be an isometric automorphism of `Ω` that maps `H(C, a)` into itself, `m ≠ 0`, `l ∈ H(C, a)`, and suppose that `h(m) / m` and `(h(u) - u) / m` lie in `H(C, a)`. Then `h(θ) ∈ H(C♯, a)` for `θ = u / m - l` and `C♯ = C.exchangeBase θ θ`: with `q = h(m) / m` and `D = (h(u) - u) / m`, `h(θ) = (θ + l + D) q⁻¹ - h(l)`. -/
theorem map_div_sub_mem_chartHensel_exchangeBase {h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hh : IsIsometric h) (hH : ∀ x ∈ chartHensel C a, h x ∈ chartHensel C a)
    {u m l : HahnSeries ℝ κ} (hm : m ≠ 0) (hl : l ∈ chartHensel C a)
    (hhm : h m / m ∈ chartHensel C a) (hD : (h u - u) / m ∈ chartHensel C a) :
    h (u / m - l) ∈ chartHensel (C.exchangeBase (u / m - l) (u / m - l)) a := by
  set θ := u / m - l
  set H' := hensClosure (Subring.closure
    (((C.exchangeBase θ θ).ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  change h θ ∈ H'
  have hsub : ∀ x ∈ chartHensel C a, x ∈ H' := fun x hx =>
    chartHensel_subset_exchangeBase (C := C) (a := a) θ θ hx
  have hHc : IsHenselClosed H' := isHenselClosed_hensClosure _
  have hq1 : absVal (h m / m) = 1 := absVal_map_div_self hh hm
  have hq0 : h m / m ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hq1]; exact one_ne_zero)
  have hqi : (h m / m)⁻¹ ∈ H' := hHc.1 _ (hsub _ hhm) hq1
  have hθ : θ ∈ H' := mem_chartHensel_exchangeBase (C := C) (a := a) θ θ
  have hhm0 : h m ≠ 0 := (map_ne_zero h).2 hm
  have heq : h θ = (θ + l + (h u - u) / m) * (h m / m)⁻¹ - h l := by
    simp only [θ, map_sub, map_div₀]
    field_simp
    ring
  rw [heq]
  exact H'.sub_mem (H'.mul_mem (H'.add_mem (H'.add_mem hθ (hsub _ hl)) (hsub _ hD)) hqi)
    (hsub _ (hH _ hl))

/-- **Lemma TS, pointwise form.** Let `g` be an isometric automorphism of `Ω` that fixes `k` and every `a_i` and is stable at `C`. Let `m ≠ 0`, `l ∈ H(C, a)`, and suppose that `g(m) / m` and the displacement `(g(u) - u) / m` lie in `H(C, a)`. Then `g` is stable at the chart `C.exchangeBase θ θ` that adds the non-monomial coordinate `θ = u / m - l` to `C`. -/
theorem isStableAt_exchangeBase_of_div_mem {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (hk : FixesGround k g) (ha : ∀ i, g (a i) = a i)
    (hC : IsStableAt C a g) {u m l : HahnSeries ℝ κ} (hm : m ≠ 0) (hl : l ∈ chartHensel C a)
    (hgm : g m / m ∈ chartHensel C a) (hD : (g u - u) / m ∈ chartHensel C a) :
    IsStableAt (C.exchangeBase (u / m - l) (u / m - l)) a g := by
  set θ := u / m - l
  set H := hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a))
  have hHc : IsHenselClosed H := isHenselClosed_hensClosure _
  have hsub : ∀ x ∈ chartHensel C a, x ∈ chartHensel (C.exchangeBase θ θ) a := fun x hx =>
    chartHensel_subset_exchangeBase (C := C) (a := a) θ θ hx
  have hs := hC.symm hg
  have hgH : ∀ x ∈ chartHensel C a, g x ∈ chartHensel C a := fun x hx => by
    rw [← hC.1]
    exact Set.mem_image_of_mem _ hx
  have hsH : ∀ x ∈ chartHensel C a, g.symm x ∈ chartHensel C a := fun x hx => by
    rw [← hs.1]
    exact Set.mem_image_of_mem _ hx
  have hq1 : absVal (g m / m) = 1 := absVal_map_div_self hg hm
  have hqi : (g m / m)⁻¹ ∈ H := hHc.1 _ hgm hq1
  have hsm : g.symm m / m = g.symm (g m / m)⁻¹ := by
    rw [map_inv₀, map_div₀, RingEquiv.symm_apply_apply, inv_div]
  have hsD : (g.symm u - u) / m = -(g.symm ((g u - u) / m) * g.symm (g m / m)⁻¹) := by
    have hm' : g.symm m ≠ 0 := (map_ne_zero g.symm).2 hm
    simp only [map_inv₀, map_div₀, map_sub, RingEquiv.symm_apply_apply]
    field_simp
    ring
  have hθs : g.symm θ ∈ chartHensel (C.exchangeBase θ θ) a :=
    map_div_sub_mem_chartHensel_exchangeBase hg.symm hsH hm hl
      (by rw [hsm]; exact hsH _ hqi)
      (by rw [hsD]; exact H.neg_mem (H.mul_mem (hsH _ hD) (hsH _ hqi)))
  have hθg : g θ ∈ chartHensel (C.exchangeBase θ θ) a :=
    map_div_sub_mem_chartHensel_exchangeBase hg hgH hm hl hgm hD
  have hRH : ∀ x ∈ C.model, x ∈ chartHensel C a := fun x hx =>
    le_hensClosure _ (Subring.subset_closure (Or.inl (mem_localRing_of_mem hx)))
  refine isStableAt_of_generators (C := C.exchangeBase θ θ) (S := (C.model : Set _) ∪ {θ})
    (Θ := ∅) hg ha (by rw [Set.union_empty]; rfl) hk ?_ (fun _ h => h.elim) (fun _ h => h.elim)
    fun j => hsub _ (hC.2 j)
  rintro s (hs' | hs')
  · exact ⟨hsub _ (hgH _ (hRH s hs')), hsub _ (hsH _ (hRH s hs'))⟩
  · rw [Set.mem_singleton_iff.1 hs']
    exact ⟨hθg, hθs⟩

/-- **Lemma TS, pointwise form, at a monomial level.** If `g` is as in `isStableAt_exchangeBase_of_div_mem`, the monomial coordinates of `C` are nonzero, `l ∈ H(C, a)`, and the displacement `(g(u) - u) / z^ν` lies in `H(C, a)`, then `g` is stable at the chart that adds `θ = u / z^ν - l` to `C`. The quotient `g(z^ν) / z^ν` lies in `H(C, a)` by the stability of `g` at `C`. -/
theorem isStableAt_exchangeBase_zMonomial_of_div_mem {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hg : IsIsometric g) (hk : FixesGround k g) (ha : ∀ i, g (a i) = a i)
    (hC : IsStableAt C a g) (hz : ∀ i, C.z i ≠ 0) {u l : HahnSeries ℝ κ}
    (ν : Fin C.r → ℤ) (hl : l ∈ chartHensel C a)
    (hD : (g u - u) / zMonomial C ν ∈ chartHensel C a) :
    IsStableAt (C.exchangeBase (u / zMonomial C ν - l) (u / zMonomial C ν - l)) a g :=
  isStableAt_exchangeBase_of_div_mem hg hk ha hC (zMonomial_ne_zero hz ν) hl
    (map_div_mem_of_prod_zpow (isHenselClosed_hensClosure _) hg hz hC.2 ν) hD

end Charts

end Singularity
