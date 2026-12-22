/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.TorusCoefficients
import Singularity.Statements.StableChart

/-!
# Torus fixed at unit radius gives graded values

This file is item (b) of the graded chain hT1 of Statement P on issue #1432. Let `τ` be a torus expansion of a link frame `A` (`LinkFrame.IsTorusExpansion`), so that `θ_i = torusAxis i ∘ τ` is the `i`-th axis of the torus, and let `σ : K → HahnSeries ℝ κ` be a `k`-embedding of the function field. Suppose that `|σ(·)|` is fixed by the torus at unit radius along every axis, on an additive subgroup `R` of `K` that is closed under the coefficients of the `θ_i`: `|σ(coeff_n θ_i(x))| ≤ |σ(x)|` for graded `x ∈ R`. Then `|σ(·)|` is graded on `R`: for `f_ℓ ∈ K_ℓ` with sum in `R`, `|σ(∑ f_ℓ)| = max |σ(f_ℓ)|`.

## The proof

The inequality `≤` is the ultrametric inequality. For `≥`, let `c = |σ(∑ f_ℓ)|` and let `S` be the elements `x` of `R` in the graded part with `|σ(x)| ≤ c`. By the hypothesis, `S` is closed under the coefficients of the axes, and it contains the sum. So it contains every `f_ℓ` by `mem_of_sum_mem`, which isolates the top layer of the weights along one axis by the top binomial coefficient, in every characteristic.

## Main results

* `LinkFrame.IsTorusExpansion.coeff_axis_mem_iSup_weight`: the graded part `⨆ ℓ, K_ℓ` is closed under the coefficients of the axes.
* `LinkFrame.IsTorusExpansion.absVal_sum_eq_sup_of_coeff_axis_le`: torus fixed at unit radius on `R` gives graded values on `R`.
* `LinkFrame.IsTorusExpansion.forall_absVal_sum_eq_sup`: the case `R = K`, the body of `LinkFrame.IsTorusGraded`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry NNReal PowerSeries

universe u

namespace Singularity

open Charts

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

attribute [local instance] LinkFrame.algebraFunctionField

variable {κ : Type u} [Field κ] [Algebra k κ] (σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ)
  {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- The graded part `⨆ ℓ, K_ℓ` is closed under the coefficients of the axes `torusAxis i ∘ τ` of a torus expansion. -/
theorem IsTorusExpansion.coeff_axis_mem_iSup_weight (hτ : A.IsTorusExpansion τ) (i : Fin A.rank)
    {x : A.X.functionField} (hx : x ∈ ⨆ ℓ, A.weight ℓ) (n : ℕ) :
    coeff n ((torusAxis i).comp τ x) ∈ ⨆ ℓ, A.weight ℓ :=
  coeff_mem_of_isGradedBy (W := A.weight) (S := ⨆ ℓ, A.weight ℓ) ((torusAxis i).comp τ) i
    (fun ℓ y (hy : y ∈ A.weight ℓ) => hτ.axis i ℓ y hy)
    (iSup_congr fun ℓ => inf_eq_right.2 (le_iSup A.weight ℓ)).symm hx n

/-- **Torus fixed at unit radius on `R` gives graded values on `R`** (hT1 (b)). Let `R` be closed under the coefficients of the axes of `τ`, and let `|σ(coeff_n θ_i(x))| ≤ |σ(x)|` for every axis `θ_i = torusAxis i ∘ τ`, every `n` and every graded `x ∈ R`. Then for `f_ℓ ∈ K_ℓ`, `ℓ ∈ s`, with sum in `R`, `|σ(∑ f_ℓ)|` is the largest `|σ(f_ℓ)|`. A bound `hfixR` on all of `R` gives `hfix` as `fun i x hx => hfixR i x hx.1`. -/
theorem IsTorusExpansion.absVal_sum_eq_sup_of_coeff_axis_le (hτ : A.IsTorusExpansion τ)
    {R : AddSubgroup A.X.functionField}
    (hR : ∀ i, ∀ x ∈ R, ∀ n, coeff n ((torusAxis i).comp τ x) ∈ R)
    (hfix : ∀ i, ∀ x ∈ R ⊓ ⨆ ℓ, A.weight ℓ, ∀ n,
      absVal (σ (coeff n ((torusAxis i).comp τ x))) ≤ absVal (σ x))
    (s : Finset (Fin A.rank → ℤ)) (f : (Fin A.rank → ℤ) → A.X.functionField)
    (hf : ∀ ℓ ∈ s, f ℓ ∈ A.weight ℓ) (hsum : ∑ ℓ ∈ s, f ℓ ∈ R) :
    absVal (σ (∑ ℓ ∈ s, f ℓ)) = s.sup fun ℓ => absVal (σ (f ℓ)) := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun ℓ hℓ => ?_)
  · rw [map_sum]
    exact Valuation.map_sum_le absVal fun m hm =>
      Finset.le_sup (f := fun ℓ => absVal (σ (f ℓ))) hm
  set c := absVal (σ (∑ ℓ ∈ s, f ℓ))
  let g : (Fin A.rank → ℤ) → A.X.functionField := fun m => if m ∈ s then f m else 0
  have hg : ∀ m, g m ∈ A.weight m := fun m => by
    by_cases hm : m ∈ s
    · simpa only [g, ite_eq_left hm] using hf m hm
    · simp only [g, ite_eq_right hm, zero_mem]
  have hgs : ∑ m ∈ s, g m = ∑ m ∈ s, f m := Finset.sum_congr rfl fun m hm => ite_eq_left hm
  let B := ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).comap σ.toRingHom).leAddSubgroup c
  have hB : ∀ x, x ∈ B ↔ absVal (σ x) ≤ c := fun x => Iff.rfl
  let S : AddSubgroup A.X.functionField := R ⊓ (⨆ ℓ, A.weight ℓ) ⊓ B
  have hS : ∀ i, ∀ x ∈ S, ∀ n, coeff n ((torusAxis i).comp τ x) ∈ S := by
    intro i x hx n
    obtain ⟨hx', hxc⟩ := AddSubgroup.mem_inf.1 hx
    obtain ⟨hxR, hxW⟩ := AddSubgroup.mem_inf.1 hx'
    refine AddSubgroup.mem_inf.2 ⟨AddSubgroup.mem_inf.2
      ⟨hR i x hxR n, hτ.coeff_axis_mem_iSup_weight i hxW n⟩, (hB _).2 ?_⟩
    exact (hfix i x (AddSubgroup.mem_inf.2 ⟨hxR, hxW⟩) n).trans ((hB x).1 hxc)
  have hF : ∑ m ∈ s, g m ∈ S := by
    rw [hgs]
    refine AddSubgroup.mem_inf.2 ⟨AddSubgroup.mem_inf.2 ⟨hsum, AddSubgroup.sum_mem _ fun m hm =>
      AddSubgroup.mem_iSup_of_mem m (hf m hm)⟩, (hB _).2 le_rfl⟩
  have hmem := mem_of_sum_mem (W := A.weight) (fun i => (torusAxis i).comp τ)
    (fun i ℓ y (hy : y ∈ A.weight ℓ) => hτ.axis i ℓ y hy) hS s g hg hF ℓ hℓ
  rw [show g ℓ = f ℓ from ite_eq_left hℓ] at hmem
  exact (hB _).1 (AddSubgroup.mem_inf.1 hmem).2

/-- **Torus fixed at unit radius gives graded values** (hT1 (b)). If `|σ(coeff_n θ_i(x))| ≤ |σ(x)|` for every axis `θ_i = torusAxis i ∘ τ`, every `n` and every graded `x`, then `|σ(·)|` is graded for the torus. The conclusion is the body of `LinkFrame.IsTorusGraded`. -/
theorem IsTorusExpansion.forall_absVal_sum_eq_sup (hτ : A.IsTorusExpansion τ)
    (hfix : ∀ i, ∀ x ∈ ⨆ ℓ, A.weight ℓ, ∀ n : ℕ,
      absVal (σ (coeff n ((torusAxis i).comp τ x))) ≤ absVal (σ x)) :
    ∀ (s : Finset (Fin A.rank → ℤ)) (f : (Fin A.rank → ℤ) → A.X.functionField),
      (∀ ℓ ∈ s, f ℓ ∈ A.weight ℓ) → absVal (σ (∑ ℓ ∈ s, f ℓ)) = s.sup fun ℓ => absVal (σ (f ℓ)) :=
  fun s f hf => hτ.absVal_sum_eq_sup_of_coeff_axis_le σ (R := ⊤)
    (fun _ _ _ _ => AddSubgroup.mem_top _) (fun i x hx n => hfix i x (AddSubgroup.mem_inf.1 hx).2 n)
    s f hf (AddSubgroup.mem_top _)

end LinkFrame

end Singularity
