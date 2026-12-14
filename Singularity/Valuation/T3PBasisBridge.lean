/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalComplete
import Singularity.Algebra.PBasisSeparable

/-!
# The two forms of a finite `p`-basis

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes the `p`-basis part of gap G5 of the design note D12-assembly-plan.md.

The project has two forms of a finite `p`-basis. `Singularity.Algebra.IsPBasis k p B` is a finite set `B` whose `p`-monomials form a basis of `K` over `k K^p` (Volume 1, Definition 6.2.1). The minor derivation (box D3) and the adapted chart (box D7) use it. `Singularity.T3RationalComplete.IsPBasisFamily p ζ` is a family `ζ : ι → K` whose `p`-monomials form a basis of `K` over `K^p` (Volume 9, (R2) and Lemma 7.4.4). The rational complete fields and the polynomial line (link L1 of the note A11) use it. This file proves that the two forms agree for an injective family when `k` is perfect.

## Main results

* `mem_pSubring_iff`: if `k` is perfect, then `k K^p` and `K^p` have the same elements.
* `linearIndependent_pSubring_iff`, `mem_span_pSubring_iff`: linear independence and spans over `k K^p` and over `K^p` agree.
* `pmon_eq_pMonomial`: the `p`-monomials of `ζ` are the `p`-monomials of the set `ζ(ι)`.
* `isPBasis_image_iff`: `IsPBasis k p (ζ(ι))` if and only if `IsPBasisFamily p ζ`.
* `isPIndependent_image_iff`: `ζ(ι)` is `p`-independent if and only if the `p`-monomials of `ζ` are linearly independent over `K^p`.
* `linearIndependent_pmon_comp`: a subfamily of a `p`-independent family is `p`-independent.
* `isPIndependent_image_comp`: a subfamily of a `p`-basis in the form `IsPBasisFamily` is `p`-independent in the form of box D3.

## The proof

For `k` perfect, `k K^p` is the image of the Frobenius of `K` (`Singularity.Algebra.pSubring_eq_frobenius_range`), and so is `K^p` (`T3StepCriterion.exists_pow_eq_of_mem_pthPowers`). So the two rings of scalars have the same elements, and the scalar products agree. The map `i ↦ ζ i` is a bijection from `ι` onto `ζ(ι)`, and it maps the exponents `β : ι → Fin p` onto the exponents `ζ(ι) → Fin p` and the monomial of `β` onto the monomial of its image (`Fintype.prod_equiv`). For a subfamily `ζ ∘ f`, the monomial of `β` is the monomial of `ζ` with the exponents `β` on the image of `f` and `0` elsewhere (`Function.extend`).

## The scope

* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 1, Section 6.2: Definition 6.2.1 and Lemma 6.2.2.
* The handbook, Volume 9, (R2) of Chapter 6 and Lemma 7.4.4 of Chapter 7.
* The research notes on Target T3: A11 (links L1 and L2) and D12-assembly-plan.md (gap G5).
-/

namespace Singularity

namespace T3PBasisBridge

open Finset Module Function Singularity.Algebra Singularity.T3RationalComplete

section Image

variable {K ι : Type*} [Fintype ι] [DecidableEq K] {ζ : ι → K}

/-- The bijection `ι → ζ(ι)` of an injective family. -/
noncomputable def imageEquiv (hζ : Injective ζ) : ι ≃ (univ.image ζ : Finset K) :=
  Equiv.ofBijective (fun i => ⟨ζ i, mem_image_of_mem ζ (mem_univ i)⟩)
    ⟨fun _ _ h => hζ (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact ⟨i, rfl⟩⟩

theorem imageEquiv_apply (hζ : Injective ζ) (i : ι) : (imageEquiv hζ i : K) = ζ i :=
  rfl

end Image

section Transfer

variable {K : Type*} [Field K] {S : Subring K} {T : Subfield K}

/-- Linear independence over a subring and over a subfield with the same elements agree. -/
theorem linearIndependent_iff_of_mem_iff (h : ∀ x, x ∈ S ↔ x ∈ T) {α : Type*} (v : α → K) :
    LinearIndependent S v ↔ LinearIndependent T v := by
  rw [linearIndependent_iff', linearIndependent_iff']
  constructor
  · intro H s g hg i hi
    have h0 := H s (fun j => ⟨g j, (h _).2 (g j).2⟩)
      (by simpa only [Subring.smul_def, Subfield.smul_def] using hg) i hi
    exact Subtype.ext (by simpa using congrArg Subtype.val h0)
  · intro H s g hg i hi
    have h0 := H s (fun j => ⟨g j, (h _).1 (g j).2⟩)
      (by simpa only [Subring.smul_def, Subfield.smul_def] using hg) i hi
    exact Subtype.ext (by simpa using congrArg Subtype.val h0)

/-- Spans over a subring and over a subfield with the same elements agree. -/
theorem mem_span_iff_of_mem_iff (h : ∀ x, x ∈ S ↔ x ∈ T) {α : Type*} [Fintype α] (v : α → K)
    (g : K) : g ∈ Submodule.span S (Set.range v) ↔ g ∈ Submodule.span T (Set.range v) := by
  rw [Submodule.mem_span_range_iff_exists_fun, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun i => ⟨c i, (h _).1 (c i).2⟩, by
      simpa only [Subring.smul_def, Subfield.smul_def] using hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => ⟨c i, (h _).2 (c i).2⟩, by
      simpa only [Subring.smul_def, Subfield.smul_def] using hc⟩

end Transfer

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  [PerfectRing k p] [CharP K p]

variable (k) in
/-- **`k K^p = K^p` for `k` perfect.** -/
theorem mem_pSubring_iff {x : K} : x ∈ pSubring (K := K) k p ↔ x ∈ pthPowers K p := by
  rw [pSubring_eq_frobenius_range (k := k)]
  constructor
  · rintro ⟨a, rfl⟩
    rw [frobenius_def]
    exact pow_mem_pthPowers p a
  · intro hx
    obtain ⟨b, rfl⟩ := T3StepCriterion.exists_pow_eq_of_mem_pthPowers hx
    exact ⟨b, by rw [frobenius_def]⟩

variable (k) in
/-- Linear independence over `k K^p` and over `K^p` agree. -/
theorem linearIndependent_pSubring_iff {α : Type*} (v : α → K) :
    LinearIndependent (pSubring (K := K) k p) v ↔ LinearIndependent (pthPowers K p) v :=
  linearIndependent_iff_of_mem_iff (fun _ => mem_pSubring_iff k) v

variable (k) in
/-- Spans over `k K^p` and over `K^p` agree. -/
theorem mem_span_pSubring_iff {α : Type*} [Fintype α] (v : α → K) (g : K) :
    g ∈ Submodule.span (pSubring (K := K) k p) (Set.range v) ↔
      g ∈ Submodule.span (pthPowers K p) (Set.range v) :=
  mem_span_iff_of_mem_iff (fun _ => mem_pSubring_iff k) v g

section Reindex

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq K] {ζ : ι → K}

/-- The bijection of the exponents. -/
noncomputable def expEquiv (hζ : Injective ζ) :
    (ι → Fin p) ≃ (↥(univ.image ζ) → Fin p) :=
  (imageEquiv hζ).arrowCongr (Equiv.refl _)

omit [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [DecidableEq ι] in
/-- The `p`-monomials of `ζ` are the `p`-monomials of the set `ζ(ι)`. -/
theorem pmon_eq_pMonomial (hζ : Injective ζ) (β : ι → Fin p) :
    pmon p ζ β = pMonomial (univ.image ζ) (expEquiv hζ β) := by
  rw [pmon, mon, pMonomial]
  refine Fintype.prod_equiv (imageEquiv hζ) _ _ fun i => ?_
  simp only [pexp, expEquiv, Equiv.arrowCongr_apply, Equiv.refl_apply, comp_apply,
    Equiv.symm_apply_apply, imageEquiv_apply]

omit [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [DecidableEq ι] in
theorem pmon_eq_comp (hζ : Injective ζ) :
    pmon p ζ = pMonomial (p := p) (univ.image ζ) ∘ expEquiv hζ :=
  funext (pmon_eq_pMonomial hζ)

omit [hp : Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p] [DecidableEq ι] in
theorem range_pmon (hζ : Injective ζ) :
    Set.range (pmon p ζ) = Set.range (pMonomial (p := p) (univ.image ζ)) := by
  rw [pmon_eq_comp hζ, Set.range_comp, (expEquiv hζ).range_eq_univ, Set.image_univ]

omit [DecidableEq ι] in
/-- **The `p`-independence in the two forms.** -/
theorem isPIndependent_image_iff (hζ : Injective ζ) :
    IsPIndependent k p (univ.image ζ) ↔ LinearIndependent (pthPowers K p) (pmon p ζ) := by
  rw [IsPIndependent, linearIndependent_pSubring_iff k, pmon_eq_comp hζ, linearIndependent_equiv]

omit [DecidableEq ι] in
/-- **The two forms of a finite `p`-basis agree.** For `k` perfect and `ζ` injective, the set `ζ(ι)` is a `p`-basis of `K` over `k` (Volume 1, Definition 6.2.1) if and only if `ζ` is a `p`-basis in the form of Volume 9, (R2). -/
theorem isPBasis_image_iff (hζ : Injective ζ) :
    IsPBasis k p (univ.image ζ) ↔ IsPBasisFamily p ζ := by
  refine and_congr ((isPIndependent_image_iff hζ)) ?_
  rw [range_pmon hζ]
  constructor
  · intro h g
    exact (mem_span_pSubring_iff k _ g).1 (h Submodule.mem_top)
  · intro h g _
    exact (mem_span_pSubring_iff k _ g).2 (h g)

end Reindex

section Sub

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [CharP k p] [PerfectRing k p] [CharP K p] in
/-- The `p`-monomial of a subfamily `ζ ∘ f` is a `p`-monomial of `ζ`, with the exponent `0` outside the image of `f`. -/
theorem pmon_comp {ζ : ι → K} {f : κ → ι} (hf : Injective f) (β : κ → Fin p) :
    pmon p (ζ ∘ f) β = pmon p ζ (extend f β 0) := by
  classical
  rw [pmon, mon, pmon, mon]
  have hsub : ∏ i ∈ univ.image f, ζ i ^ pexp (extend f β 0) i =
      ∏ i, ζ i ^ pexp (extend f β 0) i := by
    refine prod_subset (subset_univ _) fun i _ hi => ?_
    have hni : ¬ ∃ j, f j = i := fun ⟨j, hj⟩ => hi (hj ▸ mem_image_of_mem f (mem_univ j))
    rw [pexp, extend_apply' _ _ _ hni, Pi.zero_apply, Fin.val_zero, pow_zero]
  rw [← hsub, prod_image fun a _ b _ h => hf h]
  refine prod_congr rfl fun j _ => ?_
  rw [pexp, pexp, hf.extend_apply, comp_apply]

omit [CharP k p] [PerfectRing k p] [CharP K p] in
/-- **A subfamily of a `p`-independent family is `p`-independent.** -/
theorem linearIndependent_pmon_comp {ζ : ι → K}
    (h : LinearIndependent (pthPowers K p) (pmon p ζ)) {f : κ → ι} (hf : Injective f) :
    LinearIndependent (pthPowers K p) (pmon p (ζ ∘ f)) := by
  have hinj : Injective fun β : κ → Fin p => extend f β 0 := fun β γ hβγ => funext fun j => by
    have := congrFun hβγ (f j)
    dsimp only at this
    rwa [hf.extend_apply, hf.extend_apply] at this
  have heq : pmon p (ζ ∘ f) = pmon p ζ ∘ fun β => extend f β 0 := funext (pmon_comp hf)
  rw [heq]
  exact h.comp _ hinj

/-- **A subfamily of a `p`-basis is `p`-independent in the form of box D3.** If `ζ` is a `p`-basis in the form `IsPBasisFamily` and `ζ ∘ f` is injective, then the set `(ζ ∘ f)(κ)` is `p`-independent over `k`. -/
theorem isPIndependent_image_comp [DecidableEq K] {ζ : ι → K} (h : IsPBasisFamily p ζ)
    {f : κ → ι} (hf : Injective f) (hζf : Injective (ζ ∘ f)) :
    IsPIndependent k p (univ.image (ζ ∘ f)) :=
  (isPIndependent_image_iff hζf).2 (linearIndependent_pmon_comp h.1 hf)

end Sub

end T3PBasisBridge

end Singularity
