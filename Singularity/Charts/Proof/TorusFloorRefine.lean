/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TorusFloor

/-!
# The refinement that puts `x / v` in the ring

This file is part of item SC15 of the proof of Statement C (Chapter 21 of Volume 10), the refinement step of comment 7632346883 §2 of issue #1435. The floor lemma `Charts.hasTwistBL_of_floor` gives (BL) relative to every subring that contains the chart ring and `x / v`. Here one toric refinement of the exchanged chart `C♭` of Lemma V puts `x / v` in the ring, and the torus twist of `x` is then stable at the refined chart.

The floor `|x / v| ≤ 1` (the inequality `c ≤ c_v` of the comment) is a hypothesis here and is not proved.

* `Charts.IsToricRefinement.mono`: a toric refinement relative to `L` is one relative to every `F ⊇ L`.
* The refinement (`Charts.IsExchangeData.exists_toricRefine_div_mem`). Let `C` be a monomial chart of `L`, let `C♭` be the exchanged chart for exchange data at `x`, let `Ψ` be a finite set of monomials of `C♭`, and let `v` be a monomial of `C` with `|x / v| ≤ 1`. There is a toric refinement `C₁ = toricChart C♭ b` that is a monomial chart of `L(x)`, with `R ⊆ R♭ ⊆ R₁` and `x / v ∈ R₁`, that makes every `ψ ∈ Ψ` adapted, and that keeps monomial denominators, stability of every isometric automorphism, and the integrality clause (3b) for every translation on a field `F ⊇ L(x)`.
* (BL) at a larger chart (`Charts.hasTwistBL_chartHensel_of_floor`). If `R ⊆ R₁` and `x / v ∈ R₁`, the floor lemma gives (BL) for `C` relative to `H(C₁, a)`.
* The torus twist (`Charts.IsExchangeData.isStableAt_toricChart_of_floor`). With (BL) relative to `H(C₁, a)` for `C₁ = toricChart C♭ b`, the torus twist `g` with `g(x) = x (1 + a_l)` is stable at `C₁` (`Charts.isStableAt_toricChart_exchangeChart_of_torus`).

## The proofs

`x` is a monomial of `C♭` (`Charts.IsExchangeData.isMonomial_u`), and so is `v`, since every monomial of `C` is one of `C♭` (`Charts.IsExchangeData.isMonomial_of_isMonomial`). So `x / v = x v⁻¹` is a monomial of `C♭`. Proposition 13.2.2(b) (`Monomialization.exists_toricRefinement`) for `Ψ ∪ {x / v}` makes `x / v` adapted, and an adapted monomial of value at most `1` lies in the ring. The chart is a toric refinement (`Charts.isToricRefinement_toricChart`), so stability passes by Lemma 20.3.3(d) (`Charts.IsStableAt.toricRefinement`) and (3b) by Lemma 21.1.8(c) (`Charts.IsToricRefinement.rescaled_mem_ring`).

## The choices

* The chart that is refined is `C♭`, not the chart `C` of the solution, because (ii-d′) asks for (BL) relative to `H(C₁, a)` with `C₁` a toric refinement of `C♭`. No normality argument is needed: `x` itself, not only a power of it, is a monomial of `C♭`.
* The field `F` of the translation `τ` contains `L(x)`. The solution forms of the floor lemma take `F` to be the field of the solution, which cannot contain `x` when `x` is transcendental over it. Matching `τ` on the field of the solution with the translation `α″` belongs to building `X′` and is not done here.
-/

universe u

namespace Singularity.Charts

open scoped Classical

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A toric refinement relative to `L` is a toric refinement relative to every `F ⊇ L`: only the membership `z'_j ∈ L` depends on the field. -/
theorem IsToricRefinement.mono {L F : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    {z' : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}
    {M : Matrix (Fin C.r) (Fin C.r) ℕ} (hT : IsToricRefinement L C z' w' M) (hLF : L ≤ F) :
    IsToricRefinement F C z' w' M where
  mem j := hLF (hT.mem j)
  absVal_lt_one := hT.absVal_lt_one
  isUnit_det := hT.isUnit_det
  z_eq := hT.z_eq
  w_mem := hT.w_mem
  residue_algebraicIndependent := hT.residue_algebraicIndependent
  residue_isSeparable := hT.residue_isSeparable

section Floor

variable {L F : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {τ : F →+* PowerSeries F}
  {M : Subalgebra k (HahnSeries ℝ κ)} {x v : HahnSeries ℝ κ}

/-- (BL) at a larger chart: if the ring of `C₁` contains the ring of `C` and `x / v`, the floor lemma gives (BL) for `C` relative to `H(C₁, a)`, for every subring `A`. -/
theorem hasTwistBL_chartHensel_of_floor (hC : IsRegularLocalChart L C) (hLF : L ≤ F)
    (hMF : ∀ y ∈ M, y ∈ F) (hxF : x ∈ F)
    (hτ0 : ∀ f : F, PowerSeries.constantCoeff (τ f) = f)
    (hτM : ∀ y (hy : y ∈ M), τ ⟨y, hMF y hy⟩ = PowerSeries.C ⟨y, hMF y hy⟩)
    (hτx : τ ⟨x, hxF⟩ = PowerSeries.C ⟨x, hxF⟩ + PowerSeries.X)
    (hv : v ≠ 0) (hvF : v ∈ F)
    (hint : ∀ f ∈ C.ring, ∀ e, v ^ e * seriesCoeff F τ e f ∈ C.ring)
    (hint_z : ∀ i e, v ^ e * seriesCoeff F τ e (C.z i) / C.z i ∈ C.ring)
    {C₁ : Chart k κ} (hR : C.ring ≤ C₁.ring) (hxv : x / v ∈ C₁.ring)
    (A : Subring (HahnSeries ℝ κ)) {N₀ : ℕ} (a : Fin N₀ → HahnSeries ℝ κ) :
    HasTwistBL C A M (fun _ : Unit => x) (chartHenselSubring C₁ a) := by
  have hT : ∀ y ∈ C₁.ring, y ∈ chartHenselSubring C₁ a := fun y hy =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hy))
  have hRF : ∀ f ∈ C.ring, f ∈ F := fun f hf => hLF (hC.model.localRing_subset hf)
  exact hasTwistBL_of_floor hC.z_ne_zero (fun i => hRF _ (hC.z_mem i)) hRF hMF hxF hτ0 hτM hτx
    hv hvF hint hint_z (fun f hf => hT f (hR hf)) (hT _ hxv)

end Floor

namespace IsExchangeData

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {x : HahnSeries ℝ κ} {N : ℕ}
  {ν : Fin C.r → ℤ} {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C.r → HahnSeries ℝ κ}
  {w' : Fin C.s → HahnSeries ℝ κ}

/-- **The refinement that puts `x / v` in the ring** (item SC15, comment 7632346883 §2). Let `C` be a monomial chart of `L`, `C♭` the exchanged chart for exchange data at `x`, `Ψ` a finite set of monomials of `C♭`, and `v` a monomial of `C` with `|x / v| ≤ 1`. There is a toric refinement `C₁ = toricChart C♭ b` of `C♭` such that:

* `C₁` is a monomial chart of `L(x)` and `R♭ ⊆ R₁`, so `R ⊆ R₁`;
* `x / v ∈ R₁`, and every `ψ ∈ Ψ` is an adapted monomial of `C₁`;
* `C₁` has monomial denominators over every subring over which `C♭` has them;
* every isometric automorphism stable at `C♭` is stable at `C₁`;
* the integrality clause (3b) at `C♭` for a translation `α` on a field `F ⊇ L(x)`, rescaled by `w`, holds at `C₁`.

The floor `|x / v| ≤ 1` is a hypothesis. -/
theorem exists_toricRefine_div_mem (hC : IsMonomialChart L C)
    (hX : IsExchangeData L C x N ν h ζ w') (Ψ : Finset (HahnSeries ℝ κ))
    (hΨ : ∀ ψ ∈ Ψ, IsMonomial (exchangeChart C x N ν h ζ w') ψ) {v : HahnSeries ℝ κ}
    (hv : IsMonomial C v) (hxv : absVal (x / v) ≤ 1) :
    ∃ b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ),
      IsMonomialChart (adjoinTuple L ![x]) (toricChart (exchangeChart C x N ν h ζ w') b) ∧
      (exchangeChart C x N ν h ζ w').ring ≤ (toricChart (exchangeChart C x N ν h ζ w') b).ring ∧
      C.ring ≤ (toricChart (exchangeChart C x N ν h ζ w') b).ring ∧
      x / v ∈ (toricChart (exchangeChart C x N ν h ζ w') b).ring ∧
      (∀ ψ ∈ Ψ, IsAdapted (toricChart (exchangeChart C x N ν h ζ w') b) ψ) ∧
      (∀ A : Subring (HahnSeries ℝ κ), HasMonomialDenominators (exchangeChart C x N ν h ζ w') A →
        HasMonomialDenominators (toricChart (exchangeChart C x N ν h ζ w') b) A) ∧
      (∀ {N₀ : ℕ} (a : Fin N₀ → HahnSeries ℝ κ) (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
        IsIsometric g → IsStableAt (exchangeChart C x N ν h ζ w') a g →
          IsStableAt (toricChart (exchangeChart C x N ν h ζ w') b) a g) ∧
      ∀ (F : IntermediateField k (HahnSeries ℝ κ)), adjoinTuple L ![x] ≤ F →
        ∀ (α : F →+* PowerSeries F) (w : F), (∀ f, PowerSeries.constantCoeff (α f) = f) →
        (∀ c : k, α (algebraMap k F c) = PowerSeries.C (algebraMap k F c)) →
        (∀ f ∈ (exchangeChart C x N ν h ζ w').ring, ∀ e,
          (w : HahnSeries ℝ κ) ^ e * seriesCoeff F α e f ∈ (exchangeChart C x N ν h ζ w').ring) →
        (∀ i e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff F α e ((exchangeChart C x N ν h ζ w').z i) /
          (exchangeChart C x N ν h ζ w').z i ∈ (exchangeChart C x N ν h ζ w').ring) →
        (∀ f ∈ (toricChart (exchangeChart C x N ν h ζ w') b).ring, ∀ e,
          (w : HahnSeries ℝ κ) ^ e * seriesCoeff F α e f ∈
            (toricChart (exchangeChart C x N ν h ζ w') b).ring) ∧
        ∀ j e, (w : HahnSeries ℝ κ) ^ e *
          seriesCoeff F α e ((toricChart (exchangeChart C x N ν h ζ w') b).z j) /
            (toricChart (exchangeChart C x N ν h ζ w') b).z j ∈
              (toricChart (exchangeChart C x N ν h ζ w') b).ring := by
  have hM := hX.isMonomialChart hC
  have hz0 : ∀ j, (exchangeChart C x N ν h ζ w').z j ≠ 0 := hX.ζ_ne_zero
  have hdiv : IsMonomial (exchangeChart C x N ν h ζ w') (x / v) := by
    rw [div_eq_mul_inv]
    exact isMonomial_mul hz0 hX.isMonomial_u (isMonomial_inv (hX.isMonomial_of_isMonomial hv))
  obtain ⟨b, hT, hle, hx, hα, -, hmd, had, -⟩ :=
    exists_toricRefinement hM (insert (x / v) Ψ) fun ψ hψ => by
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact hdiv
      · exact hΨ ψ hψ
  have hTR := isToricRefinement_toricChart b hT hx hα
  have hCR : C.ring ≤ (exchangeChart C x N ν h ζ w').ring :=
    ring_le_exchangeChart (C := C) (u := x) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w')
  refine ⟨b, hT, hle, hCR.trans hle, (had _ (Finset.mem_insert_self _ _)).2.1 hxv,
    fun ψ hψ => had ψ (Finset.mem_insert_of_mem hψ), hmd,
    fun a g hg hst => hst.toricRefinement hTR hz0 hg, ?_⟩
  intro F hF α w hα0 hk hR hRz
  exact (hTR.mono hF).rescaled_mem_ring hα0 hk (fun y hy => hF (hM.model.2.1 hy)) hz0 hR hRz

/-- **The torus twist after the refinement** (item SC15, comment 7632346883 §2). Let `C` be a monomial chart of `L` with monomial denominators over `A`, every element of `A` of the form `c(x)` with `c` over `M`, and exchange data at `x`. Let `τ : F → F⟦X⟧` on a field `F ⊇ L` fix `M`, send `x` to `x + X` and be integral on `C` after rescaling by `v` (the hypotheses of `Charts.hasTwistBL_of_floor`). If `x / v` lies in the ring of a toric refinement `C₁ = toricChart C♭ b` of the exchanged chart, as `exists_toricRefine_div_mem` provides, then every torus twist `g` of `x` with `g(x) = x (1 + a_l)` that fixes `M` and `a` is stable at `C₁`. -/
theorem isStableAt_toricChart_of_floor (hC : IsMonomialChart L C)
    (hX : IsExchangeData L C x N ν h ζ w') (b : Module.Basis (Fin C.r) ℤ (Fin C.r → ℤ))
    {A : Subring (HahnSeries ℝ κ)} (hden : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ)))
    {M : Subalgebra k (HahnSeries ℝ κ)}
    (hrep : ∀ y ∈ A, ∃ c : MvPolynomial Unit (HahnSeries ℝ κ), (∀ n, c.coeff n ∈ M) ∧
      MvPolynomial.eval (fun _ : Unit => x) c = y)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hLF : L ≤ F) {τ : F →+* PowerSeries F}
    (hMF : ∀ y ∈ M, y ∈ F) (hxF : x ∈ F)
    (hτ0 : ∀ f : F, PowerSeries.constantCoeff (τ f) = f)
    (hτM : ∀ y (hy : y ∈ M), τ ⟨y, hMF y hy⟩ = PowerSeries.C ⟨y, hMF y hy⟩)
    (hτx : τ ⟨x, hxF⟩ = PowerSeries.C ⟨x, hxF⟩ + PowerSeries.X)
    {v : HahnSeries ℝ κ} (hv : v ≠ 0) (hvF : v ∈ F)
    (hint : ∀ f ∈ C.ring, ∀ e, v ^ e * seriesCoeff F τ e f ∈ C.ring)
    (hint_z : ∀ i e, v ^ e * seriesCoeff F τ e (C.z i) / C.z i ∈ C.ring)
    (hxv : x / v ∈ (toricChart (exchangeChart C x N ν h ζ w') b).ring)
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {N₀ : ℕ} {a : Fin N₀ → HahnSeries ℝ κ}
    (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i) (hM : ∀ y ∈ M, g y = y) {l : Fin N₀}
    (hu : g x = x * (1 + a l)) (ha1 : absVal (1 + a l) = 1) :
    IsStableAt (toricChart (exchangeChart C x N ν h ζ w') b) a g := by
  have hR : C.ring ≤ (toricChart (exchangeChart C x N ν h ζ w') b).ring :=
    (ring_le_exchangeChart (C := C) (u := x) (N := N) (ν := ν) (h := h) (ζ := ζ)
      (w' := w')).trans ((exchangeChart C x N ν h ζ w').ring_subset_refine _ _)
  have hBL := hasTwistBL_chartHensel_of_floor hC.toIsRegularLocalChart hLF hMF hxF hτ0 hτM hτx
    hv hvF hint hint_z hR hxv A a
  have hx0 : x ≠ 0 := fun h0 => hX.transcendental (h0 ▸ isAlgebraic_zero)
  exact isStableAt_toricChart_exchangeChart_of_torus (u := fun _ : Unit => x) (i₀ := ())
    hC.toIsRegularLocalChart hden hrep hx0 hX.ζ_eq b hBL hg ha hM hu
    (fun i hi => (hi (Subsingleton.elim _ _)).elim) ha1

end IsExchangeData

end Singularity.Charts
