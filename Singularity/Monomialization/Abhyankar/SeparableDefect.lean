/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Defectless
import Singularity.Monomialization.Abhyankar.Henselization
import Singularity.Monomialization.Abhyankar.NormalForm

/-!
# The defect bound with a separable residue extension

A step of the proof of Theorem 4.3.3 of Volume 10 of the handbook (Knaf and Kuhlmann) over a field
`k` that need not be perfect. It follows the proof of Volume 5, Theorem 2.2.1: over the monomial
subfield `F`, the henselization of `K` is generated over the henselization of `F` by one element
whose degree is at most the degree of the residue extension. So the defect of `K/F` is `1`, which
gives an étale generator (Volume 5, Lemma 1.3.3).

Let `Ω` be algebraically closed, let `κ₁` be a trivially valued subfield of `Ω`, let the orders of
`x₁, …, x_r ∈ Ω` be linearly independent over `ℤ`, and let `F = κ₁(x₁, …, x_r)`. Let `K ⊇ F` be
algebraic over `F`, with the value group of `F`, and with a residue field `κ_K` that is finite and
separable over the residue field of `κ₁`. Then there is `θ ∈ K^h` with `K ⊆ F^h(θ)` and
`[F^h(θ) : F^h] ≤ [κ_K : κ_{κ₁}]` (`exists_le_adjoinOne_henselizationIn_gaussTower`).

## The proof

The proof is that of Proposition 13.4.2(b) and Corollary 13.4.4, with `κ₁` in place of the field
`k(W)` of the book. Let `ξ` be a primitive element of `κ_K` over `κ_{κ₁}`. The residue map is an
isomorphism of `κ₁` onto `κ_{κ₁}`, so the minimal polynomial of `ξ` lifts to a monic `g` over
`κ₁`, and Hensel's lemma in `K^h` gives a root `θ ∈ K^h` of `g` with residue `ξ`. The field
`κ₂ = κ₁(θ)` is algebraic over `κ₁`, so it is trivially valued. Let `H` be the henselization of
`κ₂(x₁, …, x_r)`. Then `H ⊆ K^h`, and for `a ∈ K` the field `H(a) ⊆ K^h` has the value group and
the residue field of `H`: those of `K^h` are those of `K`, the value group of `K` is that of `F`,
and `κ_K = κ_{κ₁}(ξ)` is in the residue field of `H`. So `a ∈ H` by the case of Theorem 13.4.3
that is proved (`mem_henselizationIn_gaussTower`), which holds over every trivially valued field
`κ₂`. Finally `H ⊆ F(θ)^h = F^h(θ)` by Proposition 13.3.2 (H5), and the degree of `θ` over `F^h`
is at most `deg g = [κ_K : κ_{κ₁}]`.

## Main results

* `exists_le_adjoinOne_henselizationIn_gaussTower`: the bound above.
-/

open Polynomial

open scoped IntermediateField

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  [IsAlgClosed (HahnSeries ℝ κ)] {κ₁ K : IntermediateField k (HahnSeries ℝ κ)}
  {x : ℕ → HahnSeries ℝ κ} {r : ℕ}

/-- **The defect bound with a separable residue extension** (the proof of Volume 5, Theorem
2.2.1 of the handbook, with Proposition 13.4.2(b) and Corollary 13.4.4 of Volume 10). Let `Ω`
be algebraically closed, let `κ₁ ⊆ Ω` be trivially valued, let the orders of `x₁, …, x_r` be
linearly independent over `ℤ`, and let `F = κ₁(x₁, …, x_r)`. Let `K ⊇ F` be algebraic over `F`,
with the value group of `F`, and with a residue field that is finite and separable over the
residue field of `κ₁`. Then `K ⊆ F^h(θ)` for some `θ ∈ K^h` of degree at most `[κ_K : κ_{κ₁}]`
over `F^h`. -/
theorem exists_le_adjoinOne_henselizationIn_gaussTower
    (hκ₁ : ∀ c ∈ κ₁, c ≠ 0 → absVal c = 1) (hx : LinearIndependent ℤ fun i : Fin r => (x i).order)
    (hFK : gaussTower κ₁ x r ≤ K) (halg : ∀ a ∈ K, IsAlgebraic (gaussTower κ₁ x r) a)
    (hval : valueGroup K ≤ valueGroup (gaussTower κ₁ x r))
    (hres : residueField κ₁ ≤ residueField K)
    [FiniteDimensional (residueField κ₁) (IntermediateField.extendScalars hres)]
    [Algebra.IsSeparable (residueField κ₁) (IntermediateField.extendScalars hres)] :
    ∃ θ ∈ henselizationIn K, K ≤ adjoinOne (henselizationIn (gaussTower κ₁ x r)) θ ∧
      Module.finrank (henselizationIn (gaussTower κ₁ x r))
          (IntermediateField.adjoin (henselizationIn (gaussTower κ₁ x r)) {θ}) ≤
        Module.finrank (residueField κ₁) (IntermediateField.extendScalars hres) := by
  classical
  set F := gaussTower κ₁ x r with hF
  set R := residueField κ₁
  set E := IntermediateField.extendScalars hres
  have hκ₁F : κ₁ ≤ F := le_gaussTower r
  have hκ₁K : κ₁ ≤ K := hκ₁F.trans hFK
  -- A primitive element `ξ` of `κ_K` over `κ_{κ₁}`.
  obtain ⟨α, hα⟩ := Field.exists_primitive_element R E
  set ξ : κ := (α : κ) with hξ
  have hRξ : R⟮ξ⟯ = E := by
    have h := congrArg (IntermediateField.map E.val) hα
    rw [IntermediateField.adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val] at h
    exact h
  have hsepξ : IsSeparable R ξ := by
    rw [hξ, IsSeparable, ← IntermediateField.minpoly_eq]
    exact Algebra.IsSeparable.isSeparable R α
  have hdeg : (minpoly R ξ).natDegree = Module.finrank R E := by
    rw [← hRξ, IntermediateField.adjoin.finrank hsepξ.isIntegral]
  obtain ⟨u, ⟨huK, hu1⟩, hur⟩ := mem_residueField_iff.1 α.2
  -- The residue map of `κ₁` is onto `κ_{κ₁}`, so the minimal polynomial `ḡ` of `ξ` lifts.
  set ρ : κ₁ →+* κ := (residueAlgHom hκ₁ : κ₁ →+* κ)
  have hRρ (y : κ) (hy : y ∈ R) : y ∈ Set.range ρ := by
    obtain ⟨f, ⟨hf, -⟩, rfl⟩ := mem_residueField_iff.1 hy
    exact ⟨⟨f, hf⟩, rfl⟩
  have hlift : (minpoly R ξ).map (algebraMap R κ) ∈ lifts ρ :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      rw [coeff_map]
      exact hRρ _ ((minpoly R ξ).coeff i).2
  obtain ⟨g, hgρ, hgdeg, hgm⟩ :=
    lifts_and_degree_eq_and_monic hlift ((minpoly.monic hsepξ.isIntegral).map _)
  have hgn : g.natDegree = (minpoly R ξ).natDegree := by
    rw [natDegree_eq_of_degree_eq hgdeg, natDegree_map]
  -- `|g(u)| < 1` and `|g'(u)| = 1`.
  have hGu := absVal_eval_map_le_one_and_residue hκ₁ g hu1
  have hG'u := absVal_eval_map_le_one_and_residue hκ₁ (derivative g) hu1
  have hG0 : (g.map ρ).eval (residue u) = 0 := by
    rw [hgρ, hur, eval_map_algebraMap, minpoly.aeval]
  have hG'0 : ((derivative g).map ρ).eval (residue u) ≠ 0 := by
    rw [← derivative_map, hgρ, derivative_map, hur, eval_map_algebraMap]
    exact Polynomial.Separable.aeval_derivative_ne_zero hsepξ (minpoly.aeval _ _)
  have hG'1 : absVal ((g.map (algebraMap κ₁ (HahnSeries ℝ κ))).derivative.eval u) = 1 := by
    rw [derivative_map]
    exact hG'u.1.antisymm (not_lt.1 fun h =>
      hG'0 (hG'u.2.symm.trans (residue_eq_zero_of_absVal_lt_one h)))
  have hG1 : absVal ((g.map (algebraMap κ₁ (HahnSeries ℝ κ))).eval u) < 1 :=
    hGu.1.lt_of_ne fun h => residue_ne_zero_of_absVal_eq_one h (hGu.2.trans hG0)
  have hGK (i : ℕ) : (g.map (algebraMap κ₁ (HahnSeries ℝ κ))).coeff i ∈ κ₁ := by
    rw [coeff_map]
    exact (g.coeff i).2
  -- Hensel's lemma gives the root `θ ∈ K^h` of `g` with residue `ξ`.
  obtain ⟨θ, hθK, hθ, hθu⟩ := exists_root_henselizationIn K (hgm.map _)
    (fun i => le_henselizationIn K (hκ₁K (hGK i)))
    (fun i => absVal_le_one_of_trivial hκ₁ (hGK i)) (le_henselizationIn K huK) hu1 hG1 hG'1
  have hθ1 : absVal θ ≤ 1 := by simpa using absVal.map_add_le hθu.le hu1
  have hθr : residue θ = ξ := by rw [residue_eq_of_absVal_sub_lt_one hθu, hur]
  have hgθ : aeval θ g = 0 := by rw [← eval_map_algebraMap]; exact hθ
  have hθa : IsAlgebraic κ₁ θ := ⟨g, hgm.ne_zero, hgθ⟩
  -- `κ₂ = κ₁(θ)` is trivially valued.
  have hκ₂ : ∀ c ∈ adjoinOne κ₁ θ, c ≠ 0 → absVal c = 1 := fun c hc hc0 =>
    absVal_eq_one_of_isAlgebraic_of_trivial hκ₁ hc0 (isAlgebraic_of_mem_adjoin (fun t ht => by
      rcases ht with ht | ⟨_, rfl⟩
      · exact isAlgebraic_algebraMap (⟨t, ht⟩ : κ₁)
      · exact hθa) hc)
  -- The henselization `H` of `κ₂(x₁, …, x_r)`.
  set H := henselizationIn (gaussTower (adjoinOne κ₁ θ) x r) with hH
  have hθH : θ ∈ H := le_henselizationIn _ (le_gaussTower r mem_adjoinOne_self)
  have hκ₁H : κ₁ ≤ H := (le_adjoinOne κ₁ θ).trans ((le_gaussTower r).trans (le_henselizationIn _))
  have hFH : F ≤ H :=
    (gaussTower_le ((le_adjoinOne κ₁ θ).trans (le_gaussTower r)) fun _ hi =>
      mem_gaussTower hi).trans (le_henselizationIn _)
  have hHK : H ≤ henselizationIn K :=
    henselizationIn_le_of_isHenselianIn (isHenselianIn_henselizationIn K)
      (gaussTower_le (adjoinOne_le (hκ₁K.trans (le_henselizationIn K)) hθK) fun _ hi =>
        le_henselizationIn K (hFK (mem_gaussTower hi)))
  -- `κ_K = κ_{κ₁}(ξ)` lies in the residue field of `H`.
  have hresKH : residueField K ≤ residueField H := by
    intro ζ hζ
    have h1 : ζ ∈ (R⟮ξ⟯).restrictScalars k := by
      rw [hRξ]
      exact hζ
    rw [IntermediateField.restrictScalars_adjoin] at h1
    refine IntermediateField.adjoin_le_iff.2 ?_ h1
    rintro _ (hy | hy)
    · exact residueField_mono hκ₁H hy
    · rw [Set.mem_singleton_iff.1 hy, ← hθr]
      exact mem_residueField hθH hθ1
  -- `K ⊆ H` by the case of Theorem 13.4.3 that is proved.
  have hKH : K ≤ H := by
    intro a ha
    have hD : (IntermediateField.adjoin H {a}).restrictScalars k ≤ henselizationIn K := by
      rw [← adjoinOne_eq_adjoin_restrictScalars]
      exact adjoinOne_le hHK (le_henselizationIn K ha)
    refine mem_henselizationIn_gaussTower hκ₂ hx (isAlgebraic_of_le hFH (halg a ha)) ?_ ?_
    · refine (valueGroup_mono hD).trans ?_
      rw [valueGroup_henselizationIn]
      exact hval.trans (valueGroup_mono hFH)
    · refine (residueField_mono hD).trans ?_
      rw [residueField_henselizationIn]
      exact hresKH
  -- `H ⊆ F(θ)^h = F^h(θ)`, and the degree of `θ` over `F^h` is at most `deg g`.
  have hθF : IsAlgebraic F θ := isAlgebraic_of_le hκ₁F hθa
  have hHF : H ≤ adjoinOne (henselizationIn F) θ := by
    rw [← henselizationIn_adjoinOne hθF]
    exact henselizationIn_mono (gaussTower_le
      (adjoinOne_le (hκ₁F.trans (le_adjoinOne F θ)) mem_adjoinOne_self)
      fun _ hi => le_adjoinOne F θ (mem_gaussTower hi))
  have hκ₁Fh : κ₁ ≤ henselizationIn F := hκ₁F.trans (le_henselizationIn F)
  have hθFh : IsIntegral (henselizationIn F) θ := (isAlgebraic_of_le hκ₁Fh hθa).isIntegral
  refine ⟨θ, hθK, hKH.trans hHF, ?_⟩
  rw [IntermediateField.adjoin.finrank hθFh, ← hdeg, ← hgn]
  exact (natDegree_minpoly_le_of_le hκ₁Fh hθa.isIntegral).trans
    (natDegree_le_of_dvd (minpoly.dvd κ₁ θ hgθ) hgm.ne_zero)

end Singularity.Monomialization
