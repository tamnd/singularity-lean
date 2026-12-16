/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.GaussFlow
import Singularity.Charts.LargeExtension

/-!
# Gauss tuples over the algebraic hull

A Gauss tuple `b` of radii `c` over a subfield `F` of `Ω` stays a Gauss tuple of radii `c` over
the algebraic hull `F^alg`. So an isometric embedding `τ` of `F` with values in `F^alg` still sees
`b` as Gauss: `|P^τ(b)| = ‖P‖_c` for every polynomial `P` over `F`. With the extension along Gauss
tuples and the largeness of `Ω`, such a `τ` extends to an isometric automorphism of `Ω` that fixes
`b`, when `c > 0` and `F` has countable transcendence degree. This is the step that the push of a
configuration uses to make its pushed flows fix the new coordinates.

## Main results

* `Charts.IsGaussTuple.algHull`: a Gauss tuple over `F` is a Gauss tuple over `F^alg`.
* `Charts.IsGaussTuple.absVal_eval₂_eq_gaussNorm`: `|P^τ(b)| = ‖P‖_c` for `τ` with values in
  `F^alg`.
* `Charts.exists_isIsometric_fix_of_isGaussTuple`: such a `τ` extends to an isometric
  automorphism of `Ω` fixing `b`.

## The proof

Induct on the length of the tuple and split off its last entry `v`. The rest `u` is Gauss over
`F^alg` by induction, and `v` is a Gauss element of radius `|v|` over `F(u)`. A Gauss element of
radius `|v|` has `0` as a closest point of `F(u)^alg`, hence is a Gauss element of radius `|v|`
over `F(u)^alg`, which contains `F^alg(u)`. The tower property puts `u` and `v` back together.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- `F^alg(u) ≤ F(u)^alg`. -/
theorem adjoinTuple_algHull_le {ι : Type*} (F : IntermediateField k Ω) (u : ι → Ω) :
    adjoinTuple (algHull F) u ≤ algHull (adjoinTuple F u) :=
  IntermediateField.adjoin_le_iff.2 (Set.union_subset
    (fun _ hx => algHull_mono (le_adjoinTuple F u) hx)
    (by rintro _ ⟨i, rfl⟩; exact le_algHull _ (mem_adjoinTuple F u i)))

namespace IsGaussTuple

variable [IsAlgClosed κ] {F : IntermediateField k (HahnSeries ℝ κ)}

/-- A Gauss tuple of length `d` over `F` is a Gauss tuple over `F^alg` with the same radii. -/
theorem algHull_fin {d : ℕ} {b : Fin d → Ω} {c : Fin d → ℝ≥0} (h : IsGaussTuple F b c) :
    IsGaussTuple (Charts.algHull F) b c := by
  induction d with
  | zero =>
    have h0 := isGaussTuple_algHull_of_witness_zero (B := F) (y := 0) fun _ _ => by simp
    convert h0.comp (f := fun _ : Fin 0 => ()) (fun i => i.elim0) using 1 <;> funext i <;>
      exact i.elim0
  | succ d ih =>
    have hf : Function.Injective (Sum.elim Fin.castSucc fun _ : Unit => Fin.last d) := by
      rintro (i | ⟨⟩) (j | ⟨⟩) hij
      · exact congrArg Sum.inl (Fin.castSucc_injective _ hij)
      · exact absurd hij (Fin.castSucc_lt_last i).ne
      · exact absurd hij.symm (Fin.castSucc_lt_last j).ne
      · rfl
    have hs : IsGaussTuple F (Sum.elim (Fin.init b) fun _ : Unit => b (Fin.last d))
        (Sum.elim (Fin.init c) fun _ : Unit => c (Fin.last d)) := by
      convert h.comp hf using 1 <;> funext x <;> rcases x with i | _ <;> rfl
    have hu := hs.comp Sum.inl_injective
    rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at hu
    have hv := hs.of_sumElim
    have hc : absVal (b (Fin.last d)) = c (Fin.last d) := hv.absVal_eq ()
    have hv' : IsGaussTuple (adjoinTuple F (Fin.init b)) (fun _ : Unit => b (Fin.last d))
        fun _ => absVal (b (Fin.last d)) := by rw [hc]; exact hv
    have hH := isGaussTuple_algHull_of_witness_zero fun _ hx =>
      absVal_le_absVal_sub_of_isGaussTuple hv' hx
    have h' := (ih (b := Fin.init b) (c := Fin.init c) hu).snoc
      (hH.mono (adjoinTuple_algHull_le F _))
    rwa [hc, Fin.snoc_init_self, Fin.snoc_init_self] at h'

/-- **Gauss tuples over the algebraic hull.** A Gauss tuple of radii `c` over `F`, indexed by a
finite type, is a Gauss tuple of radii `c` over `F^alg`. -/
theorem algHull {ι : Type*} [Finite ι] {b : ι → Ω} {c : ι → ℝ≥0} (h : IsGaussTuple F b c) :
    IsGaussTuple (Charts.algHull F) b c := by
  obtain ⟨d, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h' := (algHull_fin (h.comp e.symm.injective)).comp e.injective
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using h'

/-- **A Gauss tuple seen through an embedding into the hull.** If `b` is a Gauss tuple of radii
`c` over `F'` and the isometric embedding `τ` of `E` takes values in `F'^alg`, then
`|P^τ(b)| = ‖P‖_c` for every polynomial `P` over `E`. -/
theorem absVal_eval₂_eq_gaussNorm {ι : Type*} [Finite ι] {F' E : IntermediateField k Ω}
    {b : ι → Ω} {c : ι → ℝ≥0} (hb : IsGaussTuple F' b c) {τ : E →+* Ω}
    (hτ : IsIsometricEmbedding τ) (hτF : ∀ x, τ x ∈ Charts.algHull F') (P : MvPolynomial ι E) :
    absVal (MvPolynomial.eval₂ τ b P) = gaussNorm P c := by
  classical
  set φ := τ.codRestrict (Charts.algHull F') hτF
  have h := hb.algHull (P.map φ)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h
  have hφ : (algebraMap (Charts.algHull F') Ω).comp φ = τ := RingHom.ext fun _ => rfl
  rw [hφ] at h
  rw [h, MvPolynomial.support_map_of_injective _ φ.injective]
  unfold gaussNorm
  refine Finset.sup_congr rfl fun d _ => ?_
  rw [MvPolynomial.coeff_map]
  exact congrArg (· * _) (hτ _)

end IsGaussTuple

/-- **Extensions that fix a Gauss tuple.** If `F` has countable transcendence degree, `b` is a
finite Gauss tuple of radii `c > 0` over `F` and the isometric embedding `τ` of `F` takes values in
`F^alg`, then `τ` extends to an isometric automorphism of `Ω` that fixes `b`. -/
theorem exists_isIsometric_fix_of_isGaussTuple {p : ℕ} [Fact p.Prime] [CharP κ p]
    [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) (h1 : #k < Algebra.trdeg k κ)
    {F : IntermediateField k Ω} (hF : Algebra.trdeg k F ≤ ℵ₀) {τ : F →+* Ω}
    (hτ : IsIsometricEmbedding τ) (hτF : ∀ x, τ x ∈ algHull F) {ι : Type*} [Finite ι]
    {b : ι → Ω} {c : ι → ℝ≥0} (hb : IsGaussTuple F b c) (hc : ∀ i, 0 < c i) :
    ∃ g : Ω ≃+* Ω, IsIsometric g ∧ (∀ x : F, g x = τ x) ∧ ∀ i, g (b i) = b i := by
  obtain ⟨τ', hτ', hτ'F, hτ'b⟩ := exists_isIsometricEmbedding_adjoinTuple hb hc
    (hb.absVal_eval₂_eq_gaussNorm hτ hτF)
  obtain ⟨g, hg, hgτ⟩ := exists_isIsometric_of_trdeg_le (p := p) h0 h1
    (trdeg_adjoinTuple_le_aleph0 hF b) hτ'
  exact ⟨g, hg,
    fun x => (hgτ ⟨x, IntermediateField.subset_adjoin k _ (Or.inl x.2)⟩).trans (hτ'F x),
    fun i => (hgτ ⟨b i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩).trans (hτ'b i)⟩

end Singularity.Charts
