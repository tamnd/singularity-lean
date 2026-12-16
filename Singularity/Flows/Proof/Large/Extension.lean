/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Charts.Correction
import Singularity.Flows.Proof.Large.Gauss
import Singularity.Flows.Proof.Large.Kaplansky

/-!
# Isometric automorphisms of a large valued field

Item F13 of the plan for the proof of Statement F: in a large valued field `P` over `k` (`Singularity.IsLargeValuedField`), every isometric `k`-embedding `σ : M → P` of an intermediate field of countable transcendence degree over `k` extends to an isometric automorphism of `P`.

## Main results

* `Singularity.LargeField.exists_algEquiv_extends`: the extension of `σ` to an isometric `k`-automorphism of `P`.
* `Singularity.LargeField.aleph0_lt_trdeg_resBase`: the residue field of `P` has uncountable transcendence degree over the residues of `k`.
* `Singularity.LargeField.trdeg_resField_le`: the residues of the image of a `k`-algebra map `M → P` have transcendence degree at most that of `M`.
* `Singularity.LargeField.exists_ringEquiv_of_isAlgebraic`: an isometric embedding of a subfield whose values span `ℝ` over `ℚ` and over whose residues, and those of its image, the residue field of `P` is algebraic, extends to an isometric automorphism.
* `Singularity.LargeField.exists_algEquiv_of_trdeg_lt`: the same steps between two large valued fields whose residue fields have the same transcendence degree: an isometric `k`-embedding of an intermediate field of smaller transcendence degree extends to an isometric `k`-isomorphism. The steps above are proved in this form, with a source field `P'` and a target field `P`.

## The proof

The extension is built in three steps followed by Kaplansky's uniqueness theorem (`Singularity.LargeField.exists_ringEquiv_of_kaplansky`).

1. The residues. The residues of `M` and of `σ(M)` have countable transcendence degree, and the residue field of `P` has uncountable transcendence degree, so transcendence bases of the residue field over the two have the same cardinality (`Singularity.LargeField.exists_isTranscendenceBasis_pair`). Lifts `ω` and `ω'` of the two bases satisfy the Gauss formula, and `σ` extends to `M(ω)` with `ω ↦ ω'` (`Singularity.LargeField.exists_extend_res`).
2. The values. A tuple `a` whose logarithmic values form a basis of a complement of the `ℚ`-span of the values of `M(ω)` satisfies the other Gauss formula, and the embedding extends to `M(ω, a)` with `a ↦ a` (`Singularity.LargeField.exists_extend_span`). The values of `M(ω, a)` span `ℝ` over `ℚ`.
3. The algebraic closure. The embedding extends isometrically to the algebraic closure `E` of `M(ω, a)` in `P` (`Singularity.Charts.exists_ringHom_valuation_eq`). Then `E` and its image are algebraically closed subfields with all values and all residues of `P`, and Kaplansky's theorem gives the automorphism.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.LargeField

variable {P : Type u} [Field P] {v : Valuation P ℝ≥0}

section Base

variable (v) (k : Type*) [Field k] [Algebra k P]

/-- The residues of the elements of `k`, a subfield of the residue field of `P`. -/
abbrev resBase : Subfield (ResidueField v) :=
  resSubfield v (algebraMap k P).fieldRange

variable {k}

/-- The residues of a subfield `T ⊇ k` of `P`, as an intermediate field over the residues of `k`. -/
noncomputable def resField (T : Subfield P) (hT : (algebraMap k P).fieldRange ≤ T) :
    IntermediateField (resBase v k) (ResidueField v) :=
  (resSubfield v T).toIntermediateField fun x => resSubfield_mono hT x.2

variable {v}

/-- The residue map on `k`, an isomorphism onto the residues of `k` when `v` is trivial on `k`. -/
noncomputable def resAlg (h : IsLargeValuedField k v) : k →+* resBase v k where
  toFun c := ⟨res v (algebraMap k P c), algebraMap k P c, RingHom.mem_fieldRange.2 ⟨c, rfl⟩,
    h.valuation_algebraMap_le_one c, rfl⟩
  map_one' := Subtype.ext (by simp only [map_one, res_one]; rfl)
  map_mul' a b := Subtype.ext (by
    simp only [map_mul]
    exact res_mul (h.valuation_algebraMap_le_one a) (h.valuation_algebraMap_le_one b))
  map_zero' := Subtype.ext (by simp only [map_zero, res_zero]; rfl)
  map_add' a b := Subtype.ext (by
    simp only [map_add]
    exact res_add (h.valuation_algebraMap_le_one a) (h.valuation_algebraMap_le_one b))

theorem resAlg_bijective (h : IsLargeValuedField k v) : Function.Bijective (resAlg h) := by
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · have h1 := congrArg Subtype.val hab
    change res v (algebraMap k P a) = res v (algebraMap k P b) at h1
    rw [res_eq_res_iff (h.valuation_algebraMap_le_one a) (h.valuation_algebraMap_le_one b),
      ← map_sub, h.valuation_algebraMap_lt_one_iff] at h1
    exact sub_eq_zero.1 h1
  · obtain ⟨e, he, -, hex⟩ := x.2
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 he
    exact ⟨c, Subtype.ext hex⟩

/-- The residue of a polynomial over `k` in elements of absolute value at most `1` is the polynomial over the residues of `k` in their residues. -/
theorem res_aeval (h : IsLargeValuedField k v) {ι : Type*} {ω : ι → P} (hω : ∀ i, v (ω i) ≤ 1)
    (G : MvPolynomial ι k) :
    res v (MvPolynomial.aeval ω G) =
      MvPolynomial.aeval (fun i => res v (ω i)) (G.map (resAlg h)) := by
  have hmon : ∀ d : ι →₀ ℕ, ∀ i ∈ d.support, v (ω i ^ d i) ≤ 1 := fun d i _ => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hω i)
  have hmon' : ∀ d : ι →₀ ℕ, v (∏ i ∈ d.support, ω i ^ d i) ≤ 1 := fun d => by
    rw [map_prod]
    exact Finset.prod_le_one (hmon d)
  have hterm : ∀ d ∈ G.support,
      v (algebraMap k P (G.coeff d) * ∏ i ∈ d.support, ω i ^ d i) ≤ 1 := fun d _ => by
    rw [map_mul]
    exact mul_le_one' (h.valuation_algebraMap_le_one _) (hmon' d)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, res_sum _ hterm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [res_mul (h.valuation_algebraMap_le_one _) (hmon' d), res_prod _ (hmon d)]
  exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => res_pow (hω i) _)

/-- The residue field of a large valued field has uncountable transcendence degree over the residues of `k`. -/
theorem aleph0_lt_trdeg_resBase (h : IsLargeValuedField k v) :
    ℵ₀ < Algebra.trdeg (resBase v k) (ResidueField v) := by
  obtain ⟨S, hS, hG⟩ := h.exists_uncountable
  let e := RingEquiv.ofBijective (resAlg h) (resAlg_bijective h)
  have hS1 : ∀ s : S, v (s : P) ≤ 1 := fun s => by
    have h1 := hG (MvPolynomial.X s) (MvPolynomial.X_ne_zero _)
    rw [MvPolynomial.aeval_X] at h1
    exact h1.le
  have hind : AlgebraicIndependent (resBase v k) fun s : S => res v (s : P) := by
    refine algebraicIndependent_iff.2 fun Gb hGb => by_contra fun hne => ?_
    set G := Gb.map (e.symm : resBase v k →+* k)
    have hGb' : G.map (resAlg h) = Gb := by
      rw [MvPolynomial.map_map]
      convert MvPolynomial.map_id Gb
      ext x
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have hG0 : G ≠ 0 := fun h0 => hne (by rw [← hGb', h0, map_zero])
    have h1 := hG G hG0
    have h2 := res_aeval h hS1 G
    rw [hGb', hGb] at h2
    exact (res_ne_zero_iff h1.le).2 h1 h2
  refine lt_of_lt_of_le ?_ hind.cardinalMk_le_trdeg
  rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]

/-- A polynomial whose coefficients all have nonzero weight `f d` and whose largest weight is `0` is zero. -/
theorem eq_zero_of_sup_eq_zero {R ι : Type*} [CommSemiring R] (G : MvPolynomial ι R)
    {f : (ι →₀ ℕ) → ℝ≥0} (hf : ∀ d ∈ G.support, f d ≠ 0) (h : G.support.sup f = 0) : G = 0 := by
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  exact fun d hd => hf d hd (le_antisymm ((Finset.le_sup (f := f) hd).trans h.le) zero_le)

/-- The residues of the image of a `k`-algebra map `φ : M → P` have transcendence degree over the residues of `k` at most the transcendence degree of `M` over `k`: lifts of independent residues are independent by the Gauss formula. -/
theorem trdeg_resField_le (h : IsLargeValuedField k v) {M : Type u} [Field M] [Algebra k M]
    (φ : M →ₐ[k] P) {T : Subfield P} (hkT : (algebraMap k P).fieldRange ≤ T)
    (hT : (φ : M →+* P).fieldRange = T) :
    Algebra.trdeg (resBase v k) (resField v T hkT) ≤ Algebra.trdeg k M := by
  subst hT
  obtain ⟨ι, c, hc⟩ := exists_isTranscendenceBasis' (resBase v k) (resField v _ hkT)
  rw [← hc.cardinalMk_eq_trdeg]
  have hm : ∀ i, ∃ m : M, v (φ m) ≤ 1 ∧ res v (φ m) = c i := fun i => by
    obtain ⟨e, he, he1, hec⟩ := (c i).2
    obtain ⟨m, rfl⟩ := RingHom.mem_fieldRange.1 he
    exact ⟨m, he1, hec⟩
  choose m hm1 hmc using hm
  have hres : AlgebraicIndependent (resBase v k) fun i => res v ((⇑φ ∘ m) i) := by
    have he : (fun i => res v ((⇑φ ∘ m) i)) = (resField v _ hkT).val ∘ c := funext hmc
    rw [he]
    exact hc.1.map' Subtype.val_injective
  refine (AlgebraicIndependent.of_comp (x := m) φ (algebraicIndependent_iff.2 fun G hG =>
    eq_zero_of_sup_eq_zero G (f := fun d => v (algebraMap k P (G.coeff d))) (fun d hd => ?_)
      ?_)).cardinalMk_le_trdeg
  · rw [h.valuation_algebraMap _ (MvPolynomial.mem_support_iff.1 hd)]
    exact one_ne_zero
  · rw [← valuation_eval₂_eq_sup_of_res (algebraMap k P) (ω := ⇑φ ∘ m) (fun i => hm1 i) hres G,
      ← MvPolynomial.aeval_def, hG, map_zero]

end Base

/-- **Transcendence bases over two small intermediate fields, in two fields.** Let `A` over `F` and `A'` over `F'` have the same infinite transcendence degree, and let `K ⊆ A` and `K' ⊆ A'` be intermediate fields of smaller transcendence degree. Then `A` has a transcendence basis over `K` and `A'` has one over `K'` indexed by the same type: both have the transcendence degree of `A` over `F`. -/
theorem exists_isTranscendenceBasis_pair_of_lt {F A F' A' : Type u} [Field F] [Field A]
    [Algebra F A] [Field F'] [Field A'] [Algebra F' A'] (K : IntermediateField F A)
    (K' : IntermediateField F' A') (hK : Algebra.trdeg F K < Algebra.trdeg F A)
    (hK' : Algebra.trdeg F' K' < Algebra.trdeg F' A') (hA : ℵ₀ ≤ Algebra.trdeg F A)
    (hAA : Algebra.trdeg F A = Algebra.trdeg F' A') :
    ∃ (ι : Type u) (ω : ι → A) (ω' : ι → A'),
      IsTranscendenceBasis K ω ∧ IsTranscendenceBasis K' ω' := by
  have key : ∀ {F A : Type u} [Field F] [Field A] [Algebra F A] (L : IntermediateField F A),
      ℵ₀ ≤ Algebra.trdeg F A → Algebra.trdeg F L < Algebra.trdeg F A →
        Algebra.trdeg L A = Algebra.trdeg F A := by
    intro F A _ _ _ L hA hL
    have hsum := trdeg_add_eq F L (A := A)
    refine le_antisymm ?_ (le_of_not_gt fun hlt => ?_)
    · rw [← hsum]
      exact self_le_add_left _ _
    · have h1 := Cardinal.add_lt_of_lt hA hL hlt
      rw [hsum] at h1
      exact lt_irrefl _ h1
  obtain ⟨ι, ω, hω⟩ := exists_isTranscendenceBasis' K A
  obtain ⟨ι', ω', hω'⟩ := exists_isTranscendenceBasis' K' A'
  have hcard : #ι = #ι' := by
    rw [hω.cardinalMk_eq_trdeg, hω'.cardinalMk_eq_trdeg, key K hA hK,
      key K' (hA.trans hAA.le) hK', hAA]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  exact ⟨ι, ω, ω' ∘ e, hω, hω'.comp_equiv e⟩

/-- **Transcendence bases over two small intermediate fields.** If `K` and `K'` have countable transcendence degree over `F` and `A` has uncountable transcendence degree over `F`, then `A` has transcendence bases over `K` and over `K'` indexed by the same type. -/
theorem exists_isTranscendenceBasis_pair {F A : Type u} [Field F] [Field A] [Algebra F A]
    (K K' : IntermediateField F A) (hK : Algebra.trdeg F K ≤ ℵ₀) (hK' : Algebra.trdeg F K' ≤ ℵ₀)
    (hA : ℵ₀ < Algebra.trdeg F A) :
    ∃ (ι : Type u) (ω ω' : ι → A), IsTranscendenceBasis K ω ∧ IsTranscendenceBasis K' ω' :=
  exists_isTranscendenceBasis_pair_of_lt K K' (hK.trans_lt hA) (hK'.trans_lt hA) hA.le rfl

/-- **The residue step.** Let `τ : S → P` be an isometric embedding of a subfield of a valued field `(P', v')`, and `ω`, `ω'` tuples of `P'` and `P` of absolute value at most `1` whose residues are algebraically independent over the residues of `S` and of `τ(S)`. Then `τ` extends isometrically to a subfield containing `S` and `ω`, sending `ω` to `ω'`. The two fields may be equal. -/
theorem exists_extend_res {P' : Type u} [Field P'] {v' : Valuation P' ℝ≥0} {S : Subfield P'}
    (τ : S →+* P) (hτ : ∀ x, v (τ x) = v' x) {ι : Type*} {ω : ι → P'} {ω' : ι → P}
    (hω : ∀ i, v' (ω i) ≤ 1) (hω' : ∀ i, v (ω' i) ≤ 1)
    (hind : AlgebraicIndependent (resSubfield v' S) fun i => res v' (ω i))
    (hind' : AlgebraicIndependent (resSubfield v τ.fieldRange) fun i => res v (ω' i)) :
    ∃ (T : Subfield P') (hST : S ≤ T) (hωT : ∀ i, ω i ∈ T) (τ' : T →+* P),
      (∀ x, v (τ' x) = v' x) ∧ (∀ x : S, τ' ⟨x, hST x.2⟩ = τ x) ∧
      ∀ i, τ' ⟨ω i, hωT i⟩ = ω' i := by
  have hind₀ : AlgebraicIndependent (resSubfield v' S.subtype.fieldRange)
      fun i => res v' (ω i) := by
    rwa [Subfield.fieldRange_subtype]
  have hG : ∀ G : MvPolynomial ι S,
      v' (MvPolynomial.aeval ω G) = G.support.sup fun d => v' (G.coeff d : P') := fun G => by
    rw [MvPolynomial.aeval_def]
    exact valuation_eval₂_eq_sup_of_res S.subtype hω hind₀ G
  have hG' : ∀ G : MvPolynomial ι S,
      v (G.eval₂ τ ω') = G.support.sup fun d => v' (G.coeff d : P') := fun G => by
    rw [valuation_eval₂_eq_sup_of_res τ hω' hind' G]
    simp only [hτ]
  have hindS : AlgebraicIndependent S ω := algebraicIndependent_iff.2 fun G hG0 =>
    eq_zero_of_sup_eq_zero G (fun d hd => by simpa using MvPolynomial.mem_support_iff.1 hd)
      ((hG G).symm.trans (by rw [hG0, map_zero]))
  obtain ⟨τ', hτ', hτS, hτω⟩ := exists_extend_adjoin τ hindS fun G => (hG' G).trans (hG G).symm
  exact ⟨(IntermediateField.adjoin S (Set.range ω)).toSubfield,
    fun x hx => (IntermediateField.adjoin S (Set.range ω)).algebraMap_mem ⟨x, hx⟩,
    fun i => IntermediateField.subset_adjoin S _ ⟨i, rfl⟩, τ', hτ', fun x => hτS x, hτω⟩

/-- **The value step.** An isometric embedding `τ : S → P` of a subfield of a valued field `(P', v')` extends isometrically to a subfield containing `S` whose values span `ℝ` over `ℚ` in logarithmic form: adjoin elements `a` of `P'` whose logarithmic values form a basis of a complement of the span of the values of `S`, and send them to elements `a'` of `P` with the same values. The two fields may be equal. -/
theorem exists_extend_span {P' : Type u} [Field P'] {v' : Valuation P' ℝ≥0}
    (hsurj' : Function.Surjective v') (hsurj : Function.Surjective v) {S : Subfield P'}
    (τ : S →+* P) (hτ : ∀ x, v (τ x) = v' x) :
    ∃ (T : Subfield P') (hST : S ≤ T) (τ' : T →+* P), (∀ x, v (τ' x) = v' x) ∧
      (∀ x : S, τ' ⟨x, hST x.2⟩ = τ x) ∧
      Submodule.span ℚ ((fun f : P' => Real.log (v' f)) '' {f | f ∈ T ∧ f ≠ 0}) = ⊤ := by
  set V := Submodule.span ℚ ((fun f : P' => Real.log (v' f)) '' {f | f ∈ S ∧ f ≠ 0})
  obtain ⟨D, hVD⟩ := V.exists_isCompl
  let b := Module.Basis.ofVectorSpace ℚ D
  choose a ha using fun j => hsurj' ⟨Real.exp (b j : ℝ), (Real.exp_pos _).le⟩
  choose a' ha' using fun j => hsurj ⟨Real.exp (b j : ℝ), (Real.exp_pos _).le⟩
  have hlog : ∀ j, Real.log (v' (a j)) = b j := fun j => by
    rw [ha j]
    exact Real.log_exp _
  have hpos : ∀ j, (0 : ℝ) < v' (a j) := fun j => by
    rw [ha j]
    exact Real.exp_pos _
  have ha0 : ∀ j, a j ≠ 0 := fun j h0 => by simpa [h0] using hpos j
  have haa : ∀ j, v (a' j) = v' (a j) := fun j => (ha' j).trans (ha j).symm
  have ha0' : ∀ j, a' j ≠ 0 := fun j h0 =>
    ha0 j ((Valuation.zero_iff v').1 (by rw [← haa j, h0, map_zero]))
  have hV : ∀ f : S, f ≠ 0 → Real.log (v (τ f)) ∈ V := fun f hf => by
    rw [hτ]
    exact Submodule.subset_span ⟨f, ⟨f.2, fun h0 => hf (Subtype.ext h0)⟩, rfl⟩
  have hVs : ∀ f : S, f ≠ 0 → Real.log (v' (S.subtype f)) ∈ V := fun f hf =>
    Submodule.subset_span ⟨f, ⟨f.2, fun h0 => hf (Subtype.ext h0)⟩, rfl⟩
  have hDspan : Submodule.span ℚ (Set.range fun j => (b j : ℝ)) = D := by
    rw [show (fun j => (b j : ℝ)) = D.subtype ∘ b from rfl, Set.range_comp,
      Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hli : LinearIndependent ℚ fun j => V.mkQ (Real.log (v' (a j))) := by
    simp only [hlog]
    refine (b.linearIndependent.map' D.subtype D.ker_subtype).map (f := V.mkQ) ?_
    rw [Submodule.ker_mkQ]
    refine Disjoint.mono_left ?_ hVD.symm.disjoint
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b j).2
  have hli' : LinearIndependent ℚ fun j => V.mkQ (Real.log (v (a' j))) := by
    simp only [haa]
    exact hli
  have hS : ∀ G : MvPolynomial _ S, v' (MvPolynomial.aeval a G) =
      G.support.sup fun d => v' (G.coeff d : P') * ∏ j ∈ d.support, v' (a j) ^ d j := fun G => by
    rw [MvPolynomial.aeval_def]
    exact valuation_eval₂_eq_sup_of_linearIndependent S.subtype V hVs ha0 hli G
  have hindS : AlgebraicIndependent S a := algebraicIndependent_iff.2 fun G hG0 =>
    eq_zero_of_sup_eq_zero G (fun d hd => mul_ne_zero
      (by simpa using MvPolynomial.mem_support_iff.1 hd)
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ ((Valuation.ne_zero_iff v').2 (ha0 j))))
      ((hS G).symm.trans (by rw [hG0, map_zero]))
  obtain ⟨τ', hτ', hτS, -⟩ := exists_extend_adjoin τ hindS fun G => by
    rw [valuation_eval₂_eq_sup_of_linearIndependent τ V hV ha0' hli' G, hS G]
    simp only [hτ, haa]
  set T := (IntermediateField.adjoin S (Set.range a)).toSubfield
  have hST : S ≤ T := fun x hx => (IntermediateField.adjoin S (Set.range a)).algebraMap_mem ⟨x, hx⟩
  refine ⟨T, hST, τ', hτ', fun x => hτS x, eq_top_iff.2 ?_⟩
  rw [← hVD.sup_eq_top]
  refine sup_le (Submodule.span_mono (Set.image_mono fun x hx => ⟨hST hx.1, hx.2⟩)) ?_
  rw [← hDspan, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact Submodule.subset_span
    ⟨a j, ⟨IntermediateField.subset_adjoin S _ ⟨j, rfl⟩, ha0 j⟩, hlog j⟩

/-- **The closure step.** Let `P'` and `P` be algebraically closed and spherically complete, with `P'` of characteristic `p` and its absolute value `v'` onto `ℝ≥0`. Let `τ : S → P` be an isometric embedding of a subfield of `P'` whose values span `ℝ` over `ℚ` in logarithmic form. Suppose the residue field of `P'` is algebraic over a field `A` of residues of `S`, and the residue field of `P` over a field `A'` of residues of `τ(S)`. Then `τ` extends to an isometric isomorphism `P' → P`: first to the algebraic closure of `S` in `P'`, then by Kaplansky's theorem. The two fields may be equal. -/
theorem exists_ringEquiv_of_isAlgebraic {P' : Type u} [Field P'] {v' : Valuation P' ℝ≥0}
    {p : ℕ} [Fact p.Prime] [CharP P' p] [IsAlgClosed P'] [IsAlgClosed P]
    (hsc' : IsSphericallyComplete v') (hsurj' : Function.Surjective v')
    (hsc : IsSphericallyComplete v) {S : Subfield P'} (τ : S →+* P) (hτ : ∀ x, v (τ x) = v' x)
    (hspan : Submodule.span ℚ ((fun f : P' => Real.log (v' f)) '' {f | f ∈ S ∧ f ≠ 0}) = ⊤)
    {A A' : Type*} [Field A] [Field A'] [Algebra A (ResidueField v')]
    [Algebra A' (ResidueField v)] [Algebra.IsAlgebraic A (ResidueField v')]
    [Algebra.IsAlgebraic A' (ResidueField v)]
    (hA : ∀ a, algebraMap A (ResidueField v') a ∈ resSubfield v' S)
    (hA' : ∀ a, algebraMap A' (ResidueField v) a ∈ resSubfield v τ.fieldRange) :
    ∃ g : P' ≃+* P, (∀ x, v (g x) = v' x) ∧ ∀ f : S, g f = τ f := by
  let E := algebraicClosure S P'
  have : IsAlgClosure S E := algebraicClosure.isAlgClosure S P'
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed S
  have : Normal S E := IsAlgClosure.normal S E
  obtain ⟨τ₄, hcomp, hτ₄⟩ := Charts.exists_ringHom_valuation_eq τ v (v'.comap (E.val : E →+* P'))
    fun c => hτ c
  have hSE : S ≤ E.toSubfield := fun x hx => E.algebraMap_mem ⟨x, hx⟩
  have : IsAlgClosed E.toSubfield := ‹IsAlgClosed E›
  have hle : τ.fieldRange ≤ τ₄.fieldRange := fun y hy => by
    obtain ⟨s, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact RingHom.mem_fieldRange.2 ⟨_, RingHom.congr_fun hcomp s⟩
  have : IsAlgClosed τ₄.fieldRange := IsAlgClosed.of_ringEquiv E _ τ₄.rangeRestrictFieldEquiv
  have hval : ∀ x : P', x ≠ 0 → ∃ a : E.toSubfield, v' (a : P') = v' x := fun x hx => by
    obtain ⟨a, ha, hav⟩ := exists_valuation_eq_of_span (S := E.toSubfield) hSE hspan hx
    exact ⟨⟨a, ha⟩, hav⟩
  have hres : ∀ c : ResidueField v', ∃ e : E.toSubfield, v' (e : P') ≤ 1 ∧ res v' (e : P') = c :=
    fun c => by
      obtain ⟨e, he, he1, rfl⟩ := mem_resSubfield_of_isAlgebraic (S := E.toSubfield) (A := A)
        (algebraMap A (ResidueField v')).injective (fun a => resSubfield_mono hSE (hA a))
        (Algebra.IsAlgebraic.isAlgebraic c)
      exact ⟨⟨e, he⟩, he1, rfl⟩
  have hres' : ∀ c : ResidueField v, ∃ e : E.toSubfield, v (τ₄ e) ≤ 1 ∧ res v (τ₄ e) = c :=
    fun c => by
      obtain ⟨e, he, he1, rfl⟩ := mem_resSubfield_of_isAlgebraic (S := τ₄.fieldRange) (A := A')
        (algebraMap A' (ResidueField v)).injective (fun a => resSubfield_mono hle (hA' a))
        (Algebra.IsAlgebraic.isAlgebraic c)
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 he
      exact ⟨y, he1, rfl⟩
  obtain ⟨g, hg, hgE⟩ := exists_ringEquiv_of_kaplansky (p := p) (E := E.toSubfield) (σ := τ₄)
    hsc' hsurj' hsc hval hres (fun x => hτ₄ x) hres'
  exact ⟨g, hg, fun f => (hgE ⟨f, hSE f.2⟩).trans (RingHom.congr_fun hcomp f)⟩

/-- **Isometric embeddings of small subfields extend to isomorphisms.** Let `(P', v')` and `(P, v)` be large valued fields over `k` (`Singularity.IsLargeValuedField`) of characteristic `p` whose residue fields have the same transcendence degree over the residues of `k`. Let `M` be an intermediate field of `P'` of smaller transcendence degree over `k`, and `σ : M → P` an isometric `k`-embedding. Then `σ` extends to an isometric `k`-isomorphism `P' → P`. -/
theorem exists_algEquiv_of_trdeg_lt {P' : Type u} [Field P'] {v' : Valuation P' ℝ≥0}
    {k : Type*} [Field k] [Algebra k P'] [Algebra k P] (h' : IsLargeValuedField k v')
    (h : IsLargeValuedField k v) (p : ℕ) [Fact p.Prime] [CharP P' p]
    (hres : Algebra.trdeg (resBase v' k) (ResidueField v') =
      Algebra.trdeg (resBase v k) (ResidueField v))
    {M : IntermediateField k P'} (hM : Algebra.trdeg k M < Algebra.trdeg (resBase v k) (ResidueField v))
    (σ : M →ₐ[k] P) (hσ : ∀ x, v (σ x) = v' x) :
    ∃ g : P' ≃ₐ[k] P, (∀ x, v (g x) = v' x) ∧ ∀ x : M, g x = σ x := by
  have := h'.isAlgClosed
  have := h.isAlgClosed
  have hkM : (algebraMap k P').fieldRange ≤ M.toSubfield := fun x hx => by
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hx
    exact M.algebraMap_mem c
  have hkσ : (algebraMap k P).fieldRange ≤ (σ : M →+* P).fieldRange := fun x hx => by
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.1 hx
    exact RingHom.mem_fieldRange.2 ⟨algebraMap k M c, σ.commutes c⟩
  have hMr : (M.val : M →+* P').fieldRange = M.toSubfield := by
    ext x
    exact ⟨fun hx => by
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact y.2, fun hx => RingHom.mem_fieldRange.2 ⟨⟨x, hx⟩, rfl⟩⟩
  set K := resField v' M.toSubfield hkM
  set K' := resField v (σ : M →+* P).fieldRange hkσ
  obtain ⟨ι, ω₀, ω₀', hω, hω'⟩ := exists_isTranscendenceBasis_pair_of_lt K K'
    ((trdeg_resField_le h' M.val hkM hMr).trans_lt (hM.trans_eq hres.symm))
    ((trdeg_resField_le h σ hkσ rfl).trans_lt hM) (aleph0_lt_trdeg_resBase h').le hres
  choose ω hω1 hωr using fun i => exists_res_eq (v := v') (ω₀ i)
  choose ω' hω'1 hω'r using fun i => exists_res_eq (v := v) (ω₀' i)
  have e1 : (fun i => res v' (ω i)) = ω₀ := funext hωr
  have e2 : (fun i => res v (ω' i)) = ω₀' := funext hω'r
  let σ₁ : M.toSubfield →+* P := (σ : M →+* P)
  obtain ⟨T₂, hMT₂, hωT₂, τ₂, hτ₂, hτ₂M, hτ₂ω⟩ := exists_extend_res σ₁ hσ hω1 hω'1
    (by rw [e1]; exact hω.1) (by rw [e2]; exact hω'.1)
  obtain ⟨T₃, hT₂₃, τ₃, hτ₃, hτ₃₂, hspan⟩ := exists_extend_span h'.surjective h.surjective τ₂ hτ₂
  have hτ₃M : ∀ x : M, τ₃ ⟨x, hT₂₃ (hMT₂ x.2)⟩ = σ x := fun x =>
    (hτ₃₂ ⟨x, hMT₂ x.2⟩).trans (hτ₂M x)
  have := hω.isAlgebraic_field
  have := hω'.isAlgebraic_field
  have hA : ∀ a : IntermediateField.adjoin K (Set.range ω₀), (a : ResidueField v') ∈
      resSubfield v' T₃ := by
    have hle : IntermediateField.adjoin K (Set.range ω₀) ≤ (resSubfield v' T₃).toIntermediateField
        (K := K) fun x => resSubfield_mono (hMT₂.trans hT₂₃) x.2 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact ⟨ω i, hT₂₃ (hωT₂ i), hω1 i, hωr i⟩
    exact fun a => hle a.2
  have hσle : (σ : M →+* P).fieldRange ≤ τ₃.fieldRange := fun y hy => by
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact RingHom.mem_fieldRange.2 ⟨_, hτ₃M x⟩
  have hA' : ∀ a : IntermediateField.adjoin K' (Set.range ω₀'), (a : ResidueField v) ∈
      resSubfield v τ₃.fieldRange := by
    have hle : IntermediateField.adjoin K' (Set.range ω₀') ≤
        (resSubfield v τ₃.fieldRange).toIntermediateField (K := K')
          fun x => resSubfield_mono hσle x.2 := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine ⟨ω' i, RingHom.mem_fieldRange.2 ⟨⟨ω i, hT₂₃ (hωT₂ i)⟩, ?_⟩, hω'1 i, hω'r i⟩
      exact (hτ₃₂ ⟨ω i, hωT₂ i⟩).trans (hτ₂ω i)
    exact fun a => hle a.2
  obtain ⟨g, hg, hgT⟩ := exists_ringEquiv_of_isAlgebraic (p := p) h'.isSphericallyComplete
    h'.surjective h.isSphericallyComplete τ₃ hτ₃ hspan hA hA'
  have hgM : ∀ x : M, g x = σ x := fun x => (hgT ⟨x, hT₂₃ (hMT₂ x.2)⟩).trans (hτ₃M x)
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun c => ?_, hg, hgM⟩
  have h1 := hgM (algebraMap k M c)
  rw [σ.commutes] at h1
  exact h1

/-- **Isometric embeddings of small subfields extend to automorphisms.** Let `P` be a large valued field over `k` (`Singularity.IsLargeValuedField`) of characteristic `p`, `M` an intermediate field of countable transcendence degree over `k`, and `σ : M → P` an isometric `k`-embedding. Then `σ` extends to an isometric `k`-automorphism of `P`. -/
theorem exists_algEquiv_extends {k : Type*} [Field k] [Algebra k P] (h : IsLargeValuedField k v)
    (p : ℕ) [Fact p.Prime] [CharP P p] {M : IntermediateField k P}
    (hM : Algebra.trdeg k M ≤ ℵ₀) (σ : M →ₐ[k] P) (hσ : ∀ x, v (σ x) = v x) :
    ∃ g : P ≃ₐ[k] P, (∀ x, v (g x) = v x) ∧ ∀ x : M, g x = σ x :=
  exists_algEquiv_of_trdeg_lt h h p rfl (hM.trans_lt (aleph0_lt_trdeg_resBase h)) σ hσ

end Singularity.LargeField
