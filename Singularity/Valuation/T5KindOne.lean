/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5KindsTwoToFour
import Singularity.Valuation.T7GoodRing
import Singularity.Valuation.ToricStepRegular
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# M forces the kind (K1) (Target T5, Section 9.77)

This module serves Target T5 of issue #678. It formalizes the part of Section 9.77 of the handbook, Volume 9, that can be stated with the words that are in Lean.

* `HasFullValues` and `IsFullGoodRingTwo` are Definition 11.31.1, parts 1 and 2, for corank 2: a full good ring of corank 2 with parameters `(x', t₁, t₂)`.
* `FullGoodRingOfPropertyM` is a named statement. It is Lemma 11.31.3 with `A = k` and `Z = {x₁, …, x_m}`, in the full form. This is a definition of a proposition, not an axiom. It is proved in `Singularity.Valuation.T5FullGoodRing` (`Singularity.T5FullGoodRing.fullGoodRingOfPropertyM`), which imports this module.
* `le_henselization_of_span_eq` is the inclusion `E' ⊆ F ⊆ E'^h` of Proposition 11.31.5 for each local ring with residue field `k` and a finite set of parameters. It is proved. The proof is that of `Singularity.T7GoodRing.le_henselization_of_isGoodRing` (Proposition 3.50.5), with a general set of parameters.
* `exists_unitChange` is Steps 2 to 4 of the proof of Theorem 9.77.2: the exponent matrix is unimodular, and a change of the parameters by units gives a full good ring with parameters `(x'', t₁, t₂)` and `k(x'') = k(x)`. It is proved.
* `le_henselization_of_isFullGoodRingTwo` and `isKindOne_of_isFullGoodRingTwo` are Step 5 and the conclusion of Theorem 9.77.2: a full good ring of corank 2 whose monomials give the value basis `x` puts `F` in the henselization of `K₀(t₁, t₂)`, so `(F, x)` has kind (K1). They are proved.
* `isKindOne_of_hasPropertyM` is Theorem 9.77.2, part 1, and `exists_isFullGoodRingTwo_of_hasPropertyM` is part 2. Here both take the named statement `FullGoodRingOfPropertyM` (Lemma 11.31.3) as the hypothesis `hL`. The module `Singularity.Valuation.T5FullGoodRing` proves `FullGoodRingOfPropertyM` and has the same results without `hL`.
* `not_hasPropertyM_of_not_isKindOne` and the lemmas after it are Corollary 9.77.3 (M fails off kind (K1)), the first claim and parts 3 and 5, with the hypothesis `hL`. The versions without `hL` are in `Singularity.Valuation.T5FullGoodRing`.
* `hasPropertyM_iff_isKindOne` is Corollary 9.77.4, part 4, and `isKindOne_iff_not_kinds` is the step of part 2 that uses the case list. Part 4 takes Theorem 9.66.6, part 3 (M on kind (K1) under (N1) and (N2)) as an explicit hypothesis, because Setting G and that theorem are not in Lean.
* `IsExchangeFailure`, `not_hasExchangeAt_of_isExchangeFailure` and `not_isKindTwo_of_hasExchangeAt` are the abstract form of Lemma 9.77.8 and Proposition 9.77.9, part 1: a pair that breaks the exchange property refutes (EX-G). The facts of Proposition 9.74.5 that give the failure are an explicit hypothesis.
* `isKindOne_of_isClassOG_of_hasPropertyM`, `not_hasPropertyM_of_isClassOG_of_isKindTwo` and `propertyMKindTwo_iff_kindTwoEmptyClassOG` are Theorem 9.77.2 and Corollary 9.77.3 on the class (O)_G of `Singularity.T5KindsTwoToFour`. The hypotheses of Lemma 11.31.3 (residue field `k`, `m > 0`, a value basis `x`) come from Setting G, and Question 9.74.6 (`T5KindsTwoToFour.PropertyMKindTwo`) has the answer no at each instance. So a positive answer to Question 9.74.6 is the same as (K2-EMPTY) on (O)_G. Here these take `FullGoodRingOfPropertyM` as the hypothesis `hL`, and `Singularity.Valuation.T5FullGoodRing` has them without `hL`.
* `k2Empty_of_dichotomy` is Theorem 9.77.7, part 4, in conditional form: (CT) and FIN₍K2₎ make (K2) empty, given the dichotomy of parts 2 and 3 as hypotheses. Parts 1 to 3 rest on Theorem 9.12.2, Lemma 9.11.11 and [KT18, Lemma 2.4] through Theorem 9.15.17, part 5, and they are not in Lean. Warning (Section 9.104 of the handbook): the field `F_π` with `δ = 2` refutes Theorem 9.15.17, part 5 (first claim), and the forward direction of [KT18, Lemma 2.4](b) in characteristic `p`. So part 3 (b), the hypothesis `hdisc`, has no proof at `δ = 2`, and it is open there. The theorem stays sound, but no instance of `hdisc` on all of (K2-disc) is known.

The data of Target T5 for `E' = K₀(t₁, t₂)` (algebraic independence, and `E'` a T5 field of `F`) and the equality `h(E') = F^h` are not formalized. The module does not use `Singularity.T5Termination.AlgebraicTypeTermination`, and it does not use any hypothesis on `τ`.
-/

open IsLocalRing IntermediateField Polynomial

open scoped Matrix

namespace Singularity

namespace T5KindOne

open T2MonomialTransform T2ChartStep T7RamifiedStep T7GoodRing T5ExchangeTauOne
  T1DescentAssembly

universe u

/-! ### Laurent monomials and unimodular matrices -/

section Laurent

variable {K : Type*} [Field K] {m : ℕ}

/-- A Laurent monomial of a product is the product of the Laurent monomials. -/
theorem laurentMonomial_mul_pi (y z : Fin m → K) (c : Fin m → ℤ) :
    laurentMonomial (fun i => y i * z i) c = laurentMonomial y c * laurentMonomial z c := by
  simp only [laurentMonomial, mul_zpow, Finset.prod_mul_distrib]

/-- If `B A = 1`, then the row `j` of `B` times `A` is the unit vector `e_j`. -/
theorem vecMul_eq_single_of_mul_eq_one {B A : Matrix (Fin m) (Fin m) ℤ} (h : B * A = 1)
    (j : Fin m) : B j ᵥ* A = Pi.single j 1 := by
  rw [← Matrix.mul_apply_eq_vecMul, h]
  ext l
  rw [Matrix.one_apply, Pi.single_apply]
  by_cases hjl : j = l
  · subst hjl
    simp
  · simp [hjl, Ne.symm hjl]

/-- A Laurent monomial in elements of value 1 has value 1. -/
theorem valuation_laurentMonomial_eq_one {V : ValuationSubring K} {u : Fin m → K}
    (hu : ∀ i, V.valuation (u i) = 1) (c : Fin m → ℤ) :
    V.valuation (laurentMonomial u c) = 1 := by
  simp only [laurentMonomial, map_prod, map_zpow₀, hu, one_zpow, Finset.prod_const_one]

/-- **The values of `x` generate the value group** (Volume 9, Definition 11.31.1, part 2, of the handbook). Each nonzero element of `K` has the value of a Laurent monomial in `x`. With `T1DescentAssembly.HasFreeValues`, this says that the values of `x` form a basis of the value group. -/
def HasFullValues (V : ValuationSubring K) (x : Fin m → K) : Prop :=
  ∀ y : K, y ≠ 0 → ∃ c : Fin m → ℤ, V.valuation y = V.valuation (laurentMonomial x c)

/-- **Step 2 of the proof of Theorem 9.77.2** (Volume 9 of the handbook). Let the values of `x'` be free, let the values of `x` generate the value group, and let `v(x^c) = v(x'^(c A))` for each `c`. Then there is an integer matrix `B` with `B A = 1`. -/
theorem exists_mul_eq_one {V : ValuationSubring K} {x x' : Fin m → K} (hx' : ∀ j, x' j ≠ 0)
    (hfree : HasFreeValues V x') (hval : HasFullValues V x) {A : Matrix (Fin m) (Fin m) ℤ}
    (hA : ∀ c : Fin m → ℤ,
      V.valuation (laurentMonomial x c) = V.valuation (laurentMonomial x' (c ᵥ* A))) :
    ∃ B : Matrix (Fin m) (Fin m) ℤ, B * A = 1 := by
  classical
  choose b hb using fun j => hval (x' j) (hx' j)
  refine ⟨Matrix.of b, ?_⟩
  have hj : ∀ j, b j ᵥ* A = Pi.single j 1 := by
    intro j
    have h1 : V.valuation (laurentMonomial x' (Pi.single j 1 - b j ᵥ* A)) = 1 := by
      rw [laurentMonomial_sub hx', map_div₀, laurentMonomial_single, hb j, hA,
        div_self ((V.valuation.ne_zero_iff).2 (laurentMonomial_ne_zero hx' _))]
    exact (sub_eq_zero.1 (hfree _ h1)).symm
  ext j l
  rw [Matrix.mul_apply_eq_vecMul]
  change (b j ᵥ* A) l = _
  rw [hj j, Matrix.one_apply, Pi.single_apply]
  by_cases hjl : j = l
  · subst hjl
    simp
  · simp [hjl, Ne.symm hjl]

/-- **Step 3 of the proof of Theorem 9.77.2** (Volume 9 of the handbook). Let `x_i = u_i x'^(A_i)` and `B A = 1`. Then `x^(B_j) = x'_j u^(B_j)`. -/
theorem laurentMonomial_eq_mul {x x' u : Fin m → K} (hx' : ∀ j, x' j ≠ 0)
    {A B : Matrix (Fin m) (Fin m) ℤ} (hBA : B * A = 1)
    (hx : ∀ i, x i = u i * laurentMonomial x' (A i)) (j : Fin m) :
    laurentMonomial x (B j) = x' j * laurentMonomial u (B j) := by
  classical
  have hx2 : x = fun i => u i * laurentMonomial x' (A i) := funext hx
  rw [hx2, laurentMonomial_mul_pi, ← laurentMonomial_vecMul hx' (B j) A,
    vecMul_eq_single_of_mul_eq_one hBA, laurentMonomial_single, mul_comm]

/-- A Laurent monomial in `x` lies in `k(x)`. -/
theorem laurentMonomial_mem_adjoin {k : Type*} [Field k] [Algebra k K] (x : Fin m → K)
    (c : Fin m → ℤ) : laurentMonomial x c ∈ adjoin k (Set.range x) :=
  prod_mem fun i _ => zpow_mem (subset_adjoin k _ (Set.mem_range_self i)) _

end Laurent

/-! ### Regular systems of parameters -/

section Parameters

/-- A regular system of parameters of a noetherian local ring does not contain `0`. Otherwise the other elements would generate the maximal ideal with fewer than `dim R` elements. -/
theorem zero_notMem_of_isRegularSystemOfParameters {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {s : Finset R} (hs : IsRegularSystemOfParameters s) : (0 : R) ∉ s := by
  classical
  intro h0
  have hspan' : Ideal.span ((s.erase 0 : Finset R) : Set R) = Ideal.span (s : Set R) := by
    refine le_antisymm (Ideal.span_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
      (Ideal.span_le.2 fun y hy => ?_)
    by_cases hy0 : y = 0
    · rw [hy0]
      exact zero_mem _
    · exact Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hy0, hy⟩))
  have hspan : Ideal.span ((s.erase 0 ∪ ∅ : Finset R) : Set R) = maximalIdeal R := by
    rw [Finset.union_empty, hspan']
    exact hs.1
  have hD : ((s.card : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := hs.2.le
  have hcard : (s.erase 0).card + (∅ : Finset R).card ≤ s.card := by
    rw [Finset.card_empty, add_zero]
    exact Finset.card_erase_le
  obtain ⟨-, -, heq, -⟩ := isRegularSystemOfParameters_union_of_card_le hD hspan hcard
  rw [Finset.card_erase_of_mem h0, Finset.card_empty, add_zero] at heq
  have hpos : 0 < s.card := Finset.card_pos.2 ⟨0, h0⟩
  omega

end Parameters

/-! ### Full good rings of corank 2 -/

section GoodRing

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable (k) in
open scoped Classical in
/-- **A full good ring of corank 2** (Volume 9, Definition 11.31.1, parts 1 and 2, of the handbook, with `s = 2`). The ring `A ⊆ F` is a regular local ring, essentially of finite type over `k`, with fraction field `F`, contained in `V` and dominated by `V`. The `m + 2` distinct elements `x'_1, …, x'_m, t₁, t₂` form a regular system of parameters, and the values of `x'` form a basis of the value group. -/
def IsFullGoodRingTwo (V : ValuationSubring F) (A : Subalgebra k F) {m : ℕ} (x' : Fin m → A)
    (t₁ t₂ : A) : Prop :=
  ∃ _ : IsRegularLocalRing A, Algebra.EssFiniteType k A ∧ IsFractionRing A F ∧
    (∀ a : A, (a : F) ∈ V) ∧ (∀ a : A, ¬ IsUnit a → V.valuation (a : F) < 1) ∧
    IsRegularSystemOfParameters (insert t₂ (insert t₁ (Finset.univ.image x'))) ∧
    (insert t₂ (insert t₁ (Finset.univ.image x'))).card = m + 2 ∧
    HasFreeValues V (fun i => (x' i : F)) ∧ HasFullValues V (fun i => (x' i : F))

/-- A unit of a ring that lies in `V` has value 1. -/
theorem valuation_units_eq_one {V : ValuationSubring F} {A : Subalgebra k F}
    (hmem : ∀ a : A, (a : F) ∈ V) (u : Aˣ) : V.valuation ((u : A) : F) = 1 :=
  valuation_eq_one_of_mul_eq_one (hmem _) (hmem ((u⁻¹ : Aˣ) : A))
    (congrArg Subtype.val u.mul_inv)

/-- The residue field of a local ring dominated by `V` is `k` when the residue field of `V` is `k`. -/
theorem exists_sub_mem_maximalIdeal {V : ValuationSubring F} {A : Subalgebra k F} [IsLocalRing A]
    (hmem : ∀ a : A, (a : F) ∈ V)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) (y : A) :
    ∃ c : k, y - algebraMap k A c ∈ maximalIdeal A := by
  obtain ⟨c, hc⟩ := hres y (hmem y)
  refine ⟨c, (mem_maximalIdeal _).2 fun hu => ?_⟩
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have h1 := valuation_eq_one_of_mul_eq_one (hmem _) (hmem u') (congrArg Subtype.val hu')
  rw [Subalgebra.coe_sub, Subalgebra.coe_algebraMap] at h1
  rw [h1] at hc
  exact lt_irrefl _ hc

end GoodRing

/-! ### Proposition 11.31.5: the inclusion in the henselization -/

section Henselization

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

open scoped Classical in
/-- **A local ring with parameters in `E` puts `F` in the henselization of `E`** (Volume 9, Proposition 11.31.5 of the handbook, the inclusion `E' ⊆ F ⊆ E'^h`). Let `Ω` be algebraically closed and algebraic over `F`, let `W` lie over `V`, and let `V` have rank 1. Let `A ⊆ F` be a local `k`-subalgebra, essentially of finite type over `k`, with fraction field `F` and residue field `k`, contained in `V` and dominated by `V`. Let a nonempty finite set `S` generate the maximal ideal of `A`, and let `E ⊆ F` be a subfield over `k` that contains `S`. Then `F` lies in the henselization of `E` in `Ω`.

The proof is that of `Singularity.T7GoodRing.le_henselization_of_isGoodRing` (Proposition 3.50.5). The field `F` is separable over `E`, each element of `A` is a limit of elements of `E`, and Krasner's lemma gives the inclusion. It uses no completion and no cited input. -/
theorem le_henselization_of_span_eq {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V) (hV : ringKrullDim V = 1)
    {A : Subalgebra k F} [IsLocalRing A] [Algebra.EssFiniteType k A] [IsFractionRing A F]
    (hmem : ∀ a : A, (a : F) ∈ V) (hdom : ∀ a : A, ¬ IsUnit a → V.valuation (a : F) < 1)
    (hres : ∀ y : A, ∃ c : k, y - algebraMap k A c ∈ maximalIdeal A) {S : Finset A}
    (hSne : S.Nonempty) (hS : Ideal.span (S : Set A) = maximalIdeal A)
    (E : IntermediateField k F) (hSE : ∀ s ∈ S, (s : F) ∈ E) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (E.map (IsScalarTower.toAlgHom k F Ω)) := by
  set ι := IsScalarTower.toAlgHom k F Ω with hι
  set G := E.map ι with hG_def
  -- The separability.
  have hsep : Algebra.IsSeparable E F := isSeparable_of_span_eq hres hS E fun s hs => hSE s hs
  -- The limits.
  set B : Subalgebra k A := E.toSubalgebra.comap A.val with hB_def
  have hSB : (S : Set A) ⊆ B := fun s hs => hSE s hs
  obtain ⟨g, hgS, hg⟩ := S.exists_max_image (fun s => V.valuation (s : F)) hSne
  have hgm : g ∈ maximalIdeal A := by
    rw [← hS]
    exact Ideal.subset_span (Finset.mem_coe.2 hgS)
  have hg1 : V.valuation (g : F) < 1 := hdom g ((mem_maximalIdeal _).1 hgm)
  have hgW : W.valuation (algebraMap F Ω (g : F)) < 1 := by
    rwa [valuation_map_lt_one_iff hW]
  have hlimA : ∀ b : A, ι (b : F) ∈ valuationClosure G W := by
    intro b y hy
    obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_comap_eq hW hV hgW hy
    obtain ⟨P, hPB, hP⟩ := exists_mem_sub_mem_pow B hres hS hSB n b
    refine ⟨⟨ι (P : F), (IntermediateField.mem_map _).2 ⟨_, hPB, rfl⟩⟩, ?_⟩
    have h1 := valuation_le_pow_of_mem_pow hmem hS (fun s hs => hg s hs) n _ hP
    rw [← map_pow, T1DescentAssembly.valuation_le_iff_of_comap_eq hW, map_pow] at h1
    refine lt_of_le_of_lt ?_ hn
    convert h1 using 2
    all_goals first | exact (map_pow _ _ _).symm | simp [ι, G]
  intro α hα
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hα
  -- The element `ι a` is separable over `G`.
  have hαsep : IsSeparable G (ι a) := by
    have ha : IsSeparable E a := Algebra.IsSeparable.isSeparable E a
    let ψ : E →+* G := (E.equivMap ι).toAlgHom.toRingHom
    refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (p := minpoly E a) ha (f := ψ))
      (minpoly.dvd G _ ?_)
    rw [aeval_def, eval₂_map]
    have e : (algebraMap G Ω).comp ψ = (algebraMap F Ω).comp (algebraMap E F) := rfl
    have eα : ι a = algebraMap F Ω a := rfl
    rw [e, eα, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  -- The element `ι a` is a limit of elements of `G`.
  have hlim : ι a ∈ valuationClosure G W := by
    obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A) a
    rw [map_div₀]
    exact div_mem (hlimA b) (hlimA s)
  refine mem_henselization_of_isSeparable W G hαsep fun c _ hc0 => ?_
  obtain ⟨e, he⟩ := hlim c hc0
  exact ⟨e, e.2, he⟩

end Henselization

/-! ### Theorem 9.77.2: the change of parameters and kind (K1) -/

section Main

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}

open scoped Classical in
/-- **Steps 2 to 4 of the proof of Theorem 9.77.2** (Volume 9 of the handbook). Let the values of `x` form a basis of the value group, and let `A` be a full good ring of corank 2 with parameters `(x', t₁, t₂)` such that `x_i = u_i x'^(a_i)` with units `u_i` of `A`. Then the matrix `a` is unimodular, and there are parameters `x''_j = x'_j w_j` with units `w_j` such that `A` is a full good ring with the parameters `(x'', t₁, t₂)`, each `x''_j` is a Laurent monomial in `x`, and each `x_i` is a Laurent monomial in `x''`. -/
theorem exists_unitChange {x : Fin m → F} (hx : ∀ i, x i ≠ 0) (hfree : HasFreeValues V x)
    (hfull : HasFullValues V x) {A : Subalgebra k F} {x' : Fin m → A} {t₁ t₂ : A}
    (hR : IsFullGoodRingTwo k V A x' t₁ t₂) (u : Fin m → Aˣ) (a : Matrix (Fin m) (Fin m) ℤ)
    (hxu : ∀ i, x i = ((u i : A) : F) * laurentMonomial (fun j => (x' j : F)) (a i)) :
    ∃ x'' : Fin m → A, IsFullGoodRingTwo k V A x'' t₁ t₂ ∧
      (∀ j, ∃ b : Fin m → ℤ, ((x'' j : A) : F) = laurentMonomial x b) ∧
      ∀ i, ∃ c : Fin m → ℤ, x i = laurentMonomial (fun j => ((x'' j : A) : F)) c := by
  obtain ⟨hreg, hess, hfr, hmem, hdom, hrsp, hcard, hfree', hfull'⟩ := id hR
  have := hreg
  have := hess
  have := hfr
  have := isNoetherianRing_of_essFiniteType k A
  set S' : Finset A := insert t₂ (insert t₁ (Finset.univ.image x')) with hS'_def
  set x'F : Fin m → F := fun j => (x' j : F) with hx'F_def
  set uF : Fin m → F := fun i => ((u i : A) : F) with huF_def
  -- The parameters `x'` are not zero.
  have hx'F : ∀ j, x'F j ≠ 0 := by
    intro j h
    have h0 : x' j = 0 := Subtype.ext h
    refine zero_notMem_of_isRegularSystemOfParameters hrsp ?_
    rw [← h0]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hu1 : ∀ i, V.valuation (uF i) = 1 := fun i => valuation_units_eq_one hmem (u i)
  -- Step 2: the matrix `a` is unimodular.
  have hA : ∀ c : Fin m → ℤ,
      V.valuation (laurentMonomial x c) = V.valuation (laurentMonomial x'F (c ᵥ* a)) := by
    intro c
    have hx2 : x = fun i => uF i * laurentMonomial x'F (a i) := funext hxu
    rw [hx2, laurentMonomial_mul_pi, ← laurentMonomial_vecMul hx'F c a, map_mul,
      valuation_laurentMonomial_eq_one hu1, one_mul]
  obtain ⟨B, hBA⟩ := exists_mul_eq_one hx'F hfree' hfull hA
  have hAB : a * B = 1 := mul_eq_one_comm.1 hBA
  -- Step 3: the change by units.
  let w : Fin m → Aˣ := fun j => ∏ i, u i ^ B j i
  have hwF : ∀ j, (((w j : Aˣ) : A) : F) = laurentMonomial uF (B j) := by
    intro j
    let φ : Aˣ →* Fˣ := Units.map A.val.toRingHom.toMonoidHom
    have e1 : (((w j : Aˣ) : A) : F) = ((φ (w j) : Fˣ) : F) := rfl
    rw [e1, map_prod, Units.coe_prod]
    simp only [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  let x'' : Fin m → A := fun j => x' j * (w j : A)
  have hx''F : ∀ j, ((x'' j : A) : F) = laurentMonomial x (B j) := by
    intro j
    rw [laurentMonomial_eq_mul hx'F hBA hxu j, ← hwF]
    rfl
  have hx''eq : (fun j => ((x'' j : A) : F)) = fun j => laurentMonomial x (B j) :=
    funext hx''F
  -- Step 4: the new parameters generate the maximal ideal.
  set S'' : Finset A := insert t₂ (insert t₁ (Finset.univ.image x'')) with hS''_def
  have hspan : Ideal.span (S'' : Set A) = maximalIdeal A := by
    rw [← hrsp.1]
    refine le_antisymm (Ideal.span_le.2 fun y hy => ?_) (Ideal.span_le.2 fun y hy => ?_)
    · simp only [hS''_def, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hy
      rcases hy with rfl | rfl | ⟨j, rfl⟩
      · exact Ideal.subset_span (by simp [hS'_def])
      · exact Ideal.subset_span (by simp [hS'_def])
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [hS'_def]))
    · simp only [hS'_def, Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_insert_iff, Set.mem_range] at hy
      rcases hy with rfl | rfl | ⟨j, rfl⟩
      · exact Ideal.subset_span (by simp [hS''_def])
      · exact Ideal.subset_span (by simp [hS''_def])
      · have e : x' j = x'' j * ((w j)⁻¹ : Aˣ) := by
          simp only [x'', mul_assoc, Units.mul_inv, mul_one]
        rw [e]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp [hS''_def]))
  have hdim : ((m + 2 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A :=
    le_of_eq ((congrArg (fun n : ℕ => (n : WithBot ℕ∞)) hcard).symm.trans hrsp.2)
  have h1 : S''.card ≤ (insert t₁ (Finset.univ.image x'')).card + 1 :=
    Finset.card_insert_le _ _
  have h2 := Finset.card_insert_le t₁ (Finset.univ.image x'')
  have h3 : (Finset.univ.image x'').card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at h3
  have h4 : S''.card ≤ m + 2 := by omega
  have hcard'' : S''.card + (∅ : Finset A).card ≤ m + 2 :=
    by simpa using h4
  -- The squeeze lemma uses the classical decidable equality in its union.
  have e : @Union.union (Finset A) (@Finset.instUnion A fun a b => Classical.propDecidable (a = b))
      S'' ∅ = S'' := @Finset.union_empty A (fun a b => Classical.propDecidable (a = b)) S''
  obtain ⟨-, hrsp'', hcard''', -⟩ :=
    isRegularSystemOfParameters_union_of_card_le (D := m + 2) (t := S'') (s := ∅) hdim
      (by rw [e]; exact hspan) hcard''
  rw [e] at hrsp''
  rw [Finset.card_empty, add_zero] at hcard'''
  -- The values of `x''`.
  have hlm : ∀ c : Fin m → ℤ,
      laurentMonomial (fun j => ((x'' j : A) : F)) c = laurentMonomial x (c ᵥ* B) := by
    intro c
    rw [hx''eq, laurentMonomial_vecMul hx c B]
  have hfree'' : HasFreeValues V (fun j => ((x'' j : A) : F)) := by
    intro c hc
    rw [hlm] at hc
    have h0 := hfree _ hc
    calc c = c ᵥ* (B * a) := by rw [hBA, Matrix.vecMul_one]
      _ = (c ᵥ* B) ᵥ* a := (Matrix.vecMul_vecMul c B a).symm
      _ = 0 := by rw [h0, Matrix.zero_vecMul]
  have hfull'' : HasFullValues V (fun j => ((x'' j : A) : F)) := by
    intro y hy
    obtain ⟨c, hc⟩ := hfull y hy
    refine ⟨c ᵥ* a, ?_⟩
    rw [hlm, Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one, hc]
  refine ⟨x'', ⟨hreg, hess, hfr, hmem, hdom, hrsp'', hcard''', hfree'', hfull''⟩,
    fun j => ⟨B j, hx''F j⟩, fun i => ⟨a i, ?_⟩⟩
  rw [hx''eq, ← laurentMonomial_vecMul hx (a i) B, ← Matrix.mul_apply_eq_vecMul, hAB]
  have e : (1 : Matrix (Fin m) (Fin m) ℤ) i = Pi.single i 1 := by
    ext l
    rw [Matrix.one_apply, Pi.single_apply]
    by_cases hil : i = l
    · subst hil
      simp
    · simp [hil, Ne.symm hil]
  rw [e, laurentMonomial_single]

/-- **Theorem 9.77.2, part 2, the field** (Volume 9 of the handbook). In the setting of `exists_unitChange`, the new parameters satisfy `k(x'') = k(x) = K₀`. -/
theorem adjoin_range_eq_of_unitChange {x : Fin m → F} {A : Subalgebra k F} {x'' : Fin m → A}
    (h1 : ∀ j, ∃ b : Fin m → ℤ, ((x'' j : A) : F) = laurentMonomial x b)
    (h2 : ∀ i, ∃ c : Fin m → ℤ, x i = laurentMonomial (fun j => ((x'' j : A) : F)) c) :
    adjoin k (Set.range fun j => ((x'' j : A) : F)) = adjoin k (Set.range x) := by
  refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
  · rintro _ ⟨j, rfl⟩
    obtain ⟨b, hb⟩ := h1 j
    show ((x'' j : A) : F) ∈ _
    rw [hb]
    exact laurentMonomial_mem_adjoin x b
  · rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := h2 i
    rw [hc]
    exact laurentMonomial_mem_adjoin _ c

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω] {W : ValuationSubring Ω}

open scoped Classical in
/-- **Step 5 of the proof of Theorem 9.77.2** (Volume 9 of the handbook, with Proposition 11.31.5). Let the residue field of `V` be `k`, and let `A` be a full good ring of corank 2 with parameters `(x'', t₁, t₂)` such that each `x''_j` lies in `K₀ = k(x)`. Then `F` lies in the henselization of `K₀(t₁, t₂)` in `Ω`. -/
theorem le_henselization_of_isFullGoodRingTwo (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) {x : Fin m → F}
    {A : Subalgebra k F} {x'' : Fin m → A} {t₁ t₂ : A} (hR : IsFullGoodRingTwo k V A x'' t₁ t₂)
    (hx'' : ∀ j, ((x'' j : A) : F) ∈ adjoin k (Set.range x)) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω (t₂ : F)) (insert (algebraMap F Ω (t₁ : F))
        (Set.range (algebraMap F Ω ∘ x))))) := by
  obtain ⟨hreg, hess, hfr, hmem, hdom, hrsp, -, -, -⟩ := hR
  have := hreg
  have := hess
  have := hfr
  set E : IntermediateField k F := adjoin k (insert (t₂ : F) (insert (t₁ : F) (Set.range x)))
    with hE_def
  have hxE : adjoin k (Set.range x) ≤ E :=
    adjoin_le_iff.2 fun y hy => subset_adjoin k _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ hy))
  have hSE : ∀ s ∈ insert t₂ (insert t₁ (Finset.univ.image x'')), (s : F) ∈ E := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hs
    rcases hs with rfl | rfl | ⟨j, rfl⟩
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · exact hxE (hx'' j)
  have h := le_henselization_of_span_eq (Ω := Ω) hW hV hmem hdom
    (exists_sub_mem_maximalIdeal hmem hres) (Finset.insert_nonempty _ _) hrsp.1 E hSE
  have hEmap : E.map (IsScalarTower.toAlgHom k F Ω) = adjoin k (insert (algebraMap F Ω (t₂ : F))
      (insert (algebraMap F Ω (t₁ : F)) (Set.range (algebraMap F Ω ∘ x)))) := by
    rw [hE_def, IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_insert_eq,
      Set.range_comp]
    rfl
  rwa [hEmap] at h

/-- **Theorem 9.77.2, part 1, from a good ring** (Volume 9 of the handbook). Let the residue field of `V` be `k`, let the values of `x` form a basis of the value group, and let `A` be a full good ring of corank 2 with parameters `(x', t₁, t₂)` such that `x_i = u_i x'^(a_i)` with units `u_i` of `A`. Then `F ⊆ h(K₀(t₁, t₂))` with `K₀ = k(x)`, so `(F, x)` has kind (K1) with `a = t₁` and `b = t₂`. This is Steps 2 to 5 of the proof. -/
theorem isKindOne_of_isFullGoodRingTwo (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) {x : Fin m → F}
    (hx : ∀ i, x i ≠ 0) (hfree : HasFreeValues V x) (hfull : HasFullValues V x)
    {A : Subalgebra k F} {x' : Fin m → A} {t₁ t₂ : A} (hR : IsFullGoodRingTwo k V A x' t₁ t₂)
    (u : Fin m → Aˣ) (a : Matrix (Fin m) (Fin m) ℤ)
    (hxu : ∀ i, x i = ((u i : A) : F) * laurentMonomial (fun j => (x' j : F)) (a i)) :
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω (t₂ : F)) (insert (algebraMap F Ω (t₁ : F))
        (Set.range (algebraMap F Ω ∘ x))))) := by
  obtain ⟨x'', hR'', h1, -⟩ := exists_unitChange hx hfree hfull hR u a hxu
  refine le_henselization_of_isFullGoodRingTwo hW hV hres hR'' fun j => ?_
  obtain ⟨b, hb⟩ := h1 j
  rw [hb]
  exact laurentMonomial_mem_adjoin x b

end Main

/-! ### The named statement of Lemma 11.31.3 -/

section Statements

/-- **Good rings from M, the full form** (Volume 9, Lemma 11.31.3 of the handbook, with `A = k`, `Z = {x₁, …, x_m}` and `s = 2`). Let `k` be algebraically closed of characteristic `p`, and let `(F, V)` be a valued function field over `k` of rank 1 with residue field `k` and `trdeg_k F = m + 2`. Let the values of `x` form a basis of the value group, and assume M(`F`). Then `F` has a full good ring `A` of corank 2 with parameters `(x', t₁, t₂)` such that each `x_i` is a unit of `A` times a Laurent monomial in `x'`.

This is a definition of a proposition, not an axiom. It is proved: `Singularity.T5FullGoodRing.fullGoodRingOfPropertyM`, in a module that imports this one. The proof uses the monomial transform of Lemma 5.13.7 two times, and it does not use the toric input [Ful93, Section 2.6]. For corank 1 and `A = k` it is `Singularity.GoodRingMonomialOfPropertyM`, which is also proved (`Singularity.T7GoodRing.goodRingMonomialOfPropertyM`). -/
def FullGoodRingOfPropertyM (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
    (∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1) →
    (⊤ : IntermediateField k F).FG → ∀ m : ℕ, 0 < m → Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal) →
    ∀ x : Fin m → F, (∀ i, x i ≠ 0) → HasFreeValues V x → HasFullValues V x →
      HasPropertyM k V →
        ∃ (A : Subalgebra k F) (x' : Fin m → A) (t₁ t₂ : A), IsFullGoodRingTwo k V A x' t₁ t₂ ∧
          ∃ (w : Fin m → Aˣ) (a : Matrix (Fin m) (Fin m) ℤ),
            ∀ i, x i = ((w i : A) : F) * laurentMonomial (fun j => (x' j : F)) (a i)

end Statements

/-! ### Theorem 9.77.2 and its corollaries -/

section Consequences

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Theorem 9.77.2, part 2** (Volume 9 of the handbook). Let `(F, V)` be a pair of `𝒫_m` and let the values of `x` form a basis of the value group. If M(`F`) holds, then `F` has a full good ring of corank 2 with parameters `(x'', t₁, t₂)` and `k(x'') = k(x)`. This is relative to the named statement `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem exists_isFullGoodRingTwo_of_hasPropertyM (hL : FullGoodRingOfPropertyM.{u} p)
    (hp : p.Prime) (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ∃ (A : Subalgebra k F) (x'' : Fin m → A) (t₁ t₂ : A), IsFullGoodRingTwo k V A x'' t₁ t₂ ∧
      adjoin k (Set.range fun j => ((x'' j : A) : F)) = adjoin k (Set.range x) := by
  obtain ⟨A, x', t₁, t₂, hR, w, a, hxu⟩ :=
    hL hp k F V hk hV hres hfg m hm htr x hx hfree hfull hM
  obtain ⟨x'', hR'', h1, h2⟩ := exists_unitChange hx hfree hfull hR w a hxu
  exact ⟨A, x'', t₁, t₂, hR'', adjoin_range_eq_of_unitChange h1 h2⟩

/-- **Theorem 9.77.2, part 1** (Volume 9 of the handbook). Let `(F, V)` be a pair of `𝒫_m`, let the values of `x` form a basis of the value group, and let `W` lie over `V`. If M(`F`) holds, then there are `t₁, t₂ ∈ F` with `F ⊆ h(K₀(t₁, t₂))`. There is no hypothesis on `τ`, and T5-M(`m`) is not assumed. This is relative to the named statement `FullGoodRingOfPropertyM` (Lemma 11.31.3). Proposition 11.31.5 is not a hypothesis: its inclusion is `le_henselization_of_span_eq`. -/
theorem exists_le_henselization_of_hasPropertyM (hL : FullGoodRingOfPropertyM.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ∃ t₁ t₂ : F, (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
      (adjoin k (insert (algebraMap F Ω t₂) (insert (algebraMap F Ω t₁)
        (Set.range (algebraMap F Ω ∘ x))))) := by
  obtain ⟨A, x', t₁, t₂, hR, w, a, hxu⟩ :=
    hL hp k F V hk hV hres hfg m hm htr x hx hfree hfull hM
  exact ⟨t₁, t₂, isKindOne_of_isFullGoodRingTwo hW hV hres hx hfree hfull hR w a hxu⟩

/-- **Theorem 9.77.2, part 1, kind (K1)** (Volume 9 of the handbook). M(`F`) gives kind (K1), with the given value basis `x`. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem isKindOne_of_hasPropertyM (hL : FullGoodRingOfPropertyM.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    IsKindOne k W x :=
  exists_le_henselization_of_hasPropertyM hL hp hW hk hV hres hfg hm htr hx hfree hfull hM

/-- **Corollary 9.77.3, the first claim** (Volume 9 of the handbook). Off kind (K1), M fails. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem not_hasPropertyM_of_not_isKindOne (hL : FullGoodRingOfPropertyM.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (h1 : ¬ IsKindOne k W x) :
    ¬ HasPropertyM k V := fun hM =>
  h1 (isKindOne_of_hasPropertyM hL hp hW hk hV hres hfg hm htr hx hfree hfull hM)

/-- **Corollary 9.77.3, the kinds (K2), (K3) and (K4)** (Volume 9 of the handbook). M fails on each pair of kind (K2), (K3) or (K4). In particular Question 9.74.6 has the answer no at each instance. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem not_hasPropertyM_of_kinds (hL : FullGoodRingOfPropertyM.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x)
    (h : IsKindTwo k W x ∨ IsKindThree k W x ∨ IsKindFour k W x) : ¬ HasPropertyM k V := by
  refine not_hasPropertyM_of_not_isKindOne hL hp hW hk hV hres hfg hm htr hx hfree hfull ?_
  rcases h with h | h | h
  · exact h.1
  · exact h.1
  · exact h.1

/-- **Corollary 9.77.3, part 5** (Volume 9 of the handbook). If M(`F`) holds, then the pair has none of the kinds (K2), (K3) and (K4). So M on all of `𝒫_m` gives (K2) = (K3) = (K4) = ∅. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem not_kinds_of_hasPropertyM (hL : FullGoodRingOfPropertyM.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x) (hM : HasPropertyM k V) :
    ¬ IsKindTwo k W x ∧ ¬ IsKindThree k W x ∧ ¬ IsKindFour k W x :=
  (isKind_exclusive (k := k)).1
    (isKindOne_of_hasPropertyM hL hp hW hk hV hres hfg hm htr hx hfree hfull hM)

/-- **Corollary 9.77.4, part 4** (Volume 9 of the handbook). Let M hold on each pair of kind (K1), as Theorem 9.66.6, part 3, gives under (N1) and (N2). Then M(`F`) holds if and only if the pair has kind (K1). Theorem 9.66.6, part 3, and Setting G are not in Lean, so its conclusion at this pair is the hypothesis `hK1`. The other direction is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem hasPropertyM_iff_isKindOne (hL : FullGoodRingOfPropertyM.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1)
    (hres : ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1)
    (hfg : (⊤ : IntermediateField k F).FG) (hm : 0 < m)
    (htr : Algebra.trdeg k F = ((m + 2 : ℕ) : Cardinal)) (hx : ∀ i, x i ≠ 0)
    (hfree : HasFreeValues V x) (hfull : HasFullValues V x)
    (hK1 : IsKindOne k W x → HasPropertyM k V) : HasPropertyM k V ↔ IsKindOne k W x :=
  ⟨isKindOne_of_hasPropertyM hL hp hW hk hV hres hfg hm htr hx hfree hfull, hK1⟩

end Consequences

/-! ### The case list and the exchange property -/

section Words

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F}

/-- **Corollary 9.77.4, part 2, the case list** (Volume 9 of the handbook, with Proposition 9.66.7, part 4). A pair has kind (K1) if and only if it has none of the kinds (K2), (K3) and (K4). -/
theorem isKindOne_iff_not_kinds :
    IsKindOne k W x ↔ ¬ IsKindTwo k W x ∧ ¬ IsKindThree k W x ∧ ¬ IsKindFour k W x := by
  refine ⟨(isKind_exclusive (k := k)).1, fun ⟨h2, h3, h4⟩ => ?_⟩
  rcases isKind_cases (k := k) (W := W) (x := x) with h | h | h | h
  · exact h
  · exact absurd h h2
  · exact absurd h h3
  · exact absurd h h4

/-- **Corollary 9.77.3, part 3** (Volume 9 of the handbook), in abstract form. If M fails on each pair of a class, then "M holds on each pair of the class" holds if and only if the class is empty. With the class of the pairs of kind (K2) and `not_hasPropertyM_of_kinds`, this says that a positive answer to Question 9.74.6 at each instance is the same as (K2-EMPTY). -/
theorem forall_iff_isEmpty {ι : Type*} {P M : ι → Prop} (hfail : ∀ i, P i → ¬ M i) :
    (∀ i, P i → M i) ↔ ∀ i, ¬ P i :=
  ⟨fun h i hi => hfail i hi (h i hi), fun h i hi => absurd hi (h i)⟩

variable (k) in
/-- **A failure of the exchange property** (Volume 9, Definition 9.77.1, part 4, and Lemma 9.77.8, of the handbook). The elements `y, w` of `N₂ = h(ι F)` satisfy `y ∈ cl(w)`, `y ∉ cl(∅)` and `w ∉ cl(y)`. Here `cl(w)` is the closure of `K₀(w)` and `cl(∅)` is the closure of `K₀`. -/
def IsExchangeFailure (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) (y w : Ω) : Prop :=
  y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    w ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    T5Exchange.MemClosure W (adjoin k (insert w (Set.range (algebraMap F Ω ∘ x)))) y ∧
    ¬ T5Exchange.MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y ∧
    ¬ T5Exchange.MemClosure W (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) w

variable (k) in
/-- **The exchange property at a pair** (Volume 9, Definition 9.77.1, part 4, of the handbook, (EX-G) at one pair). For all `y, w ∈ N₂` with `y ∈ cl(w) \ cl(∅)` we have `w ∈ cl(y)`. -/
def HasExchangeAt (W : ValuationSubring Ω) {m : ℕ} (x : Fin m → F) : Prop :=
  ∀ y w : Ω, y ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange →
    w ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange →
    T5Exchange.MemClosure W (adjoin k (insert w (Set.range (algebraMap F Ω ∘ x)))) y →
    ¬ T5Exchange.MemClosure W (adjoin k (Set.range (algebraMap F Ω ∘ x))) y →
    T5Exchange.MemClosure W (adjoin k (insert y (Set.range (algebraMap F Ω ∘ x)))) w

/-- **Proposition 9.77.9, part 1, the first claim** (Volume 9 of the handbook, with Lemma 9.77.8). A pair with a failure of the exchange property does not have the exchange property. -/
theorem not_hasExchangeAt_of_isExchangeFailure {y w : Ω} (h : IsExchangeFailure k W x y w) :
    ¬ HasExchangeAt k W x := fun hEX =>
  h.2.2.2.2 (hEX y w h.1 h.2.1 h.2.2.1 h.2.2.2.1)

/-- **Proposition 9.77.9, part 1: (EX-G) gives (K2-EMPTY) at a pair** (Volume 9 of the handbook). Let each pair of kind (K2) have a failure of the exchange property. By Lemma 9.77.8 the normal form `(s, η)` of Proposition 9.74.5 is one, with `(y, w) = (η, s)`. Proposition 9.74.5 is not in Lean, so this is the hypothesis `hK2`. Then the exchange property at the pair excludes kind (K2). -/
theorem not_isKindTwo_of_hasExchangeAt
    (hK2 : IsKindTwo k W x → ∃ y w : Ω, IsExchangeFailure k W x y w)
    (hEX : HasExchangeAt k W x) : ¬ IsKindTwo k W x := fun h => by
  obtain ⟨y, w, hf⟩ := hK2 h
  exact not_hasExchangeAt_of_isExchangeFailure hf hEX

end Words

/-! ### Theorem 9.77.7, part 4 -/

section Dichotomy

/-- **Theorem 9.77.7, part 4** (Volume 9 of the handbook), in conditional form. Each pair of kind (K2) lies in (K2-cont) or in (K2-disc). Let a pair of (K2-cont) give a CT field, as part 2 says, and let a pair of (K2-disc) give a failure of FIN at `k(x, s)`, as part 3 (b) says. Then (CT) and FIN₍K2₎ make (K2) empty. Parts 2 and 3 rest on Theorem 9.12.2, Lemma 9.11.11 and [KT18, Lemma 2.4], and they are the hypotheses `hcont` and `hdisc`.

Warning (Section 9.104 of the handbook): the field `F_π` with `δ = 2` refutes Theorem 9.15.17, part 5 (first claim), and the forward direction of [KT18, Lemma 2.4](b) in characteristic `p`. Part 3 (b) uses them, so `hdisc` is open at `δ = 2`. The theorem is still correct as a conditional statement. -/
theorem k2Empty_of_dichotomy {ι : Type*} {K2 Cont CT FINfail : ι → Prop}
    (hcont : ∀ i, K2 i → Cont i → CT i) (hdisc : ∀ i, K2 i → ¬ Cont i → FINfail i)
    (hCT : ∀ i, ¬ CT i) (hFIN : ∀ i, ¬ FINfail i) : ∀ i, ¬ K2 i := by
  intro i hi
  by_cases hc : Cont i
  · exact hCT i (hcont i hi hc)
  · exact hFIN i (hdisc i hi hc)

end Dichotomy

/-! ### Setting G and Question 9.74.6 -/

section SettingG

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F}

/-- **The residue field in Setting G.** Let `V` contain `k`, let the values of `x` be free, and let `F` be immediate over `K₀ = k(x)`. Then the residue field of `V` is `k`. -/
theorem exists_valuation_sub_lt_of_isImmediateOver (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) :
    ∀ y ∈ V, ∃ c : k, V.valuation (y - algebraMap k F c) < 1 := by
  intro y hy
  have hy1 : V.valuation y ≤ 1 := (V.valuation_le_one_iff y).2 hy
  rcases hy1.lt_or_eq with hlt | heq
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  · obtain ⟨c, hc, hyc⟩ := hF.2 y IntermediateField.mem_top heq
    have hc1 : V.valuation c = 1 := by
      have e : c = y + -(y - c) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg, heq]), heq]
    obtain ⟨a, ha⟩ := T5Bridge.IsValueIndependent.exists_valuation_sub_lt hk hX hc hc1
    refine ⟨a, ?_⟩
    have e : y - algebraMap k F a = (y - c) + (c - algebraMap k F a) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hyc ha

/-- **The value basis in Setting G.** Let `V` contain `k`, let the values of `x` be free, and let `F` be immediate over `K₀ = k(x)`. Then the values of `x` generate the value group of `V`. -/
theorem hasFullValues_of_isImmediateOver (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hX : IsValueIndependent V x) (hF : IsImmediateOver V (adjoin k (Set.range x)) ⊤) :
    HasFullValues V x := by
  intro y hy
  obtain ⟨c, hc, hyc⟩ := hF.1 y IntermediateField.mem_top
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at hyc
    exact hy hyc
  obtain ⟨n, hn⟩ := T5Bridge.IsValueIndependent.exists_valuation_eq hk hX hc hc0
  exact ⟨n, hyc.trans hn⟩

end SettingG

section ClassOG

open T5KindsTwoToFour

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F}

/-- **Theorem 9.77.2, part 1, on (O)_G** (Volume 9 of the handbook). If a pair `(F, x)` of (O)_G has M, then it has kind (K1). The hypotheses of Lemma 11.31.3 come from Setting G: the residue field is `k`, `m > 0`, and the values of `x` form a basis of the value group. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem isKindOne_of_isClassOG_of_hasPropertyM (hL : FullGoodRingOfPropertyM.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOG k V W x) (hM : HasPropertyM k V) :
    IsKindOne k W x := by
  obtain ⟨hfg, hX, hF, htr, -⟩ := hO
  exact isKindOne_of_hasPropertyM hL hp hW hk hV
    (exists_valuation_sub_lt_of_isImmediateOver hk hX hF) hfg (pos_of_isImmediateOver hk hV hX hF)
    htr hX.1 hX.2 (hasFullValues_of_isImmediateOver hk hX hF) hM

/-- **Corollary 9.77.3 on (O)_G** (Volume 9 of the handbook). M fails on each pair of (O)_G of kind (K2), (K3) or (K4). For kind (K2) this is the answer no to Question 9.74.6 at each instance. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem not_hasPropertyM_of_isClassOG_of_kinds (hL : FullGoodRingOfPropertyM.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOG k V W x)
    (h : IsKindTwo k W x ∨ IsKindThree k W x ∨ IsKindFour k W x) : ¬ HasPropertyM k V := by
  intro hM
  have h1 := isKindOne_of_isClassOG_of_hasPropertyM hL hp hW hk hV hO hM
  obtain ⟨h2, h3, h4⟩ := (isKindOne_iff_not_kinds (k := k)).1 h1
  rcases h with h | h | h
  · exact h2 h
  · exact h3 h
  · exact h4 h

/-- **Question 9.74.6 has the answer no at each instance** (Volume 9, Corollary 9.77.3 of the handbook). M fails on each pair of (O)_G of kind (K2). This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem not_hasPropertyM_of_isClassOG_of_isKindTwo (hL : FullGoodRingOfPropertyM.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hO : IsClassOG k V W x) (h2 : IsKindTwo k W x) :
    ¬ HasPropertyM k V :=
  not_hasPropertyM_of_isClassOG_of_kinds hL hp hW hk hV hO (Or.inl h2)

/-- **(K2-EMPTY) on (O)_G** (Volume 9, Definition 9.77.1 of the handbook). No pair of (O)_G has kind (K2). This is a definition of a proposition, not an axiom. -/
def KindTwoEmptyClassOG (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F), IsClassOG k V W x → ¬ IsKindTwo k W x

/-- **Corollary 9.77.3, part 3, for Question 9.74.6** (Volume 9 of the handbook). A positive answer to Question 9.74.6 (`T5KindsTwoToFour.PropertyMKindTwo`) is the same as (K2-EMPTY) on (O)_G. So Question 9.74.6 has a positive answer only in the vacuous case. This is relative to `FullGoodRingOfPropertyM` (Lemma 11.31.3). -/
theorem propertyMKindTwo_iff_kindTwoEmptyClassOG (hL : FullGoodRingOfPropertyM.{u} p) :
    PropertyMKindTwo.{u} p ↔ KindTwoEmptyClassOG.{u} p := by
  constructor
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x hO h2
    exact not_hasPropertyM_of_isClassOG_of_isKindTwo hL hp hW hk hV hO h2
      (h hp k F Ω V W hW hk hV m x hO h2)
  · intro h hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x hO h2
    exact absurd h2 (h hp k F Ω V W hW hk hV m x hO)

end ClassOG

end T5KindOne

end Singularity
