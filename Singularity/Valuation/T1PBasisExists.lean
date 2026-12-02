/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.MonomialPBasisValues
import Singularity.Algebra.SeparatingBasis
import Mathlib.RingTheory.Unramified.Field

/-!
# The `p`-basis for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.T1DescentAssembly.PBasisExists` of the assembly of the descent. This is Volume 9, Proposition 3.55.7, parts 1 and 2, of the handbook, for a finitely generated value group.

Let `k` be an algebraically closed field, let `K/k` be a function field of transcendence degree `r + 1`, and let `V` be a valuation subring of `K` with residue field `k` and a value group of rational rank `r`. Let the values of `x_1, ..., x_r` be a basis of the value group. Then there is `t ∈ K` such that `x_1, ..., x_r, t` are algebraically independent over `k` and `K` is separable over `k(x, t)`.

## The proof

The proof follows the handbook (Volume 9, Lemmas 3.55.4 and 3.55.5, and Proposition 3.55.7).

1. The values of `x` are linearly independent over `ℤ`, and the residue field is `k`. So `x_1, ..., x_r` are algebraically independent over `k` (`Singularity.algebraicIndependent_sumElim_of_laurentMonomial`). In particular `x` is injective.
2. Let `p` be prime. The values of the monomials `x^e` with `0 ≤ e_i < p` are in different classes modulo `p Γ`. So the monomials `x^e` are linearly independent over `K^p` (Lemma 3.55.4, `Singularity.eq_zero_of_sum_pow_mul_prod_pow_eq_zero`). Since `k` is perfect, `k K^p = K^p`. So the set of the `x_i` is `p`-independent over `k` (`isPIndependent_image_of_valuation`, `isPIndependent_image`).
3. The field `K` has a `p`-basis over `k` with `r + 1` elements (`Singularity.Algebra.exists_isPBasis_of_perfectField`). So `[K : K^p]` is finite, the set of the `x_i` is in a `p`-basis `B` (`Singularity.Algebra.IsPIndependent.exists_isPBasis_superset`), and `B` has `r + 1` elements (`Singularity.Algebra.IsPBasis.card_eq`). This is Lemma 3.55.5, parts 1 and 3.
4. Let `B` be a `p`-basis of `K` over `k`, and let `E = k(B)`. The `db` for `b ∈ B` span `Ω_{K/k}` (`Singularity.Algebra.span_D_pBasis`). They map to `0` in `Ω_{K/E}`, and the map `Ω_{K/k} → Ω_{K/E}` is onto. So `Ω_{K/E} = 0`, and `K/E` is formally unramified. The extension `K/E` is finitely generated, so it is finite and separable (`Algebra.FormallyUnramified.isSeparable`). This is Lemma 3.55.5, part 2 (`isSeparable_adjoin_of_isPBasis`).
5. The set `B` is the set of the `x_i` and one more element `t`. The field `K` is algebraic over `k(x, t)`, and `r + 1` is the transcendence degree. So `x, t` are algebraically independent (`exists_option_elim_of_finset`).
6. In characteristic `0`, extend `x` to a transcendence basis of `K`. It has `r + 1` elements, and `K` is separable over `k(x, t)` because each algebraic extension in characteristic `0` is separable (`exists_finset_of_charZero`).

## Main results

* `Singularity.T1PBasisExists.isSeparable_adjoin_of_isPBasis`: a finite `p`-basis `B` of a finitely generated extension `K/k` gives a separable algebraic extension `K/k(B)`.
* `Singularity.T1PBasisExists.isPIndependent_image_of_valuation`: Lemma 3.55.4. If the values of the monomials `x^e` with `0 ≤ e_i < p` are in different classes modulo the `p`-th powers, then the `x_i` are `p`-independent over a perfect field `k`.
* `Singularity.T1PBasisExists.isPIndependent_image`: Lemma 3.55.4 for a basis of values. The `x_i` are `p`-independent over a perfect field `k`.
* `Singularity.T1PBasisExists.exists_isPBasis_superset_of_perfectField`: Lemma 3.55.5, parts 1 and 3. A finite `p`-independent set is in a `p`-basis with `trdeg_k K` elements.
* `Singularity.T1PBasisExists.pBasisExists_holds`: the hypothesis `PBasisExists p r` holds for each `p` and `r`.

## What is not proved

* The file proves only the algebraic independence and the separability, as in `PBasisExists`. The claims of Proposition 3.55.7, part 2, on immediate extensions are not proved here.
* The other seven hypotheses of `Singularity.T1DescentAssembly.DescentHypotheses` are not proved here. Target T1 is not proved here.

## References

* The handbook, Volume 9, Lemma 3.55.4, Lemma 3.55.5 and Proposition 3.55.7.
* [Mat] H. Matsumura, Commutative ring theory, Section 26.
-/

namespace Singularity

namespace T1PBasisExists

open T1DescentAssembly

universe u

/-! ### A `p`-basis is a separating transcendence basis -/

section Separable

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}

/-- **A `p`-basis gives a separable extension** (Volume 9, Lemma 3.55.5, part 2 of the handbook). Let `K/k` be finitely generated of characteristic `p`, and let `B` be a finite `p`-basis of `K` over `k`. Then `K` is separable algebraic over `k(B)`. The `db` for `b ∈ B` span `Ω_{K/k}`, so `Ω_{K/k(B)} = 0`. A finitely generated extension of fields with no differentials is finite and separable. -/
theorem isSeparable_adjoin_of_isPBasis [CharP K p] [Algebra.EssFiniteType k K] {B : Finset K}
    (hB : Singularity.Algebra.IsPBasis k p B) :
    Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K := by
  set E := IntermediateField.adjoin k (B : Set K)
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
  have hker : Submodule.span K (Set.range fun b : B => KaehlerDifferential.D k K b) ≤
      LinearMap.ker (KaehlerDifferential.map k E K K) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have hbE : (b : K) ∈ E := IntermediateField.subset_adjoin k (B : Set K) (Finset.mem_coe.mpr b.2)
    rw [SetLike.mem_coe, LinearMap.mem_ker, KaehlerDifferential.map_D, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact (KaehlerDifferential.D E K).map_algebraMap ⟨b, hbE⟩
  have h0 : ∀ η : Ω[K⁄k], KaehlerDifferential.map k E K K η = 0 := fun η =>
    LinearMap.mem_ker.mp (hker (by rw [Singularity.Algebra.span_D_pBasis hB]; trivial))
  have : Subsingleton (Ω[K⁄E]) := by
    refine ⟨fun ω ω' => ?_⟩
    obtain ⟨η, rfl⟩ := KaehlerDifferential.map_surjective k E K ω
    obtain ⟨η', rfl⟩ := KaehlerDifferential.map_surjective k E K ω'
    rw [h0, h0]
  have : Algebra.FormallyUnramified E K := ⟨this⟩
  exact Algebra.FormallyUnramified.isSeparable E K

/-- **Extension to a `p`-basis** (Volume 9, Lemma 3.55.5, parts 1 and 3 of the handbook). Let `k` be perfect, and let `K/k` be finitely generated of characteristic `p` and of transcendence degree `n`. Then each finite `p`-independent set `S` is in a `p`-basis `B` with `n` elements. -/
theorem exists_isPBasis_superset_of_perfectField [hp : Fact p.Prime] [PerfectField k] [CharP K p]
    [Algebra.EssFiniteType k K] {n : ℕ} (htr : Algebra.trdeg k K = n) {S : Finset K}
    (hS : Singularity.Algebra.IsPIndependent k p S) :
    ∃ B : Finset K, S ⊆ B ∧ Singularity.Algebra.IsPBasis k p B ∧ B.card = n := by
  obtain ⟨B₀, -, -, hB₀, hcard, -, -⟩ :=
    Singularity.Algebra.exists_isPBasis_of_perfectField (k := k) (K := K) (p := p)
  have : Module.Finite (Singularity.Algebra.pSubring (K := K) k p) K := by
    refine ⟨?_⟩
    rw [← top_le_iff.mp hB₀.2]
    exact Submodule.fg_span (Set.finite_range _)
  obtain ⟨B, hSB, hB⟩ := hS.exists_isPBasis_superset
  refine ⟨B, hSB, hB, ?_⟩
  rw [hB.card_eq hp.out.two_le hB₀]
  exact_mod_cast hcard.symm.trans htr

end Separable

/-! ### The basis of values is `p`-independent -/

section Values

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {p r : ℕ}

/-- The value of a Laurent monomial is the product of the powers of the values. -/
theorem valuation_laurentMonomial (v : Valuation K Γ₀) (x : Fin r → K) (a : Fin r → ℤ) :
    v (laurentMonomial x a) = ∏ i, v (x i) ^ a i := by
  simp only [laurentMonomial, map_prod, map_zpow₀]

/-- **Lemma 3.55.4** (Volume 9 of the handbook). Let `k` be perfect of characteristic `p`. Let `x_1, ..., x_r` be nonzero and injective, and let the values of the monomials `x^e` with `0 ≤ e_i < p` be in different classes modulo the `p`-th powers of the values. Then the set of the `x_i` is `p`-independent over `k`. A relation `∑_e φ_e^p x^e = 0` has each `φ_e = 0` (`Singularity.eq_zero_of_sum_pow_mul_prod_pow_eq_zero`), and `k K^p = K^p`. -/
theorem isPIndependent_image_of_valuation [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    [DecidableEq K] (v : Valuation K Γ₀) {x : Fin r → K} (hx0 : ∀ i, x i ≠ 0)
    (hxp : ∀ e e' : Fin r → Fin p, e ≠ e' → ∀ c : K, c ≠ 0 →
      ∏ i, v (x i) ^ (e i : ℕ) ≠ v c ^ p * ∏ i, v (x i) ^ (e' i : ℕ))
    (hinj : Function.Injective x) :
    Singularity.Algebra.IsPIndependent k p (Finset.univ.image x) := by
  -- The monomials `x^β` are linearly independent over `k K^p = K^p`.
  have hw : LinearIndependent (Singularity.Algebra.pSubring (K := K) k p)
      (fun β : Fin r → Fin p => ∏ i, x i ^ (β i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg β
    have hmem : ∀ γ, ((g γ : Singularity.Algebra.pSubring (K := K) k p) : K) ∈
        (frobenius K p).range := fun γ => by
      rw [← Singularity.Algebra.pSubring_eq_frobenius_range (k := k)]
      exact (g γ).2
    choose φ hφ using fun γ => RingHom.mem_range.mp (hmem γ)
    have hsum : ∑ γ, φ γ ^ p * ∏ i, x i ^ (γ i : ℕ) = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Subring.smul_def, smul_eq_mul, ← hφ γ, frobenius_def]
    have h := eq_zero_of_sum_pow_mul_prod_pow_eq_zero v
      (fun i => (Valuation.ne_zero_iff v).mpr (hx0 i)) hxp hsum β
    apply Subtype.ext
    rw [← hφ β, frobenius_def, h, zero_pow (NeZero.ne p)]
    rfl
  -- Transport along the bijection `Fin r ≃ {x_1, ..., x_r}`.
  set S := Finset.univ.image x
  let e : Fin r ≃ S := Equiv.ofBijective (fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
    ⟨fun i j h => hinj (congrArg Subtype.val h), fun b => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp b.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hcomp : Singularity.Algebra.pMonomial (p := p) S =
      (fun β : Fin r → Fin p => ∏ i, x i ^ (β i : ℕ)) ∘ fun α => α ∘ e := by
    funext α
    simp only [Singularity.Algebra.pMonomial, Function.comp_apply]
    exact (Fintype.prod_equiv e _ _ fun i => rfl).symm
  unfold Singularity.Algebra.IsPIndependent
  rw [hcomp]
  refine hw.comp _ fun α α' h => funext fun b => ?_
  have := congrFun h (e.symm b)
  simpa using this

/-- **Lemma 3.55.4 for a basis of values** (Volume 9 of the handbook). Let `k` be perfect of characteristic `p`. Let `x_1, ..., x_r` be nonzero and injective, let the values of the Laurent monomials `x^a` with `a ≠ 0` not be `1`, and let each value be the value of a Laurent monomial. Then the set of the `x_i` is `p`-independent over `k`. The values of `x^e φ^p` with `0 ≤ e_i < p` are in different classes modulo `p Γ`, so a relation `∑_e φ_e^p x^e = 0` has each `φ_e = 0`. -/
theorem isPIndependent_image [Fact p.Prime] [CharP k p] [PerfectRing k p] [CharP K p]
    [DecidableEq K] (v : Valuation K Γ₀) {x : Fin r → K} (hx0 : ∀ i, x i ≠ 0)
    (hind : ∀ a : Fin r → ℤ, v (laurentMonomial x a) = 1 → a = 0)
    (hval : ∀ y : K, y ≠ 0 → ∃ a : Fin r → ℤ, v y = v (laurentMonomial x a))
    (hinj : Function.Injective x) :
    Singularity.Algebra.IsPIndependent k p (Finset.univ.image x) := by
  have hgen : ∀ y : K, y ≠ 0 → ∃ n : Fin r → ℤ, v y = ∏ i, v (x i) ^ n i := by
    intro y hy
    obtain ⟨a, ha⟩ := hval y hy
    exact ⟨a, ha.trans (valuation_laurentMonomial v x a)⟩
  have hfree : ∀ n n' : Fin r → ℤ, ∏ i, v (x i) ^ n i = ∏ i, v (x i) ^ n' i → n = n' := by
    intro n n' h
    have hne : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).mpr (hx0 i)
    have h1 : v (laurentMonomial x (n - n')) = 1 := by
      rw [valuation_laurentMonomial]
      simp only [Pi.sub_apply, zpow_sub₀ (hne _)]
      rw [Finset.prod_div_distrib, h, div_self]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hne i)
    exact sub_eq_zero.mp (hind _ h1)
  exact isPIndependent_image_of_valuation v hx0
    (prod_valuation_pow_ne_pow_mul_prod_of_free v x hx0 hgen hfree) hinj

end Values

/-! ### The extra element `t` -/

section Finish

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- Let `B` be a finite set with `r + 1` elements that contains `x_1, ..., x_r`, with `x` injective, let `K` be separable over `k(B)`, and let `trdeg_k K = r + 1`. Then `B = {x_1, ..., x_r, t}` for some `t`, the elements `x, t` are algebraically independent over `k`, and `K` is separable over `k(x, t)`. -/
theorem exists_option_elim_of_finset {x : Fin r → K} (hx : Function.Injective x)
    (htr : Algebra.trdeg k K = (r + 1 : ℕ)) {B : Finset K} (hsub : ∀ i, x i ∈ B)
    (hcard : B.card = r + 1)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K) :
    ∃ t : K, AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (insert t (Set.range x))) K := by
  classical
  set S := Finset.univ.image x
  have hcx : S.card = r := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  have hSB : S ⊆ B := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hb
    exact hsub i
  have hd : (B \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hSB, hcard, hcx]
    omega
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hd
  have hB : (B : Set K) = insert t (Set.range x) := by
    ext b
    constructor
    · intro hb
      by_cases hbx : b ∈ Set.range x
      · exact Or.inr hbx
      · left
        have hbS : b ∉ S := fun h => hbx (by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
          exact ⟨i, hi⟩)
        have : b ∈ B \ S := Finset.mem_sdiff.mpr ⟨hb, hbS⟩
        rw [ht] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | ⟨i, rfl⟩)
      · have : b ∈ B \ S := by
          rw [ht]
          exact Finset.mem_singleton_self b
        exact (Finset.mem_sdiff.mp this).1
      · exact hsub i
  have hsep' : Algebra.IsSeparable (IntermediateField.adjoin k (insert t (Set.range x))) K :=
    Singularity.Algebra.isSeparable_adjoin_of_eq hB
  refine ⟨t, ?_, hsep'⟩
  have hrange : Set.range (fun o : Option (Fin r) => o.elim t x) = insert t (Set.range x) :=
    Option.range_elim t x
  have : Algebra.IsAlgebraic
      (IntermediateField.adjoin k (Set.range fun o : Option (Fin r) => o.elim t x)) K := by
    rw [hrange]
    infer_instance
  have : Algebra.IsAlgebraic
      (Algebra.adjoin k (Set.range fun o : Option (Fin r) => o.elim t x)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k _ ?_).1
  rw [htr]
  simp

/-- **The case of characteristic `0`.** Let `K/k` be finitely generated of characteristic `0` and of transcendence degree `r + 1`, and let `x_1, ..., x_r` be algebraically independent over `k`. Then there is a finite set `B` with `r + 1` elements that contains the `x_i`, such that `K` is separable over `k(B)`. -/
theorem exists_finset_of_charZero [CharZero k] {x : Fin r → K} (hx : AlgebraicIndependent k x)
    (htr : Algebra.trdeg k K = (r + 1 : ℕ)) :
    ∃ B : Finset K, (∀ i, x i ∈ B) ∧ B.card = r + 1 ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (B : Set K)) K := by
  obtain ⟨s, hxs, hs⟩ := exists_isTranscendenceBasis_superset (R := k) (A := K)
    (s := Set.range x) hx.to_subtype_range
  have hmk : Cardinal.mk s = (r + 1 : ℕ) := hs.cardinalMk_eq_trdeg.trans htr
  obtain ⟨B, hBs, hBc⟩ := Cardinal.mk_set_eq_nat_iff_finset.mp hmk
  refine ⟨B, fun i => ?_, hBc, ?_⟩
  · rw [← Finset.mem_coe, hBs]
    exact hxs ⟨i, rfl⟩
  · have halg := hs.isAlgebraic_field
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, ← hBs] at halg
    have : CharZero (IntermediateField.adjoin k (B : Set K)) :=
      charZero_of_injective_algebraMap (algebraMap k _).injective
    infer_instance

end Finish

/-! ### The hypothesis `PBasisExists` -/

/-- A basis of values is algebraically independent over `k`. The values of the `x_i` are linearly independent over `ℤ`, and the valuation is trivial on `k`. -/
theorem algebraicIndependent_of_isValueBasis {k K : Type*} [Field k] [Field K] [Algebra k K]
    {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {n : ℕ} {x : Fin n → K}
    (hx : IsValueBasis V x) : AlgebraicIndependent k x := by
  have hy : AlgebraicIndependent k (fun j : Empty => IsLocalRing.residue V (Empty.elim j : V)) :=
    algebraicIndependent_empty_type
  have := algebraicIndependent_sumElim_of_laurentMonomial (k := k) (V := V)
    (y := (Empty.elim : Empty → V)) hx.ne_zero hx.independent hy
  exact this.comp Sum.inl Sum.inl_injective

/-- **The `p`-basis** (Volume 9, Proposition 3.55.7, parts 1 and 2 of the handbook). The hypothesis `PBasisExists p r` of the assembly of the descent holds. In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group. Then there is `t ∈ K` such that `x_1, ..., x_r, t` are algebraically independent over `k` and `K` is separable over `k(x, t)`. For `p` prime, `(x, t)` is a `p`-basis of `K`. -/
theorem pBasisExists_holds (p r : ℕ) : PBasisExists.{u} p r := by
  intro k K _ _ _ _ _ V _ _ hT x hx
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hT.isFunctionField
  have hind : AlgebraicIndependent k x := algebraicIndependent_of_isValueBasis hx
  have hinj : Function.Injective x := hind.injective
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have := Fact.mk hp
    have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    classical
    obtain ⟨B, hSB, hB, hcard⟩ := exists_isPBasis_superset_of_perfectField (k := k) hT.trdeg
      (isPIndependent_image (k := k) V.valuation hx.ne_zero hx.independent hx.value hinj)
    exact exists_option_elim_of_finset hinj hT.trdeg
      (fun i => hSB (Finset.mem_image_of_mem x (Finset.mem_univ i))) hcard
      (isSeparable_adjoin_of_isPBasis hB)
  · have : CharZero k := CharP.charP_to_charZero k
    obtain ⟨B, hsub, hcard, hsep⟩ := exists_finset_of_charZero hind hT.trdeg
    exact exists_option_elim_of_finset hinj hT.trdeg hsub hcard hsep

end T1PBasisExists

end Singularity
