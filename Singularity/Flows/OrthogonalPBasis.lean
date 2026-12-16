/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.FrobeniusExtension
import Singularity.Flows.PBasis
import Singularity.Monomialization.PBasis.Infinite

/-!
# Orthogonal `p`-bases

This file completes Proposition 19.3.2 of Volume 10 of the handbook, whose parts (a), (b) and the first claim of (c) are in `Singularity.Flows.PBasis`. Let `v` be a rank one valuation of a field `K` of characteristic `p`, and let `τ_1, ..., τ_e` and the lifts `ℓ(y)`, `y ∈ T`, of a `p`-basis `T` of `κ_v` form an initial-form `p`-basis (`Singularity.IsInitialFormPBasis`). A finite `p`-basis `τ` of `K` is *orthogonal* if `|∑_I τ^I a_I^p| = max_I |τ^I a_I^p|` for all coefficients `a_I`.

## Main definitions

* `Singularity.IsOrthogonalPBasis p v τ`: `τ` is a finite `p`-basis of `K` and it is orthogonal for `v`.

## Main results

* `Singularity.exists_isPBasisSet_superset_initialForm`: Proposition 19.3.2(c), second claim. The elements `τ_i, ℓ(y)` of an initial-form `p`-basis are distinct and lie in a `p`-basis of `K`.
* `Singularity.exists_valuation_sub_sum_initialMonomial_lt`: Proposition 19.3.2(d). For `f ≠ 0` there are `a_j` with `|f - ∑_j a_j^p m_j| < |f|`, where `m_j` runs over the monomials of the initial-form `p`-basis.
* `Singularity.exists_isOrthogonalPBasis_iff`: Proposition 19.3.2(e). For a function field over an F-finite field and a valuation trivial on the constants, `K` has an orthogonal `p`-basis if and only if `δ(v) = 0`.
* `Singularity.not_isOrthogonalPBasis_of_corank_pos`: Proposition 19.3.2(e), last claim. No `p`-basis of `K` is orthogonal when `cork(v) > 0`.

## Proof

The book's. For (c), the monomials of the initial-form `p`-basis are linearly independent over `K^p` (`Singularity.linearIndependent_initialMonomial`), which makes the set of its elements `p`-independent, and a `p`-independent set lies in a `p`-basis (`Singularity.IsPIndependentSet.exists_isPBasisSet_superset`). For (d), the class of `v(f)` in `Γ_v / pΓ_v` is that of a monomial `τ^I`, so `f = τ^I c^p u` with `u` a unit, and the residue of `u` is a combination of the monomials of `T` with coefficients in `κ_v^p`. For (e), if `δ(v) = 0` the initial-form `p`-basis has `trdeg_k K + pdeg k` elements, so its monomials span `K` over `K^p` and it is an orthogonal `p`-basis by (b). Conversely, the monomials of an orthogonal `p`-basis with the same class in `Γ_v / pΓ_v` give residues that are linearly independent over `κ_v^p`, so there are at most `p^{e'(v)} p^{s'(v)}` monomials and `δ(v) ≤ 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing Module Singularity.Algebra

open scoped TensorProduct

universe u

namespace Singularity

section Family

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {σ : Type*} [Fintype σ]

/-- If the monomials `∏_s x_s^{α_s}`, `α_s < p`, of a finite family are linearly independent over `K^p`, the family is injective. -/
theorem injective_of_linearIndependent_prod_pow {x : σ → K}
    (hx : LinearIndependent (frobenius K p).fieldRange fun α : σ → Fin p => ∏ s, x s ^ (α s : ℕ)) :
    Function.Injective x := by
  classical
  let e : σ → σ → Fin p := fun r s => if s = r then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩
  have h1 : ∀ r, ∏ s, x s ^ (e r s : ℕ) = x r := fun r => by
    rw [Finset.prod_eq_single r (fun s _ hs => by simp [e, hs])
      (fun h => absurd (Finset.mem_univ r) h)]
    simp [e]
  intro s t hst
  by_contra hne
  have h := congrFun (hx.injective (show ∏ r, x r ^ (e s r : ℕ) = ∏ r, x r ^ (e t r : ℕ) by
    rw [h1, h1, hst])) s
  simp [e, hne] at h

/-- If the monomials `∏_s x_s^{α_s}`, `α_s < p`, of a finite family are linearly independent over `K^p`, the set of its members is `p`-independent. -/
theorem isPIndependentSet_range_of_linearIndependent {x : σ → K}
    (hx : LinearIndependent (frobenius K p).fieldRange fun α : σ → Fin p => ∏ s, x s ^ (α s : ℕ)) :
    IsPIndependentSet (⊥ : Subfield K) p (Set.range x) := by
  classical
  have hinj := injective_of_linearIndependent_prod_pow hx
  let e : σ ≃ (Finset.univ.image x) := Equiv.ofBijective
    (fun s => ⟨x s, Finset.mem_image_of_mem x (Finset.mem_univ s)⟩)
    ⟨fun s t h => hinj (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨s, rfl⟩⟩
  have hrange : Set.range x = ((Finset.univ.image x : Finset K) : Set K) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hrange, isPIndependentSet_coe_iff, IsPIndependent,
    linearIndependent_subring_congr (pSubring_bot p)]
  have hM : pMonomial (p := p) (Finset.univ.image x) =
      (fun α : σ → Fin p => ∏ s, x s ^ (α s : ℕ)) ∘ fun β => β ∘ e := by
    funext β
    simp only [pMonomial, Function.comp_apply]
    exact (Fintype.prod_equiv e (fun s => x s ^ (β (e s) : ℕ)) (fun b => (b : K) ^ (β b : ℕ))
      fun s => rfl).symm
  have hx' : LinearIndependent (frobenius K p).range fun α : σ → Fin p => ∏ s, x s ^ (α s : ℕ) :=
    hx
  rw [hM]
  exact hx'.comp _ fun β β' h => funext fun b => by simpa using congrFun h (e.symm b)

end Family

section InitialForm

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {p : ℕ} {ι : Type*} [Fintype ι]

/-- The monomials of the family `τ, ℓ(T)` indexed by `ι ⊕ T` are the monomials `initialMonomial`. -/
theorem prod_sumElim_pow (τ : ι → K) {T : Finset (ResidueField v.valuationSubring)}
    (ℓ : ResidueField v.valuationSubring → v.valuationSubring) (α : ι ⊕ T → Fin p) :
    ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ) =
      initialMonomial τ ℓ (Equiv.sumArrowEquivProdArrow ι T (Fin p) α) := by
  rw [Fintype.prod_sum_type]
  rfl

/-- The monomials of an initial-form `p`-basis `τ, ℓ(T)`, written as one family indexed by `ι ⊕ T`, are linearly independent over `K^p`. -/
theorem linearIndependent_prod_sumElim [Fact p.Prime] [CharP K p] {τ : ι → K}
    (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : LinearIndependent (ZMod p) fun i => valueClass v.valuationSubring p (τ i))
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) :
    LinearIndependent (frobenius K p).fieldRange
      fun α : ι ⊕ T → Fin p => ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ) := by
  have h := (linearIndependent_initialMonomial hτ0 hτ hT hℓ).comp _
    (Equiv.sumArrowEquivProdArrow ι T (Fin p)).injective
  convert h using 1
  funext α
  exact prod_sumElim_pow τ ℓ α

/-- **Proposition 19.3.2(c)**, second claim. The elements `τ_i` and `ℓ(y)`, `y ∈ T`, of an initial-form `p`-basis are distinct, and they lie in a `p`-basis of `K`. -/
theorem exists_isPBasisSet_superset_initialForm [Fact p.Prime] [CharP K p] {τ : ι → K}
    (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : LinearIndependent (ZMod p) fun i => valueClass v.valuationSubring p (τ i))
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) :
    Function.Injective (Sum.elim τ fun y : T => (ℓ y : K)) ∧
      ∃ B : Set K, Set.range (Sum.elim τ fun y : T => (ℓ y : K)) ⊆ B ∧
        IsPBasisSet (⊥ : Subfield K) p B :=
  ⟨injective_of_linearIndependent_prod_pow (linearIndependent_prod_sumElim hτ0 hτ hT hℓ),
    (isPIndependentSet_range_of_linearIndependent
      (linearIndependent_prod_sumElim hτ0 hτ hT hℓ)).exists_isPBasisSet_superset⟩

/-- Two nonzero elements with the same class in `Γ_v / pΓ_v` differ in value by a `p`-th power: `|x| = |y| |c|^p` for some `c ≠ 0`. -/
theorem exists_valuation_eq_mul_pow_of_valueClass_eq {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : valueClass v.valuationSubring p x = valueClass v.valuationSubring p y) :
    ∃ c : K, c ≠ 0 ∧ v x = v y * v c ^ p := by
  set V := v.valuationSubring
  have hxy : x * y⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
  have h1 : valueClass V p (x * y⁻¹) = 0 := by
    have h2 := valueClass_mul (V := V) (p := p) hxy hy
    rw [inv_mul_cancel_right₀ hy, h] at h2
    calc valueClass V p (x * y⁻¹)
        = valueClass V p (x * y⁻¹) + valueClass V p y - valueClass V p y :=
          (add_sub_cancel_right _ _).symm
      _ = 0 := by rw [← h2, sub_self]
  rw [valueClass, dite_eq_right hxy] at h1
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  obtain ⟨c, hc⟩ := V.valuation_surjective ((Additive.toMul g : V.ValueGroupˣ) : V.ValueGroup)
  have hc0 : c ≠ 0 := fun h0 => (Additive.toMul g).ne_zero (by rw [← hc, h0, map_zero])
  have hpow : V.valuation (x * y⁻¹) = V.valuation (c ^ p) := by
    have h3 := congrArg (fun z => ((Additive.toMul z : V.ValueGroupˣ) : V.ValueGroup)) hg
    simp only [LinearMap.lsmul_apply, natCast_zsmul, toMul_nsmul, Units.val_pow_eq_pow_val,
      toMul_ofMul, Units.val_mk0] at h3
    rw [← h3, map_pow, hc]
  have key : V.valuation x = V.valuation (y * c ^ p) := by
    have h4 := congrArg (· * V.valuation y) hpow
    simp only [← map_mul] at h4
    rwa [inv_mul_cancel_right₀ hy, mul_comm] at h4
  refine ⟨c, hc0, ?_⟩
  rw [← map_pow, ← map_mul]
  exact (Valuation.IsEquiv.eq_iff v.isEquiv_valuation_valuationSubring).2 key

open scoped Classical in
/-- **Proposition 19.3.2(d).** Let the classes of the values of the nonzero `τ_i` span `Γ_v / pΓ_v`, let `T` be a `p`-basis of `κ_v` and let `ℓ` lift the residues. For every `f ≠ 0` there are `a_j` with `|f - ∑_j a_j^p m_j| < |f|`, where `m_j` runs over the monomials `τ^I ∏_y ℓ(y)^{β(y)}`. -/
theorem exists_valuation_sub_sum_initialMonomial_lt [hp : Fact p.Prime] [CharP K p] {τ : ι → K}
    (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : Submodule.span (ZMod p) (Set.range fun i => valueClass v.valuationSubring p (τ i)) = ⊤)
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPBasis (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) {f : K} (hf : f ≠ 0) :
    ∃ a : (ι → Fin p) × (T → Fin p) → K, v (f - ∑ j, a j ^ p * initialMonomial τ ℓ j) < v f := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : CharP (ResidueField v.valuationSubring) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue v.valuationSubring),
      show (p : v.valuationSubring) = 0 from Subtype.ext (by simp),
      map_zero])
  -- The class of `f` is that of a monomial `τ^I`.
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1
    (by rw [hτ]; exact Submodule.mem_top : valueClass v.valuationSubring p f ∈
      Submodule.span (ZMod p) (Set.range fun i => valueClass v.valuationSubring p (τ i)))
  obtain ⟨I, hI⟩ : ∃ I : ι → Fin p, ∀ i, ((I i : ℕ) : ZMod p) = c i :=
    ⟨fun i => ⟨(c i).val, ZMod.val_lt _⟩, fun i => ZMod.natCast_zmod_val _⟩
  set m := ∏ i, τ i ^ (I i : ℕ) with hm
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hτ0 i)
  have hcls : valueClass v.valuationSubring p f = valueClass v.valuationSubring p m := by
    rw [hm, valueClass_prod_pow hτ0, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), hI]
  obtain ⟨d, hd0, hd⟩ := exists_valuation_eq_mul_pow_of_valueClass_eq hf hm0 hcls
  -- So `f = w u` with `w = τ^I d^p` and `u` a unit.
  set w := m * d ^ p with hw
  have hw0 : w ≠ 0 := mul_ne_zero hm0 (pow_ne_zero _ hd0)
  have hvw : v w = v f := by rw [hw, map_mul, map_pow, hd]
  have hu : v (w⁻¹ * f) = 1 := by
    rw [map_mul, map_inv₀, hvw, inv_mul_cancel₀ ((Valuation.ne_zero_iff v).2 hf)]
  let u : v.valuationSubring := ⟨w⁻¹ * f, (v.mem_valuationSubring_iff _).2 hu.le⟩
  -- The residue of `u` is a combination of the monomials of `T` over `κ_v^p`.
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (hT.2 (Submodule.mem_top : residue v.valuationSubring u ∈ ⊤))
  have hr' : ∀ β, ∃ s : ResidueField v.valuationSubring, s ^ p = (r β : ResidueField v.valuationSubring) := fun β => by
    obtain ⟨s, hs⟩ := (pSubring_bot (K := ResidueField v.valuationSubring) p).le (r β).2
    exact ⟨s, by rw [← hs, frobenius_def]⟩
  choose s hs using hr'
  have hres : residue v.valuationSubring (u - ∑ β, ℓ (s β) ^ p * ∏ y : T, ℓ y ^ (β y : ℕ)) = 0 := by
    rw [map_sub, ← hr, sub_eq_zero, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Subring.smul_def, smul_eq_mul, ← hs β, map_mul, map_pow, hℓ, map_prod, pMonomial]
    simp only [map_pow, hℓ]
  have hlt : v (w⁻¹ * f - ∑ β, (ℓ (s β) : K) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ)) < 1 := by
    have h := v.mem_maximalIdeal_iff.1 ((residue_eq_zero_iff _).1 hres)
    push_cast [u] at h
    exact h
  refine ⟨fun j => if j.1 = I then d * (ℓ (s j.2) : K) else 0, ?_⟩
  have hsum : ∑ j, (if j.1 = I then d * (ℓ (s j.2) : K) else 0) ^ p * initialMonomial τ ℓ j =
      w * ∑ β, (ℓ (s β) : K) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single I, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun β _ => ?_
      simp only [initialMonomial, ↓reduceIte, hw, hm]
      ring
    · intro I' _ hI'
      exact Finset.sum_eq_zero fun β _ => by
        simp only [hI', ↓reduceIte, zero_pow hp.out.ne_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ I) h
  beta_reduce
  rw [hsum]
  calc v (f - w * ∑ β, (ℓ (s β) : K) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ))
      = v (w * (w⁻¹ * f - ∑ β, (ℓ (s β) : K) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ))) := by
        rw [mul_sub, mul_inv_cancel_left₀ hw0]
    _ = v w * v (w⁻¹ * f - ∑ β, (ℓ (s β) : K) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ)) :=
        map_mul _ _ _
    _ < v w * 1 := mul_lt_mul_of_pos_left hlt ((Valuation.pos_iff v).2 hw0)
    _ = v f := by rw [mul_one, hvw]

end InitialForm

section Orthogonal

variable {K : Type*} [Field K] (p : ℕ) [ExpChar K p] (v : Valuation K ℝ≥0) {σ : Type*} [Fintype σ]
  [DecidableEq σ]

/-- **Orthogonal `p`-bases**, Section 19.3. The finite family `τ` is a `p`-basis of `K` and it is orthogonal for `v`: `|∑_I τ^I a_I^p| = max_I |τ^I a_I^p|` for all coefficients `a_I`, `I ∈ {0, ..., p - 1}^σ`. -/
def IsOrthogonalPBasis (τ : σ → K) : Prop :=
  IsAbsolutePBasis p τ ∧ ∀ a : (σ → Fin p) → K,
    v (∑ α, a α ^ p * ∏ i, τ i ^ (α i : ℕ)) =
      Finset.univ.sup fun α => v (a α ^ p * ∏ i, τ i ^ (α i : ℕ))

end Orthogonal

section Defect

variable {p : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP k p]
  [CharP K p]

/-- **Proposition 19.3.2(e)**, existence. If `δ(v) = 0`, an initial-form `p`-basis is an orthogonal `p`-basis of `K`. -/
theorem exists_isOrthogonalPBasis_of_frobeniusDefect_eq_zero (hk : IsFFiniteField k p)
    (hK : IsFunctionField k K) (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring]
    [IsScalarTower k v.valuationSubring K] (h : frobeniusDefect p k v.valuationSubring = 0) :
    ∃ (σ : Type u) (_ : Fintype σ) (_ : DecidableEq σ) (τ : σ → K), IsOrthogonalPBasis p v τ := by
  classical
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨τ, T, hτ0, hτ, -, hT⟩ := exists_isInitialFormPBasis hk hK v
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ResidueField v.valuationSubring → v.valuationSubring, ∀ y, residue v.valuationSubring (ℓ y) = y :=
    ⟨fun y => (residue_surjective y).choose, fun y => (residue_surjective y).choose_spec⟩
  have hli := linearIndependent_prod_sumElim hτ0 hτ hT.1 hℓ
  -- The family has `trdeg_k K + pdeg k` members, so its monomials span `K` over `K^p`.
  have hs : (pDegree (ResidueField v.valuationSubring) p).toNat = T.card := by
    rw [IsPBasis.pDegree_eq hT, ENat.toNat_natCast]
  have hN : (Algebra.trdeg k K).toNat + (pDegree k p).toNat =
      frobeniusValueNumber p v.valuationSubring + T.card := by
    rw [frobeniusDefect, hs] at h
    omega
  have hfin := finrank_frobenius_fieldRange_eq_pow_trdeg_add (K := K) hk
  have : FiniteDimensional (frobenius K p).fieldRange K := Module.finite_of_finrank_pos (by
    rw [hfin]
    exact pow_pos hp.out.pos _)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by
    simp only [hfin, hN, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe])
  refine ⟨_, inferInstance, inferInstance, Sum.elim τ fun y : T => (ℓ y : K), ⟨hli, hspan⟩, fun a => ?_⟩
  -- Orthogonality is Proposition 19.3.2(b), after reindexing.
  let e := Equiv.sumArrowEquivProdArrow (Fin (frobeniusValueNumber p v.valuationSubring)) T (Fin p)
  have hb : v (∑ j, (a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) =
      Finset.univ.sup fun j => v ((a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) := by
    convert valuation_sum_initialMonomial hτ0 hτ hT.1 hℓ (a ∘ e.symm)
  have hterm : ∀ α : Fin (frobeniusValueNumber p v.valuationSubring) ⊕ T → Fin p,
      a α ^ p * ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ) =
        (a ∘ e.symm) (e α) ^ p * initialMonomial τ ℓ (e α) := fun α => by
    rw [prod_sumElim_pow, Function.comp_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_equiv e (fun α => a α ^ p *
      ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ))
    (fun j => (a ∘ e.symm) j ^ p * initialMonomial τ ℓ j) hterm, hb]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun α _ => ?_)
  · rw [← e.apply_symm_apply j, ← hterm]
    exact Finset.le_sup (f := fun α => v (a α ^ p *
      ∏ s, Sum.elim τ (fun y : T => (ℓ y : K)) s ^ (α s : ℕ))) (Finset.mem_univ _)
  · rw [hterm]
    exact Finset.le_sup (f := fun j => v ((a ∘ e.symm) j ^ p * initialMonomial τ ℓ j))
      (Finset.mem_univ _)

/-- **Proposition 19.3.2(e)**, the count. If `K` has an orthogonal `p`-basis, then `δ(v) = 0`. The monomials of the `p`-basis whose values have the same class in `Γ_v / pΓ_v` give residues that are linearly independent over `κ_v^p`, so there are at most `p^{e'(v)} p^{s'(v)}` monomials. -/
theorem frobeniusDefect_eq_zero_of_isOrthogonalPBasis (hk : IsFFiniteField k p)
    (hK : IsFunctionField k K) (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring]
    [IsScalarTower k v.valuationSubring K] {σ : Type*} [Fintype σ] [DecidableEq σ] {τ : σ → K}
    (hτ : IsOrthogonalPBasis p v τ) : frobeniusDefect p k v.valuationSubring = 0 := by
  classical
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨hr, hs⟩ := Cardinal.add_lt_aleph0_iff.mp
    ((abhyankar_inequality (k := k) v.valuationSubring).trans_lt (trdeg_lt_aleph0 k K))
  rw [(TensorProduct.isBaseChange ℤ (Additive v.valuationSubring.ValueGroupˣ) ℚ).rank_eq] at hr
  have : Module.Finite (ZMod p) (ModN (Additive v.valuationSubring.ValueGroupˣ) p) :=
    finite_modN_of_rank_lt_aleph0 (p := p) hr
  have hκ : IsFFiniteField (ResidueField v.valuationSubring) p := pDegree_lt_top_iff.1
    ((pDegree_le_trdeg_add hk hs).trans_lt
      (ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.mpr hk⟩))
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ResidueField v.valuationSubring → v.valuationSubring, ∀ y, residue v.valuationSubring (ℓ y) = y :=
    ⟨fun y => (residue_surjective y).choose, fun y => (residue_surjective y).choose_spec⟩
  obtain ⟨M, hM⟩ : ∃ M : (σ → Fin p) → K, ∀ α, M α = ∏ i, τ i ^ (α i : ℕ) := ⟨_, fun _ => rfl⟩
  have hM0 : ∀ α, M α ≠ 0 := fun α => by
    rw [hM]
    exact hτ.1.1.ne_zero α
  have hτ2 : ∀ a : (σ → Fin p) → K, v (∑ β, a β ^ p * M β) =
      Finset.univ.sup fun β => v (a β ^ p * M β) := fun a => by
    simp only [hM]
    exact hτ.2 a
  -- Each class in `Γ_v / pΓ_v` is the class of at most `p^{s'(v)}` monomials.
  have hfib : ∀ C, (Finset.univ.filter fun α => valueClass v.valuationSubring p (M α) = C).card ≤
      p ^ (pDegree (ResidueField v.valuationSubring) p).toNat := by
    intro C
    set F := Finset.univ.filter fun α => valueClass v.valuationSubring p (M α) = C
    rcases F.eq_empty_or_nonempty with hF | ⟨α₀, hα₀⟩
    · rw [hF, Finset.card_empty]
      exact Nat.zero_le _
    have hc : ∀ α ∈ F, ∃ c : K, c ≠ 0 ∧ v (M α) = v (M α₀) * v c ^ p := fun α hα =>
      exists_valuation_eq_mul_pow_of_valueClass_eq (hM0 α) (hM0 α₀)
        ((Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hα₀).2.symm)
    choose! c hc0 hcv using hc
    let w : F → K := fun α => (M α₀ * c α ^ p)⁻¹ * M α
    have hw : ∀ α : F, v (w α) = 1 := fun α => by
      rw [map_mul, map_inv₀, map_mul, map_pow, ← hcv α α.2, inv_mul_cancel₀ ((Valuation.ne_zero_iff v).2 (hM0 α))]
    let u : F → v.valuationSubring := fun α => ⟨w α, (v.mem_valuationSubring_iff _).2 (hw α).le⟩
    have hli : LinearIndependent (frobenius (ResidueField v.valuationSubring) p).fieldRange
        fun α : F => residue v.valuationSubring (u α) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg α
      by_contra hgα
      choose s hs using fun β => RingHom.mem_fieldRange.1 (g β).2
      have hres : residue v.valuationSubring (∑ β, ℓ (s β) ^ p * u β) = 0 := by
        rw [← hg, map_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [map_mul, map_pow, hℓ, Subfield.smul_def, smul_eq_mul, ← hs β, frobenius_def]
      have hlt : v (∑ β : F, (ℓ (s β) : K) ^ p * w β) < 1 := by
        have h := v.mem_maximalIdeal_iff.1 ((residue_eq_zero_iff _).1 hres)
        push_cast [u] at h
        exact h
      -- The coefficients `a_β = ℓ(s_β) / c_β` on the class, and `0` off it.
      let a : (σ → Fin p) → K := fun β =>
        if hβ : β ∈ F then (ℓ (s ⟨β, hβ⟩) : K) * (c β)⁻¹ else 0
      have hsum : ∑ β, a β ^ p * M β = M α₀ * ∑ β : F, (ℓ (s β) : K) ^ p * w β := by
        rw [Finset.mul_sum, ← Finset.sum_subset (f := fun β => a β ^ p * M β)
          (Finset.subset_univ F) fun β _ hβ => by simp [a, hβ, zero_pow hp.out.ne_zero],
          ← Finset.sum_coe_sort F]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [a, w, β.2, ↓reduceDIte, Subtype.coe_eta]
        have key : M α₀ * (M α₀ * c β ^ p)⁻¹ = (c β ^ p)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (hM0 α₀), one_mul]
        linear_combination (-((ℓ (s β) : K) ^ p * M β)) * key
      have hvℓ : v (ℓ (s α) : K) = 1 := by
        refine le_antisymm ((v.mem_valuationSubring_iff _).1 (ℓ (s α)).2) (not_lt.1 fun hlt' => ?_)
        have h0 : residue v.valuationSubring (ℓ (s α)) = 0 := (residue_eq_zero_iff _).2 (v.mem_maximalIdeal_iff.2 hlt')
        rw [hℓ] at h0
        exact hgα (Subtype.ext (by simp [← hs α, h0]))
      have hterm : v (a α ^ p * M α) = v (M α₀) := by
        have hcα := hc0 α α.2
        simp only [a, α.2, ↓reduceDIte, Subtype.coe_eta]
        rw [map_mul, map_pow, map_mul, map_inv₀, hvℓ, hcv α α.2, one_mul, inv_pow,
          mul_comm (v (M α₀)), ← mul_assoc,
          inv_mul_cancel₀ (pow_ne_zero p ((Valuation.ne_zero_iff v).2 hcα)), one_mul]
      have hge : v (M α₀) ≤ v (M α₀) * v (∑ β : F, (ℓ (s β) : K) ^ p * w β) := by
        rw [← map_mul, ← hsum, hτ2 a, ← hterm]
        exact Finset.le_sup (f := fun β => v (a β ^ p * M β)) (Finset.mem_univ (α : σ → Fin p))
      have hlt2 := mul_lt_mul_of_pos_left hlt ((Valuation.pos_iff v).2 (hM0 α₀))
      rw [mul_one] at hlt2
      exact lt_irrefl _ (hge.trans_lt hlt2)
    have : FiniteDimensional (frobenius (ResidueField v.valuationSubring) p).fieldRange (ResidueField v.valuationSubring) :=
      Module.finite_of_finrank_pos (by
        rw [finrank_frobenius_fieldRange_eq_pow hκ]
        exact pow_pos hp.out.pos _)
    have hle := hli.fintype_card_le_finrank
    rwa [finrank_frobenius_fieldRange_eq_pow hκ, Fintype.card_coe] at hle
  -- Counting the monomials by class.
  have hcount : p ^ Fintype.card σ ≤
      p ^ (pDegree (ResidueField v.valuationSubring) p).toNat * p ^ frobeniusValueNumber p v.valuationSubring := by
    have h := Finset.card_le_mul_card_image (f := fun α => valueClass v.valuationSubring p (M α))
      (Finset.univ : Finset (σ → Fin p)) _ fun C _ => hfib C
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    have : Finite (ModN (Additive v.valuationSubring.ValueGroupˣ) p) := Module.finite_of_finite (ZMod p)
    let := Fintype.ofFinite (ModN (Additive v.valuationSubring.ValueGroupˣ) p)
    calc _ ≤ Fintype.card (ModN (Additive v.valuationSubring.ValueGroupˣ) p) :=
        Finset.card_le_univ (α := ModN (Additive v.valuationSubring.ValueGroupˣ) p) _
      _ = p ^ frobeniusValueNumber p v.valuationSubring := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
        rfl
  have hN : Fintype.card σ = (Algebra.trdeg k K).toNat + (pDegree k p).toNat := by
    have h1 := pDegree_eq_of_isAbsolutePBasis hτ.1
    rw [pDegree_eq_trdeg_add hk, ← ENat.natCast_toNat (pDegree_lt_top_iff.mpr hk).ne] at h1
    exact_mod_cast h1.symm
  have hle : Fintype.card σ ≤
      (pDegree (ResidueField v.valuationSubring) p).toNat + frobeniusValueNumber p v.valuationSubring := by
    rw [← pow_add] at hcount
    exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hcount
  refine le_antisymm ?_ (frobeniusDefect_nonneg p hk hK v.valuationSubring)
  rw [frobeniusDefect]
  omega

/-- **Proposition 19.3.2(e).** Let `k` be F-finite, `K / k` a function field and `v` a valuation of `K` trivial on `k`. Then `K` has an orthogonal `p`-basis if and only if `δ(v) = 0`. -/
theorem exists_isOrthogonalPBasis_iff (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K] :
    (∃ (σ : Type u) (_ : Fintype σ) (_ : DecidableEq σ) (τ : σ → K), IsOrthogonalPBasis p v τ) ↔
      frobeniusDefect p k v.valuationSubring = 0 :=
  ⟨fun ⟨_, _, _, _, h⟩ => frobeniusDefect_eq_zero_of_isOrthogonalPBasis hk hK v h,
    exists_isOrthogonalPBasis_of_frobeniusDefect_eq_zero hk hK v⟩

/-- **Proposition 19.3.2(e)**, last claim. If `cork(v) > 0`, that is `rr(v) + s(v) < trdeg_k K`, then no `p`-basis of `K` is orthogonal. -/
theorem not_isOrthogonalPBasis_of_corank_pos (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]
    (hcork : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (ResidueField v.valuationSubring) < Algebra.trdeg k K)
    {σ : Type*} [Fintype σ] [DecidableEq σ] (τ : σ → K) : ¬ IsOrthogonalPBasis p v τ := fun h => by
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have h0 := frobeniusDefect_eq_zero_of_isOrthogonalPBasis hk hK v h
  rw [← frobeniusDefect_pos_iff v.valuationSubring hk hK, h0] at hcork
  exact lt_irrefl _ hcork

end Defect

end Singularity
