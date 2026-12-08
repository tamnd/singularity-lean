/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.PID
import Singularity.Frames.RationalRank

/-!
# The weight lattice of a graded pair

This file proves parts 2 to 5 of Lemma 11.1.2 of Volume 10 for the variety `X` of a link frame: each nonzero `K_ℓ` is a line over `K^T`, the weights `ℓ` with `K_ℓ ≠ 0` form a subgroup `M_X` of `ℤ^r`, for nonzero elements `t_1, ..., t_j` of `K_ℓ` for a basis `ℓ_1, ..., ℓ_j` of `M_X` the sum of the `K_ℓ` is the Laurent polynomial ring `K^T[t_1^{±1}, ..., t_j^{±1}]` and the `t_i` form a transcendence basis of `K` over `K^T`, `trdeg_k K = n(X) + j(X)`, and every element of `K_ℓ` is a quotient of homogeneous sections over a torus stable affine open set.

Part 1 and the directness of the sum in part 2 are the fields `LinkFrame.mul_mem_weight`, `LinkFrame.inv_mem_weight`, `LinkFrame.base_mem_weight` and `LinkFrame.independent` of a link frame (see `Singularity.Statements.Frame`).

## The proof

Write `K_ℓ` for the weight subgroups and `K^T = K_0`. A product of nonzero elements of `K_ℓ` and `K_m` is a nonzero element of `K_{ℓ+m}`, and the inverse of a nonzero element of `K_ℓ` lies in `K_{-ℓ}`, so the weights with `K_ℓ ≠ 0` form a subgroup (`LinkFrame.weightLattice`).

Let `t_i ∈ K_{ℓ_i}` be nonzero for linearly independent weights `ℓ_i`. A monomial `t^e` lies in `K_{Σ e_i ℓ_i}`, and distinct exponents give distinct weights. So the terms of `P(t)` for a polynomial `P` over `K^T` lie in independent subgroups, and `P(t) = 0` forces every term to vanish (`iSupIndep.eq_zero_of_sum_eq_zero`). This is `LinkFrame.algebraicIndependent_of_mem_weight`.

The same argument with Laurent monomials shows that the map from the Laurent polynomial ring `K^T[ℤ^m]` to `K` that sends the monomial of `e` to `t^e` is injective (`LinkFrame.laurentMap_injective`). If the `ℓ_i` span `M_X`, a nonzero `f ∈ K_ℓ` has `ℓ = Σ e_i ℓ_i` and is `c t^e` with `c ∈ K^T`, so the image is the sum of the `K_ℓ` (`LinkFrame.range_laurentMap`).

If the `ℓ_i` span `M_X`, every nonzero `f ∈ K_ℓ` is `c t^a / t^b` for `c ∈ K^T` and exponents `a`, `b` with `ℓ = Σ (a_i - b_i) ℓ_i`. A section of the ring `B` of a torus stable affine open set is a sum of such elements, and `K` is the fraction field of `B`. So every element of `K` is a quotient of two elements of `K^T[t]`, and `K` is algebraic over `K^T[t]` (`LinkFrame.isTranscendenceBasis_of_mem_weight`). The tower law for transcendence degrees finishes the proof.

For part 5, an affine open set is torus stable if its ring of sections `B`, as a subring of `K`, is the sum of its intersections with the `K_ℓ` (`LinkFrame.IsTorusStable`). Write `f ∈ K_ℓ` as `a / b` with `a, b ∈ B`, and write `a` and `b` as sums of homogeneous elements of `B`. Since the sum of the `K_ℓ` is direct, `f b_ν = a_{ℓ+ν}` for every `ν` (`LinkFrame.exists_mul_eq_of_isGradedBy`).

With `trdeg_k K = n(X) + j(X)`, the bound `trdeg_k K` of `LinkFrame.FrameSystem.rationalRank` becomes the bound `D = max(1, n(A) + j(A))` of Proposition 11.3.3 (`LinkFrame.FrameSystem.rationalRank_le_max`). It also gives the bound `m(A) ≤ n(A) + j(A)` of Definition 11.1.10 (`LinkFrame.m_le_n_add_j`).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `W` be an independent family of additive subgroups. If elements `v_i ∈ W (f i)` with `f` injective on `s` sum to zero, then each of them is zero. -/
theorem iSupIndep.eq_zero_of_sum_eq_zero {ι κ G : Type*} [AddCommGroup G]
    {W : ι → AddSubgroup G} (h : iSupIndep W) {s : Finset κ} {f : κ → ι} (hf : Set.InjOn f s)
    {v : κ → G} (hv : ∀ i ∈ s, v i ∈ W (f i)) (hsum : ∑ i ∈ s, v i = 0) {i : κ} (hi : i ∈ s) :
    v i = 0 := by
  classical
  have hrest : v i = -∑ j ∈ s.erase i, v j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase s v hi, hsum]
  have hmem : v i ∈ ⨆ (ℓ) (_ : ℓ ≠ f i), W ℓ := by
    rw [hrest]
    refine neg_mem (sum_mem fun j hj => ?_)
    have hjs := Finset.mem_of_mem_erase hj
    exact AddSubgroup.mem_iSup_of_mem (f j) (AddSubgroup.mem_iSup_of_mem
      (fun e => Finset.ne_of_mem_erase hj (hf hjs hi e)) (hv j hjs))
  exact (AddSubgroup.mem_bot).1 ((h (f i)).le_bot (AddSubgroup.mem_inf.2 ⟨hv i hi, hmem⟩))

/-- The map from the sections on `U` to the function field through the stalk at `x ∈ U` is the germ at the generic point. -/
theorem sectionsToFunctionField_apply {X : Scheme.{u}} [IsIntegral X] (U : X.Opens) [Nonempty U]
    (x : X) (hx : x ∈ U) (r : Γ(X, U)) :
    sectionsToFunctionField U x hx r = algebraMap Γ(X, U) X.functionField r := by
  show (X.presheaf.stalkSpecializes _).hom ((X.presheaf.germ U x hx).hom r) =
    (X.presheaf.germ U (genericPoint X) _).hom r
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The unit lies in `K_0`. -/
theorem one_mem_weight : (1 : A.X.functionField) ∈ A.weight 0 := by
  simpa using A.base_mem_weight 1

/-- A power `a^n` of `a ∈ K_ℓ` lies in `K_{nℓ}`. -/
theorem pow_mem_weight {ℓ : Fin A.rank → ℤ} {a : A.X.functionField} (ha : a ∈ A.weight ℓ)
    (n : ℕ) : a ^ n ∈ A.weight ((n : ℤ) • ℓ) := by
  induction n with
  | zero => simpa using A.one_mem_weight
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact A.mul_mem_weight _ _ _ _ ih ha

/-- A power `a^n` with `n ∈ ℤ` of `a ∈ K_ℓ` lies in `K_{nℓ}`. -/
theorem zpow_mem_weight {ℓ : Fin A.rank → ℤ} {a : A.X.functionField} (ha : a ∈ A.weight ℓ)
    (n : ℤ) : a ^ n ∈ A.weight (n • ℓ) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_coe, zpow_natCast]
    exact A.pow_mem_weight ha n
  | negSucc n =>
    have h := A.pow_mem_weight ha (n + 1)
    rw [natCast_zsmul] at h
    rw [zpow_negSucc, negSucc_zsmul]
    exact A.inv_mem_weight _ _ h

/-- A Laurent monomial `t^e` in elements `t_i ∈ K_{ℓ_i}` lies in `K_{Σ e_i ℓ_i}`. -/
theorem prod_zpow_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (e : Fin m → ℤ) :
    ∏ i, t i ^ e i ∈ A.weight (∑ i, e i • ℓ i) := by
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using A.one_mem_weight
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact A.mul_mem_weight _ _ _ _ (A.zpow_mem_weight (ht i) _) ih

/-- A monomial `t^e` in elements `t_i ∈ K_{ℓ_i}` lies in `K_{Σ e_i ℓ_i}`. -/
theorem prod_pow_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ} {t : Fin m → A.X.functionField}
    (ht : ∀ i, t i ∈ A.weight (ℓ i)) (e : Fin m → ℕ) :
    ∏ i, t i ^ e i ∈ A.weight (∑ i, (e i : ℤ) • ℓ i) := by
  have h := A.prod_zpow_mem_weight ht fun i => (e i : ℤ)
  simp only [zpow_natCast] at h
  exact h

/-- `K_ℓ ≠ 0` if and only if `K_ℓ` has a nonzero element. -/
theorem weight_ne_bot_iff {ℓ : Fin A.rank → ℤ} :
    A.weight ℓ ≠ ⊥ ↔ ∃ a ∈ A.weight ℓ, a ≠ 0 := by
  simp [Ne, AddSubgroup.eq_bot_iff_forall]

/-- Lemma 11.1.2(2): each nonzero `K_ℓ` is a line over `K^T`. If `g ∈ K_ℓ` is nonzero, the elements
of `K_ℓ` are the `c g` with `c ∈ K^T`, since `f / g` lies in `K_{ℓ-ℓ} = K^T`. The sum of the `K_ℓ`
is direct by the frame (`LinkFrame.independent`). -/
theorem mem_weight_iff_exists_mul {ℓ : Fin A.rank → ℤ} {g : A.X.functionField}
    (hg : g ∈ A.weight ℓ) (hg0 : g ≠ 0) {f : A.X.functionField} :
    f ∈ A.weight ℓ ↔ ∃ c ∈ A.invariantField, f = c * g := by
  refine ⟨fun hf => ⟨f * g⁻¹, ?_, (inv_mul_cancel_right₀ hg0 f).symm⟩, ?_⟩
  · have h := A.mul_mem_weight _ _ _ _ hf (A.inv_mem_weight _ _ hg)
    rw [add_neg_cancel] at h
    exact h
  · rintro ⟨c, hc, rfl⟩
    have h := A.mul_mem_weight 0 ℓ c g hc hg
    rw [zero_add] at h
    exact h

/-- The weight lattice `M_X` (Lemma 11.1.2(3)): the weights `ℓ` with `K_ℓ ≠ 0` form a subgroup of `ℤ^r`. -/
def weightLattice : AddSubgroup (Fin A.rank → ℤ) where
  carrier := {ℓ | A.weight ℓ ≠ ⊥}
  zero_mem' := A.weight_ne_bot_iff.2 ⟨1, A.one_mem_weight, one_ne_zero⟩
  add_mem' {ℓ m} hℓ hm := by
    obtain ⟨a, ha, ha0⟩ := A.weight_ne_bot_iff.1 hℓ
    obtain ⟨b, hb, hb0⟩ := A.weight_ne_bot_iff.1 hm
    exact A.weight_ne_bot_iff.2 ⟨_, A.mul_mem_weight _ _ _ _ ha hb, mul_ne_zero ha0 hb0⟩
  neg_mem' {ℓ} hℓ := by
    obtain ⟨a, ha, ha0⟩ := A.weight_ne_bot_iff.1 hℓ
    exact A.weight_ne_bot_iff.2 ⟨_, A.inv_mem_weight _ _ ha, inv_ne_zero ha0⟩

/-- Lemma 11.1.2(3): the subgroup `M_X` generated by the weights `ℓ` with `K_ℓ ≠ 0` is the set of these weights. -/
theorem mem_span_weights_iff {ℓ : Fin A.rank → ℤ} :
    ℓ ∈ Submodule.span ℤ {ℓ : Fin A.rank → ℤ | A.weight ℓ ≠ ⊥} ↔ A.weight ℓ ≠ ⊥ := by
  rw [show {ℓ : Fin A.rank → ℤ | A.weight ℓ ≠ ⊥} = (A.weightLattice.toIntSubmodule : Set _) from rfl,
    Submodule.span_eq]
  rfl

/-- Lemma 11.1.2(3): nonzero elements `t_i ∈ K_{ℓ_i}` for linearly independent weights `ℓ_i` are algebraically independent over `K^T`. The terms of a polynomial in the `t_i` lie in distinct weight subgroups. -/
theorem algebraicIndependent_of_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    (hℓ : LinearIndependent ℤ ℓ) {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i))
    (ht0 : ∀ i, t i ≠ 0) : AlgebraicIndependent A.invariantField t := by
  rw [algebraicIndependent_iff]
  intro p hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  have hinj : Set.InjOn (fun d : Fin m →₀ ℕ => ∑ i, (d i : ℤ) • ℓ i) p.support := by
    intro d _ d' _ h
    have h0 := Fintype.linearIndependent_iff.1 hℓ (fun i => (d i : ℤ) - d' i) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h)
    ext i
    have := h0 i
    omega
  refine MvPolynomial.ext _ _ fun e => ?_
  by_cases he : e ∈ p.support
  · have h := iSupIndep.eq_zero_of_sum_eq_zero A.independent hinj
      (fun d _ => by
        have := A.mul_mem_weight _ _ _ _ (p.coeff d).2 (A.prod_pow_mem_weight ht d)
        rwa [zero_add] at this)
      hp he
    rcases mul_eq_zero.1 h with h | h
    · simpa using h
    · exact absurd h (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht0 i))
  · simpa [MvPolynomial.notMem_support_iff] using he

/-- The map `K^T[t_1^{±1}, ..., t_m^{±1}] → K` from the Laurent polynomial ring `K^T[ℤ^m]`, which sends the monomial of `e` to `t^e = ∏ t_i^{e_i}`. -/
noncomputable def laurentMap {m : ℕ} (t : Fin m → A.X.functionField) (ht0 : ∀ i, t i ≠ 0) :
    AddMonoidAlgebra A.invariantField (Fin m → ℤ) →ₐ[A.invariantField] A.X.functionField :=
  AddMonoidAlgebra.lift _ _ _
    { toFun e := ∏ i, t i ^ e.toAdd i
      map_one' := by simp
      map_mul' e e' := by
        simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => zpow_add₀ (ht0 i) _ _ }

/-- Lemma 11.1.2(3): Laurent monomials in nonzero `t_i ∈ K_{ℓ_i}` with linearly independent `ℓ_i` are linearly independent over `K^T`, so the map from the Laurent polynomial ring `K^T[t^{±1}]` to `K` is injective. The term of `t^e` lies in `K_{Σ e_i ℓ_i}`, distinct exponents give distinct weights, and the `K_ℓ` are independent. -/
theorem laurentMap_injective {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ} (hℓ : LinearIndependent ℤ ℓ)
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0) :
    Function.Injective (A.laurentMap t ht0) := by
  classical
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  rw [laurentMap, AddMonoidAlgebra.lift_apply', Finsupp.sum] at hp
  have hinj : Set.InjOn (fun e : Fin m → ℤ => ∑ i, e i • ℓ i) p.coeff.support := by
    intro e _ e' _ h
    have h0 := Fintype.linearIndependent_iff.1 hℓ (e - e') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h)
    funext i
    exact sub_eq_zero.1 (h0 i)
  rw [← AddMonoidAlgebra.coeff_eq_zero]
  ext e
  by_cases he : e ∈ p.coeff.support
  · have h := iSupIndep.eq_zero_of_sum_eq_zero A.independent hinj (fun e _ => by
      have h := A.mul_mem_weight _ _ _ _ (p.coeff e).2 (A.prod_zpow_mem_weight ht e)
      rwa [zero_add] at h) hp he
    rcases mul_eq_zero.1 h with h | h
    · simpa using h
    · exact absurd h (show ∏ i, t i ^ e i ≠ 0 from
        Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))
  · simpa using he

/-- Lemma 11.1.2(3): for nonzero `t_i ∈ K_{ℓ_i}`, where the `ℓ_i` span the weight lattice `M_X`, the image of the Laurent polynomial ring `K^T[t^{±1}]` in `K` is the sum of the `K_ℓ`. A nonzero `f ∈ K_ℓ` has `ℓ = Σ e_i ℓ_i`, and `f = c t^e` with `c ∈ K^T` because `K_ℓ` is a line over `K^T`. With `LinkFrame.laurentMap_injective` and a basis of `M_X`, the sum of the `K_ℓ`, which is direct by `LinkFrame.independent`, is the Laurent polynomial ring `K^T[t_1^{±1}, ..., t_j^{±1}]`. -/
theorem range_laurentMap {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    (hspan : ∀ ℓ', A.weight ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ))
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0) :
    Set.range (A.laurentMap t ht0) = ((⨆ ℓ', A.weight ℓ' : AddSubgroup A.X.functionField) : Set _) := by
  classical
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    rw [laurentMap, AddMonoidAlgebra.lift_apply', Finsupp.sum]
    refine sum_mem fun e _ => AddSubgroup.mem_iSup_of_mem (∑ i, e i • ℓ i) ?_
    have h := A.mul_mem_weight _ _ _ _ (p.coeff e).2 (A.prod_zpow_mem_weight ht e)
    rwa [zero_add] at h
  · intro hy
    refine AddSubgroup.iSup_induction (C := fun y => y ∈ Set.range (A.laurentMap t ht0)) _ hy
      (fun ℓ' f hf => ?_) ⟨0, map_zero _⟩ ?_
    · by_cases hf0 : f = 0
      · exact ⟨0, by rw [map_zero, hf0]⟩
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
        (hspan ℓ' (A.weight_ne_bot_iff.2 ⟨f, hf, hf0⟩))
      have hte := A.prod_zpow_mem_weight ht e
      rw [he] at hte
      obtain ⟨c, hc, rfl⟩ := (A.mem_weight_iff_exists_mul hte
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (ht0 i))).1 hf
      refine ⟨AddMonoidAlgebra.single e ⟨c, hc⟩, ?_⟩
      rw [laurentMap, AddMonoidAlgebra.lift_single, Algebra.smul_def]
      rfl
    · rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p + q, map_add _ _ _⟩

/-- Lemma 11.1.2(4): nonzero elements `t_i ∈ K_{ℓ_i}`, for a basis `ℓ_1, ..., ℓ_j` of the weight lattice `M_X`, form a transcendence basis of `K` over `K^T`. A nonzero `f ∈ K_ℓ` is `c t^a / t^b` with `c ∈ K^T`; a section of a torus stable affine open set is a sum of such elements; and `K` is the fraction field of this ring of sections. So every element of `K` is a quotient of two elements of `K^T[t]`. -/
theorem isTranscendenceBasis_of_mem_weight {m : ℕ} {ℓ : Fin m → Fin A.rank → ℤ}
    (hℓ : LinearIndependent ℤ ℓ)
    (hspan : ∀ ℓ', A.weight ℓ' ≠ ⊥ → ℓ' ∈ Submodule.span ℤ (Set.range ℓ))
    {t : Fin m → A.X.functionField} (ht : ∀ i, t i ∈ A.weight (ℓ i)) (ht0 : ∀ i, t i ≠ 0) :
    IsTranscendenceBasis A.invariantField t := by
  classical
  set S := Algebra.adjoin A.invariantField (Set.range t)
  have hmono : ∀ e : Fin m → ℕ, ∏ i, t i ^ e i ∈ S := fun e =>
    prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  have hne : ∀ e : Fin m → ℕ, ∏ i, t i ^ e i ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ht0 i)
  have hhom : ∀ ℓ' f, f ∈ A.weight ℓ' → ∃ s ∈ S, s ≠ 0 ∧ f * s ∈ S := by
    intro ℓ' f hf
    by_cases hf0 : f = 0
    · exact ⟨1, S.one_mem, one_ne_zero, by simp [hf0]⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun ℤ |>.1
      (hspan ℓ' (A.weight_ne_bot_iff.2 ⟨f, hf, hf0⟩))
    let pos : Fin m → ℕ := fun i => (a i).toNat
    let neg : Fin m → ℕ := fun i => (-a i).toNat
    have hc := A.mul_mem_weight _ _ _ _ (A.mul_mem_weight _ _ _ _ hf (A.prod_pow_mem_weight ht neg))
      (A.inv_mem_weight _ _ (A.prod_pow_mem_weight ht pos))
    have e : ℓ' + ∑ i, (neg i : ℤ) • ℓ i + -∑ i, (pos i : ℤ) • ℓ i = 0 := by
      rw [← ha, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← neg_smul, ← add_smul, ← add_smul]
      convert zero_smul ℤ (ℓ i)
      simp only [pos, neg]
      omega
    rw [e] at hc
    refine ⟨_, hmono neg, hne neg, ?_⟩
    have : f * ∏ i, t i ^ neg i =
        algebraMap A.invariantField A.X.functionField (⟨_, hc⟩ : A.invariantField) * ∏ i, t i ^ pos i :=
      (inv_mul_cancel_right₀ (hne pos) _).symm
    rw [this]
    exact S.mul_mem (S.algebraMap_mem _) (hmono pos)
  have hadd : ∀ y y', (∃ s ∈ S, s ≠ 0 ∧ y * s ∈ S) → (∃ s ∈ S, s ≠ 0 ∧ y' * s ∈ S) →
      ∃ s ∈ S, s ≠ 0 ∧ (y + y') * s ∈ S := by
    rintro y y' ⟨s, hs, hs0, hys⟩ ⟨s', hs', hs'0, hys'⟩
    refine ⟨s * s', S.mul_mem hs hs', mul_ne_zero hs0 hs'0, ?_⟩
    rw [show (y + y') * (s * s') = y * s * s' + y' * s' * s by ring]
    exact S.add_mem (S.mul_mem hys hs') (S.mul_mem hys' hs)
  let x := genericPoint A.X
  let U : A.X.Opens := A.stableOpen x
  have : Nonempty U := ⟨⟨x, A.mem_stableOpen x⟩⟩
  have : IsFractionRing Γ(A.X, U) A.X.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.X U (A.stableOpen x).2
  have hsec : ∀ r : Γ(A.X, U), ∃ s ∈ S, s ≠ 0 ∧
      algebraMap Γ(A.X, U) A.X.functionField r * s ∈ S := by
    intro r
    have hr : sectionsToFunctionField U x (A.mem_stableOpen x) r ∈
        (sectionsToFunctionField U x (A.mem_stableOpen x)).range.toAddSubgroup := ⟨r, rfl⟩
    rw [A.graded x, sectionsToFunctionField_apply] at hr
    exact AddSubgroup.iSup_induction (C := fun y => ∃ s ∈ S, s ≠ 0 ∧ y * s ∈ S) _ hr (fun ℓ' f hf => hhom ℓ' f (AddSubgroup.mem_inf.1 hf).2)
      ⟨1, S.one_mem, one_ne_zero, by simp⟩ hadd
  have hfrac : ∀ y : A.X.functionField, ∃ s ∈ S, s ≠ 0 ∧ y * s ∈ S := by
    intro y
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective Γ(A.X, U) y
    have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := A.X.functionField) hb
    obtain ⟨s, hs, hs0, has⟩ := hsec a
    obtain ⟨s', hs', hs'0, hbs'⟩ := hsec b
    refine ⟨_, S.mul_mem hbs' hs, mul_ne_zero (mul_ne_zero hb0 hs'0) hs0, ?_⟩
    rw [show algebraMap _ _ a / algebraMap _ _ b * (algebraMap _ _ b * s' * s) =
      algebraMap _ _ a * s * s' by field_simp]
    exact S.mul_mem has hs'
  refine ((A.algebraicIndependent_of_mem_weight hℓ ht ht0).isTranscendenceBasis_iff_isAlgebraic).2
    ⟨fun y => ?_⟩
  obtain ⟨s, hs, hs0, hys⟩ := hfrac y
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨y * s, hys⟩, fun h => hs0 ?_, ?_⟩
  · have h1 := congrArg (fun p : Polynomial S => (p.coeff 1 : A.X.functionField)) h
    simpa using h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    exact sub_eq_zero.2 (mul_comm _ _)

/-- Lemma 11.1.2(4): `trdeg_k K = n(X) + j(X)`. Choose a basis `ℓ_1, ..., ℓ_j` of the weight lattice and nonzero `t_i ∈ K_{ℓ_i}`. They form a transcendence basis of `K` over `K^T`, so `trdeg_{K^T} K = j`, and `trdeg_k K = trdeg_k K^T + trdeg_{K^T} K`. -/
theorem trdeg_eq :
    letI := A.algebraFunctionField
    Algebra.trdeg k A.X.functionField = A.n + A.j := by
  let _ := A.algebraFunctionField
  classical
  set N := Submodule.span ℤ {ℓ : Fin A.rank → ℤ | A.weight ℓ ≠ ⊥}
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin A.rank)) N
  have hj : A.j = m := by
    rw [j, Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hex : ∀ i, ∃ a ∈ A.weight (b i), a ≠ 0 := fun i =>
    A.weight_ne_bot_iff.1 (A.mem_span_weights_iff.1 (b i).2)
  choose t ht ht0 using hex
  have hℓ : LinearIndependent ℤ (fun i => (b i : Fin A.rank → ℤ)) :=
    b.linearIndependent.map' N.subtype (Submodule.ker_subtype N)
  have hspan : ∀ ℓ', A.weight ℓ' ≠ ⊥ →
      ℓ' ∈ Submodule.span ℤ (Set.range fun i => (b i : Fin A.rank → ℤ)) := by
    intro ℓ' h
    rw [show (Set.range fun i => (b i : Fin A.rank → ℤ)) = N.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    exact A.mem_span_weights_iff.2 h
  have htr : Algebra.trdeg A.invariantField A.X.functionField = m := by
    simpa using (A.isTranscendenceBasis_of_mem_weight hℓ hspan ht ht0).lift_cardinalMk_eq_trdeg.symm
  have : IsScalarTower k A.invariantField A.X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul k A.invariantField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h =>
      (algebraMap k A.X.functionField).injective (congrArg Subtype.val h)
  have : FaithfulSMul A.invariantField A.X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have h := lift_trdeg_add_eq k A.invariantField A.X.functionField
  simp only [Cardinal.lift_id, htr] at h
  have hn : Algebra.trdeg k A.invariantField = A.n :=
    (Cardinal.cast_toNat_of_lt_aleph0 ((self_le_add_right _ _).trans_lt
      (h.symm ▸ A.trdeg_lt_aleph0))).symm
  rw [← h, hn, hj]

/-- Let `B` be an additive subgroup of `K` that is the sum of its intersections with the `K_ℓ`, and let `f ∈ K_ℓ` with `f b = a` for `a, b ∈ B` and `b ≠ 0`. Then `f b' = a'` for some `a' ∈ B ∩ K_{ℓ+ν}` and nonzero `b' ∈ B ∩ K_ν`. Write `a = Σ_μ a_μ` and `b = Σ_ν b_ν` with homogeneous terms in `B`. The terms `f b_{μ-ℓ} - a_μ` lie in the independent subgroups `K_μ` and sum to `f b - a = 0`, so `f b_ν = a_{ℓ+ν}` for every `ν`. Take `ν` with `b_ν ≠ 0`. -/
theorem exists_mul_eq_of_isGradedBy {B : AddSubgroup A.X.functionField}
    (hB : IsGradedBy A.weight B) {ℓ : Fin A.rank → ℤ} {f a b : A.X.functionField}
    (hf : f ∈ A.weight ℓ) (ha : a ∈ B) (hb : b ∈ B) (hb0 : b ≠ 0) (hab : f * b = a) :
    ∃ ν, ∃ a' ∈ B ⊓ A.weight (ℓ + ν), ∃ b' ∈ B ⊓ A.weight ν, b' ≠ 0 ∧ f * b' = a' := by
  classical
  have hdec : ∀ y ∈ B, ∃ β : (Fin A.rank → ℤ) →₀ A.X.functionField,
      (∀ ν, β ν ∈ (B ⊓ A.weight ν).toIntSubmodule) ∧ (β.sum fun _ z => z) = y := by
    intro y hy
    rw [hB] at hy
    refine (Submodule.mem_iSup_iff_exists_finsupp _ y).1 ?_
    rw [← AddSubgroup.toIntSubmodule.map_iSup]
    exact hy
  obtain ⟨α, hα, rfl⟩ := hdec a ha
  obtain ⟨β, hβ, rfl⟩ := hdec b hb
  obtain ⟨ν, hν⟩ : β.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hb0 (Finsupp.sum_zero_index)
  set s := α.support ∪ β.support.image (ℓ + ·)
  have hα_sum : ∑ μ ∈ s, α μ = α.sum fun _ z => z :=
    (Finsupp.sum_of_support_subset α Finset.subset_union_left (fun _ z => z) fun _ _ => rfl).symm
  have hβ_sum : ∑ μ ∈ s, β (μ - ℓ) = β.sum fun _ z => z := by
    have hsub := Finset.sum_subset (f := fun μ => β (μ - ℓ))
      (Finset.subset_union_right (s₁ := α.support) (s₂ := β.support.image (ℓ + ·)))
        fun μ _ hμ => Finsupp.notMem_support_iff.1 fun h =>
          hμ (Finset.mem_image.2 ⟨μ - ℓ, h, add_sub_cancel ℓ μ⟩)
    rw [← hsub, Finset.sum_image fun _ _ _ _ h => add_left_cancel h]
    simp only [add_sub_cancel_left]
    rfl
  have hsum : ∑ μ ∈ s, (f * β (μ - ℓ) - α μ) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hβ_sum, hα_sum, hab, sub_self]
  have h0 := iSupIndep.eq_zero_of_sum_eq_zero A.independent (Set.injOn_id _)
    (v := fun μ => f * β (μ - ℓ) - α μ) (fun μ _ => sub_mem (by
      have h := A.mul_mem_weight _ _ _ _ hf (AddSubgroup.mem_inf.1 (hβ (μ - ℓ))).2
      rwa [add_sub_cancel] at h) (AddSubgroup.mem_inf.1 (hα μ)).2) hsum
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hν))
  simp only [add_sub_cancel_left, sub_eq_zero] at h0
  exact ⟨ν, α (ℓ + ν), hα _, β ν, hβ ν, Finsupp.mem_support_iff.1 hν, h0⟩

/-- An affine open set `U` of `X` is torus stable if its ring of sections, as a subring of `K`, is the sum of its intersections with the `K_ℓ`. The open sets `U_x` of the frame are torus stable (`LinkFrame.isTorusStable_stableOpen`). -/
def IsTorusStable (U : A.X.affineOpens) : Prop :=
  ∀ x (hx : x ∈ (U : A.X.Opens)),
    IsGradedBy A.weight (sectionsToFunctionField (U : A.X.Opens) x hx).range.toAddSubgroup

/-- The open set `U_x` of the frame is torus stable. The map from its sections to `K` does not depend on the point. -/
theorem isTorusStable_stableOpen (x : A.X) : A.IsTorusStable (A.stableOpen x) := by
  intro y hy
  have : Nonempty (A.stableOpen x : A.X.Opens) := ⟨⟨y, hy⟩⟩
  have h : sectionsToFunctionField (A.stableOpen x : A.X.Opens) y hy =
      sectionsToFunctionField _ x (A.mem_stableOpen x) :=
    RingHom.ext fun r => by rw [sectionsToFunctionField_apply, sectionsToFunctionField_apply]
  rw [h]
  exact A.graded x

/-- Lemma 11.1.2(5): let `U = Spec B` be a torus stable affine open set and `f ∈ K_ℓ`. Then `f = a / b` with `a ∈ B_{ℓ+ν}` and nonzero `b ∈ B_ν` for some weight `ν`. Write `f = a / b` with `a, b ∈ B`, as `K` is the fraction field of `B`, and compare components (`LinkFrame.exists_mul_eq_of_isGradedBy`). -/
theorem exists_mul_eq_of_mem_weight_of_isTorusStable {U : A.X.affineOpens}
    (hU : A.IsTorusStable U) {x : A.X} (hx : x ∈ (U : A.X.Opens)) {ℓ : Fin A.rank → ℤ}
    {f : A.X.functionField} (hf : f ∈ A.weight ℓ) :
    ∃ ν, ∃ a b : Γ(A.X, U), sectionsToFunctionField (U : A.X.Opens) x hx a ∈ A.weight (ℓ + ν) ∧
      sectionsToFunctionField (U : A.X.Opens) x hx b ∈ A.weight ν ∧ b ≠ 0 ∧
        f * sectionsToFunctionField (U : A.X.Opens) x hx b =
          sectionsToFunctionField (U : A.X.Opens) x hx a := by
  have : Nonempty (U : A.X.Opens) := ⟨⟨x, hx⟩⟩
  have : IsFractionRing Γ(A.X, U) A.X.functionField :=
    functionField_isFractionRing_of_isAffineOpen A.X _ U.2
  have hφ := sectionsToFunctionField_apply (U : A.X.Opens) x hx
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective Γ(A.X, U) f
  have hb0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := A.X.functionField) hb
  obtain ⟨ν, _, ha', _, hb', hb'0, h⟩ := A.exists_mul_eq_of_isGradedBy (hU x hx) hf ⟨a, rfl⟩
    ⟨b, rfl⟩ (by rwa [hφ]) (by rw [hφ, hφ, ← hab, div_mul_cancel₀ _ hb0])
  obtain ⟨ha', ha'ν⟩ := AddSubgroup.mem_inf.1 ha'
  obtain ⟨hb', hb'ν⟩ := AddSubgroup.mem_inf.1 hb'
  obtain ⟨a', rfl⟩ := RingHom.mem_range.1 ha'
  obtain ⟨b', rfl⟩ := RingHom.mem_range.1 hb'
  exact ⟨ν, a', b', ha'ν, hb'ν, fun h0 => hb'0 (by rw [h0, map_zero]), h⟩

/-- Definition 11.1.10: the codimension of a frame satisfies `m(A) ≤ n(A) + j(A)`, since `codim_A(z) ≤ trdeg_k K = n(A) + j(A)` at every point `z`. -/
theorem m_le_n_add_j : A.m ≤ A.n + A.j := by
  refine csSup_le' ?_
  rintro _ ⟨z, -, rfl⟩
  have h : A.codim z ≤
      (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) :=
    Nat.sub_le _ _
  rwa [A.trdeg_eq, ← Nat.cast_add, Cardinal.toNat_natCast] at h

namespace FrameSystem

variable {A} {p : ℕ} (G : A.FrameSystem p)

/-- Proposition 11.3.3: the patching system of a frame satisfies P3 on `L_∅` with the bound `D = max(1, n(A) + j(A))`. The bound `trdeg_k K` of `FrameSystem.rationalRank` is `n(A) + j(A)` by Lemma 11.1.2(4). -/
theorem rationalRank_le_max (w : G.sys.L ∅) (n : ℕ) (ψ : Fin n → G.sys.PLFun ∅)
    (hψ : LinearIndependent ℚ (fun j => (ψ j).eval w)) : n ≤ max 1 (A.n + A.j) := by
  have h := G.rationalRank w n ψ hψ
  rw [A.trdeg_eq, ← Nat.cast_add, Cardinal.toNat_natCast] at h
  exact le_max_of_le_right h

end FrameSystem

end LinkFrame

end Singularity
