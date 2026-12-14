/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Infinite

/-!
# The `p^e`-monomials of a `p`-basis

Theorem 3.2.3(c) of Volume 10 of the handbook for `p`-bases of any cardinality. Let `p` be a prime, `K` a field of characteristic `p` and `K^{p^e}` the image `(iterateFrobenius K p e).range` of the `e`-th iterate of the Frobenius. The `p^e`-monomials in a finite set `T` are the products `∏ b^(α b)` with `0 ≤ α b < p^e`, that is `Singularity.Algebra.pMonomial (p := p ^ e) T`.

* `Singularity.IsPIndependent.linearIndependent_iterateFrobenius`: the `p^e`-monomials in a finite `p`-independent set are linearly independent over `K^{p^e}`.
* `Singularity.span_pMonomial_iterateFrobenius`: the `p^e`-monomials in a finite set `T` span the algebra `K^{p^e}[T]`.
* `Singularity.IsPBasisSet.adjoin_iterateFrobenius_eq_top`: for a `p`-basis `B`, `K = K^{p^e}[B]`, so `K = K^{p^e}(B)`.
* `Singularity.IsPBasisSet.exists_mem_span_pMonomial`: each element of `K` is a `K^{p^e}`-linear combination of the `p^e`-monomials in a finite subset of a `p`-basis `B`. With the first item, the `p^e`-monomials in `B` form a basis of `K` over `K^{p^e}`, in the sense of Definition 3.2.1 where a linear relation involves finitely many monomials.
* `Singularity.IsPBasis.iterateFrobeniusBasis`: this basis for a finite `p`-basis `B`, and `Singularity.IsPBasis.finrank_iterateFrobenius_range_eq`: `[K : K^{p^e}] = p^(e |B|)`. The case `e = 1` is `Singularity.finrank_frobenius_range_eq`.
-/

open Module Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] {p : ℕ}

/-- If each element of the subring `S` lies in the algebra `T[s]`, then `S[s] ⊆ T[s]`. -/
theorem mem_adjoin_of_forall_mem {S T : Subring K} {s : Set K}
    (h : ∀ x ∈ S, x ∈ Algebra.adjoin T s) {x : K} (hx : x ∈ Algebra.adjoin S s) :
    x ∈ Algebra.adjoin T s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r => exact h r r.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- An element of the algebra `R[s]` lies in `R[T]` for a finite subset `T ⊆ s`. -/
theorem exists_finset_of_mem_algebraAdjoin {R : Subring K} {s : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin R s) :
    ∃ T : Finset K, (T : Set K) ⊆ s ∧ x ∈ Algebra.adjoin R (T : Set K) := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, Algebra.subset_adjoin (by simp)⟩
  | algebraMap r => exact ⟨∅, by simp, Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨T, hT, hxT⟩ := hx
    obtain ⟨T', hT', hyT⟩ := hy
    exact ⟨T ∪ T', by simp [hT, hT'], add_mem (Algebra.adjoin_mono (by simp) hxT)
      (Algebra.adjoin_mono (by simp) hyT)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T, hT, hxT⟩ := hx
    obtain ⟨T', hT', hyT⟩ := hy
    exact ⟨T ∪ T', by simp [hT, hT'], mul_mem (Algebra.adjoin_mono (by simp) hxT)
      (Algebra.adjoin_mono (by simp) hyT)⟩

variable [Fact p.Prime] [CharP K p]

/-- If `x` lies in `K^{p^e}[s]`, then `x^p` lies in `K^{p^(e+1)}[s]`. -/
theorem pow_mem_adjoin_iterateFrobenius {s : Set K} {e : ℕ} {x : K}
    (hx : x ∈ Algebra.adjoin (iterateFrobenius K p e).range s) :
    x ^ p ∈ Algebra.adjoin (iterateFrobenius K p (e + 1)).range s := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact pow_mem (Algebra.subset_adjoin hx) p
  | algebraMap r =>
    obtain ⟨w, hw⟩ := RingHom.mem_range.mp r.2
    have hr : (r : K) ^ p ∈ (iterateFrobenius K p (e + 1)).range :=
      ⟨w, by rw [← hw, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_succ]⟩
    exact Subalgebra.algebraMap_mem _ (⟨_, hr⟩ : (iterateFrobenius K p (e + 1)).range)
  | add x y _ _ hx hy =>
    have h := map_add (frobenius K p) x y
    rw [frobenius_def, frobenius_def, frobenius_def] at h
    rw [h]
    exact add_mem hx hy
  | mul x y _ _ hx hy => rw [mul_pow]; exact mul_mem hx hy

/-- For a `p`-basis `B` and each `e`, `K = K^{p^e}[B]`, so `K = K^{p^e}(B)` (Theorem 3.2.3(c)). By induction on `e`: `K = K^p[B]`, and `K^p` is the image of `K = K^{p^e}[B]` under the Frobenius, which lies in `K^{p^(e+1)}[B]`. -/
theorem IsPBasisSet.adjoin_iterateFrobenius_eq_top {B : Set K}
    (hB : IsPBasisSet (⊥ : Subfield K) p B) (e : ℕ) :
    Algebra.adjoin (iterateFrobenius K p e).range B = ⊤ := by
  have h1 : ∀ x : K, x ∈ Algebra.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B := by
    intro x
    have hx : x ∈ IntermediateField.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B := by
      rw [hB.2]; exact IntermediateField.mem_top
    rwa [← IntermediateField.mem_toSubalgebra, adjoin_toSubalgebra_pSubring] at hx
  suffices h : ∀ x : K, x ∈ Algebra.adjoin (iterateFrobenius K p e).range B from
    eq_top_iff.mpr fun x _ => h x
  induction e with
  | zero =>
    intro x
    exact Subalgebra.algebraMap_mem _
      (⟨x, x, by rw [iterateFrobenius_def, pow_zero, pow_one]⟩ : (iterateFrobenius K p 0).range)
  | succ e ih =>
    intro x
    refine mem_adjoin_of_forall_mem (fun y hy => ?_) (h1 x)
    rw [pSubring_bot] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [frobenius_def]
    exact pow_mem_adjoin_iterateFrobenius (ih z)

/-- For a finite `p`-independent set `T` and each `e`, the `p^e`-monomials in `T` are linearly independent over `K^{p^e}` (Theorem 3.2.3(c)). By induction on `e`: write an exponent below `p^(e+1)` as `β + p^e r` with `β < p^e` and `r < p`. A relation over `K^{p^(e+1)}` becomes a relation over `K^{p^e}` whose coefficients are the `p^e`-th powers of `p`-expansions over `K^p`, and these vanish. -/
theorem IsPIndependent.linearIndependent_iterateFrobenius {T : Finset K}
    (hT : IsPIndependent (⊥ : Subfield K) p T) (e : ℕ) :
    LinearIndependent (iterateFrobenius K p e).range (pMonomial (p := p ^ e) T) := by
  classical
  induction e with
  | zero =>
    rw [Fintype.linearIndependent_iff]
    intro g hg α
    have hα : ∀ (β : T → Fin (p ^ 0)) (b : T), (β b : ℕ) = 0 := fun β b => by
      have := lt_of_lt_of_eq (β b).2 (pow_zero p)
      omega
    have hone : pMonomial (p := p ^ 0) T α = 1 := by simp [pMonomial, hα]
    rw [Fintype.sum_eq_single α fun β hβ => absurd (funext fun b => Fin.ext (by rw [hα, hα])) hβ,
      hone, Subring.smul_def, smul_eq_mul, mul_one] at hg
    exact Subtype.ext hg
  | succ e ih =>
    let φ : (T → Fin p) × (T → Fin (p ^ e)) ≃ (T → Fin (p ^ (e + 1))) :=
      (Equiv.arrowProdEquivProdArrow T (fun _ => Fin p) (fun _ => Fin (p ^ e))).symm.trans
        (Equiv.arrowCongr (Equiv.refl T) (finProdFinEquiv.trans (finCongr (pow_succ' p e).symm)))
    have hφ : ∀ r β b, ((φ (r, β) b : Fin (p ^ (e + 1))) : ℕ) = β b + p ^ e * r b :=
      fun _ _ _ => rfl
    have hM : ∀ r β, pMonomial (p := p ^ (e + 1)) T (φ (r, β)) =
        pMonomial (p := p ^ e) T β * pMonomial (p := p) T r ^ p ^ e := by
      intro r β
      rw [pMonomial, pMonomial, pMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [hφ, pow_add, mul_comm (p ^ e), pow_mul]
    rw [IsPIndependent, Fintype.linearIndependent_iff] at hT
    rw [Fintype.linearIndependent_iff] at ih ⊢
    intro g hg
    choose h hh using fun α => RingHom.mem_range.mp (g α).2
    have hc : ∀ β, ∑ r, h (φ (r, β)) ^ p * pMonomial (p := p) T r = 0 := by
      intro β
      refine iterateFrobenius_inj K p e ?_
      rw [map_zero]
      refine congrArg Subtype.val (ih (fun β =>
        ⟨_, ∑ r, h (φ (r, β)) ^ p * pMonomial (p := p) T r, rfl⟩) ?_ β)
      rw [← hg, ← φ.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Subring.smul_def, smul_eq_mul]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hh, hM, map_mul]
      simp only [iterateFrobenius_def]
      rw [← pow_mul, ← pow_succ']
      ring
    intro α
    obtain ⟨⟨r, β⟩, rfl⟩ := φ.surjective α
    have hr := hT (fun r => ⟨h (φ (r, β)) ^ p, pow_mem_pSubring _⟩)
      (by simpa [Subring.smul_def] using hc β) r
    have hzero : h (φ (r, β)) = 0 :=
      (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp (congrArg Subtype.val hr)
    simpa [hzero] using (hh (φ (r, β))).symm

/-- The `p^e`-monomials in a finite set `T` span the algebra `K^{p^e}[T]` over `K^{p^e}`, because `b ^ p^e ∈ K^{p^e}`. -/
theorem span_pMonomial_iterateFrobenius (T : Finset K) (e : ℕ) :
    Submodule.span (iterateFrobenius K p e).range (Set.range (pMonomial (p := p ^ e) T)) =
      Subalgebra.toSubmodule (Algebra.adjoin (iterateFrobenius K p e).range (T : Set K)) :=
  le_antisymm (Submodule.span_le.mpr (by
    rintro _ ⟨α, rfl⟩
    exact pMonomial_mem_adjoin (R := (iterateFrobenius K p e).range) T α))
    (adjoin_le_span_pMonomial_of_pow_mem (pow_pos (Fact.out : p.Prime).pos e) _ T
      fun b _ => ⟨b, rfl⟩)

/-- For a `p`-basis `B` and each `e`, every element of `K` is a `K^{p^e}`-linear combination of the `p^e`-monomials in a finite subset of `B` (Theorem 3.2.3(c)). -/
theorem IsPBasisSet.exists_mem_span_pMonomial {B : Set K}
    (hB : IsPBasisSet (⊥ : Subfield K) p B) (e : ℕ) (x : K) :
    ∃ T : Finset K, (T : Set K) ⊆ B ∧
      x ∈ Submodule.span (iterateFrobenius K p e).range (Set.range (pMonomial (p := p ^ e) T)) := by
  have hx : x ∈ Algebra.adjoin (iterateFrobenius K p e).range B := by
    rw [hB.adjoin_iterateFrobenius_eq_top e]
    exact Algebra.mem_top
  obtain ⟨T, hTB, hxT⟩ := exists_finset_of_mem_algebraAdjoin hx
  exact ⟨T, hTB, by rw [span_pMonomial_iterateFrobenius]; exact hxT⟩

/-- For a finite `p`-basis `B` and each `e`, the `p^e`-monomials in `B` form a basis of `K` over `K^{p^e}` (Theorem 3.2.3(c)). -/
noncomputable def IsPBasis.iterateFrobeniusBasis {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) (e : ℕ) :
    Basis (B → Fin (p ^ e)) (iterateFrobenius K p e).range K :=
  Basis.mk (IsPIndependent.linearIndependent_iterateFrobenius hB.1 e) (by
    rw [span_pMonomial_iterateFrobenius,
      ((isPBasisSet_coe_iff B).mpr hB).adjoin_iterateFrobenius_eq_top e]
    intro x _
    exact Algebra.mem_top (R := (iterateFrobenius K p e).range))

/-- The basis `IsPBasis.iterateFrobeniusBasis` consists of the `p^e`-monomials in `B`. -/
@[simp]
theorem IsPBasis.coe_iterateFrobeniusBasis {B : Finset K} (hB : IsPBasis (⊥ : Subfield K) p B)
    (e : ℕ) : ⇑(IsPBasis.iterateFrobeniusBasis hB e) = pMonomial (p := p ^ e) B :=
  Basis.coe_mk _ _

/-- For a finite `p`-basis `B` and each `e`, `[K : K^{p^e}] = p ^ (e |B|)` (Theorem 3.2.3(c)). -/
theorem IsPBasis.finrank_iterateFrobenius_range_eq {B : Finset K}
    (hB : IsPBasis (⊥ : Subfield K) p B) (e : ℕ) :
    finrank (iterateFrobenius K p e).range K = p ^ (e * B.card) := by
  classical
  rw [finrank_eq_card_basis (IsPBasis.iterateFrobeniusBasis hB e), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe, ← pow_mul]

end Singularity
