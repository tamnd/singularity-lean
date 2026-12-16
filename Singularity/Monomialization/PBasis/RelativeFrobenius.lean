/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Singularity.Algebra.RelativeFrobenius
import Singularity.Control.PowerSeriesAdic
import Singularity.Monomialization.PBasis.Infinite

/-!
# The relative Frobenius of a `p`-basis of any cardinality, Lemma 3.2.11, Theorem 3.5.3(a) and Theorem 18.2.4

Let `p` be a prime, `K` a field of characteristic `p` and `B ⊆ K` a subset, finite or not. Put `A = 𝔽_p[X_b : b ∈ B]` and make `K` an `A`-algebra by `X_b ↦ b`. Before Theorem 9.1.4, Volume 10 of the handbook says that the generators of `A` form a log `p`-basis when the relative Frobenius `Φ : F_*A ⊗_A K → K`, `a ⊗ g ↦ a g^p`, is bijective. This file shows that a `p`-basis in the sense of Definition 3.2.1 (`IsPBasisSet`) satisfies this condition. The lifting theorem `Singularity.Algebra.existsUnique_lift_of_bijective_relativeFrobenius` then applies, and it gives Theorem 18.2.4 for a `p`-basis that need not be finite. The pushout property `Singularity.Algebra.existsUnique_of_bijective_relativeFrobenius` gives Lemma 3.2.11, lifting along thickenings, for such a `p`-basis, and the lifting theorem gives the section of Theorem 3.5.3(a).

## Main definitions

* `Singularity.pBasisEval p B`: the ring map `𝔽_p[X_b : b ∈ B] → K`, `X_b ↦ b`.
* `Singularity.pBasisAlgebra p B`: `K` as an algebra over `𝔽_p[X_b : b ∈ B]` through `pBasisEval p B`.

## Main results

* `Singularity.exists_eq_sum_monomial_tmul`: each element of `F_*A ⊗_A K` is a finite sum `∑_r X^r ⊗ g_r` over reduced exponents `r`, that is `r_b < p` for all `b`.
* `Singularity.relativeFrobenius_sum_monomial_tmul`: `Φ (∑_r X^r ⊗ g_r) = ∑_r b^r g_r^p`.
* `Singularity.IsPIndependentSet.eq_zero_of_sum_eq_zero`: if `B` is `p`-independent and `∑_r b^r g_r^p = 0` for finitely many reduced exponents `r`, then all `g_r` vanish.
* `Singularity.IsPIndependentSet.injective_relativeFrobenius`: if `B` is `p`-independent, then `Φ` is injective.
* `Singularity.IsPBasisSet.surjective_relativeFrobenius`: if `K = K^p(B)`, then `Φ` is surjective.
* `Singularity.IsPBasisSet.bijective_relativeFrobenius`: if `B` is a `p`-basis, then `Φ` is bijective.
* `Singularity.IsPBasisSet.existsUnique_ringHom_mvPowerSeries`: Theorem 18.2.4 for a `p`-basis `B` of any cardinality. For power series `P_b ∈ K[[X_1, …, X_r]]` with constant term `b`, there is exactly one ring map `K → K[[X_1, …, X_r]]` that reduces to the identity modulo `(X_1, …, X_r)` and sends each `b` to `P_b`. For a finite `p`-basis this is `Singularity.IsRingPBasis.existsUnique_ringHom_mvPowerSeries`.
* `Singularity.IsPBasisSet.existsUnique_lift`: Lemma 3.2.11 for a `p`-basis `B` of any cardinality. Let `π : A → A'` be a surjective ring map of rings of characteristic `p` with `a ^ p = 0` for every `a` in its kernel. A ring map `φ₀ : K → A'` with prescribed lifts `β b` of the `φ₀ b` lifts uniquely to a ring map `φ : K → A` with `φ b = β b`. For a finite `p`-basis this is `Singularity.IsRingPBasis.existsUnique_lift`.
* `Singularity.IsPBasisSet.existsUnique_section`: Theorem 3.5.3(a), the section, for a `p`-basis `B` of any cardinality. For a complete local ring `(A, 𝔪, κ)` of characteristic `p`, a `p`-basis `B` of `κ` and lifts `β b ∈ A` of the `b ∈ B`, there is exactly one ring section `κ → A` of the residue map with `b ↦ β b`. The coefficient fields of Theorem 3.5.3(a) and (b) are in `Singularity/Algebra/CoefficientFieldLift.lean`.

## The proof

Write an exponent `e` as `p q + r` with `r` reduced. As `c^p = c` in `𝔽_p`, `c X^e = (c X^q)^p X^r`, so `c X^e ⊗ g = X^r ⊗ (c b^q) g` in `F_*A ⊗_A K`. Hence each element of `F_*A ⊗_A K` is `∑_r X^r ⊗ g_r` with `r` reduced, and its image is `∑_r b^r g_r^p`. The monomials `b^r` that occur involve finitely many elements of `B`, and they are linearly independent over `K^p` by the `p`-independence of this finite set. So the image vanishes only if every `g_r` does. The image of `Φ` is a subring of `K` that contains `K^p` and `B`, so it is `K^p[B] = K^p(B)`.

For Theorem 18.2.4, make `K[[X]]` an `A`-algebra by `X_b ↦ P_b`. As `P_b ≡ b` modulo `(X)`, the map `K → K[[X]]/(X)`, `g ↦ g`, is an `A`-algebra map, and `K[[X]]` is complete and separated for the `(X)`-adic topology. The lifting theorem gives exactly one `A`-algebra map `K → K[[X]]` over it, and an `A`-algebra map is a ring map that sends `b = X_b · 1` to `P_b`.

For Lemma 3.2.11, the Frobenius of `A` kills the kernel of `π`, so it factors as `F ∘ π` with a ring map `F : A' → A`. The pushout property gives a ring map `φ : K → A` with `φ (X_b) = β b` on `𝔽_p[X_b : b ∈ B]` and `φ (g^p) = F (φ₀ g)`. The maps `π ∘ φ` and `φ₀` both send `X_b` to `φ₀ b` and `g^p` to `φ₀ g ^ p`, so they agree by the uniqueness of the pushout in `A'`. A ring map `φ'` with `π ∘ φ' = φ₀` and `φ' b = β b` has `φ' (g^p) = F (π (φ' g)) = F (φ₀ g)`, so it equals `φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open TensorProduct MvPolynomial Singularity.Algebra

namespace Singularity

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- The ring map `𝔽_p[X_b : b ∈ B] → K`, `X_b ↦ b`. -/
noncomputable def pBasisEval (B : Set K) : MvPolynomial B (ZMod p) →+* K :=
  eval₂Hom (ZMod.castHom dvd_rfl K) (↑)

variable {p}

@[simp]
theorem pBasisEval_X {B : Set K} (b : B) : pBasisEval p B (X b) = b :=
  eval₂Hom_X' _ _ b

theorem pBasisEval_monomial {B : Set K} (r : B →₀ ℕ) :
    pBasisEval p B (monomial r 1) = r.prod fun b n => (b : K) ^ n := by
  rw [pBasisEval, eval₂Hom_monomial, map_one, one_mul]

omit [CharP K p] in
/-- **`p`-independence of the reduced monomials.** Let `B` be `p`-independent. If `∑_r b^r g_r^p = 0`, the sum over a finite set of exponents `r` with `r_b < p` for all `b`, then each `g_r` vanishes. The exponents involve a finite subset `F` of `B`, and the monomials `b^r` are distinct `p`-monomials in `F`. -/
theorem IsPIndependentSet.eq_zero_of_sum_eq_zero {B : Set K}
    (hB : IsPIndependentSet (⊥ : Subfield K) p B) (s : Finset (B →₀ ℕ))
    (hs : ∀ r ∈ s, ∀ b, r b < p) (g : (B →₀ ℕ) → K)
    (h : ∑ r ∈ s, (r.prod fun b n => (b : K) ^ n) * g r ^ p = 0) : ∀ r ∈ s, g r = 0 := by
  classical
  let S : Finset B := s.biUnion Finsupp.support
  let F : Finset K := S.map (Function.Embedding.subtype _)
  have hFB : ∀ x ∈ F, x ∈ B := fun x hx => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hx
    exact b.2
  have hF : IsPIndependent (⊥ : Subfield K) p F := hB F fun x hx => hFB x hx
  have hsub : ∀ r ∈ s, r.support ⊆ S := fun r hr => Finset.subset_biUnion_of_mem _ hr
  let φ : s → F → Fin p := fun r x => ⟨r.1 ⟨x.1, hFB x.1 x.2⟩, hs r.1 r.2 _⟩
  have hφ : Function.Injective φ := by
    rintro ⟨r, hr⟩ ⟨r', hr'⟩ hrr
    refine Subtype.ext (Finsupp.ext fun b => ?_)
    by_cases hb : b ∈ S
    · exact congrArg Fin.val (congrFun hrr ⟨b.1, Finset.mem_map_of_mem _ hb⟩)
    · rw [Finsupp.notMem_support_iff.mp fun h => hb (hsub r hr h),
        Finsupp.notMem_support_iff.mp fun h => hb (hsub r' hr' h)]
  have hmon : ∀ r : s, pMonomial (p := p) F (φ r) = r.1.prod fun b n => (b : K) ^ n := by
    rintro ⟨r, hr⟩
    let f : K → K := fun y => if hy : y ∈ B then y ^ r ⟨y, hy⟩ else 1
    calc pMonomial (p := p) F (φ ⟨r, hr⟩) = ∏ x : F, f x :=
          Finset.prod_congr rfl fun x _ =>
            (dite_eq_left (hFB x.1 x.2) : f x = (x : K) ^ r ⟨x, hFB x.1 x.2⟩).symm
      _ = ∏ b ∈ S, f b := (Finset.prod_coe_sort F f).trans (Finset.prod_map S _ f)
      _ = ∏ b ∈ S, (b : K) ^ r b := Finset.prod_congr rfl fun b _ => dite_eq_left b.2
      _ = r.prod fun b n => (b : K) ^ n :=
          (Finsupp.prod_of_support_subset r (hsub r hr) _ fun _ _ => pow_zero _).symm
  have hli : LinearIndependent (pSubring (K := K) (⊥ : Subfield K) p)
      fun r : s => r.1.prod fun b n => (b : K) ^ n := by
    have := LinearIndependent.comp hF φ hφ
    rwa [show pMonomial (p := p) F ∘ φ = fun r : s => r.1.prod fun b n => (b : K) ^ n from
      funext hmon] at this
  intro r hr
  have key := Fintype.linearIndependent_iff.mp hli
    (fun r => ⟨g r ^ p, pow_mem_pSubring _⟩) ?_ ⟨r, hr⟩
  · exact (pow_eq_zero_iff hp.out.ne_zero).mp (Subtype.ext_iff.mp key)
  · rw [← h, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Subring.smul_def, smul_eq_mul]
    exact mul_comm _ _

variable (p) in
/-- `K` as an algebra over `A = 𝔽_p[X_b : b ∈ B]` through `X_b ↦ b`. -/
noncomputable abbrev pBasisAlgebra (B : Set K) : Algebra (MvPolynomial B (ZMod p)) K :=
  (pBasisEval p B).toAlgebra

section Frobenius

attribute [local instance] pBasisAlgebra

variable (B : Set K)

/-- Each element of `F_*A ⊗_A K` is a finite sum `∑_r X^r ⊗ g_r` over reduced exponents `r`, that is `r_b < p` for all `b`. For a monomial `c X^e` with `e = p q + r` and `r` reduced, `c X^e = (c X^q)^p X^r`, as `c^p = c` in `𝔽_p`, so `c X^e ⊗ g = X^r ⊗ (c b^q) g`. -/
theorem exists_eq_sum_monomial_tmul
    (t : FrobeniusPushforward (MvPolynomial B (ZMod p)) p ⊗[MvPolynomial B (ZMod p)] K) :
    ∃ c : (B →₀ ℕ) →₀ K, (∀ r ∈ c.support, ∀ b, r b < p) ∧
      t = c.sum fun r g => FrobeniusPushforward.of _ p (monomial r 1) ⊗ₜ g := by
  classical
  let P : FrobeniusPushforward (MvPolynomial B (ZMod p)) p ⊗[MvPolynomial B (ZMod p)] K → Prop :=
    fun t => ∃ c : (B →₀ ℕ) →₀ K, (∀ r ∈ c.support, ∀ b, r b < p) ∧
      t = c.sum fun r g => FrobeniusPushforward.of _ p (monomial r 1) ⊗ₜ g
  have hadd : ∀ t t', P t → P t' → P (t + t') := by
    rintro t t' ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine ⟨c + c', fun r hr => ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hr) with h | h
      exacts [hc r h, hc' r h]
    · rw [Finsupp.sum_add_index' (fun _ => tmul_zero _ _) fun _ _ _ => tmul_add _ _ _]
  have hmono : ∀ (e : B →₀ ℕ) (a : ZMod p) (g : K),
      P (FrobeniusPushforward.of _ p (monomial e a) ⊗ₜ g) := by
    intro e a g
    let q : B →₀ ℕ := e.mapRange (· / p) (Nat.zero_div p)
    let r : B →₀ ℕ := e.mapRange (· % p) (Nat.zero_mod p)
    have he : monomial e a = monomial q a ^ p * monomial r (1 : ZMod p) := by
      rw [monomial_pow, monomial_mul_monomial, ZMod.pow_card, mul_one]
      refine congrArg (fun e' => monomial e' a) (Finsupp.ext fun b => ?_)
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.mapRange_apply, q, r]
      exact (Nat.div_add_mod _ _).symm
    refine ⟨Finsupp.single r (algebraMap _ K (monomial q a) * g), fun r' hr' b => ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply, ne_eq, ite_eq_right_iff, not_forall] at hr'
      obtain ⟨rfl, -⟩ := hr'
      exact Nat.mod_lt _ hp.out.pos
    · rw [Finsupp.sum_single_index, he, ← FrobeniusPushforward.smul_of, smul_tmul, Algebra.smul_def]
      exact tmul_zero _ _
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact hadd _ _ hx hy
  | tmul x g =>
    obtain ⟨a, rfl⟩ := (FrobeniusPushforward.of _ p).surjective x
    induction a using MvPolynomial.induction_on' with
    | monomial e c => exact hmono e c g
    | add a a' ha ha' =>
      rw [map_add, add_tmul]
      exact hadd _ _ ha ha'

/-- `Φ (∑_r X^r ⊗ g_r) = ∑_r b^r g_r^p`. -/
theorem relativeFrobenius_sum_monomial_tmul (c : (B →₀ ℕ) →₀ K) :
    relativeFrobenius p (MvPolynomial B (ZMod p)) K
        (c.sum fun r g => FrobeniusPushforward.of _ p (monomial r 1) ⊗ₜ g) =
      ∑ r ∈ c.support, (r.prod fun b n => (b : K) ^ n) * c r ^ p := by
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [relativeFrobenius_tmul, RingHom.algebraMap_toAlgebra, pBasisEval_monomial]

variable {B}

/-- If `B` is `p`-independent, then the relative Frobenius `Φ : F_*A ⊗_A K → K` of `A = 𝔽_p[X_b : b ∈ B]` is injective. -/
theorem IsPIndependentSet.injective_relativeFrobenius
    (hB : IsPIndependentSet (⊥ : Subfield K) p B) :
    Function.Injective (relativeFrobenius p (MvPolynomial B (ZMod p)) K) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨c, hc, rfl⟩ := exists_eq_sum_monomial_tmul B t
  rw [relativeFrobenius_sum_monomial_tmul] at ht
  have hc0 : c = 0 := Finsupp.support_eq_empty.mp <| Finset.eq_empty_of_forall_notMem fun r hr =>
    Finsupp.mem_support_iff.mp hr (hB.eq_zero_of_sum_eq_zero c.support hc c ht r hr)
  rw [hc0, Finsupp.sum_zero_index]

/-- If `K = K^p(B)`, then the relative Frobenius `Φ : F_*A ⊗_A K → K` of `A = 𝔽_p[X_b : b ∈ B]` is surjective: its image is a subring that contains `K^p` and `B`, and `K^p(B) = K^p[B]`. -/
theorem IsPBasisSet.surjective_relativeFrobenius (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    Function.Surjective (relativeFrobenius p (MvPolynomial B (ZMod p)) K) := by
  have htop : Algebra.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B = ⊤ := by
    rw [← adjoin_toSubalgebra_pSubring, hB.2, IntermediateField.top_toSubalgebra]
  suffices h : ∀ x, x ∈ (relativeFrobenius p (MvPolynomial B (ZMod p)) K).range from
    fun x => RingHom.mem_range.mp (h x)
  intro x
  have hx : x ∈ Algebra.adjoin (pSubring (K := K) (⊥ : Subfield K) p) B := by
    rw [htop]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    have := algebraMap_mem_range_relativeFrobenius (p := p) (R := K) (X (R := ZMod p) (⟨x, hx⟩ : B))
    rwa [RingHom.algebraMap_toAlgebra, pBasisEval_X] at this
  | algebraMap c =>
    obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := K)) (c : K)).mp c.2
    change (c : K) ∈ _
    rw [← ha, frobenius_def]
    exact pow_mem_range_relativeFrobenius a
  | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy

/-- **The relative Frobenius of a `p`-basis of any cardinality.** If `B` is a `p`-basis of `K` (Definition 3.2.1 of Volume 10 of the handbook), then the relative Frobenius `Φ : F_*A ⊗_A K → K`, `a ⊗ g ↦ a g^p`, of `A = 𝔽_p[X_b : b ∈ B]` with `X_b ↦ b` is bijective. -/
theorem IsPBasisSet.bijective_relativeFrobenius (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    Function.Bijective (relativeFrobenius p (MvPolynomial B (ZMod p)) K) :=
  ⟨hB.1.injective_relativeFrobenius, hB.surjective_relativeFrobenius⟩

end Frobenius

section Lift

attribute [local instance] pBasisAlgebra

variable {σ : Type*} [Finite σ] {B : Set K}

/-- A ring map out of `𝔽_p[X_b : b ∈ β]` is determined by its values on the `X_b`. -/
theorem ringHom_ext_mvPolynomial_zmod {β T : Type*} [CommRing T]
    {f g : MvPolynomial β (ZMod p) →+* T}
    (h : ∀ b, f (X b) = g (X b)) : f = g :=
  MvPolynomial.ringHom_ext (fun r => congr($(RingHom.ext_zmod (f.comp C) (g.comp C)) r)) h

/-- **Theorem 18.2.4 of Volume 10 of the handbook (Hasse-Schmidt maps along a `p`-basis).** Let `B` be a `p`-basis of `K`, of any cardinality, and for each `b ∈ B` let `P_b ∈ K[[X_1, …, X_r]]` have constant term `b`. There is exactly one ring map `φ : K → K[[X_1, …, X_r]]` with `φ(g) ≡ g` modulo `(X_1, …, X_r)` for all `g ∈ K` and `φ(b) = P_b` for all `b ∈ B`. By `IsPBasisSet.bijective_relativeFrobenius` the lifting theorem `Singularity.Algebra.existsUnique_lift_of_bijective_relativeFrobenius` applies to `K → K[[X]] / (X)`, `g ↦ g`, over `A = 𝔽_p[X_b : b ∈ B]` acting on `K[[X]]` by `X_b ↦ P_b`. -/
theorem IsPBasisSet.existsUnique_ringHom_mvPowerSeries (hB : IsPBasisSet (⊥ : Subfield K) p B)
    (P : B → MvPowerSeries σ K) (hP : ∀ b, MvPowerSeries.constantCoeff (P b) = b) :
    ∃! θ : K →+* MvPowerSeries σ K,
      (∀ g, MvPowerSeries.constantCoeff (θ g) = g) ∧ ∀ b : B, θ b = P b := by
  let ψ : MvPolynomial B (ZMod p) →+* MvPowerSeries σ K :=
    eval₂Hom (MvPowerSeries.C.comp (ZMod.castHom dvd_rfl K)) P
  let _ : Algebra (MvPolynomial B (ZMod p)) (MvPowerSeries σ K) := ψ.toAlgebra
  have := isAdicComplete_varIdeal (σ := σ) (R := K)
  let 𝔫 := varIdeal σ K
  have hmk : ∀ x y : MvPowerSeries σ K, Ideal.Quotient.mk 𝔫 x = Ideal.Quotient.mk 𝔫 y ↔
      MvPowerSeries.constantCoeff x = MvPowerSeries.constantCoeff y := fun x y => by
    rw [Ideal.Quotient.eq, sub_mem_varIdeal_iff]
  -- a ring map `K → K[[X]]` with constant term the identity is an `A`-algebra map exactly when it
  -- sends `b` to `P_b`
  have hA : ∀ w : K →+* MvPowerSeries σ K, (∀ b : B, w b = P b) → w.comp (pBasisEval p B) = ψ :=
    fun w hw => ringHom_ext_mvPolynomial_zmod fun b => by
      rw [RingHom.comp_apply, pBasisEval_X, hw]
      exact (eval₂Hom_X' _ _ b).symm
  have hcomp : ((Ideal.Quotient.mk 𝔫).comp MvPowerSeries.C).comp (pBasisEval p B) =
      (Ideal.Quotient.mk 𝔫).comp ψ := ringHom_ext_mvPolynomial_zmod fun b => by
    simp only [RingHom.comp_apply]
    rw [pBasisEval_X, hmk, MvPowerSeries.constantCoeff_C]
    exact ((congrArg MvPowerSeries.constantCoeff (eval₂Hom_X' _ P b)).trans (hP b)).symm
  let u : K →ₐ[MvPolynomial B (ZMod p)] MvPowerSeries σ K ⧸ 𝔫 :=
    { (Ideal.Quotient.mk 𝔫).comp MvPowerSeries.C with
      commutes' := fun a => RingHom.congr_fun hcomp a }
  obtain ⟨v, hv, hvu⟩ := Algebra.existsUnique_lift_of_bijective_relativeFrobenius
    hB.bijective_relativeFrobenius 𝔫 u
  refine ⟨v.toRingHom, ⟨fun g => ?_, fun b => ?_⟩, fun w ⟨hw₁, hw₂⟩ => ?_⟩
  · have h := (hmk (v g) (MvPowerSeries.C g)).mp congr($hv g)
    rwa [MvPowerSeries.constantCoeff_C] at h
  · have h := v.commutes (X b)
    change v (pBasisEval p B (X b)) = ψ (X b) at h
    rw [pBasisEval_X] at h
    exact h.trans (eval₂Hom_X' _ P b)
  · let w' : K →ₐ[MvPolynomial B (ZMod p)] MvPowerSeries σ K :=
      { w with commutes' := fun a => congr($(hA w hw₂) a) }
    refine congrArg AlgHom.toRingHom (hvu w' (AlgHom.ext fun g => ?_))
    change Ideal.Quotient.mk 𝔫 (w g) = Ideal.Quotient.mk 𝔫 (MvPowerSeries.C g)
    rw [hmk, hw₁, MvPowerSeries.constantCoeff_C]

/-- **Lifting along thickenings for a `p`-basis of any cardinality** (Lemma 3.2.11 of Volume 10 of the handbook). Let `B` be a `p`-basis of `K`, and let `π : A → A'` be a surjective ring map of rings of characteristic `p` such that `a ^ p = 0` for each `a` in the kernel of `π`. Let `φ₀ : K → A'` be a ring map and `β b ∈ A` a lift of `φ₀ b` for each `b ∈ B`. Then there is a unique ring map `φ : K → A` with `π ∘ φ = φ₀` and `φ b = β b`. The Frobenius of `A` factors as `F ∘ π`, and the pushout property of `IsPBasisSet.bijective_relativeFrobenius` gives `φ` from `X_b ↦ β b` and `g ↦ F (φ₀ g)`. For a finite `p`-basis this is `Singularity.IsRingPBasis.existsUnique_lift`. -/
theorem IsPBasisSet.existsUnique_lift (hB : IsPBasisSet (⊥ : Subfield K) p B) {A A' : Type*}
    [CommRing A] [CommRing A'] [CharP A p] (π : A →+* A') (hs : Function.Surjective π)
    (hπ : ∀ a ∈ RingHom.ker π, a ^ p = 0) (φ₀ : K →+* A') (β : B → A)
    (hβ : ∀ b : B, π (β b) = φ₀ b) :
    ∃! φ : K →+* A, π.comp φ = φ₀ ∧ ∀ b : B, φ b = β b := by
  let F : A' →+* A := π.liftOfRightInverse (Function.surjInv hs)
    (Function.rightInverse_surjInv hs)
    ⟨frobenius A p, fun a ha => by rw [RingHom.mem_ker, frobenius_def]; exact hπ a ha⟩
  have hF : ∀ a, F (π a) = a ^ p := fun a => π.liftOfRightInverse_comp_apply _ _ _ a
  let ψ : MvPolynomial B (ZMod p) →+* A := eval₂Hom (ZMod.castHom dvd_rfl A) β
  have hψX : ∀ b : B, ψ (X b) = β b := fun b => eval₂Hom_X' _ _ b
  have hψ : π.comp ψ = φ₀.comp (pBasisEval p B) := ringHom_ext_mvPolynomial_zmod fun b => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hψX, pBasisEval_X, hβ]
  let χ : K →+* A := F.comp φ₀
  have hχ : ∀ g, π (χ g) = φ₀ (g ^ p) := fun g => by
    obtain ⟨y, hy⟩ := hs (φ₀ g)
    rw [RingHom.comp_apply, ← hy, hF, map_pow, hy, map_pow]
  have hc : ∀ a, χ (algebraMap (MvPolynomial B (ZMod p)) K a) = ψ (a ^ p) := fun a => by
    change F (φ₀ (pBasisEval p B a)) = ψ (a ^ p)
    rw [← RingHom.comp_apply φ₀, ← hψ, RingHom.comp_apply, hF, map_pow]
  obtain ⟨u, ⟨hu₁, hu₂⟩, hu⟩ :=
    Algebra.existsUnique_of_bijective_relativeFrobenius hB.bijective_relativeFrobenius ψ χ hc
  -- the uniqueness of the pushout in `A'` shows `π ∘ u = φ₀`
  obtain ⟨u', -, hu'⟩ := Algebra.existsUnique_of_bijective_relativeFrobenius
    hB.bijective_relativeFrobenius (π.comp ψ) (π.comp χ) fun a => congrArg π (hc a)
  have hπu : π.comp u = φ₀ := by
    refine (hu' _ ⟨?_, fun g => congrArg π (hu₂ g)⟩).trans
      (hu' _ ⟨hψ.symm, fun g => (hχ g).symm⟩).symm
    rw [RingHom.comp_assoc, hu₁]
  refine ⟨u, ⟨hπu, fun b => ?_⟩, fun φ ⟨hφ₁, hφ₂⟩ => hu φ ⟨?_, fun g => ?_⟩⟩
  · exact (congrArg u (pBasisEval_X b)).symm.trans
      ((RingHom.congr_fun hu₁ (X b)).trans (hψX b))
  · refine ringHom_ext_mvPolynomial_zmod fun b => ?_
    change φ (pBasisEval p B (X b)) = ψ (X b)
    rw [pBasisEval_X, hφ₂, hψX]
  · rw [map_pow, ← hF, ← RingHom.comp_apply π φ, hφ₁]
    rfl

end Lift

section CoefficientField

open IsLocalRing

/-- **Theorem 3.5.3(a), the section, for a `p`-basis of any cardinality.** Let `(A, 𝔪, κ)` be a local ring of characteristic `p` that is complete and separated for the `𝔪`-adic topology. Let `B` be a `p`-basis of `κ` and let `β b ∈ A` lift `b` for each `b ∈ B`. Then there is a unique ring map `s : κ → A` with `s a + 𝔪 = a` for all `a` and `s b = β b` for all `b ∈ B`. By `IsPBasisSet.bijective_relativeFrobenius` the lifting theorem `Singularity.Algebra.existsUnique_lift_of_bijective_relativeFrobenius` applies to the identity `κ → A/𝔪`, over `A = 𝔽_p[X_b : b ∈ B]` acting on `A` by `X_b ↦ β b`. For a finite `p`-basis this is `Singularity.IsRingPBasis.existsUnique_section`. -/
theorem IsPBasisSet.existsUnique_section {A : Type*} [CommRing A] [IsLocalRing A] [CharP A p]
    [CharP (ResidueField A) p] [IsAdicComplete (maximalIdeal A) A] {B : Set (ResidueField A)}
    (hB : IsPBasisSet (⊥ : Subfield (ResidueField A)) p B) (β : B → A)
    (hβ : ∀ b : B, residue A (β b) = b) :
    ∃! s : ResidueField A →+* A, (∀ a, residue A (s a) = a) ∧ ∀ b : B, s b = β b := by
  let ψ : MvPolynomial B (ZMod p) →+* A := eval₂Hom (ZMod.castHom dvd_rfl A) β
  let _ : Algebra (MvPolynomial B (ZMod p)) A := ψ.toAlgebra
  let _ : Algebra (MvPolynomial B (ZMod p)) (ResidueField A) := pBasisAlgebra p B
  have hψX : ∀ b : B, ψ (X b) = β b := fun b => eval₂Hom_X' _ _ b
  -- a ring map `κ → A` is an algebra map over `𝔽_p[X_b : b ∈ B]` when it sends `b` to `β b`
  have hA : ∀ w : ResidueField A →+* A, (∀ b : B, w b = β b) → w.comp (pBasisEval p B) = ψ :=
    fun w hw => ringHom_ext_mvPolynomial_zmod fun b => by
      rw [RingHom.comp_apply, pBasisEval_X, hw, hψX]
  have hcomp : (residue A).comp ψ = pBasisEval p B := ringHom_ext_mvPolynomial_zmod fun b => by
    rw [RingHom.comp_apply, hψX, hβ, pBasisEval_X]
  let u : ResidueField A →ₐ[MvPolynomial B (ZMod p)] A ⧸ maximalIdeal A :=
    { RingHom.id (ResidueField A) with commutes' := fun r => (RingHom.congr_fun hcomp r).symm }
  obtain ⟨v, hv, hvu⟩ := Algebra.existsUnique_lift_of_bijective_relativeFrobenius
    hB.bijective_relativeFrobenius (maximalIdeal A) u
  refine ⟨v.toRingHom, ⟨fun a => congr($hv a), fun b => ?_⟩, fun w ⟨hw₁, hw₂⟩ => ?_⟩
  · have h := v.commutes (X b)
    change v (pBasisEval p B (X b)) = ψ (X b) at h
    rwa [pBasisEval_X, hψX] at h
  · let w' : ResidueField A →ₐ[MvPolynomial B (ZMod p)] A :=
      { w with commutes' := fun r => congr($(hA w hw₂) r) }
    exact congrArg AlgHom.toRingHom (hvu w' (AlgHom.ext fun a => hw₁ a))

end CoefficientField

end Singularity
