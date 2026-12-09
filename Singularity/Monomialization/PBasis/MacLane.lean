/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Basic
import Singularity.Algebra.MacLaneCriterion
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Separable extensions and the criterion of Mac Lane

This file proves Theorem 3.2.7 of Volume 10 of the handbook, the criterion of Mac Lane, for fields with a finite `p`-basis, and Corollary 3.2.10, that a separably generated extension is separable. Let `K / k` be an extension of fields of characteristic `p`.

Definition 3.2.2 calls `K / k` separable if `k` and `K^p` are linearly disjoint over `k^p`: every finite subset of `k` that is linearly independent over `k^p` stays linearly independent over `K^p`. This is `Singularity.Algebra.MacLaneCriterion.PreservesPIndep p k K`. It is the same as the notion of Mathlib, `Algebra.IsTranscendentalSeparable k K`: each finitely generated subextension has a separating transcendence basis (`preservesPIndep_iff_isTranscendentalSeparable`). For an algebraic extension this is `Algebra.IsSeparable k K`.

A subset `B` of `k` is `p`-independent in `K` when its image `B.image (algebraMap k K)` is `p`-independent over the prime field of `K`.

## Main results

* `Singularity.isPIndependent_image_iff`: `B` is `p`-independent in `K` if and only if the images of the `p`-monomials of `B` are linearly independent over `K^p`.
* `Singularity.IsPIndependent.image_of_preservesPIndep`: if `K / k` is separable, every `p`-independent finite subset of `k` stays `p`-independent in `K`.
* `Singularity.IsPIndependent.of_image`: a finite subset of `k` whose image is `p`-independent in `K` is `p`-independent in `k`.
* `Singularity.preservesPIndep_of_mem_span`: the core of (iii) ⇒ (i). Let `B ⊆ k` be finite and `p`-independent, with image `p`-independent in `K`. A finite subset of the span of the `p`-monomials of `B` over `k^p` that is independent over `k^p` stays independent over `K^p`.
* `Singularity.preservesPIndep_of_isPBasis`: if one finite `p`-basis of `k` is `p`-independent in `K`, then `K / k` is separable.
* `Singularity.preservesPIndep_iff_isTranscendentalSeparable`: Definition 3.2.2 agrees with `Algebra.IsTranscendentalSeparable`, by the criterion of Mac Lane in `Singularity/Algebra/MacLaneCriterion.lean` and in Mathlib (Stacks, Tag 030W).
* `Singularity.preservesPIndep_of_algebraicIndependent`, `Singularity.isTranscendentalSeparable_of_algebraicIndependent` and `Singularity.isTranscendentalSeparable_of_isSeparablyGenerated`: Corollary 3.2.10, a separably generated extension is separable.
* `Singularity.preservesPIndep_iff_isReduced_tensorProduct` and `Singularity.isTranscendentalSeparable_iff_isReduced_tensorProduct`: Theorem 3.2.7, (i) if and only if (ii): `K / k` is separable if and only if `K ⊗_k k^{1/p}` is reduced. Here `k^{1/p}` is any field `L` over `k` whose `p`-th powers lie in `k` and in which every element of `k` has a `p`-th root; such a field exists (`Singularity.exists_field_algebraMap_eq_pow`).
* `Singularity.macLane_tfae`: Theorem 3.2.7, conditions (i), (iii) and (iv), for a field `k` with a finite `p`-basis.
* `Singularity.exists_isPBasis_superset_image`: Theorem 3.2.7, last claim: if `K / k` is separable and `K` is F-finite, a `p`-basis of `k` extends to a `p`-basis of `K`.

## The proof

Let `B` be a `p`-basis of `k` with `p`-monomials `b^α`, and let `S ⊆ k` be finite and independent over `k^p`. Write `s = ∑_α a_{s,α}^p b^α` for `s ∈ S`. The rows `(a_{s,α})_α` are linearly independent over `k`, since a relation `∑_s λ_s a_{s,α} = 0` gives `∑_s λ_s^p s = 0`. A relation `∑_s y_s^p s = 0` with `y_s ∈ K` reads `∑_α (∑_s y_s a_{s,α})^p b^α = 0`. If the `b^α` stay independent over `K^p`, then `∑_s y_s a_{s,α} = 0` for each `α`. The rows stay independent over `K` (`linearIndependent_algebraMap_comp_iff`), so `y = 0`.

## What is not here

Conditions (iii) and (iv) of Theorem 3.2.7 are here only for a field `k` with a finite `p`-basis. For any `p`-basis they are in `Singularity/Monomialization/PBasis/MacLaneInfinite.lean`.
-/

open Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion
open scoped TensorProduct

universe u

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime]

/-- A finite subset `B` of `k` is `p`-independent in `K` if and only if the images in `K` of the `p`-monomials of `B` are linearly independent over `K^p`. -/
theorem isPIndependent_image_iff [CharP K p] [DecidableEq K] (B : Finset k) :
    IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K)) ↔
      LinearIndependent (frobenius K p).range
        (fun α : B → Fin p => algebraMap k K (pMonomial (p := p) B α)) := by
  have hinj := (algebraMap k K).injective
  let e : B ≃ B.image (algebraMap k K) := Equiv.ofBijective
    (fun b => ⟨algebraMap k K b, Finset.mem_image_of_mem _ b.2⟩)
    ⟨fun b c h => Subtype.ext (hinj (congrArg Subtype.val h)), fun c => by
      obtain ⟨b, hb, hbc⟩ := Finset.mem_image.mp c.2
      exact ⟨⟨b, hb⟩, Subtype.ext hbc⟩⟩
  let e' : (B → Fin p) ≃ (B.image (algebraMap k K) → Fin p) := e.arrowCongr (Equiv.refl _)
  have hcomp : pMonomial (p := p) (B.image (algebraMap k K)) ∘ e' =
      fun α => algebraMap k K (pMonomial (p := p) B α) := by
    funext α
    simp only [Function.comp, pMonomial, map_prod, map_pow]
    exact (Fintype.prod_equiv e _ _ fun b => by simp [e', e]; rfl).symm
  rw [IsPIndependent, linearIndependent_subring_congr (pSubring_bot p), ← hcomp,
    linearIndependent_equiv]

/-- An element of `K^p` is a `p`-th power. -/
private theorem exists_pow_eq [CharP K p] (x : (frobenius K p).range) : ∃ z : K, z ^ p = x := by
  obtain ⟨z, hz⟩ := x.2
  exact ⟨z, hz⟩

/-- **Separable extensions keep `p`-independence** (Theorem 3.2.7, (i) ⇒ (iv)). If `K / k` is separable in the sense of Definition 3.2.2, then every finite subset of `k` that is `p`-independent stays `p`-independent in `K`. -/
theorem IsPIndependent.image_of_preservesPIndep [CharP k p] [CharP K p] [DecidableEq K]
    (h : PreservesPIndep p k K) {B : Finset k} (hB : IsPIndependent (⊥ : Subfield k) p B) :
    IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K)) := by
  classical
  rw [isPIndependent_image_iff, Fintype.linearIndependent_iff]
  intro g hg α
  choose y hy using fun α => exists_pow_eq (g α)
  set M := pMonomial (p := p) B
  have hMinj : Function.Injective M := hB.injective
  have hinv : ∀ β, Function.invFun M (M β) = β := Function.leftInverse_invFun hMinj
  have hk := Fintype.linearIndependent_iff.mp hB
  have key := h (Finset.univ.image M) (fun a ha => ?_) (y ∘ Function.invFun M) ?_ (M α)
    (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  · apply Subtype.ext
    simp only [Function.comp_apply, hinv] at key
    rw [← hy α, key, zero_pow hp.out.ne_zero, ZeroMemClass.coe_zero]
  · rw [Finset.sum_image fun x _ y _ hxy => hMinj hxy] at ha
    intro b hb
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hb
    have := hk (fun γ => ⟨a (M γ) ^ p, pow_mem_pSubring _⟩) (by simpa [Subring.smul_def] using ha) β
    exact pow_eq_zero_iff hp.out.ne_zero |>.mp (congrArg Subtype.val this)
  · rw [Finset.sum_image fun x _ y _ hxy => hMinj hxy]
    simpa [hinv, hy, Subring.smul_def] using hg

/-- **`p`-independence descends** to a subfield: if the image in `K` of a finite subset `B` of `k` is `p`-independent, then `B` is `p`-independent in `k`. -/
theorem IsPIndependent.of_image [CharP k p] [CharP K p] [DecidableEq K] {B : Finset k}
    (hB : IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K))) :
    IsPIndependent (⊥ : Subfield k) p B := by
  classical
  rw [isPIndependent_image_iff, Fintype.linearIndependent_iff] at hB
  rw [IsPIndependent, linearIndependent_subring_congr (pSubring_bot p),
    Fintype.linearIndependent_iff]
  intro g hg α
  choose y hy using fun α => exists_pow_eq (g α)
  have h := hB (fun α => ⟨_, (frobenius K p).mem_range_self (algebraMap k K (y α))⟩) ?_ α
  · apply Subtype.ext
    simpa [← hy α, frobenius_def, hp.out.ne_zero] using congrArg Subtype.val h
  · simpa [Subring.smul_def, frobenius_def, ← hy] using congrArg (algebraMap k K) hg

/-- The proof of Theorem 3.2.7, (iii) ⇒ (i), for one finite set. Let `B ⊆ k` be finite and
`p`-independent, with image `p`-independent in `K`. A finite subset `S` of the span of the
`p`-monomials of `B` over `k^p` that is linearly independent over `k^p` stays linearly independent
over `K^p`. -/
theorem preservesPIndep_of_mem_span [CharP k p] [CharP K p] [DecidableEq K] {B : Finset k}
    (hB : IsPIndependent (⊥ : Subfield k) p B)
    (hK : IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K))) {S : Finset k}
    (hSB : ∀ s ∈ S, s ∈ Submodule.span (pSubring (K := k) (⊥ : Subfield k) p)
      (Set.range (pMonomial (p := p) B)))
    (hS : ∀ a : k → k, ∑ b ∈ S, a b ^ p * b = 0 → ∀ b ∈ S, a b = 0) (y : k → K)
    (hy : ∑ b ∈ S, y b ^ p * algebraMap k K b = 0) : ∀ b ∈ S, y b = 0 := by
  classical
  rw [isPIndependent_image_iff, Fintype.linearIndependent_iff] at hK
  set M := pMonomial (p := p) B
  set f := algebraMap k K
  let bB := Basis.span hB
  let c : k → (B → Fin p) → pSubring (K := k) (⊥ : Subfield k) p := fun s α =>
    if hs : s ∈ Submodule.span (pSubring (K := k) (⊥ : Subfield k) p) (Set.range M) then
      bB.repr ⟨s, hs⟩ α else 0
  have hc : ∀ (s : k) (α : B → Fin p), ∃ a : k, a ^ p = c s α := fun s α => by
    obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := k)) _).mp (c s α).2
    exact ⟨a, ha⟩
  choose a ha using hc
  have hexp : ∀ s ∈ S, s = ∑ α, a s α ^ p * M α := fun s hs => by
    have h := congrArg Subtype.val (bB.sum_repr ⟨s, hSB s hs⟩)
    rw [Submodule.coe_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun α _ => ?_)
    have hbB : (bB α : k) = M α := congrArg Subtype.val (Basis.span_apply hB α)
    rw [Submodule.coe_smul, hbB, Subring.smul_def, smul_eq_mul, ha]
    simp [c, hSB s hs]
  intro s hs
  -- the relation over `K` gives the relations `∑_s y_s a_{s,α} = 0`
  have hrel : ∀ α, ∑ t ∈ S, y t * f (a t α) = 0 := by
    have h2 : ∑ α, (∑ t ∈ S, y t * f (a t α)) ^ p * f (M α) = 0 := by
      refine Eq.trans ?_ hy
      simp_rw [sum_pow_char, mul_pow, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [show algebraMap k K t = f (∑ α, a t α ^ p * M α) from congrArg f (hexp t ht)]
      simp [map_sum, Finset.mul_sum, mul_assoc]
    intro α
    have := hK (fun β => ⟨(∑ t ∈ S, y t * f (a t β)) ^ p, ⟨_, rfl⟩⟩)
      (by simpa [Subring.smul_def] using h2) α
    exact pow_eq_zero_iff hp.out.ne_zero |>.mp (congrArg Subtype.val this)
  -- the rows `(a_{s,α})_α` are linearly independent over `k`
  have hv : LinearIndependent k (fun t : S => fun α => a t α) := by
    rw [Fintype.linearIndependent_iff]
    intro l hl t
    have hl' : ∀ α, ∑ u : S, l u * a u α = 0 := fun α => by
      simpa using congrFun hl α
    have := hS (fun x => if hx : x ∈ S then l ⟨x, hx⟩ else 0) ?_ t t.2
    · simpa using this
    rw [← Finset.sum_coe_sort]
    simp only [Finset.coe_mem, dite_true]
    calc ∑ u : S, l u ^ p * (u : k) = ∑ u : S, l u ^ p * ∑ α, a u α ^ p * M α :=
          Finset.sum_congr rfl fun u _ => by rw [← hexp u u.2]
      _ = ∑ α, (∑ u : S, l u * a u α) ^ p * M α := by
          simp_rw [sum_pow_char, mul_pow, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          simp [mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun α _ => by rw [hl' α, zero_pow hp.out.ne_zero, zero_mul]
  -- so they stay linearly independent over `K`
  have hvK := (linearIndependent_algebraMap_comp_iff (S := K)).mpr hv
  exact Fintype.linearIndependent_iff.mp hvK (fun t => y t) (funext fun α => by
    simpa [← Finset.sum_coe_sort S] using hrel α) ⟨s, hs⟩

/-- **One `p`-basis that stays `p`-independent gives separability** (Theorem 3.2.7, (iii) ⇒ (i)).
If a finite `p`-basis `B` of `k` is `p`-independent in `K`, then `K / k` is separable in the sense
of Definition 3.2.2. -/
theorem preservesPIndep_of_isPBasis [CharP k p] [CharP K p] [DecidableEq K] {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B)
    (hK : IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K))) :
    PreservesPIndep p k K := fun _ hS y hy =>
  preservesPIndep_of_mem_span hB.1 hK (fun _ _ => hB.2 Submodule.mem_top) hS y hy

/-- **Definition 3.2.2 is separability in the sense of Mathlib.** The extension `K / k` keeps the linear independence over the `p`-th powers if and only if each finitely generated subextension has a separating transcendence basis. This is the criterion of Mac Lane (Stacks, Tag 030W): one direction is in `Singularity/Algebra/MacLaneCriterion.lean`, the other in Mathlib. -/
theorem preservesPIndep_iff_isTranscendentalSeparable [CharP k p] :
    PreservesPIndep p k K ↔ Algebra.IsTranscendentalSeparable k K := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  refine ⟨fun h => ⟨fun L _ => ?_⟩, fun _ => ?_⟩
  swap
  · exact preservesPIndep_of_linearIndependent_pow fun s hs =>
      linearIndependent_pow_of_isTranscendentalSeparable hs
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have hL : PreservesPIndep p k L := fun B hB y hy b hb => by
    refine Subtype.ext (h B hB (fun c => (y c : K)) ?_ b hb)
    simpa using congrArg Subtype.val hy
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      p hp.out fun s hs => linearIndependent_pow_of_preservesPIndep hL hs
  exact ⟨⟨s, hs, hsep⟩⟩

/-- **Separably generated extensions are separable** (Corollary 3.2.10 of Volume 10 of the handbook). Let `X ⊆ K` be algebraically independent over `k`, and let `K` be separable algebraic over `k(X)`. Then `K / k` is separable in the sense of Definition 3.2.2. The extension `k(X) / k` keeps `p`-independence because it is purely transcendental, `K / k(X)` keeps it because it is separable algebraic, and the property goes up the tower. -/
theorem preservesPIndep_of_algebraicIndependent [CharP k p] {X : Set K}
    (hX : AlgebraicIndependent k ((↑) : X → K))
    [Algebra.IsSeparable (IntermediateField.adjoin k X) K] : PreservesPIndep p k K := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (IntermediateField.adjoin k X) p :=
    charP_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k X)).injective p
  have hkE : PreservesPIndep p k (IntermediateField.adjoin k X) := preservesPIndep_adjoin hX
  have hEK : PreservesPIndep p (IntermediateField.adjoin k X) K :=
    preservesPIndep_of_linearIndependent_pow fun s hs => by
      simpa only [pow_one] using hs.map_pow_expChar_pow_of_isSeparable p 1
  exact hkE.trans hEK

/-- **Separably generated extensions are separable** (Corollary 3.2.10 of Volume 10 of the handbook), in the language of Mathlib. Let `X ⊆ K` be algebraically independent over `k`, and let `K` be separable algebraic over `k(X)`. Then every finitely generated subextension of `K / k` has a separating transcendence basis. -/
theorem isTranscendentalSeparable_of_algebraicIndependent [CharP k p] {X : Set K}
    (hX : AlgebraicIndependent k ((↑) : X → K))
    [Algebra.IsSeparable (IntermediateField.adjoin k X) K] :
    Algebra.IsTranscendentalSeparable k K :=
  preservesPIndep_iff_isTranscendentalSeparable.mp
    (preservesPIndep_of_algebraicIndependent (p := p) hX)

/-- **Separably generated extensions are separable** (Corollary 3.2.10 of Volume 10 of the handbook): an extension with a separating transcendence basis is separable. -/
theorem isTranscendentalSeparable_of_isSeparablyGenerated [CharP k p]
    [Algebra.IsSeparablyGenerated k K] : Algebra.IsTranscendentalSeparable k K := by
  obtain ⟨X, hX, _⟩ := ‹Algebra.IsSeparablyGenerated k K›.isSeparable
  exact isTranscendentalSeparable_of_algebraicIndependent (p := p) hX.1

/-- **The `p`-th power of a tensor over `k^{1/p}`.** Let `L` be a field over `k` and let `a_i ∈ k` with `a_i = y_i^p` in `L`. Then `(∑ y_i ⊗ x_i)^p = 1 ⊗ ∑ a_i x_i^p` in `L ⊗_k K`. This is the computation in the proof of Theorem 3.2.7, (i) if and only if (ii), of Volume 10 of the handbook. -/
theorem sum_tmul_pow_eq_one_tmul [CharP k p] {L : Type*} [Field L] [Algebra k L] {ι : Type*}
    (s : Finset ι) {y : ι → L} {x : ι → K} {a : ι → k}
    (ha : ∀ i ∈ s, algebraMap k L (a i) = y i ^ p) :
    (∑ i ∈ s, y i ⊗ₜ[k] x i) ^ p = (1 : L) ⊗ₜ[k] ∑ i ∈ s, a i • x i ^ p := by
  have : Nontrivial (L ⊗[k] K) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left (R := k) (A := L)
      (B := K) (algebraMap k K).injective
  have : CharP (L ⊗[k] K) p :=
    charP_of_injective_algebraMap (algebraMap k (L ⊗[k] K)).injective p
  rw [sum_pow_char, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Algebra.TensorProduct.tmul_pow, ← ha i hi, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

/-- **The criterion of Mac Lane, (i) if and only if (ii)** (Theorem 3.2.7 of Volume 10 of the handbook). Let `L` play the role of `k^{1/p}`: a field over `k` whose `p`-th powers lie in `k`, and in which every element of `k` is a `p`-th power. Then `K / k` is separable in the sense of Definition 3.2.2 if and only if the ring `K ⊗_k k^{1/p}` is reduced. For `z ∈ k^{1/p} ⊗_k K`, `z^p = 1 ⊗ c` for some `c ∈ K`. Writing `z = ∑ y_i ⊗ x_i` with the `x_i` free over `k`, `c = ∑ y_i^p x_i^p`, and separability says that the `x_i^p` stay free over `k`. -/
theorem preservesPIndep_iff_isReduced_tensorProduct [CharP k p] (L : Type*) [Field L]
    [Algebra k L] (hpow : ∀ y : L, ∃ a : k, algebraMap k L a = y ^ p)
    (hroot : ∀ a : k, ∃ y : L, algebraMap k L a = y ^ p) :
    PreservesPIndep p k K ↔ IsReduced (K ⊗[k] L) := by
  classical
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hcomm : IsReduced (K ⊗[k] L) ↔ IsReduced (L ⊗[k] K) :=
    ⟨fun _ => isReduced_of_injective (Algebra.TensorProduct.comm k L K).toRingHom
      (Algebra.TensorProduct.comm k L K).injective,
     fun _ => isReduced_of_injective (Algebra.TensorProduct.comm k K L).toRingHom
      (Algebra.TensorProduct.comm k K L).injective⟩
  rw [hcomm]
  constructor
  · intro hD
    refine (isReduced_iff_pow_one_lt p hp.out.one_lt).mpr fun z hz => ?_
    let b := Basis.ofVectorSpace k K
    let B := Algebra.TensorProduct.basis L b
    choose a ha using hpow
    have hz' : z = ∑ i ∈ (B.repr z).support, B.repr z i ⊗ₜ[k] (b i : K) := by
      conv_lhs => rw [← B.linearCombination_repr z]
      simp [Finsupp.linearCombination_apply, Finsupp.sum, B, TensorProduct.smul_tmul']
    have h0 : ∑ i ∈ (B.repr z).support, a (B.repr z i) • (b i : K) ^ p = 0 := by
      apply Module.Flat.tensorProduct_mk_injective k K L
      simp only [TensorProduct.mk_apply, TensorProduct.tmul_zero]
      rw [← sum_tmul_pow_eq_one_tmul _ fun i _ => ha (B.repr z i), ← hz', hz]
    have hli := Fintype.linearIndependent_iff.mp (linearIndependent_pow_of_preservesPIndep hD
      (b.linearIndependent.comp (fun i : (B.repr z).support => (i : _)) Subtype.val_injective))
      (fun i => a (B.repr z i))
      ((Finset.sum_coe_sort _ fun i => a (B.repr z i) • (b i : K) ^ p).trans h0)
    rw [hz']
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 : B.repr z i ^ p = 0 := by rw [← ha, hli ⟨i, hi⟩, map_zero]
    rw [pow_eq_zero_iff hp.out.ne_zero |>.mp h1, TensorProduct.zero_tmul]
  · intro _
    refine preservesPIndep_of_linearIndependent_pow fun s hs => ?_
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose y hy using hroot
    have hz : (∑ j : s, y (g j) ⊗ₜ[k] (j : K)) ^ p = 0 := by
      rw [sum_tmul_pow_eq_one_tmul _ fun j _ => hy (g j), hg, TensorProduct.tmul_zero]
    have hz0 := IsReduced.eq_zero _ ⟨p, hz⟩
    have hli := Fintype.linearIndependent_iff.mp (Module.Flat.linearIndependent_one_tmul (S := L) hs)
      (fun j => y (g j)) ((Finset.sum_congr rfl fun j _ => by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]).trans hz0) i
    have h1 : algebraMap k L (g i) = 0 := by rw [hy, hli, zero_pow hp.out.ne_zero]
    exact (map_eq_zero_iff _ (algebraMap k L).injective).mp h1

/-- **The criterion of Mac Lane, (i) if and only if (ii)** (Theorem 3.2.7 of Volume 10 of the handbook), in the language of Mathlib. With `L` as in `preservesPIndep_iff_isReduced_tensorProduct`, every finitely generated subextension of `K / k` has a separating transcendence basis if and only if `K ⊗_k k^{1/p}` is reduced. -/
theorem isTranscendentalSeparable_iff_isReduced_tensorProduct [CharP k p] (L : Type*) [Field L]
    [Algebra k L] (hpow : ∀ y : L, ∃ a : k, algebraMap k L a = y ^ p)
    (hroot : ∀ a : k, ∃ y : L, algebraMap k L a = y ^ p) :
    Algebra.IsTranscendentalSeparable k K ↔ IsReduced (K ⊗[k] L) :=
  preservesPIndep_iff_isTranscendentalSeparable.symm.trans
    (preservesPIndep_iff_isReduced_tensorProduct L hpow hroot)

/-- **The field `k^{1/p}` exists** (Theorem 3.2.7 of Volume 10 of the handbook uses it). For a field `k` of characteristic `p` there is a field `L` over `k` whose `p`-th powers lie in `k` and in which every element of `k` is a `p`-th power: `k` itself, made a `k`-algebra by the Frobenius `a ↦ a^p`. -/
theorem exists_field_algebraMap_eq_pow (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra k L),
      (∀ y : L, ∃ a : k, algebraMap k L a = y ^ p) ∧ ∀ a : k, ∃ y : L, algebraMap k L a = y ^ p :=
  ⟨k, inferInstance, (frobenius k p).toAlgebra, fun y => ⟨y, rfl⟩, fun a => ⟨a, rfl⟩⟩

/-- **The criterion of Mac Lane** (Theorem 3.2.7, conditions (i), (iii) and (iv)). Let `k` have a finite `p`-basis. The following are equivalent: `K / k` is separable; some `p`-basis of `k` is `p`-independent in `K`; every `p`-basis of `k` is `p`-independent in `K`. -/
theorem macLane_tfae [CharP k p] [DecidableEq K] (hk : HasPBasis k p) :
    List.TFAE [Algebra.IsTranscendentalSeparable k K,
      ∃ B : Finset k, IsPBasis (⊥ : Subfield k) p B ∧
        IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K)),
      ∀ B : Finset k, IsPBasis (⊥ : Subfield k) p B →
        IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K))] := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  tfae_have 1 → 3 := fun h B hB =>
    IsPIndependent.image_of_preservesPIndep (preservesPIndep_iff_isTranscendentalSeparable.mpr h)
      hB.1
  tfae_have 3 → 2 := fun h => hk.imp fun B hB => ⟨hB, h B hB⟩
  tfae_have 2 → 1 := fun ⟨B, hB, hBK⟩ =>
    preservesPIndep_iff_isTranscendentalSeparable.mp (preservesPIndep_of_isPBasis hB hBK)
  tfae_finish

/-- **`p`-bases extend along separable extensions** (Theorem 3.2.7, last claim). If `K / k` is separable and `K` is F-finite, every finite `p`-basis of `k` extends to a `p`-basis of `K`. -/
theorem exists_isPBasis_superset_image [CharP k p] [CharP K p] [DecidableEq K]
    [Algebra.IsTranscendentalSeparable k K] (hK : IsFFiniteField K p) {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    ∃ B' : Finset K, B.image (algebraMap k K) ⊆ B' ∧ IsPBasis (⊥ : Subfield K) p B' := by
  obtain ⟨C, hC⟩ := isFFiniteField_iff_hasPBasis.mp hK
  have : Module.Finite (pSubring (⊥ : Subfield K) p) K := .of_basis (Basis.mk hC.1 hC.2)
  exact (IsPIndependent.image_of_preservesPIndep
    (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance) hB.1).exists_isPBasis_superset

end Singularity
