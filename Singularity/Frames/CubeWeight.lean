/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeField
import Singularity.Frames.GradedPair

/-!
# The weights of a cube frame

Let `A` be a link frame with variety `X`, function field `K` and torus `T`, and `n` a finite set of variables. Definition 11.1.7 of Volume 10 of the handbook lets the torus `T × 𝔾_m^n` act on `X × 𝔸^n`, and the paragraph "The graded pair" after it gives the weight `(ℓ, a)` part of `K' = K(t)` as `K_ℓ t^a`. This file defines these subgroups and proves the conditions of a link frame on them. They are the third stage of the construction of the cube frames.

## The proof

Products and inverses are clear. The image of `k` lies in `K_0 t^0`, since `ι` is compatible with the maps from `k`. For independence, let `∑ ι(g_(ℓ, a)) t^a = 0` with `g_(ℓ, a) ∈ K_ℓ`. Multiply by a monomial `t^N` with `N` large to make all exponents nonnegative. The `t_i` are algebraically independent over `ι K`, so for each `a` the sum `∑_ℓ g_(ℓ, a)` is zero. The `K_ℓ` are independent, so each `g_(ℓ, a)` is zero.

## Main results

* `Singularity.LinkFrame.cubeWeight`: the subgroup `K_ℓ t^a` of `K(t)`.
* `Singularity.LinkFrame.mul_mem_cubeWeight`, `Singularity.LinkFrame.inv_mem_cubeWeight`, `Singularity.LinkFrame.toFunctionField_mem_cubeWeight`, `Singularity.LinkFrame.iSupIndep_cubeWeight`: the conditions of a link frame on the weights.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable (n : Type u) {X : Scheme.{u}} [IsIntegral X]

/-- The coordinates `t_i` are nonzero in the function field. -/
theorem affineSpaceVar_ne_zero (i : n) : affineSpaceVar n X i ≠ 0 := by
  simpa using (map_ne_zero_iff _ (injective_eval₂Hom_affineSpaceVar n (X := X))).2
    (MvPolynomial.X_ne_zero i)

/-- `ι` is compatible with the maps from `k` to the function fields. -/
theorem affineSpaceFieldMap_toFunctionField {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    (c : k) : affineSpaceFieldMap n X (toFunctionField f c) =
      toFunctionField ((𝔸(n; X) ↘ X) ≫ f) c := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  have := nonempty_affineSpace_preimage n (⊤ : X.Opens)
  exact affineSpaceFieldMap_algebraMap n ⊤ (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))

/-- Laurent monomials in the `t_i` are linearly independent over `ι K`: if `∑_{a ∈ s} ι(c_a) t^a = 0`, then every `c_a` is zero. -/
theorem eq_zero_of_sum_affineSpaceFieldMap_mul_eq_zero [Fintype n] {s : Finset (n → ℤ)}
    {c : (n → ℤ) → X.functionField}
    (h : ∑ a ∈ s, affineSpaceFieldMap n X (c a) * ∏ i, affineSpaceVar n X i ^ a i = 0)
    {a : n → ℤ} (ha : a ∈ s) : c a = 0 := by
  classical
  set N : n → ℤ := fun i => ∑ b ∈ s, |b i|
  have hN : ∀ b ∈ s, ∀ i, 0 ≤ b i + N i := fun b hb i => by
    have := Finset.single_le_sum (f := fun b : n → ℤ => |b i|) (fun _ _ => abs_nonneg _) hb
    linarith [neg_abs_le (b i)]
  let d : (n → ℤ) → n →₀ ℕ := fun b => Finsupp.equivFunOnFinite.symm fun i => (b i + N i).toNat
  have hd : Set.InjOn d s := by
    intro b hb b' hb' e
    funext i
    have := DFunLike.congr_fun e i
    simp only [d, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    have := hN b hb i
    have := hN b' hb' i
    omega
  have hterm : ∀ b ∈ s, MvPolynomial.eval₂Hom (affineSpaceFieldMap n X) (affineSpaceVar n X)
      (MvPolynomial.monomial (d b) (c b)) = affineSpaceFieldMap n X (c b) *
        (∏ i, affineSpaceVar n X i ^ b i) * ∏ i, affineSpaceVar n X i ^ N i := by
    intro b hb
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    rw [← zpow_add₀ (affineSpaceVar_ne_zero n i), ← Int.toNat_of_nonneg (hN b hb i), zpow_natCast]
    rfl
  have hP : ∑ b ∈ s, MvPolynomial.monomial (d b) (c b) = 0 := by
    refine injective_eval₂Hom_affineSpaceVar n ?_
    rw [map_sum, map_zero, Finset.sum_congr rfl hterm, ← Finset.sum_mul, h, zero_mul]
  have := congrArg (fun P : MvPolynomial n X.functionField => P.coeff (d a)) hP
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a (fun b hb hba => by
    simp [MvPolynomial.coeff_monomial, show d b ≠ d a from fun e => hba (hd hb ha e)])
    (fun h => absurd ha h)] at this
  simpa [MvPolynomial.coeff_monomial] using this

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) [Fintype n]

/-- The weight `(ℓ, a)` part `K_ℓ t^a` of the function field `K(t)` of `X × 𝔸^n`, for the torus `T × 𝔾_m^n` (Definition 11.1.7). -/
noncomputable def cubeWeight (p : (Fin A.rank → ℤ) × (n → ℤ)) :
    AddSubgroup 𝔸(n; A.X).functionField :=
  (A.weight p.1).map ((AddMonoidHom.mulRight (∏ i, affineSpaceVar n A.X i ^ p.2 i)).comp
    (affineSpaceFieldMap n A.X).toAddMonoidHom)

/-- The elements of `K_ℓ t^a` are the `ι(g) t^a` with `g ∈ K_ℓ`. -/
theorem mem_cubeWeight {ℓ : Fin A.rank → ℤ} {a : n → ℤ} {F : 𝔸(n; A.X).functionField} :
    F ∈ A.cubeWeight n (ℓ, a) ↔
      ∃ g ∈ A.weight ℓ, F = affineSpaceFieldMap n A.X g * ∏ i, affineSpaceVar n A.X i ^ a i := by
  simp only [cubeWeight, AddSubgroup.mem_map, AddMonoidHom.coe_comp, Function.comp_apply,
    AddMonoidHom.coe_mulRight, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, eq_comm]

/-- `K_ℓ t^a · K_m t^b ⊆ K_(ℓ + m) t^(a + b)`. -/
theorem mul_mem_cubeWeight (p q : (Fin A.rank → ℤ) × (n → ℤ)) (F G : 𝔸(n; A.X).functionField)
    (hF : F ∈ A.cubeWeight n p) (hG : G ∈ A.cubeWeight n q) : F * G ∈ A.cubeWeight n (p + q) := by
  obtain ⟨ℓ, a⟩ := p
  obtain ⟨m, b⟩ := q
  obtain ⟨g, hg, rfl⟩ := (A.mem_cubeWeight n).1 hF
  obtain ⟨h, hh, rfl⟩ := (A.mem_cubeWeight n).1 hG
  refine (A.mem_cubeWeight n).2 ⟨g * h, A.mul_mem_weight _ _ _ _ hg hh, ?_⟩
  simp only [Pi.add_apply, zpow_add₀ (affineSpaceVar_ne_zero n (X := A.X) _),
    Finset.prod_mul_distrib, map_mul]
  ring

/-- `(K_ℓ t^a)⁻¹ ⊆ K_(-ℓ) t^(-a)`. -/
theorem inv_mem_cubeWeight (p : (Fin A.rank → ℤ) × (n → ℤ)) (F : 𝔸(n; A.X).functionField)
    (hF : F ∈ A.cubeWeight n p) : F⁻¹ ∈ A.cubeWeight n (-p) := by
  obtain ⟨ℓ, a⟩ := p
  obtain ⟨g, hg, rfl⟩ := (A.mem_cubeWeight n).1 hF
  refine (A.mem_cubeWeight n).2 ⟨g⁻¹, A.inv_mem_weight _ _ hg, ?_⟩
  simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, map_inv₀, mul_inv]

/-- The image of `k` lies in `K_0 t^0`. -/
theorem toFunctionField_mem_cubeWeight (c : k) :
    toFunctionField ((𝔸(n; A.X) ↘ A.X) ≫ A.toBase) c ∈ A.cubeWeight n 0 :=
  (A.mem_cubeWeight n).2 ⟨_, A.base_mem_weight c, by
    simp [affineSpaceFieldMap_toFunctionField]⟩

/-- The subgroups `K_ℓ t^a` are independent. -/
theorem iSupIndep_cubeWeight : iSupIndep (A.cubeWeight n) := by
  classical
  rw [← iSupIndep_map_orderIso_iff (AddSubgroup.toIntSubmodule : AddSubgroup _ ≃o _),
    iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  have hv' : ∀ p ∈ s, ∃ g ∈ A.weight p.1,
      v p = affineSpaceFieldMap n A.X g * ∏ i, affineSpaceVar n A.X i ^ p.2 i :=
    fun p hp => (A.mem_cubeWeight n).1 (hv p hp)
  choose! g hg hgv using hv'
  have hfib : ∀ a ∈ s.image Prod.snd, ∑ p ∈ s with p.2 = a, g p = 0 := by
    intro a ha
    refine eq_zero_of_sum_affineSpaceFieldMap_mul_eq_zero n
      (c := fun a => ∑ p ∈ s with p.2 = a, g p) ?_ ha
    rw [← hsum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd)
      fun p hp => Finset.mem_image_of_mem _ hp]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hgv p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2]
  intro p hp
  have hp' : p ∈ s.filter (·.2 = p.2) := Finset.mem_filter.2 ⟨hp, rfl⟩
  rw [hgv p hp, iSupIndep.eq_zero_of_sum_eq_zero A.independent (f := Prod.fst)
    (fun q hq q' hq' e => Prod.ext e (((Finset.mem_filter.1 hq).2).trans
      (Finset.mem_filter.1 hq').2.symm))
    (fun q hq => hg q (Finset.mem_filter.1 hq).1)
    (hfib _ (Finset.mem_image_of_mem _ hp)) hp', map_zero, zero_mul]

end LinkFrame

end Singularity
