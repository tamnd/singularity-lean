/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFlow
import Singularity.Frames.CubeWeight

/-!
# The characters of the flows of a cube frame

Let `A` be a link frame with function field `K`, and `n` a finite set of variables. Definition 11.1.7 of Volume 10 of the handbook extends the flows `θ_i` of `A` to `K' = K(t)` by fixing the `t_v`, and adds the translations `τ_v` of `t_v`. The paragraph "The chain" after it checks condition (C1): `θ_i^S` has character `(χ_i, 0)` and `τ_v` has character `(0, -e_v)`. This file proves it. It is the sixth stage of the construction of the cube frames.

## The proof

Call a power series `P ∈ K'⟦ε⟧` homogeneous of weight `w` for the character `χ` if its coefficient of `ε^m` has weight `w + m χ`. Products of homogeneous series are homogeneous, with the sum of the weights. If `P Q = 1` and `P` is homogeneous of weight `w` with nonzero constant term, then `Q` is homogeneous of weight `-w`: the coefficients of `Q` are found one by one from `P Q = 1`. An element of `K_ℓ t^a` is `ι(g) ∏ t_v^(a_v)`, so a ring map `f : K' → K'⟦ε⟧` with constant term the identity maps it to a homogeneous series of weight `(ℓ, a)` as soon as it does so for the `ι(g)` with `g ∈ K_ℓ` and for the `t_v`. For `θ_i^S` this is (C1) for `θ_i`, and `θ_i^S(t_v) = t_v`. For `τ_v` the images of the `ι(g)` are constant, and `τ_v(t_v) = t_v + ε` with `ε` of weight `(0, e_v) + (0, -e_v) = 0`.

## Main results

* `Singularity.IsHomogeneousSeries`: a power series homogeneous of weight `w` for a character `χ`.
* `Singularity.LinkFrame.cubeFlow_weight`: (C1) for `θ_i^S`, with character `(χ_i, 0)`.
* `Singularity.LinkFrame.cubeTranslation_weight`: (C1) for `τ_v`, with character `(0, -e_v)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

section Series

variable {Λ K : Type*} [AddCommGroup Λ] [Field K] (W : Λ → AddSubgroup K) (χ : Λ)

/-- The power series `P` is homogeneous of weight `w` for the character `χ` of `ε`: its coefficient of `ε^m` has weight `w + m χ`. -/
def IsHomogeneousSeries (w : Λ) (P : K⟦X⟧) : Prop :=
  ∀ m : ℕ, coeff m P ∈ W (w + (m : ℤ) • χ)

variable {W χ}

theorem isHomogeneousSeries_C {w : Λ} {a : K} (ha : a ∈ W w) :
    IsHomogeneousSeries W χ w (C a) := fun m => by
  rw [coeff_C]
  split_ifs with h
  · subst h
    simpa using ha
  · exact zero_mem _

theorem isHomogeneousSeries_X {w : Λ} (h : (1 : K) ∈ W (w + χ)) :
    IsHomogeneousSeries W χ w X := fun m => by
  rw [coeff_X]
  split_ifs with h'
  · subst h'
    simpa using h
  · exact zero_mem _

theorem IsHomogeneousSeries.add {w : Λ} {P Q : K⟦X⟧} (hP : IsHomogeneousSeries W χ w P)
    (hQ : IsHomogeneousSeries W χ w Q) : IsHomogeneousSeries W χ w (P + Q) := fun m => by
  rw [map_add]
  exact add_mem (hP m) (hQ m)

/-- The product of homogeneous series of weights `w` and `w'` is homogeneous of weight `w + w'`. -/
theorem IsHomogeneousSeries.mul (hW : ∀ ℓ m a b, a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m))
    {w w' : Λ} {P Q : K⟦X⟧} (hP : IsHomogeneousSeries W χ w P)
    (hQ : IsHomogeneousSeries W χ w' Q) : IsHomogeneousSeries W χ (w + w') (P * Q) := fun m => by
  rw [coeff_mul]
  refine sum_mem fun p hp => ?_
  have h := hW _ _ _ _ (hP p.1) (hQ p.2)
  rwa [show w + (p.1 : ℤ) • χ + (w' + (p.2 : ℤ) • χ) = w + w' + (m : ℤ) • χ by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    push_cast
    rw [add_smul]
    abel] at h

/-- A finite product of homogeneous series is homogeneous, of the sum of the weights. -/
theorem IsHomogeneousSeries.prod (hW : ∀ ℓ m a b, a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m))
    (h1 : (1 : K) ∈ W 0) {ι : Type*} (s : Finset ι) {w : ι → Λ} {P : ι → K⟦X⟧}
    (h : ∀ i ∈ s, IsHomogeneousSeries W χ (w i) (P i)) :
    IsHomogeneousSeries W χ (∑ i ∈ s, w i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousSeries_C (χ := χ) h1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul hW
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If `P Q = 1` and `P` is homogeneous of weight `w` with nonzero constant term, then `Q` is homogeneous of weight `-w`. -/
theorem IsHomogeneousSeries.of_mul_eq_one
    (hW : ∀ ℓ m a b, a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m))
    (hinv : ∀ ℓ a, a ∈ W ℓ → a⁻¹ ∈ W (-ℓ)) (h1 : (1 : K) ∈ W 0) {w : Λ} {P Q : K⟦X⟧}
    (hP : IsHomogeneousSeries W χ w P) (hP0 : constantCoeff P ≠ 0) (hPQ : P * Q = 1) :
    IsHomogeneousSeries W χ (-w) Q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have h0 : ((0, m) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal m :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add m)
  have hc := congrArg (coeff m) hPQ
  rw [coeff_mul, ← Finset.add_sum_erase _ _ h0, coeff_one] at hc
  have hP0' : coeff 0 P ≠ 0 := by rwa [coeff_zero_eq_constantCoeff_apply]
  have hQm : coeff m Q = (coeff 0 P)⁻¹ * ((if m = 0 then 1 else 0) -
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m), coeff p.1 P * coeff p.2 Q) := by
    rw [← hc]
    field_simp
    ring
  have hw : -w + (m : ℤ) • χ = -(w + ((0 : ℕ) : ℤ) • χ) + (m : ℤ) • χ := by
    rw [Nat.cast_zero, zero_smul, add_zero]
  rw [hQm, hw]
  refine hW _ _ _ _ (hinv _ _ (hP 0)) (sub_mem ?_ (sum_mem fun p hp => ?_))
  · split_ifs with h
    · subst h
      rw [Nat.cast_zero, zero_smul]
      exact h1
    · exact zero_mem _
  · obtain ⟨hp0, hp⟩ := Finset.mem_erase.1 hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have hlt : p.2 < m := by
      rcases p with ⟨a, b⟩
      simp only at hsum ⊢
      have : a ≠ 0 := fun ha => hp0 (Prod.ext ha (show b = m by omega))
      omega
    have h := hW _ _ _ _ (hP p.1) (ih p.2 hlt)
    rwa [show w + (p.1 : ℤ) • χ + (-w + (p.2 : ℤ) • χ) = (m : ℤ) • χ by
      rw [← hsum]
      push_cast
      rw [add_smul]
      abel] at h

/-- A ring map `f : K → K⟦ε⟧` with constant term the identity maps `t^a`, `a ∈ ℤ`, to a homogeneous series of weight `a w` if it maps `t ≠ 0` to one of weight `w`. -/
theorem IsHomogeneousSeries.zpow (hW : ∀ ℓ m a b, a ∈ W ℓ → b ∈ W m → a * b ∈ W (ℓ + m))
    (hinv : ∀ ℓ a, a ∈ W ℓ → a⁻¹ ∈ W (-ℓ)) (h1 : (1 : K) ∈ W 0) {f : K →+* K⟦X⟧}
    (hf : ∀ y, constantCoeff (f y) = y) {t : K} (ht : t ≠ 0) {w : Λ}
    (h : IsHomogeneousSeries W χ w (f t)) (a : ℤ) : IsHomogeneousSeries W χ (a • w) (f (t ^ a)) := by
  have hpow : ∀ k : ℕ, IsHomogeneousSeries W χ ((k : ℤ) • w) (f (t ^ k)) := by
    intro k
    simpa [map_pow, Finset.prod_const, Finset.sum_const] using
      IsHomogeneousSeries.prod hW h1 (Finset.range k) (w := fun _ => w) fun _ _ => h
  rcases a with k | k
  · simpa using hpow k
  · rw [zpow_negSucc, negSucc_zsmul, ← natCast_zsmul]
    refine (hpow (k + 1)).of_mul_eq_one hW hinv h1 (by rw [hf]; exact pow_ne_zero _ ht) ?_
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ ht), map_one]

end Series

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k) (n : Type u) [Fintype n]

theorem one_mem_cubeWeight : (1 : 𝔸(n; A.X).functionField) ∈ A.cubeWeight n 0 :=
  (A.mem_cubeWeight n).2 ⟨1, by simpa using A.base_mem_weight 1, by simp⟩

theorem affineSpaceVar_mem_cubeWeight [DecidableEq n] (u : n) :
    affineSpaceVar n A.X u ∈ A.cubeWeight n (0, Pi.single u 1) := by
  refine (A.mem_cubeWeight n).2 ⟨1, by simpa using A.base_mem_weight 1, ?_⟩
  rw [map_one, one_mul, Finset.prod_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
  simp

/-- A ring map `f : K' → K'⟦ε⟧` with constant term the identity maps `K_ℓ t^a` to homogeneous series of weight `(ℓ, a)` for a character `χ`, if it does so on the `ι(g)` with `g ∈ K_ℓ` and on the `t_v`. -/
theorem isHomogeneousSeries_of_mem_cubeWeight [DecidableEq n]
    {f : 𝔸(n; A.X).functionField →+* 𝔸(n; A.X).functionField⟦X⟧}
    (hf : ∀ y, constantCoeff (f y) = y) {χ : (Fin A.rank → ℤ) × (n → ℤ)}
    (hι : ∀ ℓ g, g ∈ A.weight ℓ →
      IsHomogeneousSeries (A.cubeWeight n) χ (ℓ, 0) (f (affineSpaceFieldMap n A.X g)))
    (hT : ∀ u, IsHomogeneousSeries (A.cubeWeight n) χ (0, Pi.single u 1)
      (f (affineSpaceVar n A.X u)))
    {p : (Fin A.rank → ℤ) × (n → ℤ)} {F : 𝔸(n; A.X).functionField}
    (hF : F ∈ A.cubeWeight n p) : IsHomogeneousSeries (A.cubeWeight n) χ p (f F) := by
  obtain ⟨ℓ, a⟩ := p
  obtain ⟨g, hg, rfl⟩ := (A.mem_cubeWeight n).1 hF
  have hw : ((ℓ, 0) + ∑ u, a u • ((0, Pi.single u 1) : (Fin A.rank → ℤ) × (n → ℤ))) = (ℓ, a) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [← hw, map_mul, map_prod]
  exact (hι ℓ g hg).mul (A.mul_mem_cubeWeight n)
    (IsHomogeneousSeries.prod (A.mul_mem_cubeWeight n) (A.one_mem_cubeWeight n) _ fun u _ =>
      IsHomogeneousSeries.zpow (A.mul_mem_cubeWeight n) (A.inv_mem_cubeWeight n)
        (A.one_mem_cubeWeight n) hf (affineSpaceVar_ne_zero n u) (hT u) (a u))

/-- Condition (C1) for the flow `θ_i^S` of the cube frame, with the character `(χ_i, 0)`. -/
theorem cubeFlow_weight [DecidableEq n] (i : Fin A.chainLength) :
    ∃ χ, ∀ p F (m : ℕ), F ∈ A.cubeWeight n p →
      coeff m (A.cubeFlow n i F) ∈ A.cubeWeight n (p + (m : ℤ) • χ) := by
  obtain ⟨χ, hχ⟩ := A.flow_weight i
  refine ⟨(χ, 0), fun p F m hF => A.isHomogeneousSeries_of_mem_cubeWeight n
    (A.constantCoeff_cubeFlow n i) (fun ℓ g hg m => ?_) (fun u => ?_) hF m⟩
  · rw [cubeFlow_map, coeff_map]
    refine (A.mem_cubeWeight n).2 ⟨_, hχ ℓ g m hg, ?_⟩
    simp
  · rw [cubeFlow_var]
    exact isHomogeneousSeries_C (A.affineSpaceVar_mem_cubeWeight n u)

/-- Condition (C1) for the translation `τ_v` of the cube frame, with the character `(0, -e_v)`. -/
theorem cubeTranslation_weight [DecidableEq n] (v : n) :
    ∃ χ, ∀ p F (m : ℕ), F ∈ A.cubeWeight n p →
      coeff m (A.cubeTranslation n v F) ∈ A.cubeWeight n (p + (m : ℤ) • χ) := by
  refine ⟨(0, -Pi.single v 1), fun p F m hF => A.isHomogeneousSeries_of_mem_cubeWeight n
    (A.constantCoeff_cubeTranslation n v) (fun ℓ g hg => ?_) (fun u => ?_) hF m⟩
  · rw [cubeTranslation_map]
    exact isHomogeneousSeries_C ((A.mem_cubeWeight n).2 ⟨g, hg, by simp⟩)
  · rw [cubeTranslation_var]
    refine (isHomogeneousSeries_C (A.affineSpaceVar_mem_cubeWeight n u)).add ?_
    split_ifs with h
    · subst h
      refine isHomogeneousSeries_X ?_
      convert A.one_mem_cubeWeight n using 2
      ext <;> simp
    · simpa using isHomogeneousSeries_C (χ := (0, -Pi.single v 1))
        (zero_mem (A.cubeWeight n (0, Pi.single u 1)))

end LinkFrame

end Singularity
