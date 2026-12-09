/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Toric.Multiplicity
import Singularity.Frames.Toric.StarCones
import Singularity.Link.SkeletonClosed
import Singularity.Link.ToricCone
import Singularity.Link.ToricIdealSheaf
import Singularity.Link.ToricResolution
import Singularity.Link.ToricResolutionPair
import Singularity.Scheme.ToricRegularOrbit

/-!
# Proposition 7.5.4(3): the components of the boundary and their multiplicities

Let `σ` be a cone, `m_0` a lattice point in the interior of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, and `Σ` a regular fan whose cones lie in `σ`, with toric morphism `p : X_Σ → U_σ`. Proposition 7.5.4(3) of Volume 10 of the handbook says that the components `D` of the boundary of `(X_Σ, p^* π)` correspond to the rays of `Σ`: there is a map `v` from the components onto the primitive vectors of the rays, injective on the components, and the multiplicity of `p^* π` along `D` is `m_D = ⟨m_0, v_D⟩`. This file proves this part (`Singularity.Fan.exists_rayVector`).

## The proof

* For `τ ∈ Σ` let `V(τ)` be the support of the ideal sheaf `I_τ` of Proposition 6.4.4(5) (`Singularity.Fan.orbitClosure`). Every point `x` has a smallest cone `τ_x` whose chart contains it, and `x ∈ V(τ)` exactly when `τ ⊆ τ_x` (`Singularity.Fan.IsOrbitCone.mem_orbitClosure_iff`).
* The generic point of the orbit of `τ` is the prime `I_{τ,τ}` of the chart `U_τ` (`Singularity.Fan.orbitPoint`), and its closure is `V(τ)` (`Singularity.Fan.closure_orbitPoint`).
* The complement of the torus is the union of the `V(ρ)` over the rays `ρ` of `Σ`, since every nonzero regular cone has a ray as a face (`Singularity.Fan.compl_torus_eq`). The support of `p^* π` is the complement of the torus, so its components are the `V(ρ)` (`Singularity.Fan.boundaryComponents_comap_toricBoundary`).
* For the multiplicity, let `x ∈ V(ρ)` with `ρ = ⟨b_i⟩` a ray of `τ_x = ⟨b_j, j ∈ t⟩`, `b` a basis of `ℤ^r`. On the chart `U_{τ_x}` the ideal of `V(ρ)` is `I_{ρ,τ_x} = (χ^{ε})` with `⟨ε, b_j⟩ = δ_{ij}`, which stays prime in the local ring at `x`, and `χ^{m_0} = (χ^{ε})^n χ^w` with `n = ⟨m_0, b_i⟩` and `χ^w ∉ I_{ρ,τ_x}`. So the largest power of the ideal of `V(ρ)` that contains `p^* π` at `x` is the `n`-th (`Singularity.Fan.boundaryMultiplicity_orbitClosure`).

## Main results

* `Singularity.Fan.boundaryComponents_comap_toricBoundary`: the components of the boundary are the closures `V(ρ)` of the orbits of the rays.
* `Singularity.Fan.boundaryMultiplicity_orbitClosure`: the multiplicity along `V(⟨u⟩)` is `⟨m_0, u⟩`.
* `Singularity.Fan.exists_rayVector`: the map `v` of Proposition 7.5.4(3).
-/

open AlgebraicGeometry CategoryTheory Singularity.Algebra

open scoped Matrix

universe u

namespace Singularity

/-- In a domain, if `e ≠ 0` does not divide `c`, the largest `k` with `(e^n c) ⊆ (e)^k` is `n`. -/
theorem sSup_span_pow_mul_le {L : Type*} [CommRing L] [IsDomain L] {e c : L} (he : e ≠ 0)
    (hc : ¬e ∣ c) (n : ℕ) :
    sSup {k : ℕ | Ideal.span {e ^ n * c} ≤ Ideal.span {e} ^ k} = n := by
  have hset : {k : ℕ | Ideal.span {e ^ n * c} ≤ Ideal.span {e} ^ k} = Set.Iic n := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_Iic, Ideal.span_singleton_pow,
      Ideal.span_singleton_le_span_singleton]
    refine ⟨fun h => ?_, fun h => (pow_dvd_pow e h).mul_right c⟩
    by_contra hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hk)
    rw [add_assoc, pow_add] at h
    exact hc ((dvd_pow_self e (Nat.succ_ne_zero j)).trans
      ((mul_dvd_mul_iff_left (pow_ne_zero n he)).1 h))
  rw [hset, csSup_Iic]

/-- A ring isomorphism reflects inclusions of ideals. -/
theorem map_le_map_iff_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    {I J : Ideal A} : I.map e ≤ J.map e ↔ I ≤ J := by
  refine ⟨fun h => ?_, Ideal.map_mono⟩
  have h' := Ideal.comap_mono (f := e) h
  rwa [Ideal.comap_map_of_bijective _ e.bijective,
    Ideal.comap_map_of_bijective _ e.bijective] at h'

/-- The image of an ideal under a ring isomorphism is its image under the ring map. -/
theorem map_ringEquiv_eq_map_toRingHom {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) : I.map e = I.map (e : A →+* B) :=
  rfl

/-- A ring isomorphism carries the radical to the radical. -/
theorem map_radical_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (I : Ideal A) : I.radical.map e = (I.map e).radical := by
  rw [← Ideal.comap_symm, ← Ideal.comap_symm, Ideal.comap_radical]

namespace Toric

variable {r : ℕ}

/-- The vectors of a basis of `ℤ^r` are primitive. -/
theorem isPrimitive_basis (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) (i : Fin r) :
    IsPrimitive (b i) := fun k z hz => by
  have h1 : (1 : ℤ) = k * b.repr z i := by
    have := congrArg (fun x => b.repr x i) hz
    simp only [Module.Basis.repr_self, LinearEquiv.map_smul, Finsupp.single_eq_same,
      Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  exact Nat.dvd_one.mp (Int.natCast_dvd.mp ⟨_, h1⟩)

/-- The vectors of a basis of `ℤ^r` are linearly independent in `ℝ^r`. -/
theorem linearIndependent_toReal_basis (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) :
    LinearIndependent ℝ (toReal ∘ b) := by
  have hstd : ∀ z : Fin r → ℤ, toReal z ∈ Submodule.span ℝ (Set.range (toReal ∘ b)) := fun z => by
    rw [← b.sum_repr z, toReal_sum']
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range (toReal ∘ b)) := by
    rintro x -
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    convert hstd fun j => if i = j then 1 else 0 using 1
    funext j
    simp only [toReal]
    split_ifs <;> simp
  exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by
    rw [Fintype.card_fin, Module.finrank_fin_fun])

/-- The cone spanned by part of a basis is the cone of the image of the part. -/
theorem hull_basis_eq_cone (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) (t : Finset (Fin r)) :
    PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) = cone (t.image b) := by
  classical
  rw [cone, Finset.coe_image]

/-- Part of a basis of `ℤ^r` is linearly independent in `ℝ^r`. -/
theorem linearIndepOn_image_basis (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) (t : Finset (Fin r)) :
    LinearIndepOn ℝ toReal ((t.image b : Finset (Fin r → ℤ)) : Set (Fin r → ℤ)) := by
  classical
  rw [Finset.coe_image]
  exact ((linearIndependent_toReal_basis b).linearIndepOn _).image_of_comp b toReal

/-- The cone of the empty set is the zero cone. -/
theorem cone_empty' : cone (∅ : Finset (Fin r → ℤ)) = ⊥ := by
  change Submodule.span _ _ = ⊥
  simp

/-- A face of a cone lies in the cone. -/
theorem le_of_isFace {τ σ : PointedCone ℝ (Fin r → ℝ)} (h : IsFace τ σ) : τ ≤ σ := by
  obtain ⟨m, -, hm⟩ := h
  exact fun u hu => ((hm u).1 hu).1

/-- The points of the ray `⟨u⟩` are the nonnegative multiples of `u`. -/
theorem mem_cone_singleton {u : Fin r → ℤ} {v : Fin r → ℝ} :
    v ∈ cone {u} ↔ ∃ c : ℝ, 0 ≤ c ∧ c • toReal u = v := by
  rw [cone, Finset.coe_singleton, Set.image_singleton]
  exact PointedCone.mem_hull_singleton

/-- A primitive vector on the ray of a primitive vector `u` is `u`. -/
theorem eq_of_toReal_mem_cone_singleton {u w : Fin r → ℤ} (hu : IsPrimitive u)
    (hw : IsPrimitive w) (h : toReal w ∈ cone {u}) : w = u := by
  obtain ⟨c, hc, e⟩ := mem_cone_singleton.1 h
  exact hu.eq_of_toReal_eq_smul hw hc e.symm

/-- A ray `⟨u⟩` of a fan inside a cone `⟨b_j, j ∈ t⟩` of the fan, `b` a basis, is one of the rays `⟨b_i⟩`, `i ∈ t`. -/
theorem exists_eq_basis_of_cone_le {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ∈ F) {u : Fin r → ℤ}
    (hu : IsPrimitive u) (hρ : cone {u} ∈ F)
    (h : cone {u} ≤ PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) :
    ∃ i ∈ t, b i = u := by
  classical
  rw [hull_basis_eq_cone] at hσ h
  obtain ⟨s, hs, hus⟩ := (isFace_of_le_of_isFan hF hρ hσ h).exists_subset
  obtain ⟨w, hw⟩ : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h0 : toReal u ∈ cone (∅ : Finset (Fin r → ℤ)) := by
      rw [← hus]
      exact subset_cone (Finset.mem_singleton_self u)
    rw [cone_empty', Submodule.mem_bot] at h0
    exact toReal_ne_zero hu h0
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hs hw)
  refine ⟨i, hi, eq_of_toReal_mem_cone_singleton hu (isPrimitive_basis b i) ?_⟩
  rw [hus]
  exact subset_cone hw

/-- A nonzero cone `⟨b_j, j ∈ t⟩` of a fan, `b` a basis, has a ray `⟨b_i⟩`, `i ∈ t`, in the fan. -/
theorem exists_cone_basis_le {F : Set (PointedCone ℝ (Fin r → ℝ))} (hF : IsFan F)
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ∈ F)
    (h : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ≠ ⊥) :
    ∃ i ∈ t, cone {b i} ∈ F ∧
      cone {b i} ≤ PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) := by
  classical
  rw [hull_basis_eq_cone] at hσ h ⊢
  obtain ⟨i, hi⟩ : t.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact h (by rw [Finset.image_empty, cone_empty'])
  have hface := isFace_cone_of_subset (linearIndepOn_image_basis b t)
    (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem b hi))
  exact ⟨i, hi, hF.2.2.1 _ hσ _ hface, le_of_isFace hface⟩

/-- The vector `ε_i` of the dual basis: `⟨ε_i, b_j⟩ = δ_{ij}`. -/
noncomputable def dualVec (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) (i : Fin r) : Fin r → ℤ :=
  (dualCoord b).symm (Pi.single i 1)

theorem dualVec_dotProduct (b : Module.Basis (Fin r) ℤ (Fin r → ℤ)) (i j : Fin r) :
    dualVec b i ⬝ᵥ b j = (Pi.single i 1 : Fin r → ℤ) j :=
  congrFun ((dualCoord b).apply_symm_apply (Pi.single i 1)) j

/-- For `σ = ⟨b_j, j ∈ t⟩`, `m ∈ S_σ` exactly when `⟨m, b_j⟩ ≥ 0` for `j ∈ t`. -/
theorem mem_monoid_basis_iff {σ : PointedCone ℝ (Fin r → ℝ)}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : σ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) {m : Fin r → ℤ} :
    m ∈ monoid σ ↔ ∀ j ∈ t, 0 ≤ m ⬝ᵥ b j := by
  subst hσ
  exact mem_monoid_regular_iff b t

theorem dualVec_mem {σ : PointedCone ℝ (Fin r → ℝ)}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : σ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) (i : Fin r) :
    dualVec b i ∈ monoid σ := by
  rw [mem_monoid_basis_iff hσ]
  intro j _
  rw [dualVec_dotProduct]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [Pi.single_eq_of_ne hij]

/-- The ray `⟨b_i⟩`, `i ∈ t`, lies in `⟨b_j, j ∈ t⟩`. -/
theorem cone_basis_le {σ : PointedCone ℝ (Fin r → ℝ)}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : σ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) {i : Fin r} (hi : i ∈ t) :
    cone {b i} ≤ σ := by
  classical
  rw [hσ, hull_basis_eq_cone, cone, cone]
  exact Submodule.span_mono (Set.image_mono (by simpa using Finset.mem_image_of_mem b hi))

variable {k : Type u} [Field k]

/-- The ideal `I_{τ,σ}` grows with `τ`. -/
theorem orbitIdeal_mono {σ τ τ' : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ τ') (h' : τ' ≤ σ) :
    orbitIdeal k σ τ ≤ orbitIdeal k σ τ' := by
  rw [orbitIdeal_of_le (h.trans h'), Ideal.span_le]
  rintro _ ⟨m, ⟨u, hu, hmu⟩, rfl⟩
  exact single_mem_orbitIdeal ⟨u, h hu, hmu⟩ 1

/-- The map `k[S_σ] → k[S_τ]` does not change the coefficients. -/
theorem coeff_faceHom {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) (f : toricRing k σ)
    (m : monoid σ) :
    (faceHom k h f).coeff (AddSubmonoid.inclusion (monoid_anti h) m) = f.coeff m := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg]
  | single m' c =>
    rw [faceHom_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr (AddSubmonoid.inclusion_injective _).eq_iff rfl rfl

/-- For `τ ⊆ σ`, the pullback of the prime `I_{τ,τ}` of `k[S_τ]` to `k[S_σ]` lies in `I_{τ,σ}`. -/
theorem comap_faceHom_orbitIdeal_le {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ) :
    (orbitIdeal k τ τ).comap (faceHom k h) ≤ orbitIdeal k σ τ := fun f hf => by
  rw [Ideal.mem_comap, mem_orbitIdeal_iff le_rfl] at hf
  rw [mem_orbitIdeal_iff h]
  intro m hm
  refine hf (AddSubmonoid.inclusion (monoid_anti h) m) ?_
  rw [Finsupp.mem_support_iff, coeff_faceHom]
  exact Finsupp.mem_support_iff.1 hm

/-- For `σ = ⟨b_j, j ∈ t⟩` and `i ∈ t`, the ideal `I_{⟨b_i⟩,σ}` is generated by `χ^{ε_i}`. -/
theorem orbitIdeal_cone_basis {σ : PointedCone ℝ (Fin r → ℝ)}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : σ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) {i : Fin r} (hi : i ∈ t) :
    orbitIdeal k σ (cone {b i}) =
      Ideal.span
        {AddMonoidAlgebra.single (⟨dualVec b i, dualVec_mem hσ i⟩ : monoid σ) (1 : k)} := by
  refine le_antisymm ?_ ?_
  · rw [orbitIdeal_of_le (cone_basis_le hσ hi), Ideal.span_le]
    rintro _ ⟨m, ⟨v, hv, hmv⟩, rfl⟩
    obtain ⟨c, -, rfl⟩ := mem_cone_singleton.1 hv
    rw [dotProduct_smul, toReal_dotProduct, smul_eq_mul] at hmv
    have hm0 : (m : Fin r → ℤ) ⬝ᵥ b i ≠ 0 := fun h0 => hmv (by rw [h0, Int.cast_zero, mul_zero])
    have hm1 : 1 ≤ (m : Fin r → ℤ) ⬝ᵥ b i :=
      lt_of_le_of_ne ((mem_monoid_basis_iff hσ).1 m.2 i hi) (Ne.symm hm0)
    have hw : (m : Fin r → ℤ) - dualVec b i ∈ monoid σ := by
      rw [mem_monoid_basis_iff hσ]
      intro j hj
      rw [sub_dotProduct, dualVec_dotProduct]
      by_cases hij : j = i
      · subst hij
        rw [Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hij, sub_zero]
        exact (mem_monoid_basis_iff hσ).1 m.2 j hj
    have e : AddMonoidAlgebra.single m (1 : k) =
        AddMonoidAlgebra.single (⟨dualVec b i, dualVec_mem hσ i⟩ : monoid σ) (1 : k) *
          AddMonoidAlgebra.single (⟨_, hw⟩ : monoid σ) 1 := by
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      exact Subtype.ext (add_sub_cancel _ _).symm
    change AddMonoidAlgebra.single m (1 : k) ∈ _
    rw [e]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine single_mem_orbitIdeal ⟨toReal (b i), subset_cone (Finset.mem_singleton_self _), ?_⟩ 1
    rw [toReal_dotProduct, dualVec_dotProduct, Pi.single_eq_same]
    norm_num

/-- For `σ = ⟨b_j, j ∈ t⟩`, `i ∈ t` and `m ∈ S_σ`, `χ^m = (χ^{ε_i})^n χ^w` with `n = ⟨m, b_i⟩` and `⟨w, b_i⟩ = 0`. -/
theorem exists_single_eq_pow_mul {σ : PointedCone ℝ (Fin r → ℝ)}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : σ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) {i : Fin r} (hi : i ∈ t)
    (m : monoid σ) :
    ∃ w : monoid σ, (w : Fin r → ℤ) ⬝ᵥ b i = 0 ∧
      AddMonoidAlgebra.single m (1 : k) =
        AddMonoidAlgebra.single (⟨dualVec b i, dualVec_mem hσ i⟩ : monoid σ) (1 : k) ^
          ((m : Fin r → ℤ) ⬝ᵥ b i).toNat * AddMonoidAlgebra.single w 1 := by
  set n := ((m : Fin r → ℤ) ⬝ᵥ b i).toNat
  have hn : (n : ℤ) = (m : Fin r → ℤ) ⬝ᵥ b i :=
    Int.toNat_of_nonneg ((mem_monoid_basis_iff hσ).1 m.2 i hi)
  have hdot : ∀ j, ((m : Fin r → ℤ) - (n : ℤ) • dualVec b i) ⬝ᵥ b j =
      (m : Fin r → ℤ) ⬝ᵥ b j - (n : ℤ) * (Pi.single i 1 : Fin r → ℤ) j := fun j => by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dualVec_dotProduct]
  have hw : (m : Fin r → ℤ) - (n : ℤ) • dualVec b i ∈ monoid σ := by
    rw [mem_monoid_basis_iff hσ]
    intro j hj
    rw [hdot]
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same, mul_one, hn, sub_self]
    · rw [Pi.single_eq_of_ne hij, mul_zero, sub_zero]
      exact (mem_monoid_basis_iff hσ).1 m.2 j hj
  refine ⟨⟨_, hw⟩, ?_, ?_⟩
  · change ((m : Fin r → ℤ) - (n : ℤ) • dualVec b i) ⬝ᵥ b i = 0
    rw [hdot, Pi.single_eq_same, mul_one, hn, sub_self]
  · rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
    congr 1
    refine Subtype.ext ?_
    change (m : Fin r → ℤ) = n • dualVec b i + ((m : Fin r → ℤ) - (n : ℤ) • dualVec b i)
    rw [← natCast_zsmul, add_sub_cancel]

/-- A character `χ^w` with `⟨w, u⟩ = 0` is not in the ideal `I_{⟨u⟩,σ}`. -/
theorem single_notMem_orbitIdeal_cone {σ : PointedCone ℝ (Fin r → ℝ)} {u : Fin r → ℤ}
    (hle : cone {u} ≤ σ) (w : monoid σ) (hw : (w : Fin r → ℤ) ⬝ᵥ u = 0) :
    AddMonoidAlgebra.single w (1 : k) ∉ orbitIdeal k σ (cone {u}) := by
  rw [mem_orbitIdeal_iff hle]
  intro h
  obtain ⟨v, hv, hwv⟩ := h w (by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero)
  obtain ⟨c, -, rfl⟩ := mem_cone_singleton.1 hv
  rw [dotProduct_smul, toReal_dotProduct, hw, Int.cast_zero, smul_zero] at hwv
  exact hwv rfl

/-- The ideal sheaf `π = (χ^{m_0})` on `U_σ` is the ideal sheaf of the ideal `(χ^{m_0})`. -/
theorem toricBoundary_eq_specIdealSheaf {σ : PointedCone ℝ (Fin r → ℝ)} (m₀ : monoid σ) :
    toricBoundary k σ m₀ = specIdealSheaf (Ideal.span {AddMonoidAlgebra.single m₀ (1 : k)}) := by
  rw [toricBoundary, specIdealSheaf, Ideal.map_span, Set.image_singleton]
  rfl

/-- For `τ ⊆ σ` and a prime `P ⊇ I_{τ,σ}`, the ideal `I_{τ,σ}` stays prime in the localization at `P`. -/
theorem isPrime_map_orbitIdeal {σ τ : PointedCone ℝ (Fin r → ℝ)} (h : τ ≤ σ)
    (P : Ideal (toricRing k σ)) [P.IsPrime] (hP : orbitIdeal k σ τ ≤ P) :
    ((orbitIdeal k σ τ).map (algebraMap (toricRing k σ) (Localization.AtPrime P))).IsPrime :=
  IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl _ _ (isPrime_orbitIdeal k h)
    (Set.disjoint_left.2 fun _ ha haI => ha (hP haI))

/-- For `σ = ⟨b_j, j ∈ t⟩`, `i ∈ t`, a prime `P ⊇ I_{⟨b_i⟩,σ}` and `m ∈ S_σ`, the largest `n` with `χ^m ∈ (I_{⟨b_i⟩,σ})^n` in the localization at `P` is `⟨m, b_i⟩`. -/
theorem sSup_le_map_orbitIdeal_pow {σ : PointedCone ℝ (Fin r → ℝ)}
    {b : Module.Basis (Fin r) ℤ (Fin r → ℤ)} {t : Finset (Fin r)}
    (hσ : σ = PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r))))) {i : Fin r} (hi : i ∈ t)
    (P : Ideal (toricRing k σ)) [P.IsPrime] (hP : orbitIdeal k σ (cone {b i}) ≤ P)
    (m : monoid σ) :
    sSup {n : ℕ | Ideal.span {(algebraMap (toricRing k σ) (Localization.AtPrime P)
        (AddMonoidAlgebra.single m 1))} ≤ ((orbitIdeal k σ (cone {b i})).map
          (algebraMap (toricRing k σ) (Localization.AtPrime P))) ^ n} =
      ((m : Fin r → ℤ) ⬝ᵥ b i).toNat := by
  have hle := cone_basis_le hσ hi
  have hdisj : Disjoint (P.primeCompl : Set (toricRing k σ)) (orbitIdeal k σ (cone {b i})) :=
    Set.disjoint_left.2 fun _ ha haI => ha (hP haI)
  have hQc := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl
    (Localization.AtPrime P) (isPrime_orbitIdeal k hle) hdisj
  have hinj : Function.Injective (algebraMap (toricRing k σ) (Localization.AtPrime P)) :=
    IsLocalization.injective (M := P.primeCompl) (Localization.AtPrime P)
      (Ideal.primeCompl_le_nonZeroDivisors P)
  obtain ⟨w, hw0, hfac⟩ := exists_single_eq_pow_mul (k := k) hσ hi m
  rw [orbitIdeal_cone_basis hσ hi, Ideal.map_span, Set.image_singleton, hfac, map_mul, map_pow]
  refine sSup_span_pow_mul_le ((map_ne_zero_iff _ hinj).2
    (AddMonoidAlgebra.single_ne_zero.2 one_ne_zero)) (fun hdvd => ?_) _
  have hmem : AddMonoidAlgebra.single w (1 : k) ∈ ((orbitIdeal k σ (cone {b i})).map
      (algebraMap (toricRing k σ) (Localization.AtPrime P))).under (toricRing k σ) := by
    change algebraMap (toricRing k σ) (Localization.AtPrime P) (AddMonoidAlgebra.single w (1 : k)) ∈
      (orbitIdeal k σ (cone {b i})).map (algebraMap (toricRing k σ) (Localization.AtPrime P))
    rw [orbitIdeal_cone_basis hσ hi, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton.2 hdvd
  rw [hQc] at hmem
  exact single_notMem_orbitIdeal_cone hle w hw0 hmem

end Toric

/-- A point of `Spec R` is a prime ideal of `R`. -/
theorem isPrime_asIdeal_spec {R : Type u} [CommRing R] (y : Spec (CommRingCat.of R)) :
    (PrimeSpectrum.asIdeal (R := R) y).IsPrime :=
  y.isPrime

attribute [local instance] isPrime_asIdeal_spec

/-- The stalk at `y` of the ideal sheaf of `J` on `Spec R`, carried to `R_y`, is `J R_y`. -/
theorem map_stalkIso_stalkIdeal_specIdealSheaf {R : Type u} [CommRing R] (J : Ideal R)
    (y : Spec (CommRingCat.of R)) :
    (stalkIdeal (specIdealSheaf J) y).map
        (Spec.stalkIso (CommRingCat.of R) y).commRingCatIsoToRingEquiv =
      J.map (algebraMap R (Localization.AtPrime y.asIdeal)) := by
  set ψ := (Spec.stalkIso (CommRingCat.of R) y).commRingCatIsoToRingEquiv
  have hψ : ∀ f : R, ψ.symm (algebraMap R _ f) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv f) := fun f => by
    have h := congr($(Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R) (x := y)).hom f)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have hg : (ψ : _ →+* _).comp (((Spec (CommRingCat.of R)).presheaf.germ ⊤ y trivial).hom.comp
      (((Spec (CommRingCat.of R)).presheaf.map (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of
        R)).Opens) ≤ ⊤)).op).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) =
      algebraMap R (Localization.AtPrime y.asIdeal) := RingHom.ext fun f => by
    have h2 := congr($((Spec (CommRingCat.of R)).presheaf.germ_res
      (homOfLE (le_top : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ ⊤)) y trivial).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv f))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    exact (congrArg ψ (h2.trans (hψ f).symm)).trans (ψ.apply_symm_apply _)
  rw [stalkIdeal_eq_map_germ _ ⟨⊤, isAffineOpen_top _⟩ trivial, specIdealSheaf,
    Scheme.IdealSheafData.ofIdealTop_ideal, ← hg]
  rw [map_ringEquiv_eq_map_toRingHom]
  simp only [Ideal.map_map]

namespace Fan

open Toric

variable {r : ℕ} (F : Fan r) (k : Type u) [Field k]

/-- The closure `V(τ)` of the orbit of a cone `τ ∈ Σ`: the support of the ideal sheaf `I_τ` of Proposition 6.4.4(5). -/
def orbitClosure (τ : F.cones) : Set (F.toricVariety k) :=
  ((F.orbitIdealSheaf k τ).support : Set (F.toricVariety k))

theorem isClosed_orbitClosure (τ : F.cones) : IsClosed (F.orbitClosure k τ) :=
  (F.orbitIdealSheaf k τ).support.isClosed

/-- The point of `V(τ)` given by the chart `U_σ` at `y` is in `V(τ)` exactly when `I_{τ,σ} ⊆ y`. -/
theorem ι_mem_orbitClosure_iff {τ σ : F.cones} (y : toricScheme k (σ : PointedCone ℝ (Fin r → ℝ))) :
    F.ι k σ y ∈ F.orbitClosure k τ ↔
      orbitIdeal k (σ : PointedCone ℝ (Fin r → ℝ)) (τ : PointedCone ℝ (Fin r → ℝ)) ≤ y.asIdeal := by
  have h : F.ι k σ y ∈ F.orbitClosure k τ ↔
      y ∈ ((F.orbitIdealSheaf k τ).comap (F.ι k σ)).support := by
    rw [Scheme.IdealSheafData.support_comap]
    rfl
  rw [h, comap_ι_orbitIdealSheaf]
  change y ∈ ((specIdealSheaf (orbitIdeal k (σ : PointedCone ℝ (Fin r → ℝ))
    (τ : PointedCone ℝ (Fin r → ℝ)))).support : Set (Spec (CommRingCat.of
      (toricRing k (σ : PointedCone ℝ (Fin r → ℝ)))))) ↔ _
  rw [support_specIdealSheaf]
  exact (PrimeSpectrum.mem_zeroLocus (R := toricRing k (σ : PointedCone ℝ (Fin r → ℝ))) y _).trans
    SetLike.coe_subset_coe

/-- The cone `τ ∈ Σ` is the smallest cone whose chart contains `x`. -/
def IsOrbitCone (x : F.toricVariety k) (τ : F.cones) : Prop :=
  x ∈ (F.ι k τ).opensRange ∧ ∀ σ : F.cones, x ∈ (F.ι k σ).opensRange → τ ≤ σ

theorem exists_isOrbitCone (x : F.toricVariety k) : ∃ τ, F.IsOrbitCone k x τ := by
  obtain ⟨τ, h₁, h₂, -⟩ := F.exists_orbitCone k x
  exact ⟨τ, h₁, h₂⟩

/-- The generic point of the orbit of `τ`: the prime `I_{τ,τ}` of the chart `U_τ`. -/
noncomputable def orbitPoint (τ : F.cones) : F.toricVariety k :=
  F.ι k τ (⟨orbitIdeal k (τ : PointedCone ℝ (Fin r → ℝ)) (τ : PointedCone ℝ (Fin r → ℝ)),
    isPrime_orbitIdeal k le_rfl⟩ : toricScheme k (τ : PointedCone ℝ (Fin r → ℝ)))

variable {F k}

theorem IsOrbitCone.unique {x : F.toricVariety k} {τ τ' : F.cones} (h : F.IsOrbitCone k x τ)
    (h' : F.IsOrbitCone k x τ') : τ = τ' :=
  le_antisymm (h.2 τ' h'.1) (h'.2 τ h.1)

theorem IsOrbitCone.mem_orbitClosure_self {x : F.toricVariety k} {τ : F.cones}
    (h : F.IsOrbitCone k x τ) : x ∈ F.orbitClosure k τ := by
  obtain ⟨τ', h₁, h₂, h₃⟩ := F.exists_orbitCone k x
  rw [h.unique ⟨h₁, h₂⟩]
  exact h₃

/-- **Proposition 6.4.4(5)**: a point `x` lies in `V(τ)` exactly when `τ ⊆ τ_x`. -/
theorem IsOrbitCone.mem_orbitClosure_iff {x : F.toricVariety k} {τx : F.cones}
    (hx : F.IsOrbitCone k x τx) (τ : F.cones) : x ∈ F.orbitClosure k τ ↔ τ ≤ τx := by
  have hself := hx.mem_orbitClosure_self
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hx.1
  rw [ι_mem_orbitClosure_iff] at hself ⊢
  refine ⟨fun h => ?_, fun h => (orbitIdeal_mono (k := k) (σ := (τx : PointedCone ℝ (Fin r → ℝ)))
    (τ := τ) (τ' := τx) h le_rfl).trans hself⟩
  by_contra hn
  rw [orbitIdeal_of_not_le (σ := (τx : PointedCone ℝ (Fin r → ℝ))) (τ := τ) hn] at h
  exact y.isPrime.ne_top (top_le_iff.1 h)

theorem orbitPoint_mem_orbitClosure (τ : F.cones) : F.orbitPoint k τ ∈ F.orbitClosure k τ :=
  (F.ι_mem_orbitClosure_iff k (τ := τ) (σ := τ) _).2 le_rfl

theorem isOrbitCone_orbitPoint (τ : F.cones) : F.IsOrbitCone k (F.orbitPoint k τ) τ := by
  obtain ⟨τ', h'⟩ := F.exists_isOrbitCone k (F.orbitPoint k τ)
  have h1 : τ ≤ τ' := (h'.mem_orbitClosure_iff τ).1 (orbitPoint_mem_orbitClosure τ)
  have h2 : τ' ≤ τ := h'.2 τ (Scheme.Hom.mem_opensRange.2 ⟨_, rfl⟩)
  rwa [le_antisymm h2 h1] at h'

/-- The closure of the generic point of the orbit of `τ` is `V(τ)`. -/
theorem closure_orbitPoint (τ : F.cones) : closure {F.orbitPoint k τ} = F.orbitClosure k τ := by
  refine subset_antisymm (closure_minimal (Set.singleton_subset_iff.2
    (orbitPoint_mem_orbitClosure τ)) (F.isClosed_orbitClosure k τ)) fun x hx => ?_
  obtain ⟨τx, hτx⟩ := F.exists_isOrbitCone k x
  have hle : τ ≤ τx := (hτx.mem_orbitClosure_iff τ).1 hx
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hτx.1
  have hy := (F.ι_mem_orbitClosure_iff k y).1 hx
  rw [← specializes_iff_mem_closure, orbitPoint, ← F.faceHom_comp_ι k hle]
  have h1 : (Spec.map (CommRingCat.ofHom (faceHom k hle).toRingHom))
      (⟨orbitIdeal k (τ : PointedCone ℝ (Fin r → ℝ)) (τ : PointedCone ℝ (Fin r → ℝ)),
        isPrime_orbitIdeal k le_rfl⟩ : toricScheme k (τ : PointedCone ℝ (Fin r → ℝ))) ⤳ y :=
    (PrimeSpectrum.le_iff_specializes _ _).1 ((comap_faceHom_orbitIdeal_le hle).trans hy)
  exact h1.map (F.ι k τx).continuous

/-- The torus is the set of points whose cone `τ_x` is zero. -/
theorem mem_torus_iff (hb : (⊥ : PointedCone ℝ (Fin r → ℝ)) ∈ F.cones) {x : F.toricVariety k}
    {τx : F.cones} (hx : F.IsOrbitCone k x τx) :
    x ∈ F.torus k ↔ (τx : PointedCone ℝ (Fin r → ℝ)) = ⊥ := by
  rw [F.torus_eq k hb]
  refine ⟨fun h => le_bot_iff.1 (show (τx : PointedCone ℝ (Fin r → ℝ)) ≤ ⊥ from
    hx.2 ⟨⊥, hb⟩ h), fun h => ?_⟩
  have e : τx = ⟨⊥, hb⟩ := Subtype.ext h
  exact e ▸ hx.1

/-- For a regular fan, the complement of the torus is the union of the `V(ρ)` over the rays `ρ` of the fan. -/
theorem compl_torus_eq (hreg : IsRegularFan F.cones)
    (hb : (⊥ : PointedCone ℝ (Fin r → ℝ)) ∈ F.cones) :
    (F.torus k : Set (F.toricVariety k))ᶜ =
      ⋃ u : {u : Fin r → ℤ // IsPrimitive u ∧ cone {u} ∈ F.cones},
        F.orbitClosure k ⟨cone {u.1}, u.2.2⟩ := by
  ext x
  obtain ⟨τx, hx⟩ := F.exists_isOrbitCone k x
  simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion]
  rw [mem_torus_iff hb hx]
  constructor
  · intro hne
    obtain ⟨b, t, ht⟩ := hreg τx τx.2
    have hτ : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ∈ F.cones := ht ▸ τx.2
    obtain ⟨i, -, hi, hle⟩ := exists_cone_basis_le F.isFan hτ (ht ▸ hne)
    refine ⟨⟨b i, isPrimitive_basis b i, hi⟩, (hx.mem_orbitClosure_iff _).2 ?_⟩
    change cone {b i} ≤ (τx : PointedCone ℝ (Fin r → ℝ))
    rw [ht]
    exact hle
  · rintro ⟨u, hxu⟩ h0
    have hle : cone {u.1} ≤ (τx : PointedCone ℝ (Fin r → ℝ)) := (hx.mem_orbitClosure_iff _).1 hxu
    rw [h0] at hle
    exact toReal_ne_zero u.2.1
      ((Submodule.mem_bot _).1 (hle (subset_cone (Finset.mem_singleton_self u.1))))

/-- Two rays with the same orbit closure are equal. -/
theorem eq_of_orbitClosure_eq {u u' : Fin r → ℤ} (hu : IsPrimitive u ∧ cone {u} ∈ F.cones)
    (hu' : IsPrimitive u' ∧ cone {u'} ∈ F.cones)
    (h : F.orbitClosure k ⟨cone {u}, hu.2⟩ = F.orbitClosure k ⟨cone {u'}, hu'.2⟩) : u = u' := by
  have hmem := orbitPoint_mem_orbitClosure (F := F) (k := k) ⟨cone {u}, hu.2⟩
  rw [h, (isOrbitCone_orbitPoint _).mem_orbitClosure_iff] at hmem
  exact (eq_of_toReal_mem_cone_singleton hu.1 hu'.1
    ((show cone {u'} ≤ cone {u} from hmem) (subset_cone (Finset.mem_singleton_self u')))).symm

/-- The ideal of the closure of `V(ρ)` is the radical of `I_ρ`. -/
theorem componentIdeal_orbitClosure (ρ : F.cones) :
    componentIdeal (F.orbitClosure k ρ) = (F.orbitIdealSheaf k ρ).radical := by
  rw [componentIdeal, ← Scheme.IdealSheafData.vanishingIdeal_support]
  congr 1
  exact TopologicalSpace.Closeds.ext (F.isClosed_orbitClosure k ρ).closure_eq

variable (F k) in
/-- The local ring of `X_Σ` at the point of the chart `U_σ` at `y` is the localization of `k[S_σ]` at `y`. -/
noncomputable def chartStalkEquiv (σ' : F.cones)
    (y : toricScheme k (σ' : PointedCone ℝ (Fin r → ℝ))) :
    (F.toricVariety k).presheaf.stalk (F.ι k σ' y) ≃+* Localization.AtPrime y.asIdeal :=
  (F.stalkEquiv k σ' y).trans (Spec.stalkIso (CommRingCat.of
    (toricRing k (σ' : PointedCone ℝ (Fin r → ℝ)))) y).commRingCatIsoToRingEquiv

/-- If an ideal sheaf `I` restricts to the ideal sheaf of `J` on the chart `U_σ`, its stalk at the point of `U_σ` at `y` is `J` localized at `y`. -/
theorem map_stalkIdeal_ι {I : (F.toricVariety k).IdealSheafData} {σ' : F.cones}
    {J : Ideal (toricRing k (σ' : PointedCone ℝ (Fin r → ℝ)))}
    (hI : I.comap (F.ι k σ') = specIdealSheaf J)
    (y : toricScheme k (σ' : PointedCone ℝ (Fin r → ℝ))) :
    (stalkIdeal I (F.ι k σ' y)).map (F.chartStalkEquiv k σ' y) =
      J.map (algebraMap (toricRing k (σ' : PointedCone ℝ (Fin r → ℝ)))
        (Localization.AtPrime y.asIdeal)) := by
  have hcomp : (stalkIdeal I (F.ι k σ' y)).map (F.chartStalkEquiv k σ' y) =
      ((stalkIdeal I (F.ι k σ' y)).map (F.stalkEquiv k σ' y)).map
        (Spec.stalkIso (CommRingCat.of (toricRing k (σ' : PointedCone ℝ (Fin r → ℝ))))
          y).commRingCatIsoToRingEquiv := by
    simp only [← Ideal.comap_symm]
    rfl
  have hθ : (stalkIdeal I (F.ι k σ' y)).map (F.stalkEquiv k σ' y) =
      stalkIdeal (I.comap (F.ι k σ')) y := by
    rw [stalkIdeal_comap]
    rfl
  rw [hcomp, hθ, hI, map_stalkIso_stalkIdeal_specIdealSheaf]

variable (F k) in
open Classical in
/-- The vector `v_D` of a component `D` of the boundary: the primitive vector `u` of the ray with `D = V(⟨u⟩)`, and `0` for the other sets. -/
noncomputable def rayVector (Z : Set (F.toricVariety k)) : Fin r → ℤ :=
  if h : ∃ u : Fin r → ℤ, ∃ hu : IsPrimitive u ∧ cone {u} ∈ F.cones,
      Z = F.orbitClosure k ⟨cone {u}, hu.2⟩ then h.choose else 0

theorem rayVector_orbitClosure {u : Fin r → ℤ} (hu : IsPrimitive u ∧ cone {u} ∈ F.cones) :
    F.rayVector k (F.orbitClosure k ⟨cone {u}, hu.2⟩) = u := by
  have h : ∃ u' : Fin r → ℤ, ∃ hu' : IsPrimitive u' ∧ cone {u'} ∈ F.cones,
      F.orbitClosure k ⟨cone {u}, hu.2⟩ = F.orbitClosure k ⟨cone {u'}, hu'.2⟩ := ⟨u, hu, rfl⟩
  rw [rayVector]
  split_ifs with h'
  · obtain ⟨hu', e⟩ := h'.choose_spec
    exact (eq_of_orbitClosure_eq hu hu' e).symm
  · exact absurd h h'

variable {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
  {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
  (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the components. For a regular fan `Σ` whose cones lie in `σ`, the components of the boundary of `(X_Σ, p^* π)` are the closures `V(⟨u⟩)` of the orbits of the rays `⟨u⟩` of `Σ`, `u` primitive. -/
theorem boundaryComponents_comap_toricBoundary (hreg : IsRegularFan F.cones) :
    boundaryComponents ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) =
      Set.range fun u : {u : Fin r → ℤ // IsPrimitive u ∧ cone {u} ∈ F.cones} =>
        F.orbitClosure k ⟨cone {u.1}, u.2.2⟩ := by
  have : Finite F.cones := F.isFan.1.to_subtype
  have hfin : Finite {u : Fin r → ℤ // IsPrimitive u ∧ cone {u} ∈ F.cones} :=
    Finite.of_injective (fun u => (⟨cone {u.1}, u.2.2⟩ : F.cones)) fun u u' h =>
      Subtype.ext (eq_of_toReal_mem_cone_singleton u'.2.1 u.2.1 (by
        have e : cone {u.1} = cone {u'.1} := congrArg Subtype.val h
        rw [← e]
        exact subset_cone (Finset.mem_singleton_self u.1)))
  set T := Set.range fun u : {u : Fin r → ℤ // IsPrimitive u ∧ cone {u} ∈ F.cones} =>
    F.orbitPoint k ⟨cone {u.1}, u.2.2⟩
  have hinc : ∀ x ∈ T, ∀ y ∈ T, x ⤳ y → x = y := by
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ h
    rw [specializes_iff_mem_closure, closure_orbitPoint,
      (isOrbitCone_orbitPoint _).mem_orbitClosure_iff] at h
    have e := eq_of_toReal_mem_cone_singleton u'.2.1 u.2.1
      ((show cone {u.1} ≤ cone {u'.1} from h) (subset_cone (Finset.mem_singleton_self u.1)))
    rw [Subtype.ext e]
  have hs : (((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)).support :
      Set (F.toricVariety k)) = ⋃ x ∈ T, closure {x} := by
    rw [coe_support_comap_toricBoundary hσ hF hτ m₀ hm₀, compl_torus_eq hreg (F.bot_mem hτ),
      Set.biUnion_range]
    simp only [closure_orbitPoint]
  rw [boundaryComponents_eq_image_closure (Set.finite_range _) hinc hs, ← Set.range_comp]
  simp only [Function.comp_def, closure_orbitPoint]

/-- The pullback of `p^* π` to the chart `U_τ` is the ideal sheaf of `χ^{m_0}` in `k[S_τ]`. -/
theorem comap_ι_comap_toricBoundary (τ' : F.cones) :
    ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)).comap (F.ι k τ') =
      specIdealSheaf (Ideal.span {(AddMonoidAlgebra.single
        (AddSubmonoid.inclusion (monoid_anti (hF τ' τ'.2)) m₀) (1 : k))}) := by
  rw [← Scheme.IdealSheafData.comap_comp, ι_toricMorphism, toricBoundary_eq_specIdealSheaf,
    comap_specIdealSheaf, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun a => specIdealSheaf (Ideal.span {a}))
    (faceHom_single (k := k) (hF τ' τ'.2) m₀ 1)

/-- **Proposition 7.5.4(3)**, the multiplicities. For a regular fan `Σ` whose cones lie in `σ`, a ray `⟨u⟩` of `Σ` with `u` primitive and a point `x` of `V(⟨u⟩)`, the multiplicity of `p^* π` along `V(⟨u⟩)` at `x` is `⟨m_0, u⟩`. -/
theorem boundaryMultiplicity_orbitClosure (hreg : IsRegularFan F.cones) {u : Fin r → ℤ}
    (hu : IsPrimitive u ∧ cone {u} ∈ F.cones) {x : F.toricVariety k}
    (hx : x ∈ F.orbitClosure k ⟨cone {u}, hu.2⟩) :
    (boundaryMultiplicity ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x
      (F.orbitClosure k ⟨cone {u}, hu.2⟩) : ℤ) = (m₀ : Fin r → ℤ) ⬝ᵥ u := by
  obtain ⟨τx, hxτ⟩ := F.exists_isOrbitCone k x
  have hle : cone {u} ≤ (τx : PointedCone ℝ (Fin r → ℝ)) := (hxτ.mem_orbitClosure_iff _).1 hx
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hxτ.1
  have hyρ : orbitIdeal k (τx : PointedCone ℝ (Fin r → ℝ)) (cone {u}) ≤ y.asIdeal :=
    (F.ι_mem_orbitClosure_iff k y).1 hx
  obtain ⟨b, t, hbt⟩ := hreg τx τx.2
  obtain ⟨i, hi, rfl⟩ := exists_eq_basis_of_cone_le (b := b) (t := t) F.isFan (hbt ▸ τx.2) hu.1
    hu.2 (hbt ▸ hle)
  have hπ := map_stalkIdeal_ι (comap_ι_comap_toricBoundary hF m₀ τx) y
  rw [Ideal.map_span, Set.image_singleton] at hπ
  have hZ : (stalkIdeal (componentIdeal (F.orbitClosure k ⟨cone {b i}, hu.2⟩))
      (F.ι k τx y)).map (F.chartStalkEquiv k τx y) =
        (orbitIdeal k (τx : PointedCone ℝ (Fin r → ℝ)) (cone {b i})).map
          (algebraMap (toricRing k (τx : PointedCone ℝ (Fin r → ℝ)))
            (Localization.AtPrime y.asIdeal)) := by
    rw [componentIdeal_orbitClosure, stalkIdeal_radical, map_radical_ringEquiv,
      map_stalkIdeal_ι (F.comap_ι_orbitIdealSheaf k ⟨cone {b i}, hu.2⟩ τx) y]
    exact (isPrime_map_orbitIdeal hle y.asIdeal hyρ).radical
  have hnonneg : 0 ≤ (m₀ : Fin r → ℤ) ⬝ᵥ b i := by
    have h := m₀.2 (toReal (b i))
      (hF τx τx.2 (hle (subset_cone (Finset.mem_singleton_self (b i)))))
    rw [toReal_dotProduct] at h
    exact_mod_cast h
  have key : boundaryMultiplicity ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))
      (F.ι k τx y) (F.orbitClosure k ⟨cone {b i}, hu.2⟩) =
        (((AddSubmonoid.inclusion (monoid_anti (hF τx τx.2)) m₀ :
          monoid (τx : PointedCone ℝ (Fin r → ℝ))) : Fin r → ℤ) ⬝ᵥ b i).toNat := by
    refine Eq.trans ?_ (sSup_le_map_orbitIdeal_pow hbt hi y.asIdeal hyρ _)
    rw [boundaryMultiplicity]
    congr 1
    ext n
    simp only [Set.mem_ofPred_eq]
    rw [← map_le_map_iff_ringEquiv (F.chartStalkEquiv k τx y), Ideal.map_pow, hπ, hZ]
  rw [key]
  exact Int.toNat_of_nonneg hnonneg

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the components and their multiplicities. For a regular fan `Σ` whose cones lie in `σ`, the map `v` from the components `D` of the boundary of `(X_Σ, p^* π)` to `ℤ^r`, with `D = V(⟨v_D⟩)`, is injective on the components, its image is the set of primitive vectors of the rays of `Σ`, and the multiplicity of `p^* π` along `D` at each point of `D` is `⟨m_0, v_D⟩`. -/
theorem exists_rayVector (hreg : IsRegularFan F.cones) :
    ∃ v : Set (F.toricVariety k) → Fin r → ℤ,
      Set.InjOn v (boundaryComponents ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))) ∧
      v '' boundaryComponents ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) =
        {u | IsPrimitive u ∧ cone {u} ∈ F.cones} ∧
      ∀ Z ∈ boundaryComponents ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)), ∀ x ∈ Z,
        (boundaryMultiplicity ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x Z : ℤ) =
          (m₀ : Fin r → ℤ) ⬝ᵥ v Z := by
  rw [boundaryComponents_comap_toricBoundary hσ hF hτ m₀ hm₀ hreg]
  refine ⟨F.rayVector k, ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ h
    have e : (u : Fin r → ℤ) = u' := by
      simpa only [rayVector_orbitClosure u.2, rayVector_orbitClosure u'.2] using h
    rw [Subtype.ext e]
  · ext u
    constructor
    · rintro ⟨_, ⟨u', rfl⟩, rfl⟩
      rw [rayVector_orbitClosure u'.2]
      exact u'.2
    · intro h
      exact ⟨_, ⟨⟨u, h⟩, rfl⟩, rayVector_orbitClosure h⟩
  · rintro _ ⟨u, rfl⟩ x hx
    rw [rayVector_orbitClosure u.2]
    exact boundaryMultiplicity_orbitClosure hF m₀ hreg u.2 hx

end Fan

end Singularity
