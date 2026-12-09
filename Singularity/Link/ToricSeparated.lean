/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Singularity.Link.ToricVarietyNormal
import Singularity.Scheme.ToricMonomialIdeal

/-!
# Toric varieties are separated

Let `Σ` be a fan. This file proves that every morphism out of the toric variety `X_Σ` is separated (`Singularity.Fan.isSeparated`), in particular the structure morphism `X_Σ → Spec k` and the toric morphism `X_{Σ'} → X_Σ` of a subdivision. This is the separatedness half of the properness of the toric morphism of a subdivision, Theorem 6.4.5(2) and Corollary 6.5.4(1) of Volume 10.

## Main results

* `Singularity.Toric.exists_nsmul_eq_add_of_mem_monoid_inf`: `(τ₁ ∩ τ₂)^∨ = τ₁^∨ + τ₂^∨` at lattice points, up to a positive multiple.
* `Singularity.Fan.exists_eq_comp_ι`: a morphism from the spectrum of a local ring whose closed point lies in a chart `U_σ` factors through `U_σ`.
* `Singularity.Fan.exists_comp_eq_of_mem_range`: a ring map `k[S_τ] → K` with integral values on the constants and the characters factors through the valuation ring `R` of `K`.
* `Singularity.Fan.quasiSeparatedSpace_toricVariety`: `X_Σ` is quasi-separated.
* `Singularity.Fan.ext_of_valuationRing`: two morphisms `Spec R → X_Σ` that agree on `Spec K` are equal, for a valuation ring `R` with fraction field `K`.
* `Singularity.Fan.isSeparated`: every morphism out of `X_Σ` is separated.

## The proof

`X_Σ` is quasi-separated since it is covered by the affine charts `U_σ` and `U_σ ∩ U_{σ'} = U_{σ ∩ σ'}` is affine. For the valuative criterion, let `l₁, l₂ : Spec R → X_Σ` agree on `Spec K`. Since `R` is local, `l_i` factors through the chart `U_{τ_i}` containing the image of the closed point, by a ring map `ψ_i : k[S_{τ_i}] → R`. The common point `Spec K → X_Σ` lies in `U_{τ₁} ∩ U_{τ₂} = U_ρ`, `ρ = τ₁ ∩ τ₂`, so it is a ring map `φ : k[S_ρ] → K` that extends `ψ₁` and `ψ₂`. Let `m ∈ S_ρ`. By Farkas' lemma some `d m`, `d ≥ 1`, is `a + b` with `a ∈ S_{τ₁}` and `b ∈ S_{τ₂}`: otherwise a form `u` nonnegative on `S_{τ₁}` and on `S_{τ₂}`, so lying in `τ₁ ∩ τ₂ = ρ` by duality, is negative at `m ∈ ρ^∨`. So `v(χ^m)^d = v(ψ₁(χ^a)) v(ψ₂(χ^b)) ≤ 1` and `v(χ^m) ≤ 1` for the valuation `v` of `R`. Hence `φ` takes values in `R`, and both `l₁` and `l₂` are `Spec R → U_ρ → X_Σ` for the ring map `k[S_ρ] → R` given by `φ`.
-/

open AlgebraicGeometry CategoryTheory Limits

open scoped Matrix

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- An integer vector that is nonnegative on a generating set `G` of the monoid `S_σ`, `σ = ⟨s⟩`, lies in `σ`. -/
theorem toReal_mem_cone_of_forall_mem_gens {s : Finset (Fin r → ℤ)} {G : Finset (monoid (cone s))}
    (hG : AddSubmonoid.closure (G : Set (monoid (cone s))) = ⊤) {U : Fin r → ℤ}
    (hU : ∀ g ∈ G, 0 ≤ (g : Fin r → ℤ) ⬝ᵥ U) : toReal U ∈ cone s := by
  refine toReal_mem_cone_of_forall_monoid fun w hw => ?_
  have key : ∀ y ∈ AddSubmonoid.closure (G : Set (monoid (cone s))),
      0 ≤ (y : Fin r → ℤ) ⬝ᵥ U := fun y hy => by
    induction hy using AddSubmonoid.closure_induction with
    | mem x hx => exact hU x hx
    | zero => simp
    | add x y _ _ hx hy =>
      rw [AddSubmonoid.coe_add, add_dotProduct]
      exact add_nonneg hx hy
  exact key ⟨w, hw⟩ (by rw [hG]; exact AddSubmonoid.mem_top _)

/-- `(τ₁ ∩ τ₂)^∨ = τ₁^∨ + τ₂^∨` at lattice points. Let `τ₁, τ₂` be rational polyhedral and `m ∈ S_{τ₁ ∩ τ₂}`. Then some `d m`, `d ≥ 1`, is `a + b` with `a ∈ S_{τ₁}` and `b ∈ S_{τ₂}`. Otherwise Farkas' lemma gives a lattice point `U`, nonnegative on `S_{τ₁}` and on `S_{τ₂}`, with `⟨m, U⟩ < 0`. By duality `U ∈ τ₁ ∩ τ₂`, which contradicts `m ∈ (τ₁ ∩ τ₂)^∨`. -/
theorem exists_nsmul_eq_add_of_mem_monoid_inf {τ₁ τ₂ : PointedCone ℝ (Fin r → ℝ)}
    (h₁ : IsRationalPolyhedral τ₁) (h₂ : IsRationalPolyhedral τ₂) {m : Fin r → ℤ}
    (hm : m ∈ monoid (τ₁ ⊓ τ₂)) :
    ∃ d : ℕ, 0 < d ∧ ∃ a ∈ monoid τ₁, ∃ b ∈ monoid τ₂, d • m = a + b := by
  classical
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  obtain ⟨G₁, hG₁⟩ := AddMonoid.isAddFG_iff.1 (fg_monoid s₁)
  obtain ⟨G₂, hG₂⟩ := AddMonoid.isAddFG_iff.1 (fg_monoid s₂)
  set T : Finset (monoid (cone s₁) ⊕ monoid (cone s₂)) := G₁.disjSum G₂ with hT
  let S : monoid (cone s₁) ⊕ monoid (cone s₂) → Fin r → ℚ :=
    Sum.elim (fun g => toRat (g : Fin r → ℤ)) fun g => toRat (g : Fin r → ℤ)
  by_cases h : ∃ c : monoid (cone s₁) ⊕ monoid (cone s₂) → ℚ, (∀ i ∈ T, 0 ≤ c i) ∧
      toRat m = ∑ i ∈ T, c i • S i
  · obtain ⟨c, hc, hcm⟩ := h
    obtain ⟨d, hd, z, hz⟩ := exists_intCast_eq_nat_mul T c
    have hzn : ∀ i ∈ T, (((z i).toNat : ℕ) : ℚ) = d * c i := fun i hi => by
      have h0z : 0 ≤ z i := by
        have : (0 : ℚ) ≤ z i := by
          rw [hz i hi]
          exact mul_nonneg (Nat.cast_nonneg _) (hc i hi)
        exact_mod_cast this
      rw [← hz i hi, ← Int.cast_natCast, Int.toNat_of_nonneg h0z]
    refine ⟨d, hd, ∑ g ∈ G₁, (z (Sum.inl g)).toNat • (g : Fin r → ℤ),
      sum_mem fun g _ => nsmul_mem g.2 _, ∑ g ∈ G₂, (z (Sum.inr g)).toNat • (g : Fin r → ℤ),
      sum_mem fun g _ => nsmul_mem g.2 _, ?_⟩
    rw [hT, Finset.sum_disjSum] at hcm
    funext i
    apply Int.cast_injective (α := ℚ)
    have hs : (m i : ℚ) = ∑ g ∈ G₁, c (Sum.inl g) * ((g : Fin r → ℤ) i : ℚ) +
        ∑ g ∈ G₂, c (Sum.inr g) * ((g : Fin r → ℤ) i : ℚ) := by
      have := congrFun hcm i
      simpa [S, Finset.sum_apply, toRat] using this
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    push_cast [nsmul_eq_mul]
    rw [hs, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun g hg => ?_
    · rw [hzn _ (Finset.inl_mem_disjSum.2 hg)]
      ring
    · rw [hzn _ (Finset.inr_mem_disjSum.2 hg)]
      ring
  · obtain ⟨M, hM, hMm⟩ := farkas_finset T S (toRat m) fun c hc heq => h ⟨c, hc, heq⟩
    obtain ⟨d, hd, Z, hZ⟩ := exists_intCast_eq_nat_mul Finset.univ M
    have hZ' : ∀ i, (Z i : ℚ) = d * M i := fun i => hZ i (Finset.mem_univ _)
    have hcast : ∀ v : Fin r → ℤ, ((v ⬝ᵥ Z : ℤ) : ℚ) = d * (M ⬝ᵥ toRat v) := fun v => by
      rw [dotProduct_comm]
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hZ', toRat,
        Finset.mul_sum, mul_assoc]
    have hpos : ∀ v : Fin r → ℤ, 0 ≤ M ⬝ᵥ toRat v → 0 ≤ v ⬝ᵥ Z := fun v hv => by
      have : (0 : ℚ) ≤ ((v ⬝ᵥ Z : ℤ) : ℚ) := by
        rw [hcast]
        exact mul_nonneg (Nat.cast_nonneg _) hv
      exact_mod_cast this
    have hZ₁ : toReal Z ∈ cone s₁ := toReal_mem_cone_of_forall_mem_gens hG₁ fun g hg => by
      have h := hM _ (Finset.inl_mem_disjSum.2 hg)
      have e : S (Sum.inl g) = toRat (g : Fin r → ℤ) := rfl
      rw [e] at h
      exact hpos _ h
    have hZ₂ : toReal Z ∈ cone s₂ := toReal_mem_cone_of_forall_mem_gens hG₂ fun g hg => by
      have h := hM _ (Finset.inr_mem_disjSum.2 hg)
      have e : S (Sum.inr g) = toRat (g : Fin r → ℤ) := rfl
      rw [e] at h
      exact hpos _ h
    have h1 : ((m ⬝ᵥ Z : ℤ) : ℚ) < 0 := by
      rw [hcast]
      exact mul_neg_of_pos_of_neg (Nat.cast_pos.2 hd) hMm
    have h2 : (0 : ℝ) ≤ ((m ⬝ᵥ Z : ℤ) : ℝ) := by
      rw [← toReal_dotProduct]
      exact hm _ ⟨hZ₁, hZ₂⟩
    have h3 : (0 : ℚ) ≤ ((m ⬝ᵥ Z : ℤ) : ℚ) := by exact_mod_cast h2
    linarith

end Toric

namespace Fan

open Toric

variable {r : ℕ} (F : Fan r) (k : Type u) [CommRing k]

/-- A morphism from the spectrum of a local ring whose closed point lies in the chart `U_σ` factors through `U_σ`: every point of `Spec R` specializes to the closed point, and `U_σ` is open. -/
theorem exists_eq_comp_ι {R : Type u} [CommRing R] [IsLocalRing R]
    (l : Spec (.of R) ⟶ F.toricVariety k) (σ : F.cones)
    (hσ : l (IsLocalRing.closedPoint R) ∈ Set.range (F.ι k σ)) :
    ∃ ψ : toricRing k (σ : PointedCone ℝ (Fin r → ℝ)) →+* R,
      l = Spec.map (CommRingCat.ofHom ψ) ≫ F.ι k σ := by
  have hrange : Set.range l ⊆ Set.range (F.ι k σ) := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map l.continuous).mem_open
      (F.ι k σ).isOpenEmbedding.isOpen_range hσ
  refine ⟨(Spec.preimage (IsOpenImmersion.lift (F.ι k σ) l hrange)).hom, ?_⟩
  rw [CommRingCat.ofHom_hom, Spec.map_preimage, IsOpenImmersion.lift_fac]

/-- Read on rings, a factorization `Spec B → Spec A → U_σ → X_Σ` through the chart `U_τ`, `τ ⊆ σ`, of `X_Σ`: if `Spec B → Spec A → U_σ` and `Spec B → U_τ → U_σ` agree in `X_Σ`, then the ring maps `k[S_σ] → A → B` and `k[S_σ] → k[S_τ] → B` agree. -/
theorem comp_eq_comp_faceHom {A B : Type u} [CommRing A] [CommRing B] {σ τ : F.cones}
    (hτσ : τ ≤ σ) (ψ : toricRing k (σ : PointedCone ℝ (Fin r → ℝ)) →+* A)
    (φ : toricRing k (τ : PointedCone ℝ (Fin r → ℝ)) →+* B) (g : A →+* B)
    (h : Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom ψ) ≫ F.ι k σ =
      Spec.map (CommRingCat.ofHom φ) ≫ F.ι k τ) :
    g.comp ψ = φ.comp (faceHom k (σ := (σ : PointedCone ℝ (Fin r → ℝ))) (τ := τ) hτσ).toRingHom := by
  rw [← F.faceHom_comp_ι k hτσ, ← Category.assoc, ← Category.assoc, cancel_mono,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

variable {k} in
/-- For a valuation ring `R` with fraction field `K`, an element of `K` comes from `R` if and only if its valuation is at most `1`. -/
theorem mem_range_algebraMap_iff {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (x : K) :
    x ∈ (algebraMap R K).range ↔ ValuationRing.valuation R K x ≤ 1 := by
  rw [RingHom.mem_range, ← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff]

/-- A ring map `φ : k[S_τ] → K` whose values on the constants and on the characters `χ^m` lie in a subring `R` of `K` factors through `R`. -/
theorem exists_comp_eq_of_mem_range {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {τ : PointedCone ℝ (Fin r → ℝ)}
    (φ : toricRing k τ →+* K)
    (h₀ : ∀ c : k, φ (AddMonoidAlgebra.single 0 c) ∈ (algebraMap R K).range)
    (h : ∀ m : monoid τ, φ (AddMonoidAlgebra.single m 1) ∈ (algebraMap R K).range) :
    ∃ ψ : toricRing k τ →+* R, (algebraMap R K).comp ψ = φ := by
  have hφ : φ.range ≤ (algebraMap R K).range := by
    rintro _ ⟨x, rfl⟩
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | single m c =>
      have e : AddMonoidAlgebra.single m c =
          AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m (1 : k) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [e, map_mul]
      exact mul_mem (h₀ c) (h m)
  let e : R ≃+* (algebraMap R K).range :=
    (AlgEquiv.ofInjective (Algebra.ofId R K) (IsFractionRing.injective _ _)).toRingEquiv
  refine ⟨e.symm.toRingHom.comp ((Subring.inclusion hφ).comp φ.rangeRestrict),
    RingHom.ext fun x => ?_⟩
  exact congr_arg Subtype.val (e.apply_symm_apply _)

/-- `X_Σ` is quasi-separated: it is covered by the affine charts `U_σ`, and `U_σ ∩ U_{σ'} = U_{σ ∩ σ'}` is affine, so quasi-compact. -/
instance quasiSeparatedSpace_toricVariety : QuasiSeparatedSpace (F.toricVariety k) := by
  refine Scheme.quasiSeparatedSpace_of_isOpenCover (fun σ : F.cones => (F.ι k σ).opensRange)
    (F.iSup_opensRange_ι k) (fun σ => isAffineOpen_opensRange (F.ι k σ)) fun σ τ => ?_
  have e : ((F.ι k σ).opensRange : Set (F.toricVariety k)) ∩ (F.ι k τ).opensRange =
      Set.range (F.ι k ⟨_, F.inf_mem σ.2 τ.2⟩) := by
    rw [← TopologicalSpace.Opens.coe_inf, F.opensRange_ι_inf k (ρ := ⟨_, F.inf_mem σ.2 τ.2⟩) rfl,
    Scheme.Hom.coe_opensRange]
  rw [e]
  exact isCompact_range (F.ι k _).continuous

/-- **Toric varieties are separated**, the valuative form. Let `R` be a valuation ring with fraction field `K`. Two morphisms `l₁, l₂ : Spec R → X_Σ` that agree on `Spec K` are equal. Both factor through the chart `U_ρ`, `ρ = τ₁ ∩ τ₂`, where `U_{τ_i}` is a chart containing the image of the closed point under `l_i`. -/
theorem ext_of_valuationRing {R K : Type u} [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {l₁ l₂ : Spec (.of R) ⟶ F.toricVariety k}
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l₂) : l₁ = l₂ := by
  obtain ⟨τ₁, y₁, hy₁⟩ := F.exists_ι_eq k (l₁ (IsLocalRing.closedPoint R))
  obtain ⟨τ₂, y₂, hy₂⟩ := F.exists_ι_eq k (l₂ (IsLocalRing.closedPoint R))
  obtain ⟨ψ₁, rfl⟩ := F.exists_eq_comp_ι k l₁ τ₁ ⟨y₁, hy₁⟩
  obtain ⟨ψ₂, rfl⟩ := F.exists_eq_comp_ι k l₂ τ₂ ⟨y₂, hy₂⟩
  let ρ : F.cones := ⟨_, F.inf_mem τ₁.2 τ₂.2⟩
  have hρ₁ : ρ ≤ τ₁ := show (τ₁ : PointedCone ℝ (Fin r → ℝ)) ⊓ τ₂ ≤ τ₁ from inf_le_left
  have hρ₂ : ρ ≤ τ₂ := show (τ₁ : PointedCone ℝ (Fin r → ℝ)) ⊓ τ₂ ≤ τ₂ from inf_le_right
  obtain ⟨g, hg⟩ : ∃ g : Spec (.of K) ⟶ F.toricVariety k,
      g = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        Spec.map (CommRingCat.ofHom ψ₁) ≫ F.ι k τ₁ := ⟨_, rfl⟩
  have hrange : Set.range g ⊆ Set.range (F.ι k ρ) := by
    have h₁ : Set.range g ⊆ Set.range (F.ι k τ₁) := by
      rw [hg, ← Category.assoc]
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
    have h₂ : Set.range g ⊆ Set.range (F.ι k τ₂) := by
      rw [hg, h, ← Category.assoc]
      rintro _ ⟨x, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
    intro x hx
    have hx' : x ∈ (F.ι k τ₁).opensRange ⊓ (F.ι k τ₂).opensRange :=
      ⟨Scheme.Hom.mem_opensRange.2 (h₁ hx), Scheme.Hom.mem_opensRange.2 (h₂ hx)⟩
    rw [F.opensRange_ι_inf k (ρ := ρ) rfl] at hx'
    exact Scheme.Hom.mem_opensRange.1 hx'
  obtain ⟨φ, hφ⟩ := F.exists_eq_comp_ι k g ρ (hrange ⟨_, rfl⟩)
  have e₁ := F.comp_eq_comp_faceHom k hρ₁ ψ₁ φ (algebraMap R K) (hg.symm.trans hφ)
  have e₂ := F.comp_eq_comp_faceHom k hρ₂ ψ₂ φ (algebraMap R K) (h.symm.trans (hg.symm.trans hφ))
  have hr₁ : ∀ x, φ (faceHom k hρ₁ x) ∈ (algebraMap R K).range := fun x =>
    ⟨ψ₁ x, RingHom.congr_fun e₁ x⟩
  have hr₂ : ∀ x, φ (faceHom k hρ₂ x) ∈ (algebraMap R K).range := fun x =>
    ⟨ψ₂ x, RingHom.congr_fun e₂ x⟩
  obtain ⟨ψ, hψ⟩ := exists_comp_eq_of_mem_range k (R := R) φ (fun c => by
      have e : faceHom k hρ₁ (AddMonoidAlgebra.single 0 c) = AddMonoidAlgebra.single 0 c := by
        rw [faceHom_single]
        rfl
      rw [← e]
      exact hr₁ _) fun m => by
    obtain ⟨d, hd, a, ha, b, hb, hab⟩ := exists_nsmul_eq_add_of_mem_monoid_inf
      (F.isRationalPolyhedral τ₁) (F.isRationalPolyhedral τ₂) m.2
    have hpow : φ (AddMonoidAlgebra.single m 1) ^ d =
        φ (faceHom k hρ₁ (AddMonoidAlgebra.single ⟨a, ha⟩ 1)) *
          φ (faceHom k hρ₂ (AddMonoidAlgebra.single ⟨b, hb⟩ 1)) := by
      rw [← map_pow, ← map_mul, faceHom_single, faceHom_single, AddMonoidAlgebra.single_pow,
        one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 2
      exact Subtype.ext (by simpa using hab)
    have h₁ := (mem_range_algebraMap_iff _).1 (hr₁ (AddMonoidAlgebra.single ⟨a, ha⟩ 1))
    have h₂ := (mem_range_algebraMap_iff _).1 (hr₂ (AddMonoidAlgebra.single ⟨b, hb⟩ 1))
    rw [mem_range_algebraMap_iff]
    refine (pow_le_one_iff hd.ne').1 ?_
    rw [← map_pow, hpow, map_mul]
    exact mul_le_one' h₁ h₂
  have key : ∀ (τ : F.cones) (hρτ : ρ ≤ τ) (ψ' : toricRing k (τ : PointedCone ℝ (Fin r → ℝ)) →+* R),
      (algebraMap R K).comp ψ' = φ.comp (faceHom k (σ := (τ : PointedCone ℝ (Fin r → ℝ)))
        (τ := ρ) hρτ).toRingHom →
      Spec.map (CommRingCat.ofHom ψ') ≫ F.ι k τ = Spec.map (CommRingCat.ofHom ψ) ≫ F.ι k ρ := by
    intro τ hρτ ψ' e
    have hψ' : ψ' = ψ.comp (faceHom k (σ := (τ : PointedCone ℝ (Fin r → ℝ))) (τ := ρ)
        hρτ).toRingHom := RingHom.ext fun x => IsFractionRing.injective R K (by
      rw [← RingHom.comp_apply, e, RingHom.comp_apply, ← hψ, RingHom.comp_apply,
        RingHom.comp_apply])
    rw [hψ', CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, F.faceHom_comp_ι k hρτ]
  rw [key τ₁ hρ₁ ψ₁ e₁, key τ₂ hρ₂ ψ₂ e₂]

/-- The uniqueness part of the valuative criterion for every morphism out of `X_Σ`. -/
theorem valuativeCriterion_uniqueness {Y : Scheme.{u}} (f : F.toricVariety k ⟶ Y) :
    ValuativeCriterion.Uniqueness f := fun S =>
  ⟨fun L₁ L₂ => CommSq.LiftStruct.ext (F.ext_of_valuationRing k (R := S.R) (K := S.K)
    (L₁.fac_left.trans L₂.fac_left.symm))⟩

/-- Every morphism out of `X_Σ` is quasi-separated, since `X_Σ` is quasi-separated. -/
theorem quasiSeparated {Y : Scheme.{u}} (f : F.toricVariety k ⟶ Y) : QuasiSeparated f := by
  have : QuasiSeparated (f ≫ terminal.from Y) := by
    rw [terminalIsTerminal.hom_ext (f ≫ terminal.from Y) (terminal.from _),
      ← quasiSeparatedSpace_iff_quasiSeparated]
    infer_instance
  exact QuasiSeparated.of_comp f (terminal.from Y)

/-- **Toric varieties are separated**: every morphism out of `X_Σ` is separated, by the valuative criterion (`Singularity.Fan.ext_of_valuationRing`). -/
theorem isSeparated {Y : Scheme.{u}} (f : F.toricVariety k ⟶ Y) : IsSeparated f := by
  have := F.quasiSeparated k f
  exact IsSeparated.of_valuativeCriterion f (F.valuativeCriterion_uniqueness k f)

/-- `X_Σ` is separated over `k`. -/
instance isSeparated_toSpec : IsSeparated (F.toSpec k) :=
  F.isSeparated k _

end Fan

end Singularity
