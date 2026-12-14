/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricSeparated
import Singularity.Link.ToricSubdivisionIso
import Singularity.Scheme.ToricOrbitIdeal

/-!
# The toric morphism of a subdivision is proper and birational

Let `Σ'` be a fan subdividing a fan `Σ`: each cone of `Σ'` lies in a cone of `Σ`, and `|Σ'| = |Σ|`. This file proves that the toric morphism `f : X_{Σ'} → X_Σ` is proper (`Singularity.Fan.isProper_subdivisionMorphism`), the properness criterion of Theorem 6.4.5(2) of Volume 10, quoted in Corollary 6.5.4(1), and that it is birational (`Singularity.Fan.birational_subdivisionMorphism`), which completes Theorem 6.4.5(2). Properness holds over any commutative ring `k`, and birationality over a domain `k`, the setting of the book.

## Main results

* `Singularity.Toric.exists_le_forall_le_one`: the combinatorial heart of the valuative criterion. A valuation on the characters of `S_γ` that is at most `1` on `S_σ`, `γ ⊆ σ`, and vanishes off `γ^⊥`, is at most `1` on `S_τ` for some cone `τ ⊇ γ` of a finite cover of `σ`.
* `Singularity.Fan.exists_mem_le_of_support_eq`: if `|Σ'| = |Σ|`, the cones of `Σ'` inside a cone `σ ∈ Σ` cover `σ`.
* `Singularity.Fan.valuativeCriterion_existence`: the existence part of the valuative criterion for `f`.
* `Singularity.Fan.subdivisionMorphism_toSpec`: `f` is a morphism over `Spec k`.
* `Singularity.Fan.isProper_subdivisionMorphism`: `f` is proper.
* `Singularity.Fan.preimage_opensRange_ι_eq_iSup`: `f^{-1}(U_σ)` is the union of the charts `U_{σ'}`, `σ' ∈ Σ'`, `σ' ⊆ σ`.
* `Singularity.Fan.dense_opensRange_ι_bot`: the torus of `X_Σ` is dense, if `Σ` has a cone.
* `Singularity.Fan.birational_subdivisionMorphism`: `f` is birational: an isomorphism over the dense torus of `X_Σ`, whose preimage is the dense torus of `X_{Σ'}`.

With `Singularity.Toric.exists_mem_le_of_subdivides` (every cone of `Σ` is the union of the cones of `Σ'` inside it) and `Singularity.Fan.isIso_morphismRestrict`, `Singularity.Fan.preimage_torus` and `Singularity.Fan.isIso_morphismRestrict_torus` (`f` is an isomorphism over `U_σ` for `σ ∈ Σ ∩ Σ'`, and the identity on `T`), this is Theorem 6.4.5(2) over a domain `k`.

The chart lemmas `Singularity.Fan.inf_mem_of_le` and `Singularity.Fan.exists_mem_range_ι_of_subdivisionMorphism` are in `Singularity/Link/ToricSubdivisionIso.lean`.

## The proof

`f` is separated (`Singularity.Fan.isSeparated`), quasi-compact since `X_{Σ'}` is quasi-compact and `X_Σ` quasi-separated, and locally of finite type since `X_{Σ'}` is locally of finite type over `k`. It remains to check the existence part of the valuative criterion. Let `R` be a valuation ring with fraction field `K` and valuation `v`, and let `Spec K → X_{Σ'}` and `Spec R → X_Σ` commute with `f`. The closed point of `Spec R` lands in a chart `U_σ`, `σ ∈ Σ`, so `Spec R → X_Σ` is a ring map `ψ : k[S_σ] → R`. The point of `Spec K` lies over `U_σ`, so in a chart `U_κ` of `X_{Σ'}` with `κ ⊆ σ`, and then in the chart `U_γ` of its orbit cone `γ`, a face of `κ`. So `Spec K → X_{Σ'}` is a ring map `φ : k[S_γ] → K` with `φ(χ^m) = 0` for `m ∉ γ^⊥`, and `v(φ(χ^m)) ≤ 1` for `m ∈ S_σ`. We look for a cone `τ ∈ Σ'` with `γ ⊆ τ ⊆ σ` and `v(φ(χ^m)) ≤ 1` for all `m ∈ S_τ`: then `φ` restricted to `k[S_τ]` takes values in `R` and gives the lift `Spec R → U_τ → X_{Σ'}`.

Suppose there is no such cone. For each cone `τ_j ∈ Σ'` with `γ ⊆ τ_j ⊆ σ` pick `g_j ∈ S_{τ_j}` with `v(φ(χ^{g_j})) > 1`. In particular `φ(χ^{g_j}) ≠ 0`, so `g_j ∈ γ^⊥`. By Farkas' lemma, either some `∑ n_j g_j`, `∑ n_j ≥ 1`, lies in `S_σ`, and then `1 ≥ v(φ(χ^{∑ n_j g_j})) = ∏ v(φ(χ^{g_j}))^{n_j} > 1`; or some `U ∈ σ` has `⟨g_j, U⟩ < 0` for all `j`. In the second case let `u_0 ∈ γ` be the sum of the generators of `γ`, and `p = U + N u_0` for `N` large. A cone `τ ∈ Σ'` inside `σ` that does not contain `γ` does not contain `u_0`, since `γ ∩ τ` is a face of `γ`, so a linear form nonnegative on `τ` is negative at `u_0` and at `p` for `N` large. Since the cones of `Σ'` inside `σ` cover `σ`, `p ∈ τ_j` for some `j`, so `0 ≤ ⟨g_j, p⟩ = ⟨g_j, U⟩ < 0`, a contradiction.
-/

open AlgebraicGeometry CategoryTheory Limits

open scoped Matrix NNReal

universe u

namespace Singularity

namespace Toric

variable {r : ℕ}

/-- If the sum of the generators of `γ = ⟨s⟩` lies in a cone `τ` such that `γ ∩ τ` is a face of `γ`, then `γ ⊆ τ`: the sum lies in the relative interior of `γ`. -/
theorem cone_le_of_sum_mem {s : Finset (Fin r → ℤ)} {τ : PointedCone ℝ (Fin r → ℝ)}
    (hf : IsFace (cone s ⊓ τ) (cone s)) (h : ∑ x ∈ s, toReal x ∈ τ) : cone s ≤ τ := by
  obtain ⟨m, hm, hmf⟩ := hf
  have h0 : m ⬝ᵥ ∑ x ∈ s, toReal x = 0 :=
    ((hmf _).1 (Submodule.mem_inf.2 ⟨sum_mem fun x hx => toReal_mem_cone hx, h⟩)).2
  rw [dotProduct_sum] at h0
  have hx : ∀ x ∈ s, m ⬝ᵥ toReal x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x hx => hm _ (toReal_mem_cone hx)).1 h0
  change Submodule.span ℝ≥0 (toReal '' (s : Set (Fin r → ℤ))) ≤ τ
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx', rfl⟩
  exact (Submodule.mem_inf.1 ((hmf _).2 ⟨toReal_mem_cone hx', hx x hx'⟩)).2

/-- The combinatorial heart of the valuative criterion for the toric morphism of a subdivision. Let `γ ⊆ σ` be rational polyhedral cones and `C` a finite set of rational polyhedral cones covering `σ`, with `γ ∩ τ` a face of `γ` for `τ ∈ C`. Let `w` be a multiplicative map on the characters of `S_γ`, with values in a linearly ordered group with zero, vanishing at `m` unless `m ∈ γ^⊥`, and at most `1` on `S_σ`. Then some `τ ∈ C` contains `γ` and `w` is at most `1` on `S_τ`. -/
theorem exists_le_forall_le_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {γ σ : PointedCone ℝ (Fin r → ℝ)} (hγ : IsRationalPolyhedral γ) (hσ : IsRationalPolyhedral σ)
    (hγσ : γ ≤ σ) {C : Set (PointedCone ℝ (Fin r → ℝ))} (hC : C.Finite)
    (hCr : ∀ τ ∈ C, IsRationalPolyhedral τ) (hCf : ∀ τ ∈ C, IsFace (γ ⊓ τ) γ)
    (hCσ : ∀ u ∈ σ, ∃ τ ∈ C, u ∈ τ) (w : Multiplicative (monoid γ) →* Γ₀)
    (hw0 : ∀ m : monoid γ, (∃ u ∈ γ, toReal (m : Fin r → ℤ) ⬝ᵥ u ≠ 0) → w (.ofAdd m) = 0)
    (hwσ : ∀ m : monoid σ, w (.ofAdd (AddSubmonoid.inclusion (monoid_anti hγσ) m)) ≤ 1) :
    ∃ τ ∈ C, ∃ hγτ : γ ≤ τ,
      ∀ m : monoid τ, w (.ofAdd (AddSubmonoid.inclusion (monoid_anti hγτ) m)) ≤ 1 := by
  classical
  obtain ⟨sγ, rfl⟩ := hγ
  obtain ⟨sσ, rfl⟩ := hσ
  by_contra hcon
  push Not at hcon
  let D : Finset (PointedCone ℝ (Fin r → ℝ)) := hC.toFinset.filter fun τ => cone sγ ≤ τ
  have hD : ∀ τ ∈ D, τ ∈ C ∧ cone sγ ≤ τ := fun τ hτ => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hτ
    exact ⟨hC.mem_toFinset.1 h1, h2⟩
  have hg : ∀ τ : D, ∃ g : monoid (cone sγ), (g : Fin r → ℤ) ∈ monoid (τ : PointedCone ℝ _) ∧
      1 < w (.ofAdd g) := fun τ => by
    obtain ⟨hτC, hγτ⟩ := hD τ τ.2
    obtain ⟨m, hm⟩ := hcon τ hτC hγτ
    exact ⟨_, m.2, hm⟩
  choose g hgτ hgw using hg
  -- The `g_τ` are orthogonal to `γ`, since `w(g_τ) ≠ 0`.
  have hperp : ∀ τ : D, ∀ u ∈ cone sγ, toReal (g τ : Fin r → ℤ) ⬝ᵥ u = 0 := fun τ u hu => by
    by_contra hne
    have h1 := hgw τ
    rw [hw0 (g τ) ⟨u, hu, hne⟩] at h1
    exact absurd h1 (not_lt.2 zero_le)
  let e := D.equivFin
  let a : Fin D.card → Fin r → ℤ := fun j => -(g (e.symm j) : Fin r → ℤ)
  rcases exists_rep_or_exists_weight sσ a 0 with ⟨d, hd, n, hn, hmem⟩ | ⟨U, t, hU, ha, ht⟩
  · -- A positive combination of the `g_τ` lies in `S_σ`.
    simp only [smul_zero, zero_sub, a, smul_neg, Finset.sum_neg_distrib, neg_neg] at hmem
    have hM : ((∑ j, n j • g (e.symm j) : monoid (cone sγ)) : Fin r → ℤ) =
        ∑ j, n j • (g (e.symm j) : Fin r → ℤ) := by
      rw [AddSubmonoid.coe_finsetSum]
      simp only [AddSubmonoidClass.coe_nsmul]
    have hmem' : ((∑ j, n j • g (e.symm j) : monoid (cone sγ)) : Fin r → ℤ) ∈
        monoid (cone sσ) := by
      rw [hM]
      exact hmem
    have h1 := hwσ ⟨_, hmem'⟩
    change w (.ofAdd (∑ j, n j • g (e.symm j))) ≤ 1 at h1
    rw [ofAdd_sum, map_prod] at h1
    simp only [ofAdd_nsmul, map_pow] at h1
    have hn0 : ∑ j, n j ≠ 0 := by
      rw [hn]
      exact hd.ne'
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn0
    have hle : ∀ j ∈ Finset.univ, 1 ≤ w (.ofAdd (g (e.symm j))) ^ n j := fun j _ =>
      one_le_pow_of_one_le' (hgw _).le _
    exact absurd h1 (not_le.2 ((hgw (e.symm j₀)).trans_le
      ((le_self_pow (hgw _).le hj₀).trans (Finset.single_le_prod hle (Finset.mem_univ j₀)))))
  · -- A lattice point `U ∈ σ` is negative on all `g_τ`.
    have ht' : t < 0 := by simpa using ht
    have hgU : ∀ τ : D, (g τ : Fin r → ℤ) ⬝ᵥ U < 0 := fun τ => by
      have h1 := ha (e τ)
      simp only [a, Equiv.symm_apply_apply, neg_dotProduct] at h1
      linarith
    have hUσ : toReal U ∈ cone sσ := toReal_mem_cone_of_forall_monoid hU
    set u₀ : Fin r → ℝ := ∑ x ∈ sγ, toReal x with hu₀
    have hu₀γ : u₀ ∈ cone sγ := sum_mem fun x hx => toReal_mem_cone hx
    -- A cone of `C` that does not contain `γ` misses `U + N u₀` for `N` large.
    have hev : ∀ τ ∈ {τ | τ ∈ C ∧ ¬cone sγ ≤ τ},
        ∀ᶠ N : ℕ in Filter.atTop, toReal U + N • u₀ ∉ τ := by
      rintro τ ⟨hτC, hγτ⟩
      obtain ⟨m, hm, hmu⟩ : ∃ m ∈ dual τ, m ⬝ᵥ u₀ < 0 := by
        obtain ⟨s, rfl⟩ := hCr τ hτC
        by_contra hne
        push Not at hne
        exact hγτ (cone_le_of_sum_mem (hCf _ hτC) (mem_cone_of_forall_dual hne))
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (m ⬝ᵥ toReal U / -(m ⬝ᵥ u₀))
      rw [div_lt_iff₀ (neg_pos.2 hmu)] at hN₀
      refine Filter.eventually_atTop.2 ⟨N₀, fun N hN hmem => ?_⟩
      have h1 : 0 ≤ m ⬝ᵥ (toReal U + N • u₀) := hm _ hmem
      rw [dotProduct_add, dotProduct_smul, nsmul_eq_mul] at h1
      have h2 : (N₀ : ℝ) * -(m ⬝ᵥ u₀) ≤ N * -(m ⬝ᵥ u₀) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (neg_pos.2 hmu).le
      linarith
    obtain ⟨N, hN⟩ := ((Filter.eventually_all_finite (hC.subset fun τ h => h.1)).2 hev).exists
    obtain ⟨τ, hτC, hpτ⟩ := hCσ _ (add_mem hUσ (nsmul_mem (hγσ hu₀γ) N))
    by_cases hγτ : cone sγ ≤ τ
    · have hτD : τ ∈ D := Finset.mem_filter.2 ⟨hC.mem_toFinset.2 hτC, hγτ⟩
      have h1 : 0 ≤ toReal (g ⟨τ, hτD⟩ : Fin r → ℤ) ⬝ᵥ (toReal U + N • u₀) :=
        hgτ ⟨τ, hτD⟩ _ hpτ
      rw [dotProduct_add, dotProduct_smul, hperp _ _ hu₀γ, smul_zero, add_zero,
        toReal_dotProduct] at h1
      have h2 : (((g ⟨τ, hτD⟩ : Fin r → ℤ) ⬝ᵥ U : ℤ) : ℝ) < 0 := by
        exact_mod_cast hgU ⟨τ, hτD⟩
      linarith
    · exact hN τ ⟨hτC, hγτ⟩ hpτ

end Toric

namespace Fan

open Toric

variable {r : ℕ}

/-- If `|Σ'| = |Σ|` and every cone of `Σ'` lies in a cone of `Σ`, the cones of `Σ'` inside a cone `σ ∈ Σ` cover `σ`. -/
theorem exists_mem_le_of_support_eq {F F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)
    (hs : support F'.cones = support F.cones) {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones)
    {u : Fin r → ℝ} (hu : u ∈ σ) : ∃ τ ∈ F'.cones, τ ≤ σ ∧ u ∈ τ := by
  have hu' : u ∈ support F'.cones := by
    rw [hs]
    exact Set.mem_biUnion hσ hu
  obtain ⟨τ, hτ, huτ⟩ := Set.mem_iUnion₂.1 hu'
  obtain ⟨ρ, hρ, hτρ⟩ := h τ hτ
  exact ⟨τ ⊓ σ, inf_mem_of_le hτ hρ hσ hτρ, inf_le_right, Submodule.mem_inf.2 ⟨huτ, hu⟩⟩

variable (k : Type u) [CommRing k] {F F' : Fan r} (h : ∀ τ ∈ F'.cones, ∃ σ ∈ F.cones, τ ≤ σ)

/-- **The existence part of the valuative criterion** for the toric morphism `f : X_{Σ'} → X_Σ` of a subdivision, `|Σ'| = |Σ|`. Given `Spec K → X_{Σ'}` and `Spec R → X_Σ` compatible with `f`, for a valuation ring `R` with fraction field `K`, the lift `Spec R → X_{Σ'}` is a chart `U_τ` for a cone `τ ∈ Σ'` given by `Singularity.Toric.exists_le_forall_le_one`. -/
theorem valuativeCriterion_existence (hs : support F'.cones = support F.cones) :
    ValuativeCriterion.Existence (subdivisionMorphism k h) := by
  intro S
  -- The ring map `ψ : k[S_σ] → R` of `Spec R → X_Σ`.
  obtain ⟨⟨σ, hσ⟩, y, hy⟩ := F.exists_ι_eq k (S.i₂ (IsLocalRing.closedPoint S.R))
  obtain ⟨ψ, hψ⟩ := F.exists_eq_comp_ι k S.i₂ ⟨σ, hσ⟩ ⟨y, hy⟩
  -- The point of `Spec K` lies in a chart `U_κ` of `X_{Σ'}` with `κ ⊆ σ`.
  obtain ⟨p, hp⟩ : ∃ p : Spec (.of S.K), p = IsLocalRing.closedPoint S.K := ⟨_, rfl⟩
  have hfp : subdivisionMorphism k h (S.i₁ p) ∈ Set.range (F.ι k ⟨σ, hσ⟩) := by
    rw [← Scheme.Hom.comp_apply, S.commSq.w, hψ, ← Category.assoc, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
  obtain ⟨κ, hκσ, y₁, hy₁⟩ := exists_mem_range_ι_of_subdivisionMorphism k h hσ _ hfp
  obtain ⟨φκ, hφκ⟩ := F'.exists_eq_comp_ι k S.i₁ κ (by rw [← hp]; exact ⟨y₁, hy₁⟩)
  -- The orbit cone `γ` of the point of `Spec K` in `U_κ`.
  obtain ⟨γ, hγ, ⟨y₂, hy₂⟩, -, hγorb, -⟩ := exists_orbitCone (k := k)
    (F'.isRationalPolyhedral κ) (Spec.map (CommRingCat.ofHom φκ) p)
  have hγF : γ ∈ F'.cones := by
    obtain ⟨m, hm, hmγ⟩ := hγ
    exact F'.isFan.2.2.1 κ κ.2 γ ⟨toReal m, hm, hmγ⟩
  let γ' : F'.cones := ⟨γ, hγF⟩
  have hγκ : γ' ≤ κ := hγ.le
  have hγσ : γ ≤ σ := hγ.le.trans hκσ
  have hpγ : S.i₁ p ∈ Set.range (F'.ι k γ') := by
    obtain ⟨y₃, hy₃⟩ : ∃ y₃ : toricScheme k γ, Spec.map (CommRingCat.ofHom
        (faceHom k (σ := (κ : PointedCone ℝ (Fin r → ℝ))) (τ := γ) hγ.le).toRingHom) y₃ =
          Spec.map (CommRingCat.ofHom φκ) p := ⟨y₂, hy₂⟩
    refine ⟨y₃, ?_⟩
    rw [← F'.faceHom_comp_ι k hγκ, Scheme.Hom.comp_apply, hy₃, hφκ, Scheme.Hom.comp_apply]
  obtain ⟨φ, hφ⟩ := F'.exists_eq_comp_ι k S.i₁ γ' (by rw [← hp]; exact hpγ)
  have hring : φκ = φ.comp (faceHom k (σ := (κ : PointedCone ℝ (Fin r → ℝ))) (τ := γ)
      hγ.le).toRingHom := by
    have e : Spec.map (CommRingCat.ofHom φκ) ≫ F'.ι k κ =
        Spec.map (CommRingCat.ofHom (φ.comp (faceHom k (σ := (κ : PointedCone ℝ (Fin r → ℝ)))
          (τ := γ) hγ.le).toRingHom)) ≫ F'.ι k κ := by
      rw [← hφκ, hφ, ← F'.faceHom_comp_ι k hγκ, CommRingCat.ofHom_comp, Spec.map_comp,
        Category.assoc]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 e))
  -- `φ` kills the characters off `γ^⊥`.
  have hzero : ∀ m : monoid γ, (∃ u ∈ γ, toReal (m : Fin r → ℤ) ⬝ᵥ u ≠ 0) →
      φ (AddMonoidAlgebra.single m 1) = 0 := fun m hm => by
    have hmem := hγorb (Spec.map (CommRingCat.ofHom φ) p) (by rw [hring]; rfl)
      (single_mem_orbitIdeal hm 1)
    by_contra hne
    exact (PrimeSpectrum.isPrime (p : PrimeSpectrum S.K)).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem (isUnit_iff_ne_zero.2 hne))
  -- The square, read on rings: `k[S_σ] → R → K` is `k[S_σ] → k[S_γ] → K`.
  have hsq : (algebraMap S.R S.K).comp ψ = φ.comp (faceHom k hγσ).toRingHom := by
    have e := S.commSq.w
    rw [hφ, hψ, Category.assoc, ι_subdivisionMorphism k h γ' hσ hγσ, ← Category.assoc,
      ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp] at e
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective e)).symm
  -- The valuation of `R` on the characters of `S_γ`.
  let v := ValuationRing.valuation S.R S.K
  let w : Multiplicative (monoid γ) →* ValuationRing.ValueGroup S.R S.K :=
    v.toMonoidWithZeroHom.toMonoidHom.comp
      (φ.toMonoidHom.comp (AddMonoidAlgebra.of k (monoid γ)))
  have hw : ∀ m : monoid γ, w (.ofAdd m) = v (φ (AddMonoidAlgebra.single m 1)) := fun _ => rfl
  obtain ⟨τ, ⟨hτF, hτσ⟩, hγτ, hτ1⟩ := exists_le_forall_le_one (F'.isRationalPolyhedral γ')
    (F.isRationalPolyhedral ⟨σ, hσ⟩) hγσ (C := {τ | τ ∈ F'.cones ∧ τ ≤ σ})
    (F'.isFan.1.subset fun τ hτ => hτ.1) (fun τ hτ => (F'.isFan.2.1 τ hτ.1).1)
    (fun τ hτ => (F'.isFan.2.2.2 γ hγF τ hτ.1).1)
    (fun u hu => by
      obtain ⟨τ, hτ, hτσ, huτ⟩ := exists_mem_le_of_support_eq h hs hσ hu
      exact ⟨τ, ⟨hτ, hτσ⟩, huτ⟩)
    w (fun m hm => by rw [hw, hzero m hm, map_zero])
    (fun m => by
      rw [hw, ← faceHom_single (k := k) hγσ m 1]
      exact (mem_range_algebraMap_iff _).1 ⟨ψ (AddMonoidAlgebra.single m 1), RingHom.congr_fun hsq _⟩)
  -- `φ` restricted to `k[S_τ]` takes values in `R`.
  obtain ⟨χ, hχ⟩ := exists_comp_eq_of_mem_range k (R := S.R)
    (φ.comp (faceHom k hγτ).toRingHom)
    (fun c => ⟨ψ (AddMonoidAlgebra.single 0 c), (RingHom.congr_fun hsq _).trans (by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        faceHom_single, map_zero])⟩)
    (fun m => (mem_range_algebraMap_iff _).2 (by
      have h1 := hτ1 m
      rw [hw, ← faceHom_single (k := k) hγτ m 1] at h1
      exact h1))
  have hχψ : χ.comp (faceHom k hτσ).toRingHom = ψ := by
    refine RingHom.ext fun x => IsFractionRing.injective S.R S.K ?_
    have h1 := RingHom.congr_fun hχ (faceHom k hτσ x)
    have h2 := RingHom.congr_fun hsq x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h1 h2 ⊢
    rw [h1, h2, ← AlgHom.comp_apply, faceHom_comp]
  let τ' : F'.cones := ⟨τ, hτF⟩
  have hγτ' : γ' ≤ τ' := hγτ
  refine CommSq.HasLift.mk' ⟨Spec.map (CommRingCat.ofHom χ) ≫ F'.ι k τ', ?_, ?_⟩
  · rw [hφ, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hχ,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, F'.faceHom_comp_ι k hγτ']
  · rw [hψ, Category.assoc, ι_subdivisionMorphism k h τ' hσ hτσ, ← Category.assoc,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hχψ]

/-- The toric morphism `X_{Σ'} → X_Σ` is a morphism over `Spec k`. -/
@[reassoc]
theorem subdivisionMorphism_toSpec : subdivisionMorphism k h ≫ F.toSpec k = F'.toSpec k := by
  refine colimit.hom_ext fun τ => ?_
  change F'.ι k τ ≫ _ = F'.ι k τ ≫ _
  obtain ⟨σ, hσ, hτσ⟩ := h τ τ.2
  rw [ι_toSpec, ← Category.assoc, ι_subdivisionMorphism k h τ hσ hτσ, Category.assoc, ι_toSpec,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (faceHom k hτσ).comp_algebraMap

/-- **Theorem 6.4.5(2)**, quoted in **Corollary 6.5.4(1)**: if `Σ'` subdivides `Σ`, that is every cone of `Σ'` lies in a cone of `Σ` and `|Σ'| = |Σ|`, the toric morphism `f : X_{Σ'} → X_Σ` is proper. It is separated, quasi-compact, and locally of finite type, and satisfies the existence part of the valuative criterion (`Singularity.Fan.valuativeCriterion_existence`). -/
theorem isProper_subdivisionMorphism (hs : support F'.cones = support F.cones) :
    IsProper (subdivisionMorphism k h) := by
  have : QuasiSeparated (subdivisionMorphism k h) := F'.quasiSeparated k _
  have : QuasiCompact (subdivisionMorphism k h) := by
    have : QuasiCompact (subdivisionMorphism k h ≫ terminal.from (F.toricVariety k)) := by
      rw [terminalIsTerminal.hom_ext (subdivisionMorphism k h ≫ terminal.from _)
        (terminal.from _), ← compactSpace_iff_quasiCompact]
      infer_instance
    have : QuasiSeparated (terminal.from (F.toricVariety k)) := by
      rw [← quasiSeparatedSpace_iff_quasiSeparated]
      infer_instance
    exact QuasiCompact.of_comp _ (terminal.from _)
  have : LocallyOfFiniteType (subdivisionMorphism k h) := by
    have : LocallyOfFiniteType (subdivisionMorphism k h ≫ F.toSpec k) := by
      rw [subdivisionMorphism_toSpec]
      infer_instance
    exact locallyOfFiniteType_of_comp _ (F.toSpec k)
  exact IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.2
    ⟨valuativeCriterion_existence k h hs, F'.valuativeCriterion_uniqueness k _⟩)

/-- **Theorem 6.4.5(2)** for a subdivision in the sense of `Singularity.Toric.Subdivides`: the toric morphism `X_{Σ'} → X_Σ` is proper. -/
theorem isProper_subdivisionMorphism_of_subdivides (hs : Subdivides F'.cones F.cones) :
    IsProper (subdivisionMorphism k hs.1) :=
  isProper_subdivisionMorphism k hs.1 hs.2

/-- **Theorem 6.4.5(2)**, the preimage of a chart: for `σ ∈ Σ`, `f^{-1}(U_σ)` is the union of the charts `U_{σ'}` of the cones `σ' ∈ Σ'` inside `σ`. -/
theorem preimage_opensRange_ι_eq_iSup {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : σ ∈ F.cones) :
    subdivisionMorphism k h ⁻¹ᵁ (F.ι k ⟨σ, hσ⟩).opensRange =
      ⨆ κ : {κ : F'.cones // (κ : PointedCone ℝ (Fin r → ℝ)) ≤ σ}, (F'.ι k κ.1).opensRange := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun κ x hx => ?_)
  · obtain ⟨κ, hκσ, hxκ⟩ :=
      exists_mem_range_ι_of_subdivisionMorphism k h hσ x (Scheme.Hom.mem_opensRange.1 hx)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨κ, hκσ⟩, Scheme.Hom.mem_opensRange.2 hxκ⟩
  · obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.1 hx
    show subdivisionMorphism k h (F'.ι k κ.1 y) ∈ (F.ι k ⟨σ, hσ⟩).opensRange
    rw [← Scheme.Hom.comp_apply, ι_subdivisionMorphism k h κ.1 hσ κ.2, Scheme.Hom.comp_apply]
    exact Scheme.Hom.mem_opensRange.2 ⟨_, rfl⟩

section dense

variable (F) [IsDomain k]

/-- The torus `U_0` of `X_Σ` is dense, if `Σ` has a cone: it meets every chart `U_τ`, and `U_τ` is
irreducible. -/
theorem dense_opensRange_ι_bot {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) :
    Dense ((F.ι k ⟨⊥, F.bot_mem hτ⟩).opensRange : Set (F.toricVariety k)) := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨x, hx⟩
  obtain ⟨ρ, y₀, hy₀⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (F.diagram k) x
  obtain ⟨y, rfl⟩ : ∃ y : toricScheme k (ρ : PointedCone ℝ (Fin r → ℝ)), F.ι k ρ y = x :=
    ⟨y₀, hy₀⟩
  have hle : (⟨⊥, F.bot_mem hτ⟩ : F.cones) ≤ ρ :=
    show (⊥ : PointedCone ℝ (Fin r → ℝ)) ≤ ρ from bot_le
  obtain ⟨z₀⟩ : Nonempty (toricScheme k (⊥ : PointedCone ℝ (Fin r → ℝ))) :=
    PrimeSpectrum.nonempty_iff_nontrivial.2 inferInstance
  obtain ⟨z, hzW, hzT⟩ := nonempty_preirreducible_inter (hW.preimage (F.ι k ρ).continuous)
    ((F.ι k ⟨⊥, F.bot_mem hτ⟩).opensRange.isOpen.preimage (F.ι k ρ).continuous) ⟨y, hx⟩
    ⟨Spec.map (CommRingCat.ofHom (faceHom k hle).toRingHom) z₀, by
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, F.faceHom_comp_ι k hle]
      exact ⟨z₀, rfl⟩⟩
  exact ⟨F.ι k ρ z, hzW, hzT⟩

end dense

/-- **Theorem 6.4.5(2)**, `f` is birational: if `Σ'` has a cone, `f` is an isomorphism over the torus `T` of `X_Σ`, `T` is dense in `X_Σ`, and `f^{-1}(T)`, the torus of `X_{Σ'}`, is dense in `X_{Σ'}`. -/
theorem birational_subdivisionMorphism [IsDomain k] {τ : PointedCone ℝ (Fin r → ℝ)}
    (hτ : τ ∈ F'.cones) :
    ∃ U : (F.toricVariety k).Opens, Dense (U : Set (F.toricVariety k)) ∧
      Dense ((subdivisionMorphism k h ⁻¹ᵁ U : (F'.toricVariety k).Opens) :
        Set (F'.toricVariety k)) ∧ IsIso (subdivisionMorphism k h ∣_ U) := by
  refine ⟨_, F.dense_opensRange_ι_bot k (h τ hτ).choose_spec.1, ?_,
    isIso_morphismRestrict_torus k h hτ⟩
  rw [preimage_torus k h hτ]
  exact F'.dense_opensRange_ι_bot k hτ

end Fan

end Singularity
