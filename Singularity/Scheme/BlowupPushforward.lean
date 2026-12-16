/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Pigeonhole
import Singularity.Scheme.BlowupCompositeCharts
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupIso

/-!
# Proposition 6.1.7, last clause: `K_d = p_*(J^d J')`

Let `p : X₁ ⟶ X` be the blowup of `X` along `J`, let `J'` be an ideal sheaf on `X₁` and let `K_d` be the ideal of Proposition 6.1.7 of Volume 10 (`Singularity.compositeIdeal`), the kernel of `𝒪_X → p_*(𝒪_{X₁} / J^d J')`. The last clause of Proposition 6.1.7 says: if `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism, for instance if `X` is normal and integral and `J ≠ 0`, then `K_d = p_*(J^d J')`.

The first half is formal. For every quasi-compact `p` and every affine open set `U` of `X`, the ideal `K_d(U)` is the inverse image under `p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)` of the sections of `J^d J'` over `p⁻¹ U` (`Singularity.ideal_map_eq_comap_idealSections`). If `p^#` is onto, it maps `K_d(U)` onto these sections (`Singularity.map_compositeIdeal_ideal`). This holds when `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism, which is the hypothesis of the book (`Singularity.map_compositeIdeal_ideal_of_isIso`).

The second half is the statement in brackets. The book leaves it to the reader; here is the proof. Let `U = Spec A` be a nonempty affine open set with `J(U) = (g_1, ..., g_m)`, let `B = Γ(X₁, p⁻¹ U)` and let `ρ = p^# : A → B`.

1. Every `t ∈ B` satisfies `ρ(g_i)^n t = ρ(a)` with `a ∈ J(U)^n`, for each `i` (`Singularity.BlowupChartData.exists_pow_mul_eq_app`). On the chart `V_i = Spec A[J/g_i]` this holds since `t` is a fraction `a / g_i^n` there. On another chart `V_l` the difference `ρ(g_i)^n t - ρ(a)` vanishes on the basic open set `D(u)` of `u = g_i / g_l`, which lies in `V_i`, so a power of `u` kills it on `V_l`, and then so does a power of `g_i = g_l u`. The charts cover `p⁻¹ U`, so a power of `ρ(g_i)` kills it on `p⁻¹ U`.
2. So `t` is integral over `A` when `B` is a domain and `ρ(J(U)) ≠ 0` (`Singularity.BlowupChartData.isIntegral_app`). With `n` as in step 1 for all `i` and `N = m n + 1`, every product of `N` of the generators has some `g_i` at least `n` times, so `t ρ(J(U)^N) ⊆ ρ(J(U)^N)`. The `A`-module `ρ(J(U)^N)` is finitely generated and nonzero in the domain `B`, and the determinant trick (`isIntegral_of_smul_mem_submodule`) makes `t` integral over `A`.
3. If `X` is integral with integrally closed local rings and `J ≠ 0`, then `X₁` is integral, `p` is an isomorphism over the dense open set `X ∖ V(J)`, and `B` embeds into the function field `K` of `X` over `A`. An element of `K` integral over the integrally closed domain `A` lies in `A`, so `ρ` is bijective (`Singularity.IsBlowup.bijective_app`).

## Main results

* `Singularity.idealSections`: the sections of an ideal sheaf over an open set.
* `Singularity.ideal_map_eq_comap_idealSections`: `(p_* 𝔍)(U)` is the inverse image of the sections of `𝔍` over `p⁻¹ U`.
* `Singularity.map_compositeIdeal_ideal`: Proposition 6.1.7, last clause: if `p^#` is onto on `U`, then `p^#` maps `K_d(U)` onto the sections of `J^d J'` over `p⁻¹ U`.
* `Singularity.map_compositeIdeal_ideal_of_isIso`: Proposition 6.1.7, last clause: if `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism, then `K_d = p_*(J^d J')`.
* `Singularity.BlowupChartData.exists_pow_mul_eq_app`, `Singularity.BlowupChartData.isIntegral_app`: steps 1 and 2.
* `Singularity.isNowhereDense_support_of_ne_bot`: a nonzero ideal sheaf on an integral scheme has nowhere dense support.
* `Singularity.IsBlowup.bijective_app`: `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism on affine open sets, for `X` normal, integral and locally Noetherian and `J ≠ 0`.
* `Singularity.IsBlowup.isIso_c`: `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism of sheaves, under the same hypotheses.
* `Singularity.IsBlowup.map_compositeIdeal_ideal`: Proposition 6.1.7, last clause, for `X` normal, integral and locally Noetherian and `J ≠ 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

section Sections

/-- The ideal of sections over an open set `W` of an ideal sheaf `𝔍`: the sections of `𝒪` on `W`
whose restriction to every affine open set `V ⊆ W` lies in `𝔍(V)`. -/
noncomputable def idealSections (𝔍 : Y.IdealSheafData) (W : Y.Opens) : Ideal Γ(Y, W) :=
  ⨅ (V : Y.affineOpens) (h : V.1 ≤ W), (𝔍.ideal V).comap (Y.presheaf.map (homOfLE h).op).hom

theorem mem_idealSections_iff {𝔍 : Y.IdealSheafData} {W : Y.Opens} {t : Γ(Y, W)} :
    t ∈ idealSections 𝔍 W ↔
      ∀ (V : Y.affineOpens) (h : V.1 ≤ W), (Y.presheaf.map (homOfLE h).op).hom t ∈ 𝔍.ideal V := by
  simp only [idealSections, Submodule.mem_iInf, Ideal.mem_comap]

/-- The map `p.appLE U V` is `p^#` on `U` followed by the restriction from `p⁻¹ U` to `V`. -/
theorem appLE_apply (p : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : V ≤ p ⁻¹ᵁ U) (s : Γ(X, U)) :
    (p.appLE U V h).hom s = (Y.presheaf.map (homOfLE h).op).hom ((p.app U).hom s) := by
  rw [Scheme.Hom.appLE, CommRingCat.comp_apply]

/-- The push forward of an ideal sheaf `𝔍` along a quasi-compact morphism `p`, on an affine open
set `U`: `(p_* 𝔍)(U)` is the inverse image under `p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)` of the sections of
`𝔍` over `p⁻¹ U`. -/
theorem ideal_map_eq_comap_idealSections (p : Y ⟶ X) [QuasiCompact p] (𝔍 : Y.IdealSheafData)
    (U : X.affineOpens) :
    (𝔍.map p).ideal U = (idealSections 𝔍 (p ⁻¹ᵁ U.1)).comap (p.app U.1).hom := by
  ext s
  rw [mem_ideal_map_iff p 𝔍 U (fun V : {V : Y.affineOpens // V.1 ≤ p ⁻¹ᵁ U.1} => V.1)
    (fun V => V.2) ?_ s, Ideal.mem_comap, mem_idealSections_iff]
  · simp only [appLE_apply]
    exact ⟨fun h V hV => h ⟨V, hV⟩, fun h V => h V.1 V.2⟩
  · intro y hy
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVsub⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hy (p ⁻¹ᵁ U.1).isOpen
    exact ⟨⟨⟨V, hV⟩, fun _ h => hVsub h⟩, hyV⟩

variable (p : Y ⟶ X) [QuasiCompact p]

/-- **Proposition 6.1.7** of Volume 10, last clause. If `p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)` is onto, for
instance if `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism, then `p^#` maps `K_d(U)` onto the sections of
`J^d J'` over `p⁻¹ U`: `K_d = p_*(J^d J')`. -/
theorem map_compositeIdeal_ideal (J : X.IdealSheafData) (J' : Y.IdealSheafData) (d : ℕ)
    (U : X.affineOpens) (hU : Function.Surjective (p.app U.1).hom) :
    ((compositeIdeal p J J' d).ideal U).map (p.app U.1).hom =
      idealSections (J.comap p ^ d * J') (p ⁻¹ᵁ U.1) := by
  rw [compositeIdeal, ideal_map_eq_comap_idealSections, Ideal.map_comap_of_surjective _ hU]

/-- **Proposition 6.1.7** of Volume 10, last clause, with the hypothesis of the book. If
`𝒪_X → p_* 𝒪_{X₁}` is an isomorphism, then on every affine open set `U` of `X` the map `p^#` maps
`K_d(U)` onto the sections of `J^d J'` over `p⁻¹ U`: `K_d = p_*(J^d J')`. -/
theorem map_compositeIdeal_ideal_of_isIso [IsIso p.c] (J : X.IdealSheafData)
    (J' : Y.IdealSheafData) (d : ℕ) (U : X.affineOpens) :
    ((compositeIdeal p J J' d).ideal U).map (p.app U.1).hom =
      idealSections (J.comap p ^ d * J') (p ⁻¹ᵁ U.1) := by
  have : IsIso (p.app U.1) := NatIso.isIso_app_of_isIso p.c _
  exact map_compositeIdeal_ideal p J J' d U (ConcreteCategory.bijective_of_isIso (p.app U.1)).2

end Sections

namespace BlowupChartData

variable {p : Y ⟶ X} {J : X.IdealSheafData} {U : X.affineOpens} (C : BlowupChartData p J U)

/-- Step 1. Every section `t` of `𝒪_{X₁}` on `p⁻¹ U` satisfies `ρ(g_i)^n t = ρ(a)` with
`a ∈ J(U)^n`, where `ρ = p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)`. -/
theorem exists_pow_mul_eq_app (i : C.ι) (t : Γ(Y, p ⁻¹ᵁ U.1)) :
    ∃ n : ℕ, ∃ a ∈ J.ideal U ^ n, (p.app U.1).hom (C.g i) ^ n * t = (p.app U.1).hom a := by
  have := C.finite
  have := Fintype.ofFinite C.ι
  set ρ := (p.app U.1).hom
  let res : ∀ {W₁ W₂ : Y.Opens}, W₂ ≤ W₁ → Γ(Y, W₁) →+* Γ(Y, W₂) := fun h =>
    (Y.presheaf.map (homOfLE h).op).hom
  have hres : ∀ {W₁ W₂ W₃ : Y.Opens} (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂) (x : Γ(Y, W₁)),
      res h₂ (res h₁ x) = res (h₂.trans h₁) x := by
    intro W₁ W₂ W₃ h₁ h₂ x
    simp only [res]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hρ : ∀ l x, (p.appLE U (C.V l) (C.le_preimage l)).hom x = res (C.le_preimage l) (ρ x) :=
    fun l x => appLE_apply p _ x
  obtain ⟨n, a, ha, hab⟩ := C.exists_pow_mul_eq i (res (C.le_preimage i) t)
  set z := ρ (C.g i) ^ n * t - ρ a
  have hzi : res (C.le_preimage i) z = 0 := by
    simp only [z, map_sub, map_mul, map_pow, ← hρ, hab, sub_self]
  choose u hu hD using C.overlap i
  -- On the chart `V_l`, a power of `u_l` kills `z`.
  have hM : ∀ l, ∃ M : ℕ, u l ^ M * res (C.le_preimage l) z = 0 := by
    intro l
    have := (C.V l).2.isLocalization_basicOpen (u l)
    have h0 : algebraMap Γ(Y, C.V l) Γ(Y, Y.basicOpen (u l)) (res (C.le_preimage l) z) = 0 := by
      rw [RingHom.algebraMap_toAlgebra]
      change res (Y.basicOpen_le (u l)) (res (C.le_preimage l) z) = 0
      rw [hres, show res ((Y.basicOpen_le (u l)).trans (C.le_preimage l)) z =
        res (hD l) (res (C.le_preimage i) z) from (hres _ _ _).symm, hzi, map_zero]
    obtain ⟨⟨_, M, rfl⟩, hM⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (u l)) _ _).mp h0
    exact ⟨M, hM⟩
  choose M hM using hM
  set N := ∑ l, M l
  -- So a power of `ρ(g_i) = ρ(g_l) u_l` kills `z` on every chart, hence on `p⁻¹ U`.
  have hzl : ∀ l, res (C.le_preimage l) (ρ (C.g i) ^ N * z) = 0 := by
    intro l
    have hMN : M l ≤ N := Finset.single_le_sum (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ l)
    rw [map_mul, map_pow, ← hρ, ← hu l, mul_pow, ← Nat.sub_add_cancel hMN, pow_add (u l),
      mul_assoc, mul_assoc, hM l, mul_zero, mul_zero]
  have hz : ρ (C.g i) ^ N * z = 0 := by
    refine Y.IsSheaf.section_ext fun y hy => ?_
    obtain ⟨l, hl⟩ := C.cover y hy
    refine ⟨(C.V l).1, C.le_preimage l, hl, ?_⟩
    rw [map_zero]
    exact hzl l
  refine ⟨N + n, C.g i ^ N * a, ?_, ?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (C.g_mem i) N) ha
  · rw [map_mul, map_pow, pow_add]
    linear_combination hz

/-- Step 2. If `Γ(X₁, p⁻¹ U)` is a domain and `ρ(x) ≠ 0` for some `x ∈ J(U)`, then
`ρ = p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)` is integral. Every section `t` maps the finitely generated
`Γ(X, U)`-module `ρ(J(U)^N)` into itself for `N` large, by step 1. -/
theorem isIntegral_app (C : BlowupChartData p J U) [IsDomain Γ(Y, p ⁻¹ᵁ U.1)] {x : Γ(X, U)}
    (hx : x ∈ J.ideal U) (hx0 : (p.app U.1).hom x ≠ 0) : (p.app U.1).hom.IsIntegral := by
  classical
  have := C.finite
  have := Fintype.ofFinite C.ι
  set ρ := (p.app U.1).hom
  let _ : Algebra Γ(X, U) Γ(Y, p ⁻¹ᵁ U.1) := ρ.toAlgebra
  have hρ : ∀ y, algebraMap Γ(X, U) Γ(Y, p ⁻¹ᵁ U.1) y = ρ y := fun _ => rfl
  intro t
  choose n a ha h using fun i => C.exists_pow_mul_eq_app i t
  set n₀ := ∑ i, n i
  have hn : ∀ i, n i ≤ n₀ := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  -- One exponent `n₀` for all the generators.
  have h' : ∀ i, ∃ a' ∈ J.ideal U ^ n₀, ρ (C.g i) ^ n₀ * t = ρ a' := fun i => by
    refine ⟨C.g i ^ (n₀ - n i) * a i, ?_, ?_⟩
    · have := Ideal.mul_mem_mul (Ideal.pow_mem_pow (C.g_mem i) (n₀ - n i)) (ha i)
      rwa [← pow_add, Nat.sub_add_cancel (hn i)] at this
    · rw [map_mul, map_pow, ← h i, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hn i)]
  choose a' ha' h' using h'
  set N := Fintype.card C.ι * n₀ + 1
  set M : Submodule Γ(X, U) Γ(Y, p ⁻¹ᵁ U.1) :=
    Submodule.map (Algebra.linearMap Γ(X, U) Γ(Y, p ⁻¹ᵁ U.1)) (J.ideal U ^ N)
  have hmemM : ∀ y ∈ J.ideal U ^ N, ρ y ∈ M := fun y hy =>
    ⟨y, hy, by rw [Algebra.linearMap_apply, hρ]⟩
  -- `t ρ(J(U)^N) ⊆ ρ(J(U)^N)`: each product of `N` generators has some `g_i` at least `n₀` times.
  have htM : ∀ y ∈ J.ideal U ^ N, t * ρ y ∈ M := by
    intro y hy
    rw [← C.span_g] at hy
    change y ∈ Submodule.span Γ(X, U) (Set.range C.g) ^ N at hy
    rw [Submodule.span_pow] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := Set.mem_pow.mp hy
      choose k hk using fun j => (f j).2
      rw [List.prod_ofFn]
      simp_rw [← hk]
      obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card k (n := n₀)
        (by rw [Fintype.card_fin]; omega)
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => k j = i)]
      set F := Finset.univ.filter fun j => k j = i
      set G := Finset.univ.filter fun j => ¬k j = i
      have hFG : F.card + G.card = N := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have hF : ∏ j ∈ F, C.g (k j) = C.g i ^ n₀ * C.g i ^ (F.card - n₀) := by
        rw [Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2],
          Finset.prod_const, ← pow_add, Nat.add_sub_cancel' hi.le]
      have hG : ∏ j ∈ G, C.g (k j) ∈ J.ideal U ^ G.card := by
        have := Ideal.prod_mem_prod (s := G) (I := fun _ => J.ideal U)
          (x := fun j => C.g (k j)) fun j _ => C.g_mem (k j)
        rwa [Finset.prod_const] at this
      have hrest : C.g i ^ (F.card - n₀) * ∏ j ∈ G, C.g (k j) ∈ J.ideal U ^ (N - n₀) := by
        have := Ideal.mul_mem_mul (Ideal.pow_mem_pow (C.g_mem i) (F.card - n₀)) hG
        rw [← pow_add] at this
        exact Ideal.pow_le_pow_right (by omega) this
      have hmem : a' i * (C.g i ^ (F.card - n₀) * ∏ j ∈ G, C.g (k j)) ∈ J.ideal U ^ N := by
        have := Ideal.mul_mem_mul (ha' i) hrest
        rwa [← pow_add, Nat.add_sub_cancel' (by omega)] at this
      have heq : t * ρ ((∏ j ∈ F, C.g (k j)) * ∏ j ∈ G, C.g (k j)) =
          ρ (a' i * (C.g i ^ (F.card - n₀) * ∏ j ∈ G, C.g (k j))) := by
        rw [hF, map_mul ρ (a' i), ← h' i]
        simp only [map_mul, map_pow]
        ring
      rw [heq]
      exact hmemM _ hmem
    | zero =>
      rw [map_zero, mul_zero]
      exact M.zero_mem
    | add y z _ _ hy hz =>
      rw [map_add, mul_add]
      exact M.add_mem hy hz
    | smul c y _ hy =>
      have := M.smul_mem c hy
      rwa [Algebra.smul_def, hρ, ← mul_assoc, mul_comm (ρ c), mul_assoc, ← map_mul,
        ← smul_eq_mul] at this
  have hfg : (J.ideal U).FG :=
    ⟨(Set.finite_range C.g).toFinset, by rw [Set.Finite.coe_toFinset]; exact C.span_g⟩
  have hMfg : M.FG := Submodule.FG.map _ (Ideal.FG.pow hfg)
  have hMne : M ≠ ⊥ := by
    intro hbot
    have hmem := hmemM _ (Ideal.pow_mem_pow hx N)
    rw [hbot, Submodule.mem_bot, map_pow] at hmem
    exact pow_ne_zero N hx0 hmem
  refine isIntegral_of_smul_mem_submodule M hMne hMfg t fun m hm => ?_
  obtain ⟨y, hy, rfl⟩ := hm
  rw [smul_eq_mul, Algebra.linearMap_apply, hρ]
  exact htM y hy

end BlowupChartData

/-- A nonzero ideal sheaf on an integral scheme has nowhere dense support: the support is a closed
set, and it is not everything as the scheme is reduced. -/
theorem isNowhereDense_support_of_ne_bot [IsIntegral X] {J : X.IdealSheafData} (hJ : J ≠ ⊥) :
    IsNowhereDense (J.support : Set X) := by
  have hne : ((J.support : Set X)ᶜ).Nonempty := by
    rw [Set.nonempty_compl]
    intro h
    refine hJ (Scheme.IdealSheafData.support_eq_top_iff.mp (TopologicalSpace.Closeds.ext ?_))
    rw [h, TopologicalSpace.Closeds.coe_top]
  have ho := J.support.isClosed.isOpen_compl
  exact (isClosed_isNowhereDense_iff_compl.mpr ⟨ho, ho.dense hne⟩).2

/-- **Proposition 6.1.7** of Volume 10, the case in brackets of the last clause. Let `X` be an
integral locally Noetherian scheme with integrally closed local rings and let `p : X₁ ⟶ X` be the
blowup of `X` along an ideal sheaf `J ≠ 0`. Then `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism: on every
nonempty affine open set `U`, the map `p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)` is bijective. -/
theorem IsBlowup.bijective_app [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {p : Y ⟶ X} {J : X.IdealSheafData}
    (hp : IsBlowup p J) (hJ : J ≠ ⊥) {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    Function.Bijective (p.app U).hom := by
  have hJN := isNowhereDense_support_of_ne_bot hJ
  have : IsIntegral Y := hp.isIntegral hJN
  set O := supportCompl J
  have : IsIso (p ∣_ O) := hp.isIso_restrict_supportCompl
  -- The open set `U ∩ O` is nonempty, as `O` is dense.
  have hUO : ((U ⊓ O : X.Opens) : Set X).Nonempty := by
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty U›
    have hd : Dense (O : Set X) :=
      (isClosed_isNowhereDense_iff_compl.mp ⟨J.support.isClosed, hJN⟩).2
    obtain ⟨y, hy⟩ := hd.inter_open_nonempty U U.isOpen ⟨x, hx⟩
    exact ⟨y, hy.1, hy.2⟩
  set W := U ⊓ O
  have : Nonempty W := hUO.to_subtype
  have : IsIso (p ∣_ W) := Reduction.isIso_restrict_of_le p inf_le_right
  have : IsIso (p.app W) := isIso_app_of_isIso_morphismRestrict p W
  have hle : p ⁻¹ᵁ W ≤ p ⁻¹ᵁ U := p.preimage_mono inf_le_left
  have hWne : ((p ⁻¹ᵁ W : Y.Opens) : Set Y).Nonempty := by
    obtain ⟨w, hw⟩ := hUO
    exact ⟨_, (inv (p ∣_ W) ⟨w, hw⟩).2⟩
  have : Nonempty (p ⁻¹ᵁ U) := ⟨⟨_, hle hWne.some_mem⟩⟩
  have hres := presheaf_map_injective_of_subset_closure (homOfLE hle)
    (by rw [((p ⁻¹ᵁ W).isOpen.dense hWne).closure_eq]; exact Set.subset_univ _)
  have hinv : Function.Injective (inv (p.app W)).hom := Function.LeftInverse.injective
    (g := (p.app W).hom) fun x => by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  have hcat : p.app U ≫ Y.presheaf.map (homOfLE hle).op ≫ inv (p.app W) ≫
      X.germToFunctionField W = X.germToFunctionField U := by
    have hn : X.presheaf.map (homOfLE (inf_le_left : U ⊓ O ≤ U)).op ≫ p.app W =
        p.app U ≫ Y.presheaf.map (homOfLE hle).op := p.naturality _
    rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id_assoc]
    exact X.presheaf.germ_res _ _ _
  have := isIntegrallyClosed_of_isAffineOpen hX hU
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  set ψ := (Y.presheaf.map (homOfLE hle).op ≫ inv (p.app W) ≫ X.germToFunctionField W).hom
  have hψ : Function.Injective ψ := by
    simp only [ψ, CommRingCat.hom_comp, RingHom.coe_comp]
    exact (X.germToFunctionField_injective _).comp (hinv.comp hres)
  have hψρ : ψ.comp (p.app U).hom = algebraMap Γ(X, U) X.functionField := by
    rw [← CommRingCat.hom_comp, hcat]
    rfl
  have hρ : Function.Injective (p.app U).hom := fun a b hab =>
    IsFractionRing.injective Γ(X, U) X.functionField (by
      rw [← hψρ, RingHom.comp_apply, RingHom.comp_apply, hab])
  -- A nonzero element of `J(U)`: otherwise `U` lies in the support of `J`.
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ J.ideal ⟨U, hU⟩, x ≠ 0 := by
    by_contra! h
    obtain ⟨y, hyU, hyO⟩ := hUO
    apply hyO
    show y ∈ J.support
    rw [mem_support_iff_of_mem (U := ⟨U, hU⟩) hyU, Scheme.mem_zeroLocus_iff]
    intro f hf
    simp [h f hf]
  have C := (hp.nonempty_blowupChartData ⟨U, hU⟩).some
  have hint := C.isIntegral_app hx (fun h => hx0 (hρ (h.trans (map_zero _).symm)))
  exact bijective_of_isIntegral_of_injective_comp (K := X.functionField) (p.app U).hom hint ψ hψ
    hψρ

/-- **Proposition 6.1.7** of Volume 10, the case in brackets of the last clause, as a statement about sheaves. Let `X` be an integral locally Noetherian scheme with integrally closed local rings and let `p : X₁ ⟶ X` be the blowup of `X` along an ideal sheaf `J ≠ 0`. Then `𝒪_X → p_* 𝒪_{X₁}` is an isomorphism of sheaves. The affine open sets form a basis of the topology, and on each of them the map is bijective: by `IsBlowup.bijective_app` when the open set is nonempty, and because both rings of sections are zero when it is empty. -/
theorem IsBlowup.isIso_c [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {p : Y ⟶ X} {J : X.IdealSheafData}
    (hp : IsBlowup p J) (hJ : J ≠ ⊥) : IsIso p.c := by
  let φ : X.sheaf ⟶ (TopCat.Sheaf.pushforward _ p.base).obj Y.sheaf := ⟨p.c⟩
  have : IsIso φ := TopCat.Sheaf.isIso_iff_isIso_basis (B := ((↑) : X.affineOpens → X.Opens))
      (by rw [Subtype.range_coe]; exact X.isBasis_affineOpens) fun U => by
    refine (ConcreteCategory.isIso_iff_bijective (p.app U.1)).2 ?_
    rcases (U.1 : Set X).eq_empty_or_nonempty with h | h
    · -- Over the empty set all sections agree.
      have hU : ∀ x : X, x ∉ U.1 := fun x hx => by
        have hx' : x ∈ (U.1 : Set X) := hx
        rw [h] at hx'
        exact hx'
      exact ⟨fun _ _ _ => X.IsSheaf.section_ext fun x hx => (hU x hx).elim,
        fun _ => ⟨0, Y.IsSheaf.section_ext fun y hy => (hU (p y) hy).elim⟩⟩
    · have : Nonempty U.1 := h.to_subtype
      exact hp.bijective_app hX hJ U.2
  exact (TopCat.Sheaf.forget _ _).map_isIso φ

/-- **Proposition 6.1.7** of Volume 10, last clause, for `X` integral and locally Noetherian with
integrally closed local rings and `J ≠ 0`. On every affine open set `U` of `X`, the isomorphism
`p^# : Γ(X, U) → Γ(X₁, p⁻¹ U)` maps `K_d(U)` onto the sections of `J^d J'` over `p⁻¹ U`:
`K_d = p_*(J^d J')`. -/
theorem IsBlowup.map_compositeIdeal_ideal [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {p : Y ⟶ X} {J : X.IdealSheafData}
    (hp : IsBlowup p J) (hJ : J ≠ ⊥) (J' : Y.IdealSheafData) (d : ℕ) (U : X.affineOpens) :
    ((compositeIdeal p J J' d).ideal U).map (p.app U.1).hom =
      idealSections (J.comap p ^ d * J') (p ⁻¹ᵁ U.1) := by
  have := hp.isProper
  have := hp.isIso_c hX hJ
  exact map_compositeIdeal_ideal_of_isIso p J J' d U

end Singularity
