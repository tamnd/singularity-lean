/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7MonomialVariables
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Valuation.Basic

/-!
# Descent inside the henselization (Target T7)

This module is part of Target T7, box B7 of issue #685. It formalizes the algebraic core of the first half of Section 11.59 of Volume 9 of the handbook, "Descent inside the henselization and Hensel-Kummer towers": Lemma 11.59.1, Theorem 11.59.2, Lemma 11.59.4, Definition 11.59.5, Proposition 11.59.6 and Example 11.59.7. The companion module `Singularity.Valuation.T7HenselianDescent.Tower` treats the second half of the section.

## Main results

* `isUnit_of_val_eq_zero`: Lemma 11.59.1, part 2, the step `R' ⊆ T`. In a local ring dominated by `ν`, an element of value `0` is a unit.
* `comap_map_of_flat`, `exists_mem_map_eq_span_singleton`, `isPrincipal_of_map_isPrincipal`, `isPrincipal_map_iff`, `logJacobian_descent`: Theorem 11.59.2, parts 2 and 3. For a flat local map `S → T` of local rings, `I T ∩ S = I`, and `I` is principal if and only if `I T` is principal. So `J_(D_T)(f) = J_(D_S)(f) T` gives `J_(D_T)(f) ∩ S = J_(D_S)(f)`, and the two ideals are principal together.
* `derivation_monomial`, `chart_dt`, `chart_logVector`, `chart_span`: Lemma 11.59.4, parts 2 and 3, the chart formula `φ'_i = φ_i + (x_i ∂_(x_i) h + a_i x^a t') φ_(m+1)`, `φ'_(m+1) = x^a φ_(m+1)`, and the principal ideal `φ_(i_0) R'`.
* `IsLogEtaleUnit`, `derivation_mem_span`, `not_mem_span_sq_of_isUnit`, `span_insert_eq_maximalIdeal`, `pow_mul_ne_of_val`: Definition 11.59.5 and Proposition 11.59.6. The derivation `∂_(t')` shows `t ∉ (x', t'^2)`, so `(x', g)` generates the maximal ideal, and a discrete valuation with `v(g) = 1` and `v(x^a u) = 0` has no `n`-th root of `g / (x^a u)` for `n ≥ 2`.
* `logForm_sq`, `example_logVector`, `example_span`, `example_root_sq`: Example 11.59.7, parts 1 and 3.

## What is not proved

The geometry of the handbook is not in Lean or Mathlib. It enters as explicit hypotheses, and the docstrings say so. This covers the good rings and their parameters, the henselization `B^h` and the equality `T = B^h ∩ F` of Lemma 11.59.1, Lemma 3.45.7, Lemma 11.25.2 (flatness of `S → T` and `J_(D_S)(f) T = J_(D_T)(f)`), the regular local rings of the charts and Lemma 3.50.3, the discrete valuation `v_q` of the prime `q = g T'^h` in Proposition 11.59.6, and the existence of the root `z` by the lemma of Hensel.

Theorem 11.59.2, part 2, also says that `I` and `I T` need the same number of generators. This module proves the case that matters for part 3: `I` is principal if and only if `I T` is principal. The general count by the lemma of Nakayama is not proved here.

## References

* Volume 9 of the handbook, Section 11.59, "Descent inside the henselization and Hensel-Kummer towers".
-/

open IsLocalRing

namespace Singularity

namespace T7HenselianDescent

open T7MonomialVariables

/-! ### A good ring is dominated by the valuation (Lemma 11.59.1) -/

section Units

/-- **Lemma 11.59.1, part 2, the step `R' ⊆ T`** (Volume 9 of the handbook). Let `T` be a local ring dominated by a valuation `ν`: each element of the maximal ideal has a positive value. Then an element of value `0` is a unit of `T`. In the handbook the element lies in the integral closure of `B` in `F` and outside the center of `ν`, so it lies in `𝒪_ν` with value `0`. The valuation is a function `v` here, since only domination is used. -/
theorem isUnit_of_val_eq_zero {T Γ : Type*} [CommRing T] [IsLocalRing T] [Preorder Γ] [Zero Γ]
    (v : T → Γ) (hdom : ∀ x ∈ maximalIdeal T, 0 < v x) {x : T} (hx : v x = 0) : IsUnit x := by
  by_contra h
  have h1 := hdom x ((mem_maximalIdeal x).2 (mem_nonunits_iff.2 h))
  rw [hx] at h1
  exact lt_irrefl _ h1

end Units

/-! ### Descent of ideals along a flat local map (Theorem 11.59.2) -/

section Flat

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

/-- **Theorem 11.59.2, part 2, `I T ∩ S = I`** (Volume 9 of the handbook). A flat local map of local rings is faithfully flat, so the contraction of the extension of an ideal is the ideal. The flatness of `S → T` is Lemma 11.25.2, part 1, in the handbook, and it is a hypothesis here. -/
theorem comap_map_of_flat [IsLocalRing S] [IsLocalRing T] [Module.Flat S T]
    [IsLocalHom (algebraMap S T)] (I : Ideal S) :
    (I.map (algebraMap S T)).comap (algebraMap S T) = I := by
  have : Module.FaithfullyFlat S T := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Ideal.comap_map_eq_self_of_faithfullyFlat I

/-- **Theorem 11.59.2, part 2, a generator from the ideal.** Let `T` be a local ring and let `I T = (g)` be principal. Then one element `a ∈ I` already has `I T = (a)`. If each element of `I` lies in `m_T g`, then `g = g z` with `z ∈ m_T`, so `g = 0`. Otherwise some `a = g d` with a unit `d`. -/
theorem exists_mem_map_eq_span_singleton [IsLocalRing T] {I : Ideal S} {g : T}
    (hg : I.map (algebraMap S T) = Ideal.span {g}) :
    ∃ a ∈ I, I.map (algebraMap S T) = Ideal.span {algebraMap S T a} := by
  by_cases h : ∀ a ∈ I, algebraMap S T a ∈ Ideal.span {g} * maximalIdeal T
  · refine ⟨0, I.zero_mem, ?_⟩
    have hle : I.map (algebraMap S T) ≤ Ideal.span {g} * maximalIdeal T :=
      Ideal.map_le_iff_le_comap.2 fun a ha => h a ha
    have hgm : g ∈ Ideal.span {g} * maximalIdeal T :=
      hle (hg ▸ Ideal.mem_span_singleton_self g)
    obtain ⟨z, hz, hgz⟩ := Ideal.mem_span_singleton_mul.1 hgm
    have hu : IsUnit (1 - z) := by
      by_contra hu
      have h1 : 1 - z ∈ maximalIdeal T := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu)
      have h2 : (1 : T) ∈ maximalIdeal T := by
        simpa using Ideal.add_mem _ h1 hz
      exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).2 h2)
    have hg0 : g = 0 := by
      have h3 : g * (1 - z) = 0 := by rw [mul_sub, mul_one, hgz, sub_self]
      exact (hu.mul_left_eq_zero).1 h3
    rw [hg, hg0, map_zero]
  · push Not at h
    obtain ⟨a, ha, hnot⟩ := h
    refine ⟨a, ha, ?_⟩
    have hmem : algebraMap S T a ∈ Ideal.span {g} :=
      hg ▸ Ideal.mem_map_of_mem _ ha
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hmem
    have hdu : IsUnit d := by
      by_contra hdu
      apply hnot
      rw [← hd]
      have hmul := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g)
        ((mem_maximalIdeal _).2 (mem_nonunits_iff.2 hdu))
      rwa [mul_comm g d] at hmul
    rw [hg, ← hd, Ideal.span_singleton_mul_left_unit hdu]

/-- **Theorem 11.59.2, part 2, principal ideals descend** (Volume 9 of the handbook). For a flat local map `S → T` of local rings, if `I T` is principal, then `I` is principal. This is the case of one generator of the claim that `I` and `I T` need the same number of generators. -/
theorem isPrincipal_of_map_isPrincipal [IsLocalRing S] [IsLocalRing T] [Module.Flat S T]
    [IsLocalHom (algebraMap S T)] {I : Ideal S}
    (h : (I.map (algebraMap S T)).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨g, hg⟩ := h
  rw [Ideal.submodule_span_eq] at hg
  obtain ⟨a, -, ha⟩ := exists_mem_map_eq_span_singleton hg
  refine ⟨a, ?_⟩
  rw [Ideal.submodule_span_eq, ← comap_map_of_flat (T := T) I, ha, ← Set.image_singleton,
    ← Ideal.map_span, comap_map_of_flat]

/-- **Theorem 11.59.2, part 2, both directions.** For a flat local map of local rings, `I` is principal if and only if `I T` is principal. -/
theorem isPrincipal_map_iff [IsLocalRing S] [IsLocalRing T] [Module.Flat S T]
    [IsLocalHom (algebraMap S T)] (I : Ideal S) :
    (I.map (algebraMap S T)).IsPrincipal ↔ I.IsPrincipal := by
  refine ⟨isPrincipal_of_map_isPrincipal, fun ⟨a, ha⟩ => ⟨algebraMap S T a, ?_⟩⟩
  rw [Ideal.submodule_span_eq] at ha ⊢
  rw [ha, Ideal.map_span, Set.image_singleton]

/-- **Theorem 11.59.2, part 3** (Volume 9 of the handbook). Let `S → T` be a flat local map of local rings, and let `J_S`, `J_T` be ideals with `J_T = J_S T`. Then `J_T ∩ S = J_S`, and `J_T` is principal if and only if `J_S` is principal. In the handbook `J_S = J_(D_S)(f)` and `J_T = J_(D_T)(f)`, and the equality `J_T = J_S T` is Lemma 11.25.2, part 4, with `s_j T = x'_j T`. That equality and the flatness are hypotheses here. -/
theorem logJacobian_descent [IsLocalRing S] [IsLocalRing T] [Module.Flat S T]
    [IsLocalHom (algebraMap S T)] {JS : Ideal S} {JT : Ideal T}
    (h : JT = JS.map (algebraMap S T)) :
    JT.comap (algebraMap S T) = JS ∧ (JT.IsPrincipal ↔ JS.IsPrincipal) := by
  subst h
  exact ⟨comap_map_of_flat JS, isPrincipal_map_iff JS⟩

end Flat

/-! ### Charts that change `t` (Lemma 11.59.4) -/

section Chart

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M]
  [Module R M] (D : Derivation R K M) {ι : Type*} [Fintype ι]

/-- **Lemma 11.59.4, part 2, the monomial.** `d(x^a) = ∑_i a_i x^a dx_i / x_i` for nonzero `x_i`. -/
theorem derivation_monomial {x : ι → K} (hx : ∀ i, x i ≠ 0) (a : ι → ℕ) :
    D (∏ i, x i ^ a i) = ∑ i, ((a i : K) * ∏ j, x j ^ a j) • logForm D (x i) := by
  set u : ι → Kˣ := fun i => Units.mk0 (x i) (hx i)
  have hP : ((∏ i, u i ^ (a i : ℤ) : Kˣ) : K) = ∏ i, x i ^ a i := by
    simp [u, Units.coe_prod]
  have hne : ∏ i, x i ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)
  rw [← smul_logForm D hne, ← hP, logForm_prod_zpow, hP, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul K, smul_smul]
  simp only [u, Units.val_mk0, Int.cast_natCast]
  rw [mul_comm]

/-- **Lemma 11.59.4, part 2, the form `dt`** (Volume 9 of the handbook). Let `t = h + x^a t'`, and let `D h = ∑_i h_i dx_i / x_i`, so that `h_i = x_i ∂_(x_i) h` for a polynomial `h` in `x`. Then `dt = ∑_i (h_i + a_i x^a t') dx_i / x_i + x^a dt'`. -/
theorem chart_dt {x : ι → K} (hx : ∀ i, x i ≠ 0) (a : ι → ℕ) {t h t' : K} (hφ : ι → K)
    (hh : D h = ∑ i, hφ i • logForm D (x i)) (ht : t = h + (∏ j, x j ^ a j) * t') :
    D t = ∑ i, (hφ i + (a i : K) * (∏ j, x j ^ a j) * t') • logForm D (x i) +
      (∏ j, x j ^ a j) • D t' := by
  rw [ht, map_add, Derivation.leibniz, derivation_monomial D hx, hh, Finset.smul_sum]
  simp only [smul_smul, add_smul, Finset.sum_add_distrib]
  have h1 : ∀ i, t' * ((a i : K) * ∏ j, x j ^ a j) = (a i : K) * (∏ j, x j ^ a j) * t' :=
    fun i => by ring
  simp only [h1]
  abel

/-- **Lemma 11.59.4, part 2, the chart formula** (Volume 9 of the handbook). Let `dt = ∑_i c_i u_i + X dt'` in a module, where `u_i = dx_i / x_i`. Then `∑_i φ_i u_i + φ_(m+1) dt = ∑_i (φ_i + c_i φ_(m+1)) u_i + (X φ_(m+1)) dt'`. With `c_i = x_i ∂_(x_i) h + a_i x^a t'` and `X = x^a` from `chart_dt`, this is the formula of the handbook. That `dx_1, …, dx_m, dt'` is a basis of `Ω_F`, so that these are the components of `φ'`, is Lemma 11.4.1 and is not used here. -/
theorem chart_logVector {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    (u : ι → N) (dt dt' : N) (c : ι → A) (X : A) (hdt : dt = ∑ i, c i • u i + X • dt')
    (φ : ι → A) (φ' : A) :
    ∑ i, φ i • u i + φ' • dt = ∑ i, (φ i + c i * φ') • u i + (X * φ') • dt' := by
  subst hdt
  simp only [smul_add, Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]
  rw [mul_comm φ' X, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

omit [Fintype ι] in
/-- **Lemma 11.59.4, part 3** (Volume 9 of the handbook). Let `A` be a local ring, the ring `R'` of the handbook. The old log vector is `φ_j = φ_(i_0) c_j` for `j` in `ι` and for the index `none` of `t`, with `c_(i_0) = 1`. The new log vector is `φ'_i = φ_i + e_i φ_(m+1)` and `φ'_(m+1) = X φ_(m+1)`, with `e_(i_0) ∈ m_(R')`. Then the components of `φ'` generate `φ_(i_0) R'`. In the handbook `e_i = x_i ∂_(x_i) h + a_i x^a t'`, which lies in `m_(R')` because `h ∈ (x)` and `a ≠ 0`. -/
theorem chart_span {A : Type*} [CommRing A] [IsLocalRing A] (φ0 X : A) (c : Option ι → A)
    (e : ι → A) {i0 : ι} (hc : c (some i0) = 1) (he : e i0 ∈ maximalIdeal A) :
    Ideal.span (Set.range fun j : Option ι => match j with
      | none => X * (φ0 * c none)
      | some i => φ0 * c (some i) + e i * (φ0 * c none)) = Ideal.span {φ0} := by
  set w : Option ι → A := fun j => match j with
    | none => X * c none
    | some i => c (some i) + e i * c none
  have hfun : (fun j : Option ι => match j with
      | none => X * (φ0 * c none)
      | some i => φ0 * c (some i) + e i * (φ0 * c none)) = fun j => φ0 * w j := by
    funext j
    cases j with
    | none => simp only [w]; ring
    | some i => simp only [w]; ring
  rw [hfun]
  refine span_range_mul_of_isUnit φ0 w (j := some i0) ?_
  simp only [w, hc]
  exact isUnit_add_of_mem_maximalIdeal isUnit_one (Ideal.mul_mem_right _ _ he)

end Chart

/-! ### Log-étale charts and unit radicands (Definition 11.59.5, Proposition 11.59.6) -/

section LogEtale

/-- **Definition 11.59.5, the algebraic part** (Volume 9 of the handbook). Let `T'` be a ring with elements `x'_1, …, x'_m` and a derivation `∂` (the derivation `∂_(t')` of the handbook). The family `x_1, …, x_m, t` of elements of `T'` is *log-étale for `∂`* if each `x_i` is a monomial `x'^(b_i)` times a unit, and `∂ t` is a unit. That `T'` is a good ring with the parameters `(x'; t')` and that `∂` is dual to `dx'`, `dt'` are not part of this structure. -/
structure IsLogEtaleUnit {R T' ι κ : Type*} [CommRing R] [CommRing T'] [Algebra R T']
    [Fintype ι] (δ : Derivation R T' T') (x' : ι → T') (x : κ → T') (t : T') : Prop where
  monomial : ∀ i, ∃ b : ι → ℕ, ∃ w : T', IsUnit w ∧ x i = w * ∏ j, x' j ^ b j
  isUnit_derivation : IsUnit (δ t)

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Proposition 11.59.6, the derivation step.** Let `δ` be a derivation with `δ x_j = 0` for each `j`. Then `δ` maps the ideal `(x, t'^2)` into the ideal `(x, t')`. -/
theorem derivation_mem_span (δ : Derivation R A A) (x : ι → A) (t' : A)
    (hx : ∀ j, δ (x j) = 0) {y : A} (hy : y ∈ Ideal.span (insert (t' ^ 2) (Set.range x))) :
    δ y ∈ Ideal.span (insert t' (Set.range x)) := by
  have hle : Ideal.span (insert (t' ^ 2) (Set.range x)) ≤ Ideal.span (insert t' (Set.range x)) := by
    rw [Ideal.span_le]
    rintro z (rfl | ⟨j, rfl⟩)
    · rw [pow_two]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨j, rfl⟩
    · have e : δ (t' ^ 2) = t' * (2 * δ t') := by
        rw [Derivation.leibniz_pow, show (2 : ℕ) - 1 = 1 from rfl, pow_one, nsmul_eq_mul,
          smul_eq_mul]
        push_cast
        ring
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · rw [hx j]
      exact Submodule.zero_mem _
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Ideal.add_mem _ hy hz
  | smul r z hz ih =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ (hle hz))

/-- **Proposition 11.59.6, `t ∉ (x', t'^2)`** (Volume 9 of the handbook). Let `A` be a local ring, the ring `T'` of the handbook, with `x'_j, t' ∈ m_A`, and let `δ = ∂_(t')` with `δ x'_j = 0`. If `δ t` is a unit, then `t ∉ (x', t'^2)`. -/
theorem not_mem_span_sq_of_isUnit [IsLocalRing A] (δ : Derivation R A A) (x : ι → A) (t' t : A)
    (hx : ∀ j, δ (x j) = 0) (hxm : ∀ j, x j ∈ maximalIdeal A) (ht'm : t' ∈ maximalIdeal A)
    (ht : IsUnit (δ t)) : t ∉ Ideal.span (insert (t' ^ 2) (Set.range x)) := by
  intro hmem
  have h1 := derivation_mem_span δ x t' hx hmem
  have hle : Ideal.span (insert t' (Set.range x)) ≤ maximalIdeal A := by
    rw [Ideal.span_le]
    rintro z (rfl | ⟨j, rfl⟩)
    · exact ht'm
    · exact hxm j
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (hle h1))) ht

/-- **Proposition 11.59.6, `(x', g)` generates the maximal ideal** (Volume 9 of the handbook). Let `A` be a local ring with `m_A = (x', t')`, let `t ∈ m_A \ (x', t'^2)`, and let `g - t ∈ (x')`. Then `m_A = (x', g)`. In the handbook `g = x^a u + t`, and `x^a u ∈ (x')` because each `x_i` is `x'^(b_i)` times a unit with `b_i ≠ 0`. -/
theorem span_insert_eq_maximalIdeal [IsLocalRing A] (x : ι → A) (t' t g : A)
    (hm : maximalIdeal A = Ideal.span (insert t' (Set.range x))) (ht : t ∈ maximalIdeal A)
    (htJ : t ∉ Ideal.span (insert (t' ^ 2) (Set.range x)))
    (hg : g - t ∈ Ideal.span (Set.range x)) :
    Ideal.span (insert g (Set.range x)) = maximalIdeal A := by
  have hxm : Ideal.span (Set.range x) ≤ maximalIdeal A := by
    rw [hm]
    exact Ideal.span_mono (Set.subset_insert _ _)
  rw [hm] at ht
  obtain ⟨c, z, hz, htc⟩ := Ideal.mem_span_insert.1 ht
  have hc : IsUnit c := by
    by_contra hc
    have hcm : c ∈ Ideal.span (insert t' (Set.range x)) := by
      rw [← hm]
      exact (mem_maximalIdeal _).2 (mem_nonunits_iff.2 hc)
    obtain ⟨b, z', hz', hcb⟩ := Ideal.mem_span_insert.1 hcm
    apply htJ
    rw [htc, hcb]
    have e : (b * t' + z') * t' + z = b * t' ^ 2 + (z' * t' + z) := by ring
    rw [e, Ideal.mem_span_insert]
    exact ⟨b, z' * t' + z, Ideal.add_mem _ (Ideal.mul_mem_right _ _ hz') hz, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro y (rfl | ⟨j, rfl⟩)
    · have e : y = t + (y - t) := by ring
      rw [e]
      refine Ideal.add_mem _ ?_ (hxm hg)
      rw [hm, htc]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.span_mono (Set.subset_insert _ _) hz)
    · exact hxm (Ideal.subset_span ⟨j, rfl⟩)
  · rw [hm, Ideal.span_le]
    have hsub : Ideal.span (Set.range x) ≤ Ideal.span (insert g (Set.range x)) :=
      Ideal.span_mono (Set.subset_insert _ _)
    rintro y (rfl | ⟨j, rfl⟩)
    · obtain ⟨c', hc'⟩ := hc.exists_left_inv
      have e : y = c' * (g - (g - t) - z) := by
        rw [htc]
        linear_combination (-y) * hc'
      rw [SetLike.mem_coe, e]
      refine Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (Ideal.sub_mem _ ?_ (hsub hg)) (hsub hz))
      exact Ideal.subset_span (Set.mem_insert _ _)
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)

/-- **Proposition 11.59.6, the last step** (Volume 9 of the handbook). Let `v` be a discrete valuation of a field `K` with `v(g) = 1` and `v(q) = 0`. Then for `n ≥ 2` no `z ∈ K` has `z^n q = g`. In the handbook `K = L(T')`, `v = v_q` for the prime `q = g T'^h`, `q = x^a u`, and `z` is the root of `Z^n = g / (x^a u)`. That `T'^h` is regular, that `q` is a prime of height one, and that `v_q(x^a u) = 0` are not proved here: they are the hypotheses on `v`. -/
theorem pow_mul_ne_of_val {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ)) {g q : K}
    (hg : v g = 1) (hq : v q = 0) {n : ℕ} (hn : 2 ≤ n) (z : K) : z ^ n * q ≠ g := by
  intro h
  by_cases hz0 : z = 0
  · rw [hz0, zero_pow (by omega), zero_mul] at h
    rw [← h, AddValuation.map_zero] at hg
    exact absurd hg (by simp)
  have h1 := congrArg v h
  rw [AddValuation.map_mul, AddValuation.map_pow, hq, hg, add_zero] at h1
  obtain ⟨m, hz⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff v).not.2 hz0)
  · rw [← hz] at h1
    have h2 : ((n : ℤ) * m : ℤ) = 1 := by
      have h3 : n • ((m : ℤ) : WithTop ℤ) = ((n • m : ℤ) : WithTop ℤ) := by
        rw [WithTop.coe_nsmul]
      rw [h3] at h1
      have h4 : (n • m : ℤ) = 1 := by exact_mod_cast h1
      rwa [nsmul_eq_mul] at h4
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h2 with h6 | h6 <;> omega

end LogEtale

/-! ### A unit radicand (Example 11.59.7) -/

section Example

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M]
  [Module R M] (D : Derivation R K M)

/-- **Example 11.59.7, part 1, the log vector** (Volume 9 of the handbook). If `θ^2 = x_1` with `θ ≠ 0`, then `dx_1 / x_1 = 2 dθ / θ`. So the component `φ_1` of the log vector becomes `2 φ_1`. -/
theorem logForm_sq {θ : K} (hθ : θ ≠ 0) : logForm D (θ ^ 2) = (2 : K) • logForm D θ := by
  rw [pow_two, logForm_mul D hθ hθ, two_smul]

/-- **Example 11.59.7, part 3, the form `dt`** (Volume 9 of the handbook). In the chart `R'` of Lemma 11.59.4 over `R'''` with `h = 0` and `x^a = θ^2 = x_1`, so that `t = x_1 t'`, we have `dt = (2 x_1 t') dθ / θ + x_1 dt'`. So `φ_D(t) = (2 x_1 t', 0, …, 0, x_1)` on `R'`. -/
theorem example_logVector {θ t t' : K} (hθ : θ ≠ 0) (ht : t = θ ^ 2 * t') :
    D t = (2 * θ ^ 2 * t') • logForm D θ + θ ^ 2 • D t' := by
  rw [ht, Derivation.leibniz, ← smul_logForm D (pow_ne_zero 2 hθ), logForm_sq D hθ, smul_smul,
    smul_smul, add_comm]
  congr 2
  ring

/-- **Example 11.59.7, part 3, the ideal** (Volume 9 of the handbook). The components `2 x_1 t'` and `x_1` generate the ideal `x_1 S`: `J_(D_S)(t) = x_1 S`. -/
theorem example_span {A : Type*} [CommRing A] (x₁ t' : A) :
    Ideal.span {2 * x₁ * t', x₁} = Ideal.span {x₁} := by
  have h := span_pair_mul_of_isUnit x₁ (2 * t') 1 isUnit_one
  rw [mul_one] at h
  rw [show 2 * x₁ * t' = x₁ * (2 * t') by ring]
  exact h

/-- **Example 11.59.7, the root `ρ`** (Volume 9 of the handbook). If `y^2 = x_1 + t` and `θ^2 = x_1 ≠ 0`, then `ρ = y / θ` has `ρ^2 = 1 + t / x_1`. So `ρ` is the root with the residue `1` of `Z^2 = (x_1 + t) / x_1`, the root `z` of Proposition 11.59.6 for `x^a = θ^2`, `u = 1`, `g = x_1 + t` and `n = 2`. -/
theorem example_root_sq {x₁ t y θ : K} (hy : y ^ 2 = x₁ + t) (hθ : θ ^ 2 = x₁) (hx : x₁ ≠ 0) :
    (y / θ) ^ 2 = 1 + t / x₁ := by
  rw [div_pow, hy, hθ]
  field_simp

end Example

end T7HenselianDescent

end Singularity
