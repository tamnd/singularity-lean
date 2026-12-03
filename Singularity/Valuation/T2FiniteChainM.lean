/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Transfer
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1MonomialChart
import Singularity.Algebra.MvPolynomialOrigin

/-!
# The finite chain gives the property M (hypothesis B13 of Target T2)

This file is a step to Target T2 of the milestone HR2 (issue #580). It proves the hypothesis `Singularity.T2Assembly.FiniteChainM` (field `finiteChainM` of `Singularity.T2Assembly.T2Hypotheses`, item B13) in each prime characteristic. In characteristic 0 it proves the hypothesis from one named input, fact (M1) of Section 3.55 in characteristic 0. This is Volume 9, Proposition 5.9.2 and Lemma 5.9.3 of the handbook, with part 1 of Corollary 5.9.4, in the form of Theorem 5.14.3. Let the values of `x_1, ..., x_r` be a basis of the value group, let `w, x_1, ..., x_r` be algebraically independent over `k`, and let `w` have a support over the union base. Then the field `E = k(w, x)` has the property M for the restriction of `V`.

## The proof

Write `v` for the valuation, `x^a` for a Laurent monomial, and `b_n = Σ_{i < n} c_i x^{e_i}` for the partial sums of the support. The value of `x^{e_n}` is `a_n`, and `v(w - b_n) = v(x^{e_n})`.

1. **The roots are far from `w`** (Theorem 5.14.3, Step 1 of the proof of Proposition 5.9.2). Fact (M1) says that `k(x)^h` is algebraically maximal. The support has no limit in `k(x)^h` (`IsSupport.lt_dist`). So each root `ρ` of a nonzero polynomial over `k[x]` has `n` with `v(x^{e_n}) < v(w - ρ)` (`exists_lt_of_mem_roots`).
2. **The Taylor expansion** (Theorem 5.14.3, Steps 3 and 4). Let `P ≠ 0` be a polynomial in `(w, x)`, and put `T_n = (w - b_n) / x^{e_n}`. For a large `n`, the expansion of `P(b_n + x^{e_n} T)` has a dominant constant term, because each root is far from `w` (`isDominant_comp`). So `P(w, x)` is a monomial `x^α` times an element of value 1, and this element is a polynomial in `T_n` and in a finite set of monomials of value at most 1 (`exists_monomialForm`).
3. **The chart** (Theorem 5.14.3, Step 5). Let `Σ` be a finite set of nonzero elements of `E`. Each element of `Σ` is a quotient of two polynomials in `(w, x)`. The lattice lemma (Volume 5, Lemma 2.1.4) in the form `Singularity.MonomialChart.exists_chart_totallyOrdered` gives a basis `u = x^B` of the monomials that orders the exponents of `Σ` and contains the monomials of Step 2. The elements `T_n - c_n` and `u_1, ..., u_r` are algebraically independent over `k`, and they generate `E`. The localization `A` of `k[T_n - c_n, u]` at the origin is a state of `E` (`exists_isState_of_injective`). Each element of `Σ` is a unit of `A` times a monomial in `u`, and the chart orders `Σ` by divisibility.
4. **The property M from charts** (Lemma 5.9.3). This is `Singularity.T2Transfer.hasPropertyM_of_forall_finset`.

## Main results

* `Singularity.T2FiniteChainM.exists_isState_of_injective`: the chart at the origin of a polynomial ring.
* `Singularity.T2FiniteChainM.exists_monomialForm`: the monomial form of a polynomial in `w` (Theorem 5.14.3, the main step).
* `Singularity.T2FiniteChainM.exists_lt_of_mem_roots`: the roots are far from `w` (Theorem 5.14.3 with fact (M1)).
* `Singularity.T2FiniteChainM.hasPropertyM_of_isAlgebraicallyMaximalIn`: the property M for `k(w, x)` (Proposition 5.9.2 and Lemma 5.9.3).
* `Singularity.T2FiniteChainM.finiteChainM_of_monomialAlgebraicallyMaximal`: fact (M1) gives the hypothesis B13.
* `Singularity.T2FiniteChainM.finiteChainM_holds_of_prime`: the hypothesis B13 for a prime characteristic.
* `Singularity.T2FiniteChainM.finiteChainM_holds`: the hypothesis B13 for each characteristic, from fact (M1) in characteristic 0.

## Comparison with the handbook

Proposition 5.9.2 gets the transcendental type from [Kap42, Theorem 3] when `δ < ∞`. Theorem 5.14.3 gets it from Lemma 5.11.1. The proof here uses neither. It uses the algebraic maximality of `k(x)^h` directly, through `exists_lt_valuation_sub`. The proof makes one chart for a finite set, as in Theorem 5.14.3. The step from fact (M1) to the property M (`hasPropertyM_of_isAlgebraicallyMaximalIn`) does not use the rank or the residue field.

## What is not proved

* In characteristic 0 the proof needs fact (M1) of Section 3.55, the hypothesis `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal 0 r`. The project proves it only for a prime characteristic (`Singularity.monomialAlgebraicallyMaximal_holds`). In the handbook it is Volume 5, Corollary 4.5.6 and Theorem 4.5.24, and Lemma 5.11.1, part 3.
* The other hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Proposition 5.9.2, Lemma 5.9.3 and Corollary 5.9.4, part 1.
* The handbook, Volume 9, Section 5.14 (Theorem 5.14.3), and Section 3.55, fact (M1).
* The handbook, Volume 5, Corollary 4.5.6 and Theorem 4.5.24.
-/

open Polynomial IsLocalRing

namespace Singularity

open T1DescentAssembly T2Assembly

namespace T2FiniteChainM

/-! ### The chart of a polynomial ring at the origin -/

section State

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **The chart at the origin.** Let `y_1, ..., y_n` be algebraically independent over `k` with values less than 1, and let `F = k(y)`. Let `A` be the localization of `k[y]` at the center of `V`, and let `D = {y_1, ..., y_n}`. Then `(A, D)` is a state of `F` for `V`. Each product `u y^a` with a unit `u` of `A` and `a ∈ ℤ^n` is a monomial of `(A, D)`, the elements of `D` are the `y_i`, and the dimension of `A` is `n`. -/
theorem exists_isState_of_injective {σ : Type*} [Fintype σ] [Nonempty σ] (hk : ∀ c : k, algebraMap k F c ∈ V)
    {y : σ → F} (hinj : Function.Injective (MvPolynomial.aeval (R := k) y))
    (hy : ∀ i, V.valuation (y i) < 1) (htop : IntermediateField.adjoin k (Set.range y) = ⊤) :
    ∃ (A : Subalgebra k F) (D : Finset A), IsState V A D ∧
      (∀ z ∈ Algebra.adjoin k (Set.range y), z ∈ A) ∧
      (∀ (u : A), IsUnit u → ∀ n : σ → ℤ, IsMonomial A D ((u : F) * ∏ i, y i ^ n i)) ∧
      (∀ d : A, d ∈ D ↔ ∃ i, (d : F) = y i) ∧ ringKrullDim A = Fintype.card σ := by
  classical
  set φ : MvPolynomial σ k →+* F := (MvPolynomial.aeval (R := k) y).toRingHom with hφ
  have hφinj : Function.Injective φ := hinj
  let Vk : Subalgebra k F := { V.toSubring.toSubsemiring with algebraMap_mem' := hk }
  have hφV : ∀ f, φ f ∈ V := by
    have hle : Algebra.adjoin k (Set.range y) ≤ Vk :=
      Algebra.adjoin_le fun z ⟨i, hi⟩ => hi ▸ (V.valuation_le_one_iff _).mp (hy i).le
    intro f
    refine hle ?_
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  have hφrange : φ.range = (Algebra.adjoin k (Set.range y)).toSubring := by
    ext z
    rw [RingHom.mem_range, Subalgebra.mem_toSubring, Algebra.adjoin_range_eq_range_aeval,
      AlgHom.mem_range]
    rfl
  -- The center of `V` on `k[y]` is the ideal of the origin.
  set Q : Ideal (MvPolynomial σ k) := (maximalIdeal V).comap (φ.codRestrict V hφV) with hQ
  have hmemQ : ∀ f, f ∈ Q ↔ V.valuation (φ f) < 1 := fun f =>
    V.valuation_lt_one_iff ⟨φ f, hφV f⟩
  have hQeq : Algebra.originIdeal σ k = Q := by
    refine (Algebra.originIdeal_isMaximal σ k).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Algebra.originIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, hmemQ]
    simpa [hφ] using hy i
  have hmem0 : ∀ f, f ∈ Algebra.originIdeal σ k ↔ V.valuation (φ f) < 1 := fun f => by
    rw [hQeq, hmemQ]
  -- The ring `A`.
  let A : Subalgebra k F :=
    { centerSubring V φ.range with
      algebraMap_mem' := fun c => le_centerSubring _
        ⟨MvPolynomial.C c, by simp [hφ]⟩ }
  have hmemA : ∀ z : F, z ∈ A ↔ z ∈ centerSubring V φ.range := fun z => Iff.rfl
  have hφA : ∀ f, φ f ∈ A := fun f => le_centerSubring _ ⟨f, rfl⟩
  have hrangeV : φ.range ≤ V.toSubring := by
    rintro z ⟨f, rfl⟩
    exact hφV f
  have hAV : ∀ z ∈ A, z ∈ V := fun z hz => centerSubring_le_toSubring hrangeV hz
  have hAinv : ∀ z ∈ A, V.valuation z = 1 → z⁻¹ ∈ A := fun z hz hz1 =>
    inv_mem_centerSubring hz hz1
  let j : MvPolynomial σ k →+* A := φ.codRestrict A hφA
  let _ : Algebra (MvPolynomial σ k) A := j.toAlgebra
  have hloc : IsLocalization (Algebra.originIdeal σ k).primeCompl A := by
    refine (isLocalization_iff _ A).mpr ⟨fun a => ?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
    · have ha1 : V.valuation (φ a) = 1 := by
        have h2 := a.2
        rw [Ideal.mem_primeCompl_iff, hmem0] at h2
        exact le_antisymm (V.valuation_le_one ⟨_, hφV a⟩) (not_lt.mp h2)
      have ha0 : φ a ≠ 0 := fun h0 => by
        rw [h0, map_zero] at ha1
        exact zero_ne_one ha1
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hAinv _ (hφA a) ha1⟩, Subtype.ext ?_⟩
      change φ a * (φ a)⁻¹ = 1
      exact mul_inv_cancel₀ ha0
    · obtain ⟨b, hb, c, hc, hc1, hz⟩ := mem_centerSubring.mp ((hmemA _).mp z.2)
      obtain ⟨b', rfl⟩ := RingHom.mem_range.mp hb
      obtain ⟨c', rfl⟩ := RingHom.mem_range.mp hc
      have hcq : c' ∈ (Algebra.originIdeal σ k).primeCompl := by
        rw [Ideal.mem_primeCompl_iff, hmem0, hc1]
        exact lt_irrefl _
      exact ⟨(b', ⟨c', hcq⟩), Subtype.ext hz⟩
    · have hab' : φ a = φ b := congrArg (fun t : A => (t : F)) hab
      rw [hφinj hab']
  let e : Algebra.OriginLocalRing σ k ≃ₐ[MvPolynomial σ k] A :=
    IsLocalization.algEquiv (Algebra.originIdeal σ k).primeCompl _ A
  have hreg : IsRegularLocalRing A :=
    have := Algebra.isRegularLocalRing_originLocalRing σ k
    IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  have he : ∀ f, e (algebraMap (MvPolynomial σ k) (Algebra.OriginLocalRing σ k) f) = j f :=
    fun f => e.commutes f
  -- The parameters `D = {y_1, ..., y_n}`.
  let ι : σ → A := fun i => j (MvPolynomial.X i)
  have hι : ∀ i, (ι i : F) = y i := fun i => by simp [ι, j, hφ]
  have hιinj : Function.Injective ι := fun i i' h => by
    have h2 : φ (MvPolynomial.X i) = φ (MvPolynomial.X i') := congrArg Subtype.val h
    exact MvPolynomial.X_injective (hφinj h2)
  have hpart : IsPartOfRegularSystemOfParameters (Finset.univ.image ι) := by
    have h0 : IsPartOfRegularSystemOfParameters (Finset.univ.image fun i : σ =>
        algebraMap (MvPolynomial σ k) (Algebra.OriginLocalRing σ k) (MvPolynomial.X i)) :=
      ⟨∅, Finset.disjoint_empty_right _, by
        rw [Finset.union_empty]
        exact Algebra.isRegularSystemOfParameters_X σ k⟩
    have h1 := h0.map e.toRingEquiv
    convert h1 using 1
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, he _⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (he _).symm⟩
  -- `A` is essentially of finite type over `k`.
  have hscalar : IsScalarTower k (MvPolynomial σ k) A :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
      change algebraMap k F c = φ (MvPolynomial.C c)
      simp [hφ])
  have hfin : Algebra.EssFiniteType k A := by
    have : Algebra.EssFiniteType (MvPolynomial σ k) A :=
      .of_isLocalization A (Algebra.originIdeal σ k).primeCompl
    exact Algebra.EssFiniteType.comp k (MvPolynomial σ k) A
  -- `F` is the fraction field of `A`.
  have hadjA : ∀ z ∈ Algebra.adjoin k (Set.range y), z ∈ A := fun z hz => by
    rw [← Subalgebra.mem_toSubring, ← hφrange] at hz
    exact le_centerSubring _ hz
  have hfrac : IsFractionRing A F := by
    refine IsFractionRing.of_field A F fun z => ?_
    have hz : z ∈ IntermediateField.adjoin k (Set.range y) := by
      rw [htop]
      exact IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨a, hadjA a ha⟩, ⟨b, hadjA b hb⟩, rfl⟩
  have hdom : ∀ a : A, ¬ IsUnit a → V.valuation (a : F) < 1 := by
    intro a ha
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr (hAV a a.2)) fun ha1 => ha ?_
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hAinv a a.2 ha1⟩, Subtype.ext ?_⟩
    have ha0 : (a : F) ≠ 0 := fun h0 => by
      rw [h0, map_zero] at ha1
      exact zero_ne_one ha1
    change (a : F) * (a : F)⁻¹ = 1
    exact mul_inv_cancel₀ ha0
  have hdim : ringKrullDim A = Fintype.card σ := by
    rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv, Algebra.ringKrullDim_originLocalRing]
  refine ⟨A, Finset.univ.image ι, ⟨hreg, hfin, hfrac, fun a => hAV a a.2, hdom, hpart⟩,
    hadjA, fun u hu n => ⟨u, hu, fun a => n (Function.invFun ι a), ?_⟩, fun d => ?_, hdim⟩
  swap
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi ▸ hι i⟩, fun ⟨i, hi⟩ => ⟨i, Subtype.ext ((hι i).trans hi.symm)⟩⟩
  rw [Finset.prod_image fun i _ i' _ h => hιinj h]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  rw [hι]
  dsimp only
  rw [Function.leftInverse_invFun hιinj i]

end State

/-! ### Polynomials with a dominant constant term -/

section Dominant

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation Ω Γ₀)

/-- The constant term of `f` dominates: it is not `0`, and each other coefficient has a smaller value. -/
def IsDominant (f : Polynomial Ω) : Prop :=
  f.coeff 0 ≠ 0 ∧ ∀ i, i ≠ 0 → v (f.coeff i) < v (f.coeff 0)

variable {v}

theorem IsDominant.le {f : Polynomial Ω} (hf : IsDominant v f) (i : ℕ) : v (f.coeff i) ≤ v (f.coeff 0) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact le_rfl
  · exact (hf.2 i hi).le

/-- A product of polynomials with a dominant constant term has a dominant constant term. -/
theorem IsDominant.mul {f g : Polynomial Ω} (hf : IsDominant v f) (hg : IsDominant v g) :
    IsDominant v (f * g) := by
  have hf0 : v (f.coeff 0) ≠ 0 := (Valuation.ne_zero_iff v).mpr hf.1
  have hg0 : v (g.coeff 0) ≠ 0 := (Valuation.ne_zero_iff v).mpr hg.1
  refine ⟨by rw [mul_coeff_zero]; exact mul_ne_zero hf.1 hg.1, fun i hi => ?_⟩
  rw [mul_coeff_zero, coeff_mul, map_mul]
  refine Valuation.map_sum_lt v (mul_ne_zero hf0 hg0) fun q hq => ?_
  rw [map_mul]
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rcases eq_or_ne q.1 0 with h1 | h1
  · have h2 : q.2 ≠ 0 := by omega
    rw [mul_comm (v (f.coeff 0))]
    rw [mul_comm (v (f.coeff q.1))]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hg.2 _ h2) (hf.le _) zero_le
      (zero_lt_iff.mpr hf0)
  · exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hf.2 _ h1) (hg.le _) zero_le
      (zero_lt_iff.mpr hg0)

theorem isDominant_C {a : Ω} (ha : a ≠ 0) : IsDominant v (C a) :=
  ⟨by rwa [coeff_C_zero], fun i hi => by
    rw [coeff_C_of_ne_zero hi, map_zero, coeff_C_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr ha)⟩

theorem isDominant_linear {m d : Ω} (h : v m < v d) : IsDominant v (C m * X + C d) := by
  have hd : d ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h
    exact not_lt_zero h
  have h0 : (C m * X + C d).coeff 0 = d := by simp
  refine ⟨by rw [h0]; exact hd, fun i hi => ?_⟩
  rw [h0]
  rcases eq_or_ne i 1 with rfl | hi1
  · simpa using h
  · have h2 : (C m * X + C d).coeff i = 0 := by simp [coeff_C_of_ne_zero hi, coeff_X, Ne.symm hi1]
    rw [h2, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hd)

/-- **The Taylor expansion at a good approximation** (Volume 9, Theorem 5.14.3 of the handbook, the dominance step). Let `Ω` be algebraically closed, let `P ≠ 0` be a polynomial over `Ω`, and let `v(m) < v(b - ρ)` for each root `ρ` of `P`. Then the constant term of `P(b + m T)` dominates the other coefficients. -/
theorem isDominant_comp [IsAlgClosed Ω] {P : Polynomial Ω} (hP : P ≠ 0) {b m : Ω}
    (h : ∀ ρ ∈ P.roots, v m < v (b - ρ)) : IsDominant v (P.comp (C b + C m * X)) := by
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [← hfac, mul_comp, C_comp, multiset_prod_comp, Multiset.map_map]
  refine (isDominant_C (leadingCoeff_ne_zero.mpr hP)).mul ?_
  refine Multiset.prod_induction _ _ (fun f g hf hg => hf.mul hg) (isDominant_C one_ne_zero) ?_
  intro f hf
  obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hf
  have heq : (X - C ρ).comp (C b + C m * X) = C m * X + C (b - ρ) := by
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  simp only [Function.comp_apply]
  rw [heq]
  exact isDominant_linear (h ρ hρ)

end Dominant

/-! ### The roots stay away from `w` -/

section Roots

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}

/-- **The roots are far from `w`** (Volume 9, Theorem 5.14.3 of the handbook, the root step). Let `B` be algebraically maximal in `Ω`, and let `S_n ∈ B` with `v(w - S_n) = d_n`, such that each `b ∈ B` has `n` with `d_n < v(w - b)`. Then each `ρ` algebraic over `B` also has `n` with `d_n < v(w - ρ)`. -/
theorem exists_lt_valuation_sub {B : IntermediateField k Ω}
    (hmax : IsAlgebraicallyMaximalIn B W.valuation) {w : Ω} {S : ℕ → Ω} {d : ℕ → W.ValueGroup}
    (hS : ∀ n, S n ∈ B) (hd : ∀ n, W.valuation (w - S n) = d n)
    (hlt : ∀ b ∈ B, ∃ n, d n < W.valuation (w - b)) {ρ : Ω} (hρ : IsAlgebraic B ρ) :
    ∃ n, d n < W.valuation (w - ρ) := by
  by_contra hno
  push Not at hno
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax hρ
  have h1 : ∀ n, W.valuation (ρ - algebraMap B Ω b) ≤ d n := fun n => by
    refine (hb ⟨S n, hS n⟩).trans ?_
    have h2 : ρ - algebraMap B Ω ⟨S n, hS n⟩ = (w - S n) - (w - ρ) := by
      change ρ - S n = _
      ring
    rw [h2]
    exact Valuation.map_sub_le _ (hd n).le (hno n)
  obtain ⟨n, hn'⟩ := hlt _ b.2
  have hn : d n < W.valuation (w - algebraMap B Ω b) := hn'
  have h3 : w - algebraMap B Ω b = (w - ρ) + (ρ - algebraMap B Ω b) := by ring
  rw [h3] at hn
  exact absurd (Valuation.map_add_le _ (hno n) (h1 n)) (not_le.mpr hn)

end Roots

/-! ### The Taylor expansion of a polynomial in `w` -/

section Taylor

/-- The polynomial `Σ_i P_i ν^{d - i} (β + μ X)^i`, with `d` the degree of `P`. If `β = ν b` and `μ = ν m`, then it is `ν^d P(b + m X)`. -/
noncomputable def taylorPoly {R : Type*} [CommRing R] (P : R[X]) (β μ ν : R) : R[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * C ν ^ (P.natDegree - i) * (C β + C μ * X) ^ i

theorem map_taylorPoly {R L : Type*} [CommRing R] [Field L] (f : R →+* L) (P : R[X]) {β μ ν : R}
    {b m : L} (hβ : f β = f ν * b) (hμ : f μ = f ν * m) :
    (taylorPoly P β μ ν).map f = C (f ν ^ P.natDegree) * (P.map f).comp (C b + C m * X) := by
  have hL : C (f β) + C (f μ) * X = C (f ν) * (C b + C m * X) := by
    rw [hβ, hμ, C_mul, C_mul]
    ring
  have hdeg : (P.map f).natDegree < P.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _)
  rw [taylorPoly, Polynomial.map_sum, comp, eval₂_eq_sum_range' C hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : C (f ν) ^ (P.natDegree - i) * C (f ν) ^ i = C (f ν ^ P.natDegree) := by
    rw [← pow_add, Nat.sub_add_cancel hi', C_pow]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C, map_X, coeff_map,
    hL, mul_pow]
  rw [← hpow]
  ring

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ}

/-- The value of a polynomial in `(w, x)` through the polynomial in one variable over `k[x]`. -/
theorem eval_map_optionEquivLeft (P : MvPolynomial (Option (Fin r)) k) (w : K) (x : Fin r → K) :
    ((MvPolynomial.optionEquivLeft k (Fin r) P).map (MvPolynomial.aeval x).toRingHom).eval w =
      MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p n hp =>
    cases n with
    | none =>
      simp only [map_mul, Polynomial.map_mul, eval_mul, hp, MvPolynomial.optionEquivLeft_X_none,
        Polynomial.map_X, eval_X, MvPolynomial.aeval_X, Option.elim_none]
    | some i =>
      simp only [map_mul, Polynomial.map_mul, eval_mul, hp, MvPolynomial.optionEquivLeft_X_some,
        Polynomial.map_C, eval_C, MvPolynomial.aeval_X, Option.elim_some]
      congr 1
      exact MvPolynomial.aeval_X x i

/-- A Laurent monomial times a large monomial is the value of a polynomial. -/
theorem exists_aeval_eq_mul {x : Fin r → K} (hx : ∀ i, x i ≠ 0) (a N : Fin r → ℤ)
    (hN : ∀ i, 0 ≤ a i + N i) :
    ∃ f : MvPolynomial (Fin r) k,
      MvPolynomial.aeval x f = laurentMonomial x a * laurentMonomial x N := by
  refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (a i + N i).toNat) 1, ?_⟩
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, ← laurentMonomial_add hx, laurentMonomial,
    Finsupp.prod_fintype _ _ fun i => pow_zero _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, ← Int.toNat_of_nonneg (hN i), zpow_natCast]
  simp

variable (k) in
/-- The partial sum `b_n = Σ_{i < n} c_i x^{e_i}` of the support. -/
noncomputable def partialSum (x : Fin r → K) (e : ℕ → Fin r → ℤ) (c : ℕ → k) (n : ℕ) : K :=
  ∑ i ∈ Finset.range n, algebraMap k K (c i) * laurentMonomial x (e i)

/-- The partial sums and the last monomial, times a large monomial, are values of polynomials. -/
theorem exists_clear {x : Fin r → K} (hx : ∀ i, x i ≠ 0) (e : ℕ → Fin r → ℤ) (c : ℕ → k)
    (n : ℕ) : ∃ (N : Fin r → ℤ) (β μ ν : MvPolynomial (Fin r) k),
      MvPolynomial.aeval x β = laurentMonomial x N * partialSum k x e c n ∧
      MvPolynomial.aeval x μ = laurentMonomial x N * laurentMonomial x (e n) ∧
      MvPolynomial.aeval x ν = laurentMonomial x N := by
  classical
  set N : Fin r → ℤ := fun i => ∑ j ∈ Finset.range (n + 1), |e j i| with hNdef
  have hN : ∀ j ∈ Finset.range (n + 1), ∀ i, 0 ≤ e j i + N i := fun j hj i => by
    have h1 : |e j i| ≤ N i :=
      Finset.single_le_sum (f := fun j => |e j i|) (fun _ _ => abs_nonneg _) hj
    have h2 := neg_abs_le (e j i)
    linarith
  have hN0 : ∀ i, 0 ≤ (0 : Fin r → ℤ) i + N i := fun i => by
    simpa using Finset.sum_nonneg fun j (_ : j ∈ Finset.range (n + 1)) => abs_nonneg (e j i)
  obtain ⟨ν, hν⟩ := exists_aeval_eq_mul (k := k) hx 0 N hN0
  have hj : ∀ j < n + 1, ∃ g : MvPolynomial (Fin r) k,
      MvPolynomial.aeval x g = laurentMonomial x (e j) * laurentMonomial x N :=
    fun j hj => exists_aeval_eq_mul hx (e j) N (hN j (Finset.mem_range.mpr hj))
  choose g hg using hj
  refine ⟨N, ∑ j ∈ (Finset.range n).attach, MvPolynomial.C (c j) *
    g j (Nat.lt_succ_of_lt (Finset.mem_range.mp j.2)), g n (Nat.lt_succ_self n), ν, ?_, ?_, ?_⟩
  · rw [map_sum, partialSum, Finset.mul_sum, ← Finset.sum_attach (Finset.range n)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, MvPolynomial.aeval_C, hg]
    ring
  · rw [hg, mul_comm]
  · rw [hν, laurentMonomial_zero, one_mul]

end Taylor

/-! ### The monomial form of a polynomial in `w` -/

section MonomialForm

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] {W : ValuationSubring Ω} {r : ℕ}

theorem laurentMonomial_nsmul (x : Fin r → K) (d : ℕ) (N : Fin r → ℤ) :
    laurentMonomial x (d • N) = laurentMonomial x N ^ d := by
  simp only [laurentMonomial, ← Finset.prod_pow, Pi.smul_apply, nsmul_eq_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_mul', zpow_natCast]

/-- **The monomial form of a polynomial in `w`** (Volume 9, Theorem 5.14.3 of the handbook, the main step). Let the values of `x_1, ..., x_r` be linearly independent over `ℤ`, and let `b_n = Σ_{i < n} c_i x^{e_i}` be the partial sums of a support of `w` with `v(w - b_n) = v(x^{e_n})`. Suppose that the roots of each nonzero polynomial over `k[x]` are far from `w`. Let `P ≠ 0` be a polynomial in `(w, x)`. Then for each large `n` there are an exponent `α` and a finite set `D` of exponents with `v(x^d) ≤ 1` such that `P(w, x) / x^α` has value 1 and lies in each subalgebra that contains `T_n = (w - b_n) / x^{e_n}` and the monomials `x^d`, `d ∈ D`. -/
theorem exists_monomialForm (hcomap : W.comap (algebraMap K Ω) = V) {x : Fin r → K}
    (hx : ∀ i, x i ≠ 0) (hind : ∀ a, V.valuation (laurentMonomial x a) = 1 → a = 0) {w : K}
    {e : ℕ → Fin r → ℤ} {c : ℕ → k} (hc : ∀ n, c n ≠ 0)
    (hanti : StrictAnti fun n => V.valuation (laurentMonomial x (e n)))
    (hsub : ∀ n, V.valuation (w - partialSum k x e c n) = V.valuation (laurentMonomial x (e n)))
    (hroot : ∀ f : K[X], f ≠ 0 → (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range x)) →
      ∀ ρ ∈ (f.map (algebraMap K Ω)).roots, ∃ n,
        W.valuation (algebraMap K Ω (laurentMonomial x (e n))) < W.valuation (algebraMap K Ω w - ρ))
    {P : MvPolynomial (Option (Fin r)) k} (hP : P ≠ 0) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∃ (α : Fin r → ℤ) (D : Finset (Fin r → ℤ)),
      (∀ d ∈ D, V.valuation (laurentMonomial x d) ≤ 1) ∧
      ∀ S : Subalgebra k K, (∀ d ∈ D, laurentMonomial x d ∈ S) →
        (w - partialSum k x e c n) / laurentMonomial x (e n) ∈ S →
        MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P / laurentMonomial x α ∈ S ∧
        V.valuation (MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P /
          laurentMonomial x α) = 1 := by
  classical
  set v := V.valuation with hv
  set P' := MvPolynomial.optionEquivLeft k (Fin r) P with hP'def
  set ψ : MvPolynomial (Fin r) k →+* K := (MvPolynomial.aeval (R := k) x).toRingHom with hψ
  have hψinj : Function.Injective ψ := MonomialChart.injective_aeval (V := V) hx hind
  have hP' : P' ≠ 0 := fun h =>
    hP ((MvPolynomial.optionEquivLeft k (Fin r)).injective (h.trans (map_zero _).symm))
  set PK := P'.map ψ with hPKdef
  have hPK : PK ≠ 0 := (Polynomial.map_ne_zero_iff hψinj).mpr hP'
  have hPKw : PK.eval w = MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P :=
    eval_map_optionEquivLeft P w x
  have hcoef : ∀ i, PK.coeff i ∈ Algebra.adjoin k (Set.range x) := fun i => by
    rw [coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  set Phat := PK.map (algebraMap K Ω) with hPhatdef
  have hPhat : Phat ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).mpr hPK
  choose nρ hnρ using hroot PK hPK hcoef
  set n₀ := Phat.roots.toFinset.attach.sup fun ρ => nρ ρ.1 (Multiset.mem_toFinset.mp ρ.2)
  refine ⟨n₀, fun n hn => ?_⟩
  have hWle : ∀ a b : K, v a ≤ v b ↔
      W.valuation (algebraMap K Ω a) ≤ W.valuation (algebraMap K Ω b) :=
    valuation_le_iff_of_comap_eq hcomap
  have hWlt : ∀ a b : K, v a < v b ↔
      W.valuation (algebraMap K Ω a) < W.valuation (algebraMap K Ω b) :=
    valuation_lt_iff_of_comap_eq hcomap
  have hWeq : ∀ a b : K, v a = v b ↔
      W.valuation (algebraMap K Ω a) = W.valuation (algebraMap K Ω b) :=
    valuation_eq_iff_of_comap_eq hcomap
  set b := partialSum k x e c n with hbdef
  set m := laurentMonomial x (e n) with hmdef
  -- The roots are far from `b_n`.
  have hrootn : ∀ ρ ∈ Phat.roots,
      W.valuation (algebraMap K Ω m) < W.valuation (algebraMap K Ω b - ρ) := by
    intro ρ hρ
    have h1 := hnρ ρ hρ
    have hle : nρ ρ hρ ≤ n := le_trans (Finset.le_sup (f := fun ρ : Phat.roots.toFinset =>
      nρ ρ.1 (Multiset.mem_toFinset.mp ρ.2))
        (Finset.mem_attach _ ⟨ρ, Multiset.mem_toFinset.mpr hρ⟩)) hn
    have h2 : W.valuation (algebraMap K Ω m) ≤
        W.valuation (algebraMap K Ω (laurentMonomial x (e (nρ ρ hρ)))) :=
      (hWle _ _).mp (hanti.antitone hle)
    have h3 : W.valuation (algebraMap K Ω w - algebraMap K Ω b) = W.valuation (algebraMap K Ω m) := by
      rw [← map_sub]
      exact (hWeq _ _).mp (hsub n)
    have h4 : algebraMap K Ω b - ρ = (algebraMap K Ω w - ρ) - (algebraMap K Ω w - algebraMap K Ω b) := by
      ring
    rw [h4, Valuation.map_sub_eq_of_lt_left _ (h3.trans_lt (h2.trans_lt h1))]
    exact h2.trans_lt h1
  -- Clear the denominators.
  obtain ⟨N, β, μ, ν, hβ, hμ, hν⟩ := exists_clear (k := k) hx e c n
  set xN := laurentMonomial x N with hxNdef
  have hm0 : m ≠ 0 := laurentMonomial_ne_zero hx _
  have hxN0 : xN ≠ 0 := laurentMonomial_ne_zero hx _
  set G := taylorPoly P' β μ ν with hGdef
  set d := P'.natDegree with hddef
  set M := G.natDegree with hMdef
  have hψβ : ψ β = ψ ν * b := by
    change MvPolynomial.aeval x β = MvPolynomial.aeval x ν * b
    rw [hβ, hν]
  have hψμ : ψ μ = ψ ν * m := by
    change MvPolynomial.aeval x μ = MvPolynomial.aeval x ν * m
    rw [hμ, hν]
  have hψν : ψ ν = xN := hν
  set ψ' : MvPolynomial (Fin r) k →+* Ω := (algebraMap K Ω).comp ψ with hψ'
  have hGΩ : G.map ψ' = C (ψ' ν ^ d) *
      Phat.comp (C (algebraMap K Ω b) + C (algebraMap K Ω m) * X) := by
    rw [hPhatdef, hPKdef, Polynomial.map_map]
    exact map_taylorPoly ψ' P' (by simp [hψ', hψβ]) (by simp [hψ', hψμ])
  have hGK : G.map ψ = C (ψ ν ^ d) * PK.comp (C b + C m * X) := map_taylorPoly ψ P' hψβ hψμ
  have hdom := isDominant_comp (v := W.valuation) hPhat hrootn
  -- The expansion `x^{N d} P(w, x) = Σ_j g_j(x) T^j`.
  set T := (w - b) / m with hTdef
  have hwT : b + m * T = w := by
    rw [hTdef, mul_div_cancel₀ _ hm0]
    ring
  have hsumK : xN ^ d * MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P =
      ∑ j ∈ Finset.range (M + 1), ψ (G.coeff j) * T ^ j := by
    have h1 := congrArg (Polynomial.eval T) hGK
    rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self M))] at h1
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X, coeff_map] at h1
    rw [hwT, hPKw, hψν] at h1
    exact h1.symm
  -- The dominance in `K`.
  have hcoefΩ : ∀ j, algebraMap K Ω (ψ (G.coeff j)) =
      ψ' ν ^ d * (Phat.comp (C (algebraMap K Ω b) + C (algebraMap K Ω m) * X)).coeff j := by
    intro j
    have h1 := congrArg (fun f => f.coeff j) hGΩ
    simp only [coeff_map, coeff_C_mul] at h1
    exact h1
  have hν0 : ψ' ν ^ d ≠ 0 := pow_ne_zero _ (by
    rw [hψ', RingHom.comp_apply, hψν]
    exact (_root_.map_ne_zero _).mpr hxN0)
  have hW0 : W.valuation (ψ' ν ^ d) ≠ 0 := (Valuation.ne_zero_iff _).mpr hν0
  have hdomK0 : ψ (G.coeff 0) ≠ 0 := fun h0 => by
    have h1 := hcoefΩ 0
    rw [h0, map_zero] at h1
    exact hdom.1 ((mul_eq_zero.mp h1.symm).resolve_left hν0)
  have hdomK : ∀ j, j ≠ 0 → v (ψ (G.coeff j)) < v (ψ (G.coeff 0)) := fun j hj => by
    rw [hWlt, hcoefΩ, hcoefΩ, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hdom.2 j hj) (zero_lt_iff.mpr hW0)
  have hdomKle : ∀ j, v (ψ (G.coeff j)) ≤ v (ψ (G.coeff 0)) := fun j => by
    rcases eq_or_ne j 0 with rfl | hj
    · exact le_rfl
    · exact (hdomK j hj).le
  -- The leading terms of the coefficients.
  have hlead : ∀ j, ∃ (cj : k) (αj : Fin r → ℤ) (Dj : Finset (Fin r → ℤ)) (Fj : K),
      ψ (G.coeff j) = algebraMap k K cj * laurentMonomial x αj * (1 + Fj) ∧
      (∀ a ∈ Dj, v (laurentMonomial x a) < 1) ∧
      (∀ S : Subalgebra k K, (∀ a ∈ Dj, laurentMonomial x a ∈ S) → Fj ∈ S) ∧
      v Fj < 1 ∧ (ψ (G.coeff j) ≠ 0 → cj ≠ 0) := by
    intro j
    by_cases hj : G.coeff j = 0
    · refine ⟨0, 0, ∅, 0, by simp [hj], by simp, fun S _ => S.zero_mem, by simp, ?_⟩
      intro h
      exact absurd (by rw [hj, map_zero]) h
    · obtain ⟨cj, αj, Dj, Fj, hcj, h1, h2, h3, h4⟩ := MonomialValuation.exists_leadingTerm hx hind hj
      exact ⟨cj, αj, Dj, Fj, h1, h2, h3, h4, fun _ => hcj⟩
  choose cc αα DD FF hFeq hDD hFS hFv hcc using hlead
  have hvF : ∀ j, v (1 + FF j) = 1 := fun j => Valuation.map_one_add_of_lt v (hFv j)
  have hvg : ∀ j, cc j ≠ 0 → v (ψ (G.coeff j)) = v (laurentMonomial x (αα j)) := by
    intro j hj
    rw [hFeq, map_mul, map_mul, hvF, mul_one, MonomialValuation.valuation_algebraMap_eq_one hj,
      one_mul]
  have hc0 : cc 0 ≠ 0 := hcc 0 hdomK0
  have hx0pos : 0 < v (laurentMonomial x (αα 0)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (laurentMonomial_ne_zero hx _))
  have hvdiff : ∀ j, v (laurentMonomial x (αα j - αα 0)) =
      v (laurentMonomial x (αα j)) / v (laurentMonomial x (αα 0)) := fun j => by
    rw [laurentMonomial_sub hx, map_div₀]
  have hvle : ∀ j, cc j ≠ 0 → v (laurentMonomial x (αα j - αα 0)) ≤ 1 := fun j hj => by
    rw [hvdiff, div_le_one₀ hx0pos, ← hvg j hj, ← hvg 0 hc0]
    exact hdomKle j
  have hvlt : ∀ j, j ≠ 0 → cc j ≠ 0 → v (laurentMonomial x (αα j - αα 0)) < 1 := fun j hj0 hj => by
    rw [hvdiff, div_lt_one₀ hx0pos, ← hvg j hj, ← hvg 0 hc0]
    exact hdomK j hj0
  -- The exponents.
  refine ⟨αα 0 - d • N, (Finset.range (M + 1)).biUnion DD ∪
    ((Finset.range (M + 1)).image fun j => αα j - αα 0).filter
      fun a => v (laurentMonomial x a) ≤ 1, ?_, fun S hS hT => ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp ha
      exact (hDD j a hj).le
    · exact (Finset.mem_filter.mp ha).2
  have hxα : laurentMonomial x (αα 0 - d • N) = laurentMonomial x (αα 0) / xN ^ d := by
    rw [laurentMonomial_sub hx, laurentMonomial_nsmul]
  have hexpr : MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P /
      laurentMonomial x (αα 0 - d • N) = ∑ j ∈ Finset.range (M + 1),
        algebraMap k K (cc j) * laurentMonomial x (αα j - αα 0) * (1 + FF j) * T ^ j := by
    have hx0 := laurentMonomial_ne_zero hx (αα 0)
    rw [hxα, div_div_eq_mul_div, mul_comm _ (xN ^ d), hsumK, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hFeq j, laurentMonomial_sub hx]
    field_simp
  -- The value of `T` is 1.
  have hT1 : v T = 1 := by
    have hb1 : partialSum k x e c (n + 1) = b + algebraMap k K (c n) * m := Finset.sum_range_succ _ _
    have hTc : T - algebraMap k K (c n) = (w - partialSum k x e c (n + 1)) / m := by
      rw [hb1, hTdef]
      field_simp
      ring
    have hlt : v (T - algebraMap k K (c n)) < 1 := by
      rw [hTc, map_div₀, hsub (n + 1), div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hm0))]
      exact hanti (Nat.lt_succ_self n)
    have hc1 : v (algebraMap k K (c n)) = 1 := MonomialValuation.valuation_algebraMap_eq_one (hc n)
    have h2 : T = (T - algebraMap k K (c n)) + algebraMap k K (c n) := by ring
    rw [h2, Valuation.map_add_eq_of_lt_right _ (by rw [hc1]; exact hlt), hc1]
  have hterm : ∀ j ∈ Finset.range (M + 1),
      algebraMap k K (cc j) * laurentMonomial x (αα j - αα 0) * (1 + FF j) * T ^ j ∈ S := by
    intro j hj
    by_cases hcj : cc j = 0
    · simp [hcj]
    have h1 : laurentMonomial x (αα j - αα 0) ∈ S := hS _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, hj, rfl⟩, hvle j hcj⟩))
    have h2 : FF j ∈ S := hFS j S fun a ha =>
      hS a (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩))
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.algebraMap_mem _) h1)
      (S.add_mem S.one_mem h2)) (S.pow_mem hT _)
  refine ⟨hexpr ▸ S.sum_mem hterm, ?_⟩
  rw [hexpr, Finset.sum_range_succ']
  have hf0 : v (algebraMap k K (cc 0) * laurentMonomial x (αα 0 - αα 0) * (1 + FF 0) * T ^ 0) = 1 := by
    rw [sub_self, laurentMonomial_zero, pow_zero, mul_one, mul_one, map_mul, hvF, mul_one,
      MonomialValuation.valuation_algebraMap_eq_one hc0]
  have hrest : v (∑ j ∈ Finset.range M, algebraMap k K (cc (j + 1)) *
      laurentMonomial x (αα (j + 1) - αα 0) * (1 + FF (j + 1)) * T ^ (j + 1)) < 1 := by
    refine Valuation.map_sum_lt v one_ne_zero fun j _ => ?_
    by_cases hcj : cc (j + 1) = 0
    · simp [hcj]
    rw [map_mul, map_mul, map_mul, map_pow, hT1, one_pow, mul_one, hvF, mul_one,
      MonomialValuation.valuation_algebraMap_eq_one hcj, one_mul]
    exact hvlt (j + 1) (Nat.succ_ne_zero j) hcj
  rw [Valuation.map_add_eq_of_lt_right _ (by rw [hf0]; exact hrest), hf0]

end MonomialForm

/-! ### Membership in a field generated by monomials -/

section Membership

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {L : IntermediateField k F} {r : ℕ}

theorem laurentMonomial_mem {x : Fin r → F} (hx : ∀ i, x i ∈ L) (a : Fin r → ℤ) :
    laurentMonomial x a ∈ L := by
  rw [laurentMonomial]
  exact prod_mem fun i _ => zpow_mem (hx i) _

theorem partialSum_mem {x : Fin r → F} (hx : ∀ i, x i ∈ L) (e : ℕ → Fin r → ℤ) (c : ℕ → k)
    (n : ℕ) : partialSum k x e c n ∈ L :=
  sum_mem fun _ _ => mul_mem (L.algebraMap_mem _) (laurentMonomial_mem hx _)

theorem algebraMap_partialSum {K : Type*} [Field K] [Algebra k K] [Algebra K F]
    [IsScalarTower k K F] (x : Fin r → K) (e : ℕ → Fin r → ℤ) (c : ℕ → k) (n : ℕ) :
    algebraMap K F (partialSum k x e c n) =
      ∑ i ∈ Finset.range n, algebraMap k F (c i) * algebraMap K F (laurentMonomial x (e i)) := by
  simp only [partialSum, map_sum, map_mul, ← IsScalarTower.algebraMap_apply]

/-- Each element of `k(w, x)` is a quotient of two nonzero polynomials in `(w, x)`. -/
theorem exists_eq_div {w : F} {x : Fin r → F} {s : F}
    (hs : s ∈ IntermediateField.adjoin k (insert w (Set.range x))) (hs0 : s ≠ 0) :
    ∃ P Q : MvPolynomial (Option (Fin r)) k,
      MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P ≠ 0 ∧
      MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) Q ≠ 0 ∧
      s = MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) P /
        MvPolynomial.aeval (fun o : Option (Fin r) => o.elim w x) Q := by
  rw [← Option.range_elim, IntermediateField.mem_adjoin_iff_div] at hs
  obtain ⟨a, ha, b, hb, rfl⟩ := hs
  rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).mp ha
  obtain ⟨Q, rfl⟩ := (AlgHom.mem_range _).mp hb
  exact ⟨P, Q, fun h => hs0 (by rw [h, zero_div]), fun h => hs0 (by rw [h, div_zero]), rfl⟩

/-- Let `z_1, ..., z_n` be algebraically independent over `k`, and let `y_1, ..., y_n` generate `F` over `k`. Then `y_1, ..., y_n` are algebraically independent over `k`. -/
theorem injective_aeval_of_adjoin_eq_top {σ : Type*} [Finite σ] {z y : σ → F}
    (hz : AlgebraicIndependent k z) (htop : IntermediateField.adjoin k (Set.range y) = ⊤) :
    Function.Injective (MvPolynomial.aeval (R := k) y) := by
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) F := by
    refine ⟨fun t => ?_⟩
    have ht : t ∈ IntermediateField.adjoin k (Set.range y) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp ht
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [div_zero]
      exact isAlgebraic_zero
    · set b' : Algebra.adjoin k (Set.range y) := ⟨b, hb⟩
      set a' : Algebra.adjoin k (Set.range y) := ⟨a, ha⟩
      have hb' : b' ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
      refine ⟨C b' * X - C a', fun h0 => hb' ?_, ?_⟩
      · have h1 : (C b' * X - C a').coeff 1 = 0 := by
          rw [h0, coeff_zero]
        rwa [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right one_ne_zero,
          sub_zero] at h1
      · rw [map_sub, map_mul, aeval_C, aeval_C, aeval_X]
        change b * (a / b) - a = 0
        rw [mul_div_cancel₀ _ hb0, sub_self]
  exact algebraicIndependent_iff_injective_aeval.mp
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k y
      hz.lift_cardinalMk_le_trdeg).1

end Membership

/-! ### The value group and the monomial map -/

section ValueGroup

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} {W : ValuationSubring Ω} {p r : ℕ}
  {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}

/-- The value `u` of a Laurent monomial `x^a` is the product `∏ g_i ^ a_i`. -/
theorem eq_prod_of_valuation_eq (hM : IsMonomialData p V g x) {u : V.ValueGroupˣ}
    {a : Fin r → ℤ} (hu : V.valuation (laurentMonomial x a) = u) :
    u = ∏ i, Additive.toMul (g i) ^ a i := by
  ext
  rw [← hu, Units.coe_prod, laurentMonomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, hM.valuation_eq, Units.val_zpow_eq_zpow_val]

/-- The monomial map sends the value of `x^a` to `x^a`. -/
theorem apply_eq_of_valuation_eq (hM : IsMonomialData p V g x) {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {u : V.ValueGroupˣ} {a : Fin r → ℤ}
    (hu : V.valuation (laurentMonomial x a) = u) :
    (φ u : Ω) = algebraMap K Ω (laurentMonomial x a) := by
  rw [eq_prod_of_valuation_eq hM hu, map_prod, Units.coe_prod, laurentMonomial, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, hφ.apply_eq, map_zpow₀]

/-- Each value of the support is the value of a Laurent monomial `x^{e_n}`, and the monomial map sends it to `x^{e_n}`. -/
theorem exists_exponents (hx : IsValueBasis V x) (hM : IsMonomialData p V g x)
    {φ : V.ValueGroupˣ →* Ωˣ} (hφ : IsMonomialMap k K V W g x φ) (a : ℕ → V.ValueGroupˣ) :
    ∃ e : ℕ → Fin r → ℤ, ∀ n, (φ (a n) : Ω) = algebraMap K Ω (laurentMonomial x (e n)) := by
  have h : ∀ n, ∃ e : Fin r → ℤ, (φ (a n) : Ω) = algebraMap K Ω (laurentMonomial x e) := by
    intro n
    obtain ⟨y, hy⟩ := V.valuation_surjective (a n : V.ValueGroup)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact (a n).ne_zero hy.symm
    obtain ⟨e, he⟩ := hx.value y hy0
    exact ⟨e, apply_eq_of_valuation_eq hM hφ (he.symm.trans hy)⟩
  choose e he using h
  exact ⟨e, he⟩

omit [Algebra k Ω] [IsScalarTower k K Ω] in
/-- In the setting of Target T2, a value basis of monomial data makes the value group finitely generated. So the setting of Target T2 is the setting of Target T1. -/
theorem isT1Setting_of [Algebra k V] (hS : IsT2Setting r k K Ω V W) (hx : IsValueBasis V x)
    (hM : IsMonomialData p V g x) : IsT1Setting r k K Ω V W := by
  have hsurj : Function.Surjective (Fintype.linearCombination ℤ g) := by
    intro u
    obtain ⟨y, hy⟩ := V.valuation_surjective ((Additive.toMul u : V.ValueGroupˣ) : V.ValueGroup)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact (Additive.toMul u).ne_zero hy.symm
    obtain ⟨a, ha⟩ := hx.value y hy0
    refine ⟨a, ?_⟩
    have h1 := eq_prod_of_valuation_eq hM (ha.symm.trans hy)
    apply Additive.toMul.injective
    rw [Fintype.linearCombination_apply, toMul_sum, h1]
    simp only [toMul_zsmul]
  have hfin : Module.Finite ℤ (Additive V.ValueGroupˣ) := Module.Finite.of_surjective _ hsurj
  exact ⟨⟨hS.data.isFunctionField, hS.data.trdeg, hS.data.ringKrullDim_eq,
    hS.data.residue_surjective, hfin, hS.data.rationalRank_eq⟩, hS.comap_eq⟩

/-- **The roots are far from `w`** (Volume 9, Theorem 5.14.3 of the handbook, with fact (M1) of Section 3.55). Let `k(x)^h` be algebraically maximal. Then the roots of each nonzero polynomial over `k[x]` are far from `w`: for each root `ρ` there is `n` with `v(x^{e_n}) < v(w - ρ)`, in multiplicative notation. -/
theorem exists_lt_of_mem_roots [IsAlgClosed Ω] {φ : V.ValueGroupˣ →* Ωˣ}
    (hφ : IsMonomialMap k K V W g x φ) {w : K} {a : ℕ → V.ValueGroupˣ} {c : ℕ → k}
    (hsup : IsSupport k W φ (algebraMap K Ω w) a c) {e : ℕ → Fin r → ℤ}
    (he : ∀ n, (φ (a n) : Ω) = algebraMap K Ω (laurentMonomial x (e n)))
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation
      ((IntermediateField.adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
      W.valuation)
    (f : K[X]) (hf : f ≠ 0) (hcoef : ∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range x))
    (ρ : Ω) (hρ : ρ ∈ (f.map (algebraMap K Ω)).roots) :
    ∃ n, W.valuation (algebraMap K Ω (laurentMonomial x (e n))) <
      W.valuation (algebraMap K Ω w - ρ) := by
  set F₀ := (IntermediateField.adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)
    with hF₀
  have hmemF : ∀ t ∈ IntermediateField.adjoin k (Set.range x),
      algebraMap K Ω t ∈ henselization W.valuation F₀ := fun t ht =>
    (isHenselizationIn_henselization W.valuation F₀).le (by
      rw [hF₀, IntermediateField.mem_map]
      exact ⟨t, ht, rfl⟩)
  have hBU : henselization W.valuation F₀ ≤ unionBase k W φ := by
    refine IsHenselizationIn.mono ?_ (isHenselizationIn_henselization W.valuation F₀)
      (isHenselizationIn_henselization W.valuation _)
    rw [hF₀, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin k (Set.range fun u => (φ u : Ω)) ⟨_, hφ.apply_eq i⟩
  have hS : ∀ n, algebraMap K Ω (partialSum k x e c n) ∈ henselization W.valuation F₀ :=
    fun n => hmemF _ (partialSum_mem
      (fun i => IntermediateField.subset_adjoin k (Set.range x) ⟨i, rfl⟩) e c n)
  have hd : ∀ n, W.valuation (algebraMap K Ω w - algebraMap K Ω (partialSum k x e c n)) =
      W.valuation (algebraMap K Ω (laurentMonomial x (e n))) := by
    intro n
    simp only [algebraMap_partialSum, ← he]
    exact hsup.valuation_sub n
  have hlt : ∀ b ∈ henselization W.valuation F₀, ∃ n,
      W.valuation (algebraMap K Ω (laurentMonomial x (e n))) <
        W.valuation (algebraMap K Ω w - b) := by
    intro b hb
    obtain ⟨n, hn⟩ := hsup.lt_dist b (hBU hb)
    refine ⟨n, ?_⟩
    rw [← he]
    exact hn
  have hlift : f.map (algebraMap K Ω) ∈ Polynomial.lifts
      (algebraMap (henselization W.valuation F₀) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    exact ⟨⟨_, hmemF _ (IntermediateField.algebra_adjoin_le_adjoin k _ (hcoef i))⟩, rfl⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts _).mp hlift
  have hρ' : IsAlgebraic (henselization W.valuation F₀) ρ := by
    refine ⟨q, fun hq0 => ?_, ?_⟩
    · rw [hq0, Polynomial.map_zero] at hq
      exact (Polynomial.map_ne_zero_iff (algebraMap K Ω).injective).mpr hf hq.symm
    · rw [aeval_def, eval₂_eq_eval_map, hq]
      exact (mem_roots'.mp hρ).2
  exact exists_lt_valuation_sub (S := fun n => algebraMap K Ω (partialSum k x e c n))
    (d := fun n => W.valuation (algebraMap K Ω (laurentMonomial x (e n)))) hmax hS hd hlt hρ'

end ValueGroup

/-! ### The property M for the field `k(w, x)` -/

section Main

variable {p r : ℕ} {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **The finite chain gives the property M** (Volume 9, Proposition 5.9.2, Lemma 5.9.3 and Theorem 5.14.3 of the handbook). Let the values of `x_1, ..., x_r` be a basis of the value group, let `w, x_1, ..., x_r` be algebraically independent over `k`, and let `(a_n, c_n)` be a support of `w` over the union base. Suppose that `k(x)^h` is algebraically maximal (fact (M1) of Section 3.55). Then the field `E = k(w, x)` has the property M for the restriction of `V`.

The proof. Each nonzero `s ∈ E` is a quotient of two polynomials in `(w, x)`. For a large `n`, each such polynomial is a monomial `x^α` times an element of value 1 of each subalgebra that contains `T_n = (w - b_n) / x^{e_n}` and a finite set of monomials of value at most 1 (`exists_monomialForm`). A chart `u = x^B` orders the exponents and contains these monomials. The ring `A` is the localization of `k[T_n - c_n, u]` at the origin. It is a state of `E`, each `s` is a unit of `A` times a monomial in `u`, and the chart orders the set by divisibility. -/
theorem hasPropertyM_of_isAlgebraicallyMaximalIn (hcomap : W.comap (algebraMap K Ω) = V)
    {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K} {φ : V.ValueGroupˣ →* Ωˣ} {w : K}
    {a : ℕ → V.ValueGroupˣ} {c : ℕ → k} (hx : IsValueBasis V x) (hM : IsMonomialData p V g x)
    (hφ : IsMonomialMap k K V W g x φ)
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x))
    (hsup : IsSupport k W φ (algebraMap K Ω w) a c)
    (hmax : IsAlgebraicallyMaximalIn (henselization W.valuation
      ((IntermediateField.adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
      W.valuation) :
    HasPropertyM k
      (V.comap (algebraMap (IntermediateField.adjoin k (insert w (Set.range x))) K)) := by
  classical
  -- The exponents of the support and the roots.
  obtain ⟨e, he⟩ := exists_exponents hx hM hφ a
  have hanti : StrictAnti fun n => V.valuation (laurentMonomial x (e n)) := fun m n hmn => by
    rw [valuation_lt_iff_of_comap_eq hcomap, ← he, ← he]
    exact hsup.strictAnti hmn
  have hsub : ∀ n, V.valuation (w - partialSum k x e c n) =
      V.valuation (laurentMonomial x (e n)) := fun n => by
    rw [valuation_eq_iff_of_comap_eq hcomap, map_sub]
    simp only [algebraMap_partialSum, ← he]
    exact hsup.valuation_sub n
  have hroot := exists_lt_of_mem_roots hφ hsup he hmax
  -- The field `E` and its generators.
  set E := IntermediateField.adjoin k (insert w (Set.range x)) with hE
  set VE := V.comap (algebraMap E K) with hVE
  set z : Option (Fin r) → K := fun o => o.elim w x with hz
  set wE : E := ⟨w, IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)⟩ with hwEdef
  set xE : Fin r → E := fun i =>
    ⟨x i, IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ with hxEdef
  set zE : Option (Fin r) → E := fun o => o.elim wE xE with hzEdef
  have hwE : algebraMap E K wE = w := rfl
  have hzE : (fun o => E.val (zE o)) = z := funext fun o => by cases o <;> rfl
  have haevalE : ∀ P : MvPolynomial (Option (Fin r)) k,
      algebraMap E K (MvPolynomial.aeval zE P) = MvPolynomial.aeval z P := fun P => by
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := zE) E.val) P
    rw [AlgHom.comp_apply, hzE] at h1
    exact h1
  have hcoeLM : ∀ d, algebraMap E K (laurentMonomial xE d) = laurentMonomial x d := fun d =>
    map_laurentMonomial (algebraMap E K) xE d
  have hcoePS : ∀ n, algebraMap E K (partialSum k xE e c n) = partialSum k x e c n := by
    intro n
    rw [algebraMap_partialSum, partialSum]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (hcoeLM (e i))
  have hxE0 : ∀ i, xE i ≠ 0 := fun i h => hx.ne_zero i (congrArg Subtype.val h)
  have hvE1 : ∀ t : E, VE.valuation t = 1 ↔ V.valuation (algebraMap E K t) = 1 := fun t =>
    valuation_comap_eq_one_iff V (algebraMap E K) t
  have hvElt : ∀ t : E, VE.valuation t < 1 ↔ V.valuation (algebraMap E K t) < 1 := fun t =>
    valuation_comap_lt_one_iff V (algebraMap E K) t
  have hvEle : ∀ t : E, VE.valuation t ≤ 1 ↔ V.valuation (algebraMap E K t) ≤ 1 := fun t => by
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, hVE,
      ValuationSubring.mem_comap]
  have hindE : ∀ d, VE.valuation (laurentMonomial xE d) = 1 → d = 0 := fun d h =>
    hx.independent d (by rwa [hvE1, hcoeLM] at h)
  have hkE : ∀ c : k, algebraMap k E c ∈ VE := fun c => by
    rw [hVE, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  have hzEind : AlgebraicIndependent k zE := by
    refine AlgebraicIndependent.of_comp E.val ?_
    convert hind using 1
    exact hzE
  -- Apply Lemma 5.9.3.
  refine T2Transfer.hasPropertyM_of_forall_finset fun S hS => ?_
  have h1 : ∀ s : E, ∃ P Q : MvPolynomial (Option (Fin r)) k, s ≠ 0 →
      MvPolynomial.aeval z P ≠ 0 ∧ MvPolynomial.aeval z Q ≠ 0 ∧
        algebraMap E K s = MvPolynomial.aeval z P / MvPolynomial.aeval z Q := by
    intro s
    by_cases hs0 : s = 0
    · exact ⟨0, 0, fun h => absurd hs0 h⟩
    · obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_eq_div s.2 fun h => hs0 (Subtype.ext h)
      exact ⟨P, Q, fun _ => ⟨hP, hQ, hPQ⟩⟩
  choose Pa Pb hPab using h1
  have h2 : ∀ P : MvPolynomial (Option (Fin r)) k, ∃ n₀ : ℕ, P ≠ 0 → ∀ n, n₀ ≤ n →
      ∃ (α : Fin r → ℤ) (D : Finset (Fin r → ℤ)),
        (∀ d ∈ D, V.valuation (laurentMonomial x d) ≤ 1) ∧
        ∀ R : Subalgebra k K, (∀ d ∈ D, laurentMonomial x d ∈ R) →
          (w - partialSum k x e c n) / laurentMonomial x (e n) ∈ R →
          MvPolynomial.aeval z P / laurentMonomial x α ∈ R ∧
            V.valuation (MvPolynomial.aeval z P / laurentMonomial x α) = 1 := by
    intro P
    by_cases hP : P = 0
    · exact ⟨0, fun h => absurd hP h⟩
    · obtain ⟨n₀, hn₀⟩ := exists_monomialForm hcomap hx.ne_zero hx.independent hsup.ne_zero
        hanti hsub hroot hP
      exact ⟨n₀, fun _ => hn₀⟩
  choose n₀ hn₀ using h2
  have hPne : ∀ s ∈ S, Pa s ≠ 0 ∧ Pb s ≠ 0 := fun s hs => by
    obtain ⟨hP, hQ, -⟩ := hPab s (hS s hs)
    exact ⟨fun h => hP (by rw [h, map_zero]), fun h => hQ (by rw [h, map_zero])⟩
  set n := S.sup fun s => max (n₀ (Pa s)) (n₀ (Pb s)) with hn
  have hle : ∀ s ∈ S, n₀ (Pa s) ≤ n ∧ n₀ (Pb s) ≤ n := fun s hs => by
    have h3 := Finset.le_sup (f := fun s => max (n₀ (Pa s)) (n₀ (Pb s))) hs
    exact ⟨(le_max_left _ _).trans h3, (le_max_right _ _).trans h3⟩
  have h3 : ∀ s : E, ∃ (αa αb : Fin r → ℤ) (Da Db : Finset (Fin r → ℤ)), s ∈ S →
      ((∀ d ∈ Da, V.valuation (laurentMonomial x d) ≤ 1) ∧
        ∀ R : Subalgebra k K, (∀ d ∈ Da, laurentMonomial x d ∈ R) →
          (w - partialSum k x e c n) / laurentMonomial x (e n) ∈ R →
          MvPolynomial.aeval z (Pa s) / laurentMonomial x αa ∈ R ∧
            V.valuation (MvPolynomial.aeval z (Pa s) / laurentMonomial x αa) = 1) ∧
      ((∀ d ∈ Db, V.valuation (laurentMonomial x d) ≤ 1) ∧
        ∀ R : Subalgebra k K, (∀ d ∈ Db, laurentMonomial x d ∈ R) →
          (w - partialSum k x e c n) / laurentMonomial x (e n) ∈ R →
          MvPolynomial.aeval z (Pb s) / laurentMonomial x αb ∈ R ∧
            V.valuation (MvPolynomial.aeval z (Pb s) / laurentMonomial x αb) = 1) := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨αa, Da, hDa⟩ := hn₀ (Pa s) (hPne s hs).1 n (hle s hs).1
      obtain ⟨αb, Db, hDb⟩ := hn₀ (Pb s) (hPne s hs).2 n (hle s hs).2
      exact ⟨αa, αb, Da, Db, fun _ => ⟨hDa, hDb⟩⟩
    · exact ⟨0, 0, ∅, ∅, fun h => absurd h hs⟩
  choose αa αb Da Db hab using h3
  -- The chart that orders the exponents.
  set γ : E → Fin r → ℤ := fun s => αa s - αb s with hγ
  set Dall : Finset (Fin r → ℤ) := S.biUnion (fun s => Da s ∪ Db s) ∪ S.image γ with hDall
  obtain ⟨B, C, -, hCB, hBv, hBmem, hord⟩ :=
    MonomialChart.exists_chart_totallyOrdered k hxE0 hindE Dall
  -- The generators `T_n - c_n` and `u = x^B` of the state.
  set TE : E := (wE - partialSum k xE e c n) / laurentMonomial xE (e n) with hTE
  have hm0 : laurentMonomial x (e n) ≠ 0 := laurentMonomial_ne_zero hx.ne_zero _
  have hm0E : laurentMonomial xE (e n) ≠ 0 := laurentMonomial_ne_zero hxE0 _
  have hcoeT : algebraMap E K TE = (w - partialSum k x e c n) / laurentMonomial x (e n) := by
    rw [hTE, map_div₀, map_sub, hcoePS, hcoeLM, hwE]
  have hTsub : V.valuation (algebraMap E K (TE - algebraMap k E (c n))) < 1 := by
    have hb1 : partialSum k x e c (n + 1) =
        partialSum k x e c n + algebraMap k K (c n) * laurentMonomial x (e n) :=
      Finset.sum_range_succ _ _
    have h4 : algebraMap E K (TE - algebraMap k E (c n)) =
        (w - partialSum k x e c (n + 1)) / laurentMonomial x (e n) := by
      rw [map_sub, hcoeT, ← IsScalarTower.algebraMap_apply, hb1]
      field_simp
      ring
    rw [h4, map_div₀, hsub (n + 1),
      div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hm0))]
    exact hanti (Nat.lt_succ_self n)
  set y : Option (Fin r) → E :=
    fun o => o.elim (TE - algebraMap k E (c n)) fun l => laurentMonomial xE (B l) with hydef
  have hylt : ∀ o, VE.valuation (y o) < 1 := by
    rintro (_ | l)
    · exact (hvElt _).mpr hTsub
    · exact hBv l
  -- The generators `T_n - c_n` and `u` generate `E`.
  set L := IntermediateField.adjoin k (Set.range y) with hL
  have hxL : ∀ i, xE i ∈ L := fun i => by
    rw [← MonomialChart.laurentMonomial_chart hxE0 hCB i]
    exact laurentMonomial_mem
      (fun l => IntermediateField.subset_adjoin k (Set.range y) ⟨some l, rfl⟩) _
  have hwL : wE ∈ L := by
    have h4 : wE = partialSum k xE e c n +
        laurentMonomial xE (e n) * (y none + algebraMap k E (c n)) := by
      change wE = _ + _ * (TE - algebraMap k E (c n) + algebraMap k E (c n))
      rw [sub_add_cancel, hTE, mul_div_cancel₀ _ hm0E]
      ring
    rw [h4]
    exact add_mem (partialSum_mem hxL e c n) (mul_mem (laurentMonomial_mem hxL _)
      (add_mem (IntermediateField.subset_adjoin k (Set.range y) ⟨none, rfl⟩) (L.algebraMap_mem _)))
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    rintro t -
    have h4 : IntermediateField.adjoin k (insert w (Set.range x)) ≤ L.map E.val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, IntermediateField.mem_map]
        exact ⟨wE, hwL, rfl⟩
      · rw [SetLike.mem_coe, IntermediateField.mem_map]
        exact ⟨xE i, hxL i, rfl⟩
    have h5 := h4 t.2
    rw [IntermediateField.mem_map] at h5
    obtain ⟨t', ht', heq⟩ := h5
    rwa [show t' = t from Subtype.ext heq] at ht'
  have hinj := injective_aeval_of_adjoin_eq_top hzEind htop
  -- The state.
  obtain ⟨A, D, hA, hadjA, hmonoA, -, -⟩ := exists_isState_of_injective (V := VE) hkE hinj hylt htop
  have hyA : ∀ o, y o ∈ A := fun o => hadjA _ (Algebra.subset_adjoin ⟨o, rfl⟩)
  have hTA : TE ∈ A := by
    have h4 : TE = y none + algebraMap k E (c n) := (sub_add_cancel _ _).symm
    rw [h4]
    exact add_mem (hyA none) (A.algebraMap_mem _)
  have hchartA : ∀ d, laurentMonomial xE d ∈ MonomialChart.chartAlgebra k xE B →
      laurentMonomial xE d ∈ A := fun d hd =>
    hadjA _ (Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨some l, rfl⟩) hd)
  have hmapmem : ∀ t : E, algebraMap E K t ∈ A.map E.val ↔ t ∈ A := fun t => by
    rw [Subalgebra.mem_map]
    constructor
    · rintro ⟨t', ht', heq⟩
      rwa [show t' = t from Subtype.ext heq] at ht'
    · exact fun ht => ⟨t, ht, rfl⟩
  -- Each polynomial is a monomial times a unit of `A`.
  have hunitq : ∀ (P : MvPolynomial (Option (Fin r)) k) (α : Fin r → ℤ)
      (D' : Finset (Fin r → ℤ)), D' ⊆ Dall →
      (∀ d ∈ D', V.valuation (laurentMonomial x d) ≤ 1) →
      (∀ R : Subalgebra k K, (∀ d ∈ D', laurentMonomial x d ∈ R) →
        (w - partialSum k x e c n) / laurentMonomial x (e n) ∈ R →
        MvPolynomial.aeval z P / laurentMonomial x α ∈ R ∧
          V.valuation (MvPolynomial.aeval z P / laurentMonomial x α) = 1) →
      MvPolynomial.aeval zE P / laurentMonomial xE α ∈ A ∧
        VE.valuation (MvPolynomial.aeval zE P / laurentMonomial xE α) = 1 := by
    intro P α D' hD' hDv hR
    have hcoeq : algebraMap E K (MvPolynomial.aeval zE P / laurentMonomial xE α) =
        MvPolynomial.aeval z P / laurentMonomial x α := by
      rw [map_div₀, haevalE, hcoeLM]
    have hR1 : ∀ d ∈ D', laurentMonomial x d ∈ A.map E.val := fun d hd => by
      rw [← hcoeLM, hmapmem]
      refine hchartA d (hBmem d (hD' hd) ((hvEle _).mpr ?_))
      rw [hcoeLM]
      exact hDv d hd
    have hR2 : (w - partialSum k x e c n) / laurentMonomial x (e n) ∈ A.map E.val := by
      rw [← hcoeT, hmapmem]
      exact hTA
    obtain ⟨h4, h5⟩ := hR (A.map E.val) hR1 hR2
    rw [← hcoeq] at h4 h5
    exact ⟨(hmapmem _).mp h4, (hvE1 _).mpr h5⟩
  set u : E → E := fun s => (MvPolynomial.aeval zE (Pa s) / laurentMonomial xE (αa s)) /
    (MvPolynomial.aeval zE (Pb s) / laurentMonomial xE (αb s)) with hudef
  have hus : ∀ s ∈ S, u s ∈ A ∧ VE.valuation (u s) = 1 ∧ s = u s * laurentMonomial xE (γ s) := by
    intro s hs
    obtain ⟨⟨hDa, hRa⟩, hDb, hRb⟩ := hab s hs
    have hsa : Da s ⊆ Dall := fun d hd => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_left _ hd⟩)
    have hsb : Db s ⊆ Dall := fun d hd => Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_union_right _ hd⟩)
    obtain ⟨ha1, ha2⟩ := hunitq (Pa s) (αa s) (Da s) hsa hDa hRa
    obtain ⟨hb1, hb2⟩ := hunitq (Pb s) (αb s) (Db s) hsb hDb hRb
    obtain ⟨hP, hQ, hPQ⟩ := hPab s (hS s hs)
    have hPE : MvPolynomial.aeval zE (Pa s) ≠ 0 := fun h => hP (by rw [← haevalE, h, map_zero])
    have hQE : MvPolynomial.aeval zE (Pb s) ≠ 0 := fun h => hQ (by rw [← haevalE, h, map_zero])
    have hsE : s = MvPolynomial.aeval zE (Pa s) / MvPolynomial.aeval zE (Pb s) :=
      (algebraMap E K).injective (by rw [map_div₀, haevalE, haevalE]; exact hPQ)
    have hxa := laurentMonomial_ne_zero hxE0 (αa s)
    have hxb := laurentMonomial_ne_zero hxE0 (αb s)
    refine ⟨?_, ?_, ?_⟩
    · change _ / _ ∈ A
      rw [div_eq_mul_inv]
      exact A.mul_mem ha1 (hA.inv_mem hb1 hb2)
    · change VE.valuation (_ / _) = 1
      rw [map_div₀, ha2, hb2, div_one]
    · change s = _ / _ * laurentMonomial xE (αa s - αb s)
      calc s = MvPolynomial.aeval zE (Pa s) / MvPolynomial.aeval zE (Pb s) := hsE
        _ = _ := by
          rw [laurentMonomial_sub hxE0]
          field_simp
  have hprod : ∀ δ : Fin r → ℤ,
      ∏ o, y o ^ (Option.elim o 0 fun l => Matrix.vecMul δ C l) = laurentMonomial xE δ := by
    intro δ
    rw [Fintype.prod_option]
    simp only [hydef, Option.elim_none, Option.elim_some, zpow_zero, one_mul]
    change laurentMonomial (fun l => laurentMonomial xE (B l)) (Matrix.vecMul δ C) = _
    rw [← laurentMonomial_vecMul hxE0, Matrix.vecMul_vecMul, hCB, Matrix.vecMul_one]
  refine ⟨A, D, hA, fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · obtain ⟨hu1, hu2, hu3⟩ := hus s hs
    have hunit : IsUnit (⟨u s, hu1⟩ : A) := hA.isUnit_of_valuation_eq_one hu2
    have h4 := hmonoA _ hunit fun o => Option.elim o 0 fun l => Matrix.vecMul (γ s) C l
    convert h4 using 1
    rw [hprod]
    exact hu3
  · obtain ⟨hu1, hu2, hu3⟩ := hus s hs
    obtain ⟨hu1', hu2', hu3'⟩ := hus s' hs'
    have hγD : ∀ t ∈ S, γ t ∈ Dall := fun t ht =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
    have hinv := hA.inv_mem hu1 hu2
    have hinv' := hA.inv_mem hu1' hu2'
    have hdiv : ∀ t t' : E, t = u t * laurentMonomial xE (γ t) →
        t' = u t' * laurentMonomial xE (γ t') →
        t' / t = u t' * (u t)⁻¹ * laurentMonomial xE (γ t' - γ t) := by
      intro t t' ht ht'
      rw [laurentMonomial_sub hxE0]
      calc t' / t = (u t' * laurentMonomial xE (γ t')) / (u t * laurentMonomial xE (γ t)) := by
            rw [← ht, ← ht']
        _ = _ := by ring
    rcases hord (γ s) (hγD s hs) (γ s') (hγD s' hs') with h | h
    · left
      change s' / s ∈ A
      rw [hdiv s s' hu3 hu3']
      exact A.mul_mem (A.mul_mem hu1' hinv) (hchartA _ h)
    · right
      change s / s' ∈ A
      rw [hdiv s' s hu3' hu3]
      exact A.mul_mem (A.mul_mem hu1 hinv') (hchartA _ h)

end Main

/-! ### The hypothesis B13 of Target T2 -/

section Hypothesis

universe u

/-- **The finite chain gives the property M from fact (M1)** (Volume 9, Proposition 5.9.2 and Corollary 5.9.4, part 1 of the handbook). The hypothesis `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal p r` gives the hypothesis `Singularity.T2Assembly.FiniteChainM p r`. -/
theorem finiteChainM_of_monomialAlgebraicallyMaximal {p r : ℕ}
    (h : T1CompleteCase.MonomialAlgebraicallyMaximal.{u} p r) : FiniteChainM.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ w a c hx hM hφ hind hsup
  exact hasPropertyM_of_isAlgebraicallyMaximalIn hS.comap_eq hx hM hφ hind hsup
    (h k K Ω V W (isT1Setting_of hS hx hM) x hx)

/-- **Hypothesis B13 of Target T2 for a prime characteristic** (Volume 9, Proposition 5.9.2 of the handbook). For a prime `p`, the hypothesis `Singularity.T2Assembly.FiniteChainM p r` holds. -/
theorem finiteChainM_holds_of_prime (p r : ℕ) [Fact p.Prime] : FiniteChainM.{u} p r :=
  finiteChainM_of_monomialAlgebraicallyMaximal (monomialAlgebraicallyMaximal_holds p r)

/-- **Hypothesis B13 of Target T2** (Volume 9, Proposition 5.9.2 of the handbook). The hypothesis `Singularity.T2Assembly.FiniteChainM p r` holds for each `p`. For `p = 0` the proof uses fact (M1) of Section 3.55 in characteristic 0, the hypothesis `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal 0 r`. -/
theorem finiteChainM_holds (p r : ℕ) (h0 : T1CompleteCase.MonomialAlgebraicallyMaximal.{u} 0 r) :
    FiniteChainM.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ w a c hx hM hφ hind hsup
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    exact finiteChainM_holds_of_prime p r k K Ω V W hS g x φ w a c hx hM hφ hind hsup
  · exact finiteChainM_of_monomialAlgebraicallyMaximal h0 k K Ω V W hS g x φ w a c hx hM hφ
      hind hsup

end Hypothesis

end T2FiniteChainM

end Singularity
