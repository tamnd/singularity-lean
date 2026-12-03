/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Singularity.Algebra.CohenRegular
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.CompleteUniversallyCatenary
import Singularity.Algebra.RegularIntegrallyClosed
import Singularity.Threefold.InseparableStep.Generator
import Singularity.Valuation.LocalUniformizationCurves

/-!
# Noether normalization of a complete local ring

This file proves the Noether normalization of a complete local ring in the equicharacteristic case ([Mat89, Theorem 29.4]). This is Volume 6, Theorem 2.2.4 of the handbook, and the file also proves Corollary 2.2.5. Both are used in Step 2 of the proof of Volume 6, Proposition 2.2.1.

Let `(A, m, κ)` be a Noetherian local ring that is complete and separated for the `m`-adic topology. Let `K` be a field with a `K`-algebra structure on `A` such that `K → κ` is surjective. For example, `K` is a coefficient field of `A`. Let `x_1, ..., x_n ∈ A` with `√(x_1, ..., x_n) = m`. The theorem of Cohen (Volume 1, Theorem 4.4.6 of the handbook, `Singularity.Algebra.exists_cohenMap`) gives a map of `K`-algebras `φ : K[[X_1, ..., X_n]] → A` with `φ (X_i) = x_i`. This file proves that `A` is a finite module over `K[[X_1, ..., X_n]]` by `φ`. If `n = dim A`, so that `x_1, ..., x_n` is a system of parameters, then `φ` is also injective.

The proof of finiteness has three steps.

1. Some power `m^N` is in the ideal `(x_1, ..., x_n)`, because `m` is finitely generated.
2. Let `y_1, ..., y_e` generate `m`. Each `a ∈ A` is congruent modulo `m^(N+1)` to `p (y)` for a polynomial `p` over `K` of total degree at most `N` (`Singularity.Algebra.exists_homogeneous_sub_mem_pow_succ`). The polynomials of total degree at most `N` form a finite dimensional `K`-vector space. So finitely many elements `t_1, ..., t_r` of `A` generate `A` modulo `(x_1, ..., x_n) A` over `K[[X]]`.
3. The complete Nakayama lemma ([Mat89, Theorem 8.4], `surjective_of_mkQ_comp_surjective` in Mathlib) shows that `t_1, ..., t_r` generate `A` over `K[[X]]`. It needs that `K[[X]]^r` is complete for the `(X)`-adic topology (this file proves it from the completeness of `K[[X]]`) and that `A` is separated for this topology (because `(X) A ⊆ m`).

For injectivity, let `f ≠ 0` be in the kernel of `φ`. Then `A` is finite over `K[[X]] / (f)`, so `dim A ≤ dim K[[X]] / (f) < dim K[[X]] ≤ n = dim A`, a contradiction.

The ring `S = K[[X_1, ..., X_d]]` is a regular local ring, so it is integrally closed (`Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing`). So the results of `Singularity.Threefold.InseparableStep.Generator` apply to the finite extension `S ⊆ A`: there is `z ∈ A` with `Frac A = Frac S (z)` and `S[z] ≅ S[Z] / (F)` for a monic polynomial `F` of degree `[Frac A : Frac S]`. In the purely inseparable case of degree `p`, each `z ∈ A` with `z ∉ Frac S` has this property, with `F = Z^p - c`.

## Main results

* `Singularity.mem_smul_top_pi_iff`: `v ∈ J • R^ι` if and only if each coordinate of `v` is in `J`.
* `Singularity.isPrecomplete_pi`: if `R` is `I`-adically precomplete, then so is `R^ι` for a finite type `ι`.
* `Singularity.exists_totalDegree_le_sub_mem_pow_succ`: the approximation of `a ∈ A` modulo `m^(N+1)` by a polynomial of total degree at most `N` in the generators of `m`.
* `Singularity.moduleFinite_mvPowerSeries_of_radical_span_eq` and `Singularity.finite_mvPowerSeries_of_radical_span_eq`: if `√(φ (X_1), ..., φ (X_n)) = m`, then `A` is finite over `K[[X_1, ..., X_n]]`. This is Theorem 2.2.4, part 1.
* `Singularity.exists_finite_mvPowerSeries_of_radical_span_eq`: for `x_1, ..., x_n` with `√(x_1, ..., x_n) = m` there is a finite map `φ : K[[X_1, ..., X_n]] → A` with `φ (X_i) = x_i`.
* `Singularity.injective_of_finite_of_ringKrullDim_eq`: a finite map `K[[X_1, ..., X_d]] → A` with `dim A = d` is injective. This is Theorem 2.2.4, part 2.
* `Singularity.exists_injective_finite_mvPowerSeries`: the Noether normalization of a complete local ring ([Mat89, Theorem 29.4]). If `dim A = d`, then there is an injective finite map `K[[X_1, ..., X_d]] → A` that sends `X_1, ..., X_d` to a system of parameters.
* `Singularity.isIntegrallyClosed_mvPowerSeries`: `K[[X_1, ..., X_d]]` is integrally closed. This is part of Corollary 2.2.5 (1).
* `Singularity.exists_birational_generator_mvPowerSeries_of_isSeparable` and `Singularity.exists_birational_generator_mvPowerSeries_of_finrank_eq_prime`: the birational generator of Step 2 of Volume 6, Proposition 2.2.1 for `S = K[[X_1, ..., X_d]] ⊆ A`. This is Corollary 2.2.5 (2) to (4).

## What is not proved

* The existence of a coefficient field is a hypothesis here. The repository proves it when the residue field has characteristic `0` (`Singularity.Algebra.exists_field_algebra_of_charZero`) or when `A` has characteristic `p` and the residue field is perfect (`Singularity.Algebra.exists_ringHom_residue_section_of_perfectRing`). For a regular `A` of characteristic `p` the Cohen structure theorem (`Singularity.Algebra.nonempty_ringEquiv_mvPowerSeries_of_charP`) gives one. The general existence of a coefficient field in an equicharacteristic complete local ring is not connected to this file.
* The mixed characteristic case of [Mat89, Theorem 29.4], with a complete discrete valuation ring in place of `K`, is not proved.
* The handbook uses a local ring `S_0` that is essentially of finite type over `k` and the comparison of `S_0 [z] / (F)` with its completion. This comparison is not proved. In the complete setting of this file it is not needed, because `S = K[[X]]` is already complete.
* The equality `A = S[z]` is not proved. The results only give that `A` is finite over `S[z]` and that `c A ⊆ S[z]` for some `c ≠ 0` in `S`.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Cambridge University Press, 1989. Theorem 8.4 and Theorem 29.4.
* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
-/

open IsLocalRing Polynomial IntermediateField Module

namespace Singularity

section Pi

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- A vector `v : ι → R` is in `J • R^ι` if and only if each coordinate of `v` is in `J`. -/
theorem mem_smul_top_pi_iff (J : Ideal R) (v : ι → R) :
    v ∈ (J • ⊤ : Submodule R (ι → R)) ↔ ∀ j, v j ∈ J := by
  classical
  constructor
  · intro hv
    refine Submodule.smul_induction_on (p := fun w : ι → R => ∀ j, w j ∈ J) hv ?_ ?_
    · intro r hr w _ j
      rw [Pi.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_right (w j) J hr
    · intro w w' hw hw' j
      rw [Pi.add_apply]
      exact J.add_mem (hw j) (hw' j)
  · intro hv
    rw [pi_eq_sum_univ' v]
    exact sum_mem fun j _ => Submodule.smul_mem_smul (hv j) Submodule.mem_top

/-- If `R` is precomplete for the `I`-adic topology, then so is the free module `R^ι` of finite rank. -/
theorem isPrecomplete_pi (I : Ideal R) [IsPrecomplete I R] : IsPrecomplete I (ι → R) := by
  refine ⟨fun f hf => ?_⟩
  have hc : ∀ j : ι, ∀ {m n : ℕ}, m ≤ n →
      f m j ≡ f n j [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro j m n hmn
    have h := SModEq.sub_mem.mp (hf hmn)
    rw [mem_smul_top_pi_iff] at h
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h j
  choose L hL using fun j : ι =>
    IsPrecomplete.prec (inferInstance : IsPrecomplete I R) (f := fun k => f k j) (hc j)
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem, mem_smul_top_pi_iff]
  intro j
  have h := SModEq.sub_mem.mp (hL j n)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  exact h

end Pi

section Finite

variable {A : Type*} [CommRing A] [IsLocalRing A] {K : Type*} [Field K] [Algebra K A]

/-- Let `y` generate the maximal ideal `m` of `A`, and let `K → κ` be surjective. Then each `a ∈ A` is congruent modulo `m^(n+1)` to `p (y)` for a polynomial `p` over `K` of total degree at most `n`. -/
theorem exists_totalDegree_le_sub_mem_pow_succ {σ : Type*} [Fintype σ] (y : σ → A)
    (hgen : maximalIdeal A = Ideal.span (Set.range y))
    (hres : Function.Surjective fun k : K => residue A (algebraMap K A k)) (a : A) (n : ℕ) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ n ∧
      a - MvPolynomial.aeval y p ∈ maximalIdeal A ^ (n + 1) := by
  induction n with
  | zero =>
    have ha : a ∈ maximalIdeal A ^ 0 := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    obtain ⟨p, hp, hap⟩ :=
      Singularity.Algebra.exists_homogeneous_sub_mem_pow_succ y hgen hres 0 a ha
    exact ⟨p, hp.totalDegree_le, hap⟩
  | succ n ih =>
    obtain ⟨p, hp, hap⟩ := ih
    obtain ⟨q, hq, haq⟩ :=
      Singularity.Algebra.exists_homogeneous_sub_mem_pow_succ y hgen hres (n + 1) _ hap
    refine ⟨p + q, (MvPolynomial.totalDegree_add p q).trans
      (max_le (hp.trans (Nat.le_succ n)) hq.totalDegree_le), ?_⟩
    rw [map_add, ← sub_sub]
    exact haq

variable [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A]

/-- **Finiteness over a power series ring.** Let `A` be a complete Noetherian local ring, let `K → κ` be surjective, and let `K[[X_1, ..., X_n]] → A` be an algebra over `K` with `√(X_1, ..., X_n) A = m`. Then `A` is a finite module over `K[[X_1, ..., X_n]]`. -/
theorem moduleFinite_mvPowerSeries_of_radical_span_eq {σ : Type*} [Fintype σ]
    [Algebra (MvPowerSeries σ K) A] [IsScalarTower K (MvPowerSeries σ K) A]
    (hres : Function.Surjective fun k : K => residue A (algebraMap K A k))
    (hx : (Ideal.span (Set.range fun i =>
      algebraMap (MvPowerSeries σ K) A (MvPowerSeries.X i))).radical = maximalIdeal A) :
    Module.Finite (MvPowerSeries σ K) A := by
  classical
  have hmap : (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := K)))).map
      (algebraMap (MvPowerSeries σ K) A) =
      Ideal.span (Set.range fun i => algebraMap (MvPowerSeries σ K) A (MvPowerSeries.X i)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hx.ge
    (IsNoetherian.noetherian (maximalIdeal A))
  obtain ⟨y, hy⟩ := Singularity.Algebra.exists_maximalIdeal_eq_span_range_fin (R := A)
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := K)
    (M := MvPolynomial.restrictTotalDegree (Fin (maximalIdeal A).spanFinrank) K N)
  obtain ⟨t, ht⟩ : ∃ t : Fin r → A,
      ∀ i, t i = MvPolynomial.aeval y (s i : MvPolynomial (Fin (maximalIdeal A).spanFinrank) K) :=
    ⟨_, fun _ => rfl⟩
  haveI := isPrecomplete_pi (ι := Fin r)
    (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := K))))
  haveI : IsHausdorff (Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := K)))) A :=
    IsHausdorff.of_map (J := maximalIdeal A) (by
      rw [hmap]
      exact Ideal.le_radical.trans hx.le)
  have hsurj : Function.Surjective (Fintype.linearCombination (MvPowerSeries σ K) t) := by
    refine surjective_of_mkQ_comp_surjective
      (I := Ideal.span (Set.range (MvPowerSeries.X (σ := σ) (R := K)))) ?_
    intro b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨p, hp, hap⟩ := exists_totalDegree_le_sub_mem_pow_succ y hy hres a N
    have hpN : p ∈ MvPolynomial.restrictTotalDegree (Fin (maximalIdeal A).spanFinrank) K N := by
      rw [MvPolynomial.mem_restrictTotalDegree]
      exact hp
    have hmem : (⟨p, hpN⟩ : MvPolynomial.restrictTotalDegree
        (Fin (maximalIdeal A).spanFinrank) K N) ∈ Submodule.span K (Set.range s) := by
      rw [hs]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
    have hpt : MvPolynomial.aeval y p = ∑ i, c i •
        MvPolynomial.aeval y (s i : MvPolynomial (Fin (maximalIdeal A).spanFinrank) K) := by
      have h := congrArg (fun q : MvPolynomial.restrictTotalDegree
        (Fin (maximalIdeal A).spanFinrank) K N =>
          MvPolynomial.aeval y (q : MvPolynomial (Fin (maximalIdeal A).spanFinrank) K)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
      exact h.symm
    have hfv : Fintype.linearCombination (MvPowerSeries σ K) t
        (fun i => algebraMap K (MvPowerSeries σ K) (c i)) = MvPolynomial.aeval y p := by
      rw [Fintype.linearCombination_apply, hpt]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ht i]
      exact algebraMap_smul (MvPowerSeries σ K) (c i) _
    refine ⟨fun i => algebraMap K (MvPowerSeries σ K) (c i), ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hfv,
      Ideal.smul_top_eq_map, hmap, Submodule.restrictScalars_mem]
    have h1 : MvPolynomial.aeval y p - a ∈ maximalIdeal A ^ (N + 1) := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ hap
    exact hN (Ideal.pow_le_pow_right (Nat.le_succ N) h1)
  exact Module.Finite.of_surjective (Fintype.linearCombination (MvPowerSeries σ K) t) hsurj

/-- The form of `Singularity.moduleFinite_mvPowerSeries_of_radical_span_eq` for a map of `K`-algebras `φ : K[[X_1, ..., X_n]] → A`: if `√(φ (X_1), ..., φ (X_n)) = m`, then `φ` is finite. -/
theorem finite_mvPowerSeries_of_radical_span_eq {σ : Type*} [Fintype σ]
    (hres : Function.Surjective fun k : K => residue A (algebraMap K A k))
    (φ : MvPowerSeries σ K →ₐ[K] A)
    (hx : (Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))).radical = maximalIdeal A) :
    φ.Finite := by
  letI : Algebra (MvPowerSeries σ K) A := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (MvPowerSeries σ K) A :=
    IsScalarTower.of_algebraMap_eq fun k => (φ.commutes k).symm
  exact moduleFinite_mvPowerSeries_of_radical_span_eq hres hx

/-- Let `x_1, ..., x_n ∈ A` with `√(x_1, ..., x_n) = m`. Then there is a finite map of `K`-algebras `φ : K[[X_1, ..., X_n]] → A` with `φ (X_i) = x_i`. -/
theorem exists_finite_mvPowerSeries_of_radical_span_eq {σ : Type*} [Fintype σ]
    (hres : Function.Surjective fun k : K => residue A (algebraMap K A k)) (x : σ → A)
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal A) :
    ∃ φ : MvPowerSeries σ K →ₐ[K] A, (∀ i, φ (MvPowerSeries.X i) = x i) ∧ φ.Finite := by
  have hxm : ∀ i, x i ∈ maximalIdeal A := fun i => by
    rw [← hx]
    exact Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨φ, hφX, -, -⟩ := Singularity.Algebra.exists_cohenMap (K := K) x hxm
  refine ⟨φ, hφX, finite_mvPowerSeries_of_radical_span_eq hres φ ?_⟩
  simp only [hφX]
  exact hx

end Finite

section Injective

/-- Let `A` be a ring with `dim A = d`. Then each finite map of `K`-algebras `K[[X_1, ..., X_d]] → A` is injective. -/
theorem injective_of_finite_of_ringKrullDim_eq {A : Type*} [CommRing A] {K : Type*} [Field K]
    [Algebra K A] {d : ℕ} (hd : ringKrullDim A = d) (φ : MvPowerSeries (Fin d) K →ₐ[K] A)
    (hφ : φ.Finite) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra hne
  have hnzd : f ∈ nonZeroDivisors (MvPowerSeries (Fin d) K) := mem_nonZeroDivisors_of_ne_zero hne
  let ψ : MvPowerSeries (Fin d) K ⧸ Ideal.span {f} →+* A :=
    Ideal.Quotient.lift _ φ.toRingHom fun g hg => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hg
      change φ (c * f) = 0
      rw [map_mul, hf, mul_zero]
  have hcomp : ψ.comp (Ideal.Quotient.mk (Ideal.span {f})) = φ.toRingHom := rfl
  have hψ : ψ.Finite := by
    apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (Ideal.span {f}))
    rw [hcomp]
    exact hφ
  letI : Algebra (MvPowerSeries (Fin d) K ⧸ Ideal.span {f}) A := ψ.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin d) K ⧸ Ideal.span {f}) A := hψ
  have h1 :=
    Singularity.ringKrullDim_le_of_isIntegral (MvPowerSeries (Fin d) K ⧸ Ideal.span {f}) A
  have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have h3 := Singularity.Algebra.ringKrullDim_mvPowerSeries_le (σ := Fin d) (K := K)
  rw [Fintype.card_fin] at h3
  have h4 : ringKrullDim A + 1 ≤
      ringKrullDim (MvPowerSeries (Fin d) K ⧸ Ideal.span {f}) + 1 := by
    gcongr
  have h5 := (h4.trans h2).trans h3
  rw [hd] at h5
  have h6 : d + 1 ≤ d := by exact_mod_cast h5
  omega

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (maximalIdeal A) A] {K : Type*} [Field K] [Algebra K A]

/-- **Noether normalization of a complete local ring** ([Mat89, Theorem 29.4], equicharacteristic case). Let `A` be a complete Noetherian local ring of dimension `d`, and let `K → κ` be surjective. Then there is an injective finite map of `K`-algebras `φ : K[[X_1, ..., X_d]] → A`, and `φ (X_1), ..., φ (X_d)` is a system of parameters of `A`. -/
theorem exists_injective_finite_mvPowerSeries
    (hres : Function.Surjective fun k : K => residue A (algebraMap K A k)) {d : ℕ}
    (hd : ringKrullDim A = d) :
    ∃ φ : MvPowerSeries (Fin d) K →ₐ[K] A, Function.Injective φ ∧ φ.Finite ∧
      (Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))).radical = maximalIdeal A := by
  classical
  obtain ⟨s, hs, hcard⟩ := Singularity.Algebra.exists_card_eq_ringKrullDim (R := A)
  have hcard' : s.card = d := by
    rw [hd] at hcard
    have h1 : s.card ≤ d := by exact_mod_cast hcard.le
    have h2 : d ≤ s.card := by exact_mod_cast hcard.ge
    omega
  let e : s ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard')
  let x : Fin d → A := fun i => (e.symm i : A)
  have hrange : Set.range x = (s : Set A) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro ha
      exact ⟨e ⟨a, ha⟩, by simp [x]⟩
  have hx : (Ideal.span (Set.range x)).radical = maximalIdeal A := by
    rw [hrange]
    exact hs
  obtain ⟨φ, hφX, hfin⟩ := exists_finite_mvPowerSeries_of_radical_span_eq hres x hx
  refine ⟨φ, injective_of_finite_of_ringKrullDim_eq hd φ hfin, hfin, ?_⟩
  simp only [hφX]
  exact hx

end Injective

section Generator

/-- The power series ring `K[[X_1, ..., X_d]]` over a field is integrally closed, because it is a regular local ring. -/
theorem isIntegrallyClosed_mvPowerSeries (K : Type*) [Field K] (d : ℕ) :
    IsIntegrallyClosed (MvPowerSeries (Fin d) K) := by
  haveI := Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_field K d
  exact Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing _

variable {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] {d : ℕ}
  [Algebra (MvPowerSeries (Fin d) K) A] [Module.Finite (MvPowerSeries (Fin d) K) A]
  (Q L : Type*) [Field Q] [Field L] [Algebra (MvPowerSeries (Fin d) K) Q]
  [IsFractionRing (MvPowerSeries (Fin d) K) Q] [Algebra A L] [IsFractionRing A L]
  [Algebra (MvPowerSeries (Fin d) K) L] [Algebra Q L] [IsScalarTower (MvPowerSeries (Fin d) K) Q L]
  [IsScalarTower (MvPowerSeries (Fin d) K) A L]

/-- **The birational generator over `K[[X]]`, separable case.** Let `A` be a domain that is finite over `S = K[[X_1, ..., X_d]]`, with `Frac A` separable over `Frac S`. Then there is `z ∈ A` with `Frac A = Frac S (z)`, `A` is finite over `S[z]`, `S[z] ≅ S[Z] / (F)` for a monic `F` of degree `[Frac A : Frac S]`, and `c A ⊆ S[z]` for some `c ≠ 0` in `S`. -/
theorem exists_birational_generator_mvPowerSeries_of_isSeparable [FiniteDimensional Q L]
    [Algebra.IsSeparable Q L] :
    ∃ z : A, Q⟮algebraMap A L z⟯ = ⊤ ∧
      Module.Finite (Algebra.adjoin (MvPowerSeries (Fin d) K) ({z} : Set A)) A ∧
      (∃ F : (MvPowerSeries (Fin d) K)[X], F.Monic ∧ F.natDegree = finrank Q L ∧
        ∃ e : AdjoinRoot F ≃ₐ[MvPowerSeries (Fin d) K]
          Algebra.adjoin (MvPowerSeries (Fin d) K) ({z} : Set A),
          (e (AdjoinRoot.root F) : A) = z) ∧
      ∃ c : MvPowerSeries (Fin d) K, c ≠ 0 ∧
        ∀ a : A, c • a ∈ Algebra.adjoin (MvPowerSeries (Fin d) K) ({z} : Set A) := by
  haveI := Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_field K d
  haveI := Singularity.Algebra.isDomain_of_isRegularLocalRing (MvPowerSeries (Fin d) K)
  haveI := isIntegrallyClosed_mvPowerSeries K d
  exact exists_birational_generator_of_isSeparable Q L

/-- **The birational generator over `K[[X]]`, purely inseparable case of degree `p`.** Let `A` be a domain that is finite over `S = K[[X_1, ..., X_d]]`, with `Frac A` purely inseparable of degree `p` over `Frac S`. Then each `z ∈ A` with `z ∉ Frac S` generates `Frac A` over `Frac S`, `z ^ p = c` for some `c ∈ S`, the minimal polynomial of `z` over `S` is `Z^p - c`, `S[z] ≅ S[Z] / (Z^p - c)`, and `c' A ⊆ S[z]` for some `c' ≠ 0` in `S`. -/
theorem exists_birational_generator_mvPowerSeries_of_finrank_eq_prime (p : ℕ) [Fact p.Prime]
    [CharP Q p] [FiniteDimensional Q L] [IsPurelyInseparable Q L] (hL : finrank Q L = p) {z : A}
    (hz : algebraMap A L z ∉ Set.range (algebraMap Q L)) :
    Q⟮algebraMap A L z⟯ = ⊤ ∧
      Module.Finite (Algebra.adjoin (MvPowerSeries (Fin d) K) ({z} : Set A)) A ∧
      (∃ c : MvPowerSeries (Fin d) K, z ^ p = algebraMap (MvPowerSeries (Fin d) K) A c ∧
        minpoly (MvPowerSeries (Fin d) K) z = X ^ p - C c ∧
        ∃ e : AdjoinRoot (X ^ p - C c) ≃ₐ[MvPowerSeries (Fin d) K]
          Algebra.adjoin (MvPowerSeries (Fin d) K) ({z} : Set A),
          (e (AdjoinRoot.root (X ^ p - C c)) : A) = z) ∧
      ∃ c' : MvPowerSeries (Fin d) K, c' ≠ 0 ∧
        ∀ a : A, c' • a ∈ Algebra.adjoin (MvPowerSeries (Fin d) K) ({z} : Set A) := by
  haveI := Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_field K d
  haveI := Singularity.Algebra.isDomain_of_isRegularLocalRing (MvPowerSeries (Fin d) K)
  haveI := isIntegrallyClosed_mvPowerSeries K d
  exact exists_birational_generator_of_finrank_eq_prime Q L p hL hz

end Generator

end Singularity
