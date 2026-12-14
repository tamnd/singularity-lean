/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Singularity.Flows.Proof.Large.PowerSpan

/-!
# The solution lattice of an anisotropic additive system

This file is parts Lat2 and Lat3 of step T-D of item F33 of the plan for Statement F (issue #1434).

Fix a perfect field `κ` of characteristic `p`, the fraction field `F` of `κ[X_1, …, X_e]`, and an `N × M` matrix
`A` over `F` such that the additive system `y ↦ (∑_a A_{a b} y_a^{p^d})_b` vanishes only at `y = 0`. Call `y` a
solution of level `m` when every `∑_a A_{a b} y_a^{p^d}` is a polynomial of total degree at most `p^d m`.

Lat2 bounds denominators. Write every coefficient as `A_{a b} = ∑_i β_i α_{a b i}^{p^d}` over a fixed finite family
`β`, so the system becomes `∑_i β_i w_{b i}(y)^{p^d}` with `w_{b i}` linear in `y`. The families `ζ` with
`∑_i β_i ζ_{b i}^{p^d} = 0` for all `b` form an `F`-subspace `K`, and `y ↦ w(y) mod K` is injective. A left inverse
`g` recovers `y` linearly from the decomposition of the right-hand sides. One common denominator `Δ` for the
coordinates of `g` then gives `Δ y_a` polynomial of total degree at most `m + C`.

Lat3 finds generators. Homogenize the numerators of the solutions of level `n - C` to degree `n` in one more variable.
Finitely many of these vectors span all of them over the Noetherian polynomial ring. Taking homogeneous components
gives coefficients of the right degree.

## Main definitions

* `Singularity.LargeField.PolynomialSolutionLatticeFG`: finitely many graded generators with a common denominator, a
  hypothesis of the orthonormal case of the additive distance reduction.

## Main results

* `Singularity.LargeField.exists_denominator_totalDegree_le` (Lat2): a common denominator of the solutions.
* `Singularity.LargeField.exists_graded_generators` (Lat3): graded generators of the solutions.
* `Singularity.LargeField.polynomialSolutionLatticeFG`: the solution lattice is finitely generated.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.LargeField

section Statement

variable (p : ℕ) [Fact p.Prime]

/-- **The solution lattice is finitely generated.** For a perfect field `κ` of characteristic `p`, the fraction field
`F` of `κ[X_1, …, X_e]` and an anisotropic additive system `∑_a A_{a b} y_a^{p^d}` over `F`, there are a denominator
`Δ ≠ 0` and finitely many solutions `λ_i / Δ` of levels `lev_i` (right-hand sides `π_i` of total degree at most
`p^d lev_i`, numerators of total degree at most `lev_i + C`) generating every solution of level `m` with coefficients
`f_i` of total degree at most `m - lev_i`. -/
def PolynomialSolutionLatticeFG : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] (e N M d : ℕ) (F : Type u) [Field F]
    [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F]
    (A : Fin N → Fin M → F), (∀ v : Fin N → F, (∀ b, ∑ a, A a b * v a ^ p ^ d = 0) → v = 0) →
    ∃ (D : MvPolynomial (Fin e) κ) (C t : ℕ) (num : Fin t → Fin N → MvPolynomial (Fin e) κ) (lvl : Fin t → ℕ)
      (rhs : Fin t → Fin M → MvPolynomial (Fin e) κ), D ≠ 0 ∧ (∀ i b, ∑ a, A a b *
        (algebraMap _ F (num i a) / algebraMap _ F D) ^ p ^ d = algebraMap _ F (rhs i b) ∧
          (rhs i b).totalDegree ≤ p ^ d * lvl i) ∧ (∀ i a, (num i a).totalDegree ≤ lvl i + C) ∧
      ∀ (m : ℕ) (v : Fin N → F) (w : Fin M → MvPolynomial (Fin e) κ), (∀ b, ∑ a, A a b * v a ^ p ^ d =
        algebraMap _ F (w b)) → (∀ b, (w b).totalDegree ≤ p ^ d * m) → ∃ f : Fin t → MvPolynomial (Fin e) κ,
          (∀ i, f i ≠ 0 → (f i).totalDegree + lvl i ≤ m) ∧
            ∀ a, v a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (num i a) / algebraMap _ F D)

end Statement

section Denominator

variable {κ : Type*} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {e : ℕ}

omit [CharP κ p] in
/-- If every polynomial is `∑_i b_i c_i^{p^d}`, so is every element of the fraction field, with fractions `c_i`. -/
private theorem exists_eq_sum_algebraMap_mul_pow {ι : Type*} [Fintype ι] (b : ι → MvPolynomial (Fin e) κ) (d : ℕ)
    (hb : ∀ r : MvPolynomial (Fin e) κ, ∃ c : ι → MvPolynomial (Fin e) κ, r = ∑ i, b i * c i ^ p ^ d)
    {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F]
    (x : F) : ∃ c : ι → F, x = ∑ i, algebraMap _ F (b i) * c i ^ p ^ d := by
  have hpd : p ^ d ≠ 0 := pow_ne_zero d (Fact.out : p.Prime).ne_zero
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) κ) x
  have hsF : algebraMap _ F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  obtain ⟨c, hc⟩ := hb (r * s ^ (p ^ d - 1))
  -- `r / s = r s^(p^d - 1) / s^(p^d)`
  have hrs : algebraMap _ F r / algebraMap _ F s =
      algebraMap _ F (r * s ^ (p ^ d - 1)) / algebraMap _ F s ^ p ^ d := by
    rw [div_eq_div_iff hsF (pow_ne_zero _ hsF), map_mul, map_pow, mul_assoc, pow_sub_one_mul hpd]
  refine ⟨fun i => algebraMap _ F (c i) / algebraMap _ F s, ?_⟩
  rw [hrs, hc, map_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, div_pow, mul_div_assoc]

/-- **Linearization.** In characteristic `p`, let `w_{b i}(y) = ∑_a α_{a b i} y_a` and assume that
`∑_i β_i w_{b i}(y)^{p^d} = 0` for all `b` only when `y = 0`. A linear map `g` recovers `y` from every family `ζ`
with `∑_i β_i w_{b i}(y)^{p^d} = ∑_i β_i ζ_{b i}^{p^d}` for all `b`. -/
private theorem exists_linearMap_of_sum_mul_pow {F : Type*} [Field F] [CharP F p] {ι : Type*} [Fintype ι]
    (β : ι → F) (d : ℕ) {N M : ℕ} (α : Fin N → Fin M → ι → F)
    (hα : ∀ y : Fin N → F, (∀ b, ∑ i, β i * (∑ a, α a b i * y a) ^ p ^ d = 0) → y = 0) :
    ∃ g : (Fin M × ι → F) →ₗ[F] Fin N → F, ∀ (y : Fin N → F) (ζ : Fin M × ι → F),
      (∀ b, ∑ i, β i * (∑ a, α a b i * y a) ^ p ^ d = ∑ i, β i * ζ (b, i) ^ p ^ d) → g ζ = y := by
  have hpd : p ^ d ≠ 0 := pow_ne_zero d (Fact.out : p.Prime).ne_zero
  -- the linear part `y ↦ (w_{b i}(y))_{b, i}`
  let W : (Fin N → F) →ₗ[F] Fin M × ι → F := LinearMap.pi fun x => ∑ a, α a x.1 x.2 • LinearMap.proj a
  have hW : ∀ y x, W y x = ∑ a, α a x.1 x.2 * y a := fun y x => by simp [W]
  -- the families killed by the twisted form `ζ ↦ (∑_i β_i ζ_{b i}^{p^d})_b`
  let K : Submodule F (Fin M × ι → F) :=
    { carrier := {ζ | ∀ b, ∑ i, β i * ζ (b, i) ^ p ^ d = 0}
      zero_mem' := fun b => by simp [zero_pow hpd]
      add_mem' := fun {ζ ζ'} hζ hζ' b => by
        simp only [Pi.add_apply, add_pow_char_pow, mul_add, Finset.sum_add_distrib, hζ b, hζ' b, add_zero]
      smul_mem' := fun f ζ hζ b => by
        have h : ∑ i, β i * (f • ζ) (b, i) ^ p ^ d = f ^ p ^ d * ∑ i, β i * ζ (b, i) ^ p ^ d := by
          simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h, hζ b, mul_zero] }
  have hker : LinearMap.ker (K.mkQ ∘ₗ W) = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun y hy => hα y fun b => ?_
    have hK : W y ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hy
    simpa only [hW] using hK b
  obtain ⟨g', hg'⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨g' ∘ₗ K.mkQ, fun y ζ hyζ => ?_⟩
  have hsub : W y - ζ ∈ K := fun b => by
    simp only [Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib, hW, hyζ b, sub_self]
  have hq : K.mkQ ζ = K.mkQ (W y) := ((Submodule.Quotient.eq K).mpr hsub).symm
  calc (g' ∘ₗ K.mkQ) ζ = g' (K.mkQ (W y)) := by rw [LinearMap.comp_apply, hq]
    _ = y := LinearMap.congr_fun hg' y

/-- **Lat2: a denominator of bounded degree.** Let `b` be a finite family with every polynomial `r` a combination
`∑_i b_i c_i^{p^d}`, `deg c_i ≤ deg r / p^d`. For an anisotropic additive system `∑_a A_{a b} y_a^{p^d}` over the
fraction field `F`, there are `Δ ≠ 0` and `C` such that for every solution `y` whose right-hand sides are polynomials
of total degree at most `p^d m`, every `Δ y_a` is a polynomial of total degree at most `m + C`. -/
theorem exists_denominator_totalDegree_le {ι : Type*} [Fintype ι] (b : ι → MvPolynomial (Fin e) κ) (d : ℕ)
    (hb : ∀ r : MvPolynomial (Fin e) κ, ∃ c : ι → MvPolynomial (Fin e) κ, r = ∑ i, b i * c i ^ p ^ d ∧
      ∀ i, (c i).totalDegree ≤ r.totalDegree / p ^ d) {F : Type*} [Field F]
    [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F] {N M : ℕ}
    (A : Fin N → Fin M → F) (hinj : ∀ y : Fin N → F, (∀ b', ∑ a, A a b' * y a ^ p ^ d = 0) → y = 0) :
    ∃ (Δ : MvPolynomial (Fin e) κ) (C : ℕ), Δ ≠ 0 ∧ ∀ (m : ℕ) (y : Fin N → F) (z : Fin M → MvPolynomial (Fin e) κ),
      (∀ b', ∑ a, A a b' * y a ^ p ^ d = algebraMap _ F (z b')) → (∀ b', (z b').totalDegree ≤ p ^ d * m) →
        ∀ a, ∃ q : MvPolynomial (Fin e) κ, algebraMap _ F q = algebraMap _ F Δ * y a ∧ q.totalDegree ≤ m + C := by
  classical
  have hinjF : Function.Injective (algebraMap (MvPolynomial (Fin e) κ) F) := IsFractionRing.injective _ F
  have : CharP F p := charP_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin e) κ) F).comp C) (hinjF.comp (C_injective (Fin e) κ)) p
  -- decompose the coefficients of the system and rewrite it through linear forms
  choose α hα using fun a b' =>
    exists_eq_sum_algebraMap_mul_pow (p := p) b d (fun r => (hb r).imp fun _ h => h.1) (F := F) (A a b')
  have hsum : ∀ (y : Fin N → F) b', ∑ a, A a b' * y a ^ p ^ d =
      ∑ i, algebraMap _ F (b i) * (∑ a, α a b' i * y a) ^ p ^ d := by
    intro y b'
    simp only [sum_pow_char_pow, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hα a b', Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨g, hg⟩ := exists_linearMap_of_sum_mul_pow (fun i => algebraMap _ F (b i)) d α
    fun y hy => hinj y fun b' => (hsum y b').trans (hy b')
  -- the coordinates of `g` and a common denominator for them
  let G : Fin N → Fin M × ι → F := fun a x => g (fun x' => if x = x' then 1 else 0) a
  have hG : ∀ ζ a, g ζ a = ∑ x, ζ x * G a x := fun ζ a => by
    rw [LinearMap.pi_apply_eq_sum_univ g ζ, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, G]
  obtain ⟨δ, hδ⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (MvPolynomial (Fin e) κ))
    Finset.univ fun ax : Fin N × (Fin M × ι) => G ax.1 ax.2
  have hH : ∀ a x, ∃ h : MvPolynomial (Fin e) κ,
      algebraMap _ F h = algebraMap _ F (δ : MvPolynomial (Fin e) κ) * G a x := fun a x => by
    obtain ⟨h, hh⟩ := hδ (a, x) (Finset.mem_univ _)
    exact ⟨h, hh.trans (Algebra.smul_def _ _)⟩
  choose H hH using hH
  refine ⟨δ, Finset.univ.sup fun ax : Fin N × (Fin M × ι) => (H ax.1 ax.2).totalDegree,
    nonZeroDivisors.coe_ne_zero δ, fun m y z hz hzd a => ?_⟩
  choose ζ hζ hζd using fun b' => hb (z b')
  have hy : g (fun x => algebraMap _ F (ζ x.1 x.2)) = y := hg y _ fun b' => by
    refine (hsum y b').symm.trans ?_
    rw [hz b', hζ b', map_sum]
    simp only [map_mul, map_pow]
  refine ⟨∑ x, ζ x.1 x.2 * H a x, ?_, totalDegree_finsetSum_le fun x _ => ?_⟩
  · rw [← hy, hG, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, hH]
    ring
  · refine (totalDegree_mul _ _).trans (add_le_add ((hζd x.1 x.2).trans (Nat.div_le_of_le_mul (hzd x.1))) ?_)
    exact Finset.le_sup (f := fun ax : Fin N × (Fin M × ι) => (H ax.1 ax.2).totalDegree) (Finset.mem_univ (a, x))

end Denominator

section Generators

variable {κ : Type*} [Field κ]

/-- **Graded Hilbert basis.** Let `G n` be a property of vectors of homogeneous polynomials of degree `n` in finitely
many variables. Finitely many `gen_i` with `G (deg_i) gen_i` generate every `Q` with `G n Q`, with coefficients
homogeneous of degree `n - deg_i` that vanish unless `deg_i ≤ n`. -/
private theorem exists_homogeneous_generators {σ : Type*} [Finite σ] {N : ℕ}
    (G : ℕ → (Fin N → MvPolynomial σ κ) → Prop) (hG : ∀ n Q, G n Q → ∀ a, (Q a).IsHomogeneous n) :
    ∃ (t : ℕ) (deg : Fin t → ℕ) (gen : Fin t → Fin N → MvPolynomial σ κ), (∀ i, G (deg i) (gen i)) ∧
      ∀ n Q, G n Q → ∃ c : Fin t → MvPolynomial σ κ,
        (∀ i, c i ≠ 0 → deg i ≤ n ∧ (c i).IsHomogeneous (n - deg i)) ∧ ∀ a, Q a = ∑ i, c i * gen i a := by
  classical
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {Q | ∃ n, G n Q}).mp
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial σ κ) {Q | ∃ n, G n Q}))
  choose deg hdeg using fun g : T => hTS g.2
  let ee := T.equivFin
  refine ⟨T.card, fun i => deg (ee.symm i), fun i => (ee.symm i).1, fun i => hdeg _, fun n Q hQ => ?_⟩
  have hQT : Q ∈ Submodule.span (MvPolynomial σ κ) (T : Set (Fin N → MvPolynomial σ κ)) :=
    hT ▸ Submodule.subset_span ⟨n, hQ⟩
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hQT
  refine ⟨fun i => if deg (ee.symm i) ≤ n then homogeneousComponent (n - deg (ee.symm i)) (c (ee.symm i).1)
    else 0, fun i hi => ?_, fun a => ?_⟩
  · by_cases h : deg (ee.symm i) ≤ n
    · refine ⟨h, ?_⟩
      simp only [h, ite_true]
      exact homogeneousComponent_isHomogeneous _ _
    · simp only [h, ite_false, ne_eq, not_true_eq_false] at hi
  · -- the component of degree `n` of `Q a = ∑_g c_g g_a`
    have hQa : Q a = ∑ g ∈ T, c g * g a := by
      rw [← hc, Finset.sum_apply]
      rfl
    calc Q a = homogeneousComponent n (Q a) := (homogeneousComponent_eq_self (hG n Q hQ a)).symm
      _ = ∑ g : T, homogeneousComponent n (c g * g.1 a) := by rw [hQa, map_sum, ← Finset.sum_coe_sort T]
      _ = ∑ i, homogeneousComponent n (c (ee.symm i) * (ee.symm i).1 a) := (ee.symm.sum_comp _).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by
        rw [homogeneousComponent_mul_of_isHomogeneous _ _ n (hG _ _ (hdeg (ee.symm i)) a)]
        by_cases h : deg (ee.symm i) ≤ n <;> simp only [h, ite_true, ite_false, zero_mul]

variable {e : ℕ}

/-- **Lat3: graded generators.** Let `Λ m` be a set of vectors over the fraction field `F` of `κ[X_1, …, X_e]`, the
solutions of level `m`, such that `Δ y_a` is a polynomial of total degree at most `m + C` for `y ∈ Λ m`. Then finitely
many `λ_i / Δ ∈ Λ (lev_i)`, with numerators of total degree at most `lev_i + C`, generate every `y ∈ Λ m` as
`∑_i f_i λ_i / Δ` with `deg f_i + lev_i ≤ m`. -/
theorem exists_graded_generators {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] {N : ℕ} (Λ : ℕ → (Fin N → F) → Prop)
    (Δ : MvPolynomial (Fin e) κ) (hΔ : Δ ≠ 0) (C : ℕ) (hb : ∀ m y, Λ m y → ∀ a,
      ∃ q : MvPolynomial (Fin e) κ, algebraMap _ F q = algebraMap _ F Δ * y a ∧ q.totalDegree ≤ m + C) :
    ∃ (t : ℕ) (lam : Fin t → Fin N → MvPolynomial (Fin e) κ) (lev : Fin t → ℕ),
      (∀ i, Λ (lev i) fun a => algebraMap _ F (lam i a) / algebraMap _ F Δ) ∧
        (∀ i a, (lam i a).totalDegree ≤ lev i + C) ∧ ∀ m y, Λ m y →
          ∃ f : Fin t → MvPolynomial (Fin e) κ, (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m) ∧
            ∀ a, y a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (lam i a) / algebraMap _ F Δ) := by
  have hΔF : algebraMap _ F Δ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin e) κ) F)).mpr hΔ
  -- degree-`n` homogenizations of the numerators of the solutions of level `n - C`
  obtain ⟨t, deg, gen, hgen, hspan⟩ := exists_homogeneous_generators (σ := Option (Fin e))
    (fun n (Q : Fin N → MvPolynomial (Option (Fin e)) κ) => ∃ y, C ≤ n ∧ Λ (n - C) y ∧
      ∀ a, (Q a).IsHomogeneous n ∧ algebraMap _ F (dehomogenize (Fin e) (Q a)) = algebraMap _ F Δ * y a)
    fun n Q hQ a => by
      obtain ⟨_, _, _, hy⟩ := hQ
      exact (hy a).1
  choose yy hCdeg hyy hgy using hgen
  refine ⟨t, fun i a => dehomogenize (Fin e) (gen i a), fun i => deg i - C, fun i => ?_, fun i a => ?_,
    fun m y hy => ?_⟩
  · show Λ (deg i - C) fun a => algebraMap _ F (dehomogenize (Fin e) (gen i a)) / algebraMap _ F Δ
    convert hyy i using 1
    funext a
    rw [(hgy i a).2, mul_div_cancel_left₀ _ hΔF]
  · show (dehomogenize (Fin e) (gen i a)).totalDegree ≤ deg i - C + C
    have h := (totalDegree_dehomogenize_le (gen i a)).trans (hgy i a).1.totalDegree_le
    have := hCdeg i
    omega
  · choose q hq hqd using hb m y hy
    choose Q hQh hQd using fun a => exists_isHomogeneous_dehomogenize_eq (q a) (hqd a)
    obtain ⟨c, hc, hQ⟩ := hspan (m + C) Q
      ⟨y, by omega, by rwa [Nat.add_sub_cancel], fun a => ⟨hQh a, by rw [hQd a, hq a]⟩⟩
    refine ⟨fun i => dehomogenize (Fin e) (c i), fun i hi => ?_, fun a => ?_⟩
    · have hci : c i ≠ 0 := fun h => hi (by simp only [h, map_zero])
      obtain ⟨hle, hhom⟩ := hc i hci
      have h1 := (totalDegree_dehomogenize_le (c i)).trans hhom.totalDegree_le
      show (dehomogenize (Fin e) (c i)).totalDegree + (deg i - C) ≤ m
      have := hCdeg i
      omega
    · have hΔy : algebraMap _ F Δ * y a = ∑ i, algebraMap _ F (dehomogenize (Fin e) (c i)) *
          algebraMap _ F (dehomogenize (Fin e) (gen i a)) := by
        rw [← hq a, ← hQd a, hQ a, map_sum, map_sum]
        simp only [map_mul]
      rw [← mul_div_cancel_left₀ (y a) hΔF, hΔy, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

end Generators

/-- **The solution lattice is finitely generated** (Lat1, Lat2 and Lat3 of track T-D of item F33). -/
theorem polynomialSolutionLatticeFG (p : ℕ) [Fact p.Prime] : PolynomialSolutionLatticeFG.{u} p := by
  intro κ _ _ _ e N M d F _ _ _ A hinj
  -- Lat1 feeds Lat2, whose bound feeds Lat3 for the solutions of each level
  obtain ⟨Δ, C, hΔ, hden⟩ := exists_denominator_totalDegree_le
    (fun J : Fin e → Fin (p ^ d) => (∏ k, X k ^ (J k : ℕ) : MvPolynomial (Fin e) κ)) d
    (fun r => exists_eq_sum_X_pow_mul_pow d r) A hinj
  obtain ⟨t, lam, lev, hsol, hdeg, hgen⟩ := exists_graded_generators (fun m (y : Fin N → F) =>
      ∃ z : Fin M → MvPolynomial (Fin e) κ, (∀ b, ∑ a, A a b * y a ^ p ^ d = algebraMap _ F (z b)) ∧
        ∀ b, (z b).totalDegree ≤ p ^ d * m) Δ hΔ C
    fun m y ⟨z, hz, hzd⟩ => hden m y z hz hzd
  choose π hπ hπd using hsol
  exact ⟨Δ, C, t, lam, lev, π, hΔ, fun i b => ⟨hπ i b, hπd i b⟩, hdeg, fun m y z hz hzd => hgen m y ⟨z, hz, hzd⟩⟩

end Singularity.LargeField
