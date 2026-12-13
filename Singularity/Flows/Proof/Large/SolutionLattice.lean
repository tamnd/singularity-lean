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

Step T-D of item F33 of the plan for Statement F (issue #1434), parts Lat2 and Lat3. Let `κ` be a perfect field of
characteristic `p`, `F` the fraction field of `κ[X_1, …, X_e]` and `A` an `N × M` matrix over `F` whose additive
system `y ↦ (∑_a A_{a b} y_a^{p^d})_b` is anisotropic: its only zero is `y = 0`. The solutions `y` whose right-hand
sides are polynomials of total degree at most `p^d m` form a graded lattice: there are a common denominator `Δ` and
finitely many generators `λ_i / Δ` of levels `lev_i`, with numerators of total degree at most `lev_i + C`, such that
every solution of level `m` is a combination `∑_i f_i λ_i / Δ` with `deg f_i + lev_i ≤ m`.

## Main definitions

* `Singularity.LargeField.PolynomialSolutionLatticeFG`: the statement above, a hypothesis of the orthonormal case of
  the additive distance reduction.

## Main results

* `Singularity.LargeField.exists_denominator_totalDegree_le` (Lat2): a common denominator `Δ` and a constant `C` with
  `Δ y_a` a polynomial of total degree at most `m + C` for every solution `y` of level `m`.
* `Singularity.LargeField.exists_graded_generators` (Lat3): finitely many generators of a family of solution sets
  with such a denominator bound, by the Hilbert basis theorem over homogeneous polynomials in one more variable.
* `Singularity.LargeField.polynomialSolutionLatticeFG`: the statement holds.
-/

open MvPolynomial

universe u

namespace Singularity

namespace LargeField

section Statement

variable (p : ℕ) [Fact p.Prime]

/-- **The solution lattice is finitely generated.** For a perfect field `κ` of characteristic `p`, the fraction field
`F` of `κ[X_1, …, X_e]` and an anisotropic additive system `∑_a A_{a b} y_a^{p^d}` over `F`, there are a denominator
`Δ ≠ 0` and finitely many solutions `λ_i / Δ` of levels `lev_i` (right-hand sides `π_i` of total degree at most
`p^d lev_i`, numerators of total degree at most `lev_i + C`) generating every solution of level `m` with coefficients
`f_i` of total degree at most `m - lev_i`. -/
def PolynomialSolutionLatticeFG : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] (e N M d : ℕ) (F : Type u) [Field F]
    [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F] (A : Fin N → Fin M → F),
    (∀ y : Fin N → F, (∀ b, ∑ a, A a b * y a ^ p ^ d = 0) → y = 0) →
    ∃ (Δ : MvPolynomial (Fin e) κ) (C t : ℕ) (lam : Fin t → Fin N → MvPolynomial (Fin e) κ)
      (lev : Fin t → ℕ) (π : Fin t → Fin M → MvPolynomial (Fin e) κ), Δ ≠ 0 ∧
      (∀ i b, ∑ a, A a b * (algebraMap _ F (lam i a) / algebraMap _ F Δ) ^ p ^ d = algebraMap _ F (π i b) ∧
        (π i b).totalDegree ≤ p ^ d * lev i) ∧
      (∀ i a, (lam i a).totalDegree ≤ lev i + C) ∧
      ∀ (m : ℕ) (y : Fin N → F) (z : Fin M → MvPolynomial (Fin e) κ),
        (∀ b, ∑ a, A a b * y a ^ p ^ d = algebraMap _ F (z b)) → (∀ b, (z b).totalDegree ≤ p ^ d * m) →
        ∃ f : Fin t → MvPolynomial (Fin e) κ, (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m) ∧
          ∀ a, y a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (lam i a) / algebraMap _ F Δ)

end Statement

section Denominator

variable {κ : Type*} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {e : ℕ}

/-- **Lat2: a denominator of bounded degree.** Let `b` be a finite family with every polynomial `r` a combination
`∑_i b_i c_i^{p^d}`, `deg c_i ≤ deg r / p^d`. For an anisotropic additive system `∑_a A_{a b} y_a^{p^d}` over the
fraction field `F`, there are `Δ ≠ 0` and `C` such that for every solution `y` whose right-hand sides are polynomials
of total degree at most `p^d m`, every `Δ y_a` is a polynomial of total degree at most `m + C`. -/
theorem exists_denominator_totalDegree_le {ι : Type*} [Fintype ι] (b : ι → MvPolynomial (Fin e) κ) (d : ℕ)
    (hb : ∀ r : MvPolynomial (Fin e) κ, ∃ c : ι → MvPolynomial (Fin e) κ,
      r = ∑ i, b i * c i ^ p ^ d ∧ ∀ i, (c i).totalDegree ≤ r.totalDegree / p ^ d)
    {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F] [IsFractionRing (MvPolynomial (Fin e) κ) F]
    {N M : ℕ} (A : Fin N → Fin M → F) (hinj : ∀ y : Fin N → F, (∀ b', ∑ a, A a b' * y a ^ p ^ d = 0) → y = 0) :
    ∃ (Δ : MvPolynomial (Fin e) κ) (C : ℕ), Δ ≠ 0 ∧
      ∀ (m : ℕ) (y : Fin N → F) (z : Fin M → MvPolynomial (Fin e) κ),
        (∀ b', ∑ a, A a b' * y a ^ p ^ d = algebraMap _ F (z b')) → (∀ b', (z b').totalDegree ≤ p ^ d * m) →
        ∀ a, ∃ q : MvPolynomial (Fin e) κ, algebraMap _ F q = algebraMap _ F Δ * y a ∧ q.totalDegree ≤ m + C := by
  classical
  have hp : p.Prime := Fact.out
  have hq : 0 < p ^ d := pow_pos hp.pos d
  have hinjF : Function.Injective (algebraMap (MvPolynomial (Fin e) κ) F) := IsFractionRing.injective _ F
  have : CharP F p := charP_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin e) κ) F).comp C) (hinjF.comp (C_injective (Fin e) κ)) p
  -- every element of `F` is a combination of the `b i` with `p ^ d`-th powers
  have hF : ∀ x : F, ∃ c : ι → F, x = ∑ i, algebraMap _ F (b i) * c i ^ p ^ d := by
    intro x
    obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) κ) x
    obtain ⟨c, hc, -⟩ := hb (r * s ^ (p ^ d - 1))
    have hsF : algebraMap _ F s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    refine ⟨fun i => algebraMap _ F (c i) / algebraMap _ F s, ?_⟩
    have h1 : algebraMap _ F r / algebraMap _ F s =
        algebraMap _ F (r * s ^ (p ^ d - 1)) / algebraMap _ F s ^ p ^ d := by
      rw [div_eq_div_iff hsF (pow_ne_zero _ hsF), map_mul, map_pow, mul_assoc, ← pow_succ,
        Nat.sub_add_cancel hq]
    rw [h1, hc, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, div_pow, mul_div_assoc]
  choose AA hAA using fun a b' => hF (A a b')
  -- the linearization `y ↦ (∑_a AA_{a b i} y_a)_{b, i}`
  let L : (Fin N → F) →ₗ[F] (Fin M × ι → F) :=
    { toFun := fun y x => ∑ a, AA a x.1 x.2 * y a
      map_add' := fun y y' => by
        ext x
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _ }
  have hL : ∀ y b', ∑ a, A a b' * y a ^ p ^ d = ∑ i, algebraMap _ F (b i) * L y (b', i) ^ p ^ d := by
    intro y b'
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [sum_pow_char_pow, mul_pow, hAA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  -- the families with vanishing combination
  let K : Submodule F (Fin M × ι → F) :=
    { carrier := {c | ∀ b', ∑ i, algebraMap _ F (b i) * c (b', i) ^ p ^ d = 0}
      add_mem' := fun {c c'} hc hc' => by
        simp only [Set.mem_ofPred_eq] at hc hc' ⊢
        intro b'
        simp only [Pi.add_apply, add_pow_char_pow, mul_add, Finset.sum_add_distrib]
        rw [hc b', hc' b', add_zero]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        intro b'
        simp [zero_pow hq.ne']
      smul_mem' := fun f c hc => by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        intro b'
        calc ∑ i, algebraMap _ F (b i) * (f • c) (b', i) ^ p ^ d
            = f ^ p ^ d * ∑ i, algebraMap _ F (b i) * c (b', i) ^ p ^ d := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Pi.smul_apply, smul_eq_mul, mul_pow]
              ring
          _ = 0 := by rw [hc b', mul_zero] }
  have hker : LinearMap.ker (K.mkQ ∘ₗ L) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact hinj y fun b' => (hL y b').trans (hy b')
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let Gm : Fin N → Fin M × ι → F := fun a x => g (K.mkQ fun j => if x = j then 1 else 0) a
  have hG : ∀ (ζ : Fin M × ι → F) a, g (K.mkQ ζ) a = ∑ x, ζ x * Gm a x := by
    intro ζ a
    conv_lhs => rw [pi_eq_sum_univ ζ]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Gm]
  -- a common denominator of the coefficients of the left inverse
  obtain ⟨β, hβ⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (MvPolynomial (Fin e) κ))
    (Finset.univ.image fun ax : Fin N × (Fin M × ι) => Gm ax.1 ax.2)
  have hH : ∀ a x, ∃ h : MvPolynomial (Fin e) κ,
      algebraMap _ F h = algebraMap _ F (β : MvPolynomial (Fin e) κ) * Gm a x := by
    intro a x
    obtain ⟨h, hh⟩ := hβ (Gm a x) (Finset.mem_image.mpr ⟨(a, x), Finset.mem_univ _, rfl⟩)
    exact ⟨h, by rw [hh, Algebra.smul_def]⟩
  choose H hH using hH
  refine ⟨β, Finset.univ.sup fun ax : Fin N × (Fin M × ι) => (H ax.1 ax.2).totalDegree,
    nonZeroDivisors.coe_ne_zero β, ?_⟩
  intro m y z hz hzd a
  choose ζ hζ hζd using fun b' => hb (z b')
  have hmem : L y - (fun x => algebraMap _ F (ζ x.1 x.2)) ∈ K := by
    simp only [K, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    intro b'
    simp only [Pi.sub_apply, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]
    rw [← hL, hz b', hζ b', map_sum]
    simp [map_mul, map_pow]
  have hy : y = g (K.mkQ fun x => algebraMap _ F (ζ x.1 x.2)) := by
    have h1 : K.mkQ (L y) = K.mkQ fun x => algebraMap _ F (ζ x.1 x.2) := (Submodule.Quotient.eq K).mpr hmem
    have h2 := LinearMap.congr_fun hg y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [← h1, h2]
  refine ⟨∑ x, ζ x.1 x.2 * H a x, ?_, ?_⟩
  · rw [map_sum, hy, hG, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_mul, hH]
    ring
  · refine totalDegree_finsetSum_le fun x _ => (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · exact (hζd x.1 x.2).trans (Nat.div_le_of_le_mul (hzd x.1))
    · exact Finset.le_sup (f := fun ax : Fin N × (Fin M × ι) => (H ax.1 ax.2).totalDegree)
        (Finset.mem_univ (a, x))

end Denominator

section Generators

variable {κ : Type*} [Field κ] {e : ℕ}

/-- **Lat3: graded generators.** Let `Λ m` be a set of vectors over the fraction field `F` of `κ[X_1, …, X_e]`, the
solutions of level `m`, such that `Δ y_a` is a polynomial of total degree at most `m + C` for `y ∈ Λ m`. Then finitely
many `λ_i / Δ ∈ Λ (lev_i)`, with numerators of total degree at most `lev_i + C`, generate every `y ∈ Λ m` as
`∑_i f_i λ_i / Δ` with `deg f_i + lev_i ≤ m`. -/
theorem exists_graded_generators {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] {N : ℕ} (Λ : ℕ → (Fin N → F) → Prop) (Δ : MvPolynomial (Fin e) κ)
    (hΔ : Δ ≠ 0) (C : ℕ)
    (hb : ∀ m y, Λ m y → ∀ a, ∃ q : MvPolynomial (Fin e) κ,
      algebraMap _ F q = algebraMap _ F Δ * y a ∧ q.totalDegree ≤ m + C) :
    ∃ (t : ℕ) (lam : Fin t → Fin N → MvPolynomial (Fin e) κ) (lev : Fin t → ℕ),
      (∀ i, Λ (lev i) fun a => algebraMap _ F (lam i a) / algebraMap _ F Δ) ∧
      (∀ i a, (lam i a).totalDegree ≤ lev i + C) ∧
      ∀ m y, Λ m y → ∃ f : Fin t → MvPolynomial (Fin e) κ,
        (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m) ∧
        ∀ a, y a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (lam i a) / algebraMap _ F Δ) := by
  classical
  have hΔF : algebraMap _ F Δ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin e) κ) F)).mpr hΔ
  -- homogenized numerators of solutions, of degree `n` for a solution of level `n - C`
  let Gs : Set (Fin N → MvPolynomial (Option (Fin e)) κ) := {Q | ∃ n y, C ≤ n ∧ Λ (n - C) y ∧
    ∀ a, (Q a).IsHomogeneous n ∧ algebraMap _ F (dehomogenize (Fin e) (Q a)) = algebraMap _ F Δ * y a}
  obtain ⟨G0, hG0, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset Gs).mp
    (IsNoetherian.noetherian (Submodule.span (MvPolynomial (Option (Fin e)) κ) Gs))
  have hmem : ∀ g : G0, ∃ n y, C ≤ n ∧ Λ (n - C) y ∧ ∀ a, (g.1 a).IsHomogeneous n ∧
      algebraMap _ F (dehomogenize (Fin e) (g.1 a)) = algebraMap _ F Δ * y a := fun g => hG0 g.2
  choose n yy hC hΛ hQ using hmem
  let ee := G0.equivFin
  refine ⟨G0.card, fun i a => dehomogenize (Fin e) ((ee.symm i).1 a), fun i => n (ee.symm i) - C, ?_, ?_, ?_⟩
  · intro i
    have h : (fun a => algebraMap _ F (dehomogenize (Fin e) ((ee.symm i).1 a)) / algebraMap _ F Δ) =
        yy (ee.symm i) := by
      funext a
      rw [(hQ (ee.symm i) a).2, mul_div_cancel_left₀ _ hΔF]
    rw [h]
    exact hΛ _
  · intro i a
    refine (totalDegree_dehomogenize_le _).trans ((hQ (ee.symm i) a).1.totalDegree_le.trans ?_)
    have := hC (ee.symm i)
    dsimp only
    omega
  · intro m y hy
    choose q hq hqd using hb m y hy
    choose Q hQh hQd using fun a => exists_isHomogeneous_dehomogenize_eq (q a) (hqd a)
    have hQG : Q ∈ Gs :=
      ⟨m + C, y, by omega, by rwa [Nat.add_sub_cancel], fun a => ⟨hQh a, by rw [hQd a, hq a]⟩⟩
    have hQ0 : Q ∈ Submodule.span (MvPolynomial (Option (Fin e)) κ) (G0 : Set _) :=
      hspan ▸ Submodule.subset_span hQG
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hQ0
    have key : ∀ a, Q a = ∑ g : G0, if n g ≤ m + C then
        homogeneousComponent (m + C - n g) (c g.1) * g.1 a else 0 := by
      intro a
      conv_lhs => rw [← homogeneousComponent_eq_self (hQh a), ← hc]
      rw [Finset.sum_apply, map_sum, ← Finset.sum_coe_sort G0]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, homogeneousComponent_mul_of_isHomogeneous _ _ _ (hQ g a).1]
    refine ⟨fun i => if n (ee.symm i) ≤ m + C then
      dehomogenize (Fin e) (homogeneousComponent (m + C - n (ee.symm i)) (c (ee.symm i).1)) else 0, ?_, ?_⟩
    · intro i hi
      dsimp only at hi ⊢
      split_ifs at hi ⊢ with h
      · have h1 := (totalDegree_dehomogenize_le _).trans
          (homogeneousComponent_isHomogeneous (m + C - n (ee.symm i)) (c (ee.symm i).1)).totalDegree_le
        have := hC (ee.symm i)
        omega
      · exact absurd rfl hi
    · intro a
      have h2 : algebraMap _ F Δ * y a = ∑ i, algebraMap _ F (if n (ee.symm i) ≤ m + C then
          dehomogenize (Fin e) (homogeneousComponent (m + C - n (ee.symm i)) (c (ee.symm i).1)) else 0) *
            algebraMap _ F (dehomogenize (Fin e) ((ee.symm i).1 a)) := by
        rw [← hq a, ← hQd a, key a, map_sum, map_sum, ← Equiv.sum_comp ee.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [map_mul, map_mul]
        · simp
      calc y a = algebraMap _ F Δ * y a / algebraMap _ F Δ := (mul_div_cancel_left₀ _ hΔF).symm
        _ = _ := by
          rw [h2, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _

end Generators

/-- **The solution lattice is finitely generated** (Lat1, Lat2 and Lat3 of track T-D of item F33). -/
theorem polynomialSolutionLatticeFG (p : ℕ) [Fact p.Prime] : PolynomialSolutionLatticeFG.{u} p := by
  intro κ _ _ _ e N M d F _ _ _ A hinj
  obtain ⟨Δ, C, hΔ, hbd⟩ := exists_denominator_totalDegree_le
    (fun J : Fin e → Fin (p ^ d) => (∏ k, X k ^ (J k : ℕ) : MvPolynomial (Fin e) κ)) d
    (fun r => exists_eq_sum_X_pow_mul_pow d r) A hinj
  obtain ⟨t, lam, lev, h1, h2, h3⟩ := exists_graded_generators
    (fun m (y : Fin N → F) => ∃ z : Fin M → MvPolynomial (Fin e) κ,
      (∀ b, ∑ a, A a b * y a ^ p ^ d = algebraMap _ F (z b)) ∧ ∀ b, (z b).totalDegree ≤ p ^ d * m)
    Δ hΔ C fun m y hy => by
      obtain ⟨z, hz, hzd⟩ := hy
      exact hbd m y z hz hzd
  have h1' : ∀ i, ∃ z : Fin M → MvPolynomial (Fin e) κ,
      (∀ b, ∑ a, A a b * (algebraMap _ F (lam i a) / algebraMap _ F Δ) ^ p ^ d = algebraMap _ F (z b)) ∧
        ∀ b, (z b).totalDegree ≤ p ^ d * lev i := h1
  choose π hπ hπd using h1'
  exact ⟨Δ, C, t, lam, lev, π, hΔ, fun i b => ⟨hπ i b, hπd i b⟩, h2, fun m y z hz hzd => h3 m y ⟨z, hz, hzd⟩⟩

end LargeField

end Singularity
