/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.MvPolynomial.Expand
import Singularity.Charts.Proof.PolydiscAut
import Singularity.Charts.Proof.ThetaCommAxis
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# Powers and linear changes of Gauss tuples

Four generic lemmas on Gauss tuples (Definition 20.2.3(a), `Charts.IsGaussTuple`) over a subfield
`F` of `Ω`.

## Main results

* `Charts.IsGaussTuple.pow`: if `a` is a Gauss tuple of radii `c`, then `a^n` is a Gauss tuple of
  radii `c^n` for `n ≠ 0`. For `n = 0` this fails: `X - 1` vanishes at the tuple `1`.
* `Charts.IsGaussTuple.of_pow`: in characteristic `p`, if `a^q` is a Gauss tuple of radii `c^q`
  with `q = p^m`, then `a` is a Gauss tuple of radii `c`.
* `Charts.isPolydiscAut_linear`: a matrix `M` over `F` with `|M i j| ≤ 1` and `|det M| = 1` is an
  automorphism of every polydisc of constant radius.
* `Charts.isGaussTuple_of_pow_eq_mulVec_add`: if `y` is a Gauss tuple of radius `R`,
  `s^q = M y^q + δ` with `M` as above, `q = p^D` and `|δ_i| < R^q`, then `s` is a Gauss tuple of
  radius `R`.

## The proof

For `pow`, the substitution `expand n` sends the monomial `Y^d` to `Y^{n d}`, so it keeps the
coefficients and the support up to the injective map `d ↦ n d`, and `P(a^n) = (expand n P)(a)`.
For `of_pow`, raise `P(a)` to the power `q`: in characteristic `p` this is `P^φ(a^q)`, where `P^φ`
has the coefficients of `P` raised to the power `q`. The Frobenius map is injective, so `P^φ` has
the support of `P`, and the Gauss norm of `P^φ` at `c^q` is the `q`-th power of that of `P` at `c`.
Taking `q`-th roots in `ℝ≥0` gives the claim. For `isPolydiscAut_linear`, the inverse is the linear
map of `M⁻¹ = det(M)⁻¹ adj(M)`, whose entries have `|·| ≤ 1` since the adjugate is a matrix over the
ring `{|x| ≤ 1}`. The last lemma combines the three with the strict perturbation lemma
`Charts.isGaussTuple_of_strict_perturbation`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}

/-- **Powers of a Gauss tuple.** If `a` is a Gauss tuple of radii `c` over `F` and `n ≠ 0`, then
`a^n` is a Gauss tuple of radii `c^n` over `F`. -/
theorem IsGaussTuple.pow {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0} (h : IsGaussTuple F a c)
    {n : ℕ} (hn : n ≠ 0) : IsGaussTuple F (fun i => a i ^ n) (fun i => c i ^ n) := fun P => by
  classical
  have e := h (expand n P)
  rw [aeval_expand, support_expand _ hn, Finset.sup_image] at e
  change absVal (aeval (a ^ n) P) = _
  rw [e]
  refine Finset.sup_congr rfl fun d _ => ?_
  simp only [Function.comp_apply, coeff_expand_smul (hp := hn), Finsupp.prod,
    Finsupp.support_smul_eq hn, Finsupp.smul_apply, smul_eq_mul, pow_mul]

/-- **Frobenius descent of Gauss tuples.** In characteristic `p`, if `a^q` is a Gauss tuple of
radii `c^q` over `F` with `q = p^m`, then `a` is a Gauss tuple of radii `c` over `F`. -/
theorem IsGaussTuple.of_pow {p : ℕ} [Fact p.Prime] [CharP (HahnSeries ℝ κ) p] {m : ℕ}
    {a : ι → HahnSeries ℝ κ} {c : ι → ℝ≥0}
    (h : IsGaussTuple F (fun i => a i ^ p ^ m) (fun i => c i ^ p ^ m)) :
    IsGaussTuple F a c := fun P => by
  classical
  have hp : p.Prime := Fact.out
  have : ExpChar (HahnSeries ℝ κ) p := ExpChar.prime hp
  have : ExpChar F p := ExpChar.prime hp
  have hq : p ^ m ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hcomp : (algebraMap F (HahnSeries ℝ κ)).comp (iterateFrobenius F p m) =
      (iterateFrobenius (HahnSeries ℝ κ) p m).comp (algebraMap F (HahnSeries ℝ κ)) :=
    RingHom.ext fun x => by simp [iterateFrobenius_def]
  have hev : aeval (fun i => a i ^ p ^ m) (map (iterateFrobenius F p m) P) =
      aeval a P ^ p ^ m := by
    change _ = iterateFrobenius (HahnSeries ℝ κ) p m (aeval a P)
    rw [aeval_def, aeval_def, eval₂_map, hcomp, eval₂_comp_left]
    rfl
  have key : absVal (aeval a P) ^ p ^ m = (P.support.sup fun d =>
      absVal (P.coeff d : HahnSeries ℝ κ) * d.prod fun i e => c i ^ e) ^ p ^ m := by
    rw [← map_pow, ← hev, h, support_map_of_injective P (iterateFrobenius F p m).injective]
    refine (Finset.sup_congr rfl fun d _ => ?_).trans
      (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : ℝ≥0 => x ^ p ^ m)
        (fun x y hxy => pow_le_pow_left₀ zero_le hxy _) (by simp [hp.ne_zero])).symm
    simp only [Function.comp_apply, coeff_map, iterateFrobenius_def, SubmonoidClass.coe_pow,
      map_pow, mul_pow, Finsupp.prod]
    rw [← Finset.prod_pow]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  exact (pow_left_inj₀ zero_le zero_le hq).1 key

/-- **Linear automorphisms of a polydisc.** If `M` is a matrix over `F` with `|M i j| ≤ 1` and
`|det M| = 1`, then `Y ↦ M Y` is an automorphism of the polydisc of constant radius `r`. -/
theorem isPolydiscAut_linear [Fintype ι] [DecidableEq ι] {r : ℝ≥0} {M : Matrix ι ι F}
    (hM : ∀ i j, absVal (M i j : HahnSeries ℝ κ) ≤ 1)
    (hdet : absVal (M.det : HahnSeries ℝ κ) = 1) :
    IsPolydiscAut (fun _ => r) fun i => ∑ j, C (M i j) * X j := by
  have hn : ∀ N : Matrix ι ι F, (∀ i j, absVal (N i j : HahnSeries ℝ κ) ≤ 1) → ∀ i,
      gaussNorm (∑ j, C (N i j) * X j) (fun _ => r) ≤ r := fun N hN i =>
    gaussNorm_sum_le _ _ fun j _ => by
      rw [C_mul_X_eq_monomial, gaussNorm_monomial, Finsupp.prod_single_index (by simp), pow_one]
      exact mul_le_of_le_one_left zero_le (hN i j)
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 fun h0 => by
    rw [h0, ZeroMemClass.coe_zero, map_zero] at hdet
    exact zero_ne_one hdet
  have hT : ∀ (A : Matrix ι ι F) i, ∑ j, C (A i j) * X j = A.toMvPolynomial i := fun A i => by
    simp only [Matrix.toMvPolynomial, C_mul_X_eq_monomial]
  have hcomp : ∀ A B : Matrix ι ι F, ∀ i,
      bind₁ (fun j => ∑ l, C (B j l) * X l) (∑ j, C (A i j) * X j) =
        ∑ l, C ((A * B) i l) * X l := fun A B i => by
    rw [show (fun j => ∑ l, C (B j l) * X l) = B.toMvPolynomial from funext (hT B), hT A,
      hT (A * B), Matrix.toMvPolynomial_mul]
  refine ⟨fun i => by simp, hn M hM, fun i => ∑ j, C (M⁻¹ i j) * X j,
    hn _ (Polydisc.valuation_inv_apply_le_one
      (w := absVal.comap (algebraMap F (HahnSeries ℝ κ))) hM hdet), fun i => ?_, fun i => ?_⟩
  · beta_reduce
    rw [hcomp, Matrix.nonsing_inv_mul M hu]
    simp [Matrix.one_apply, apply_ite (⇑(C : F →+* MvPolynomial ι F)), ite_mul]
  · beta_reduce
    rw [hcomp, Matrix.mul_nonsing_inv M hu]
    simp [Matrix.one_apply, apply_ite (⇑(C : F →+* MvPolynomial ι F)), ite_mul]

/-- **Gauss tuples through a Frobenius twisted linear change.** Let `y` be a Gauss tuple of radius
`R` over `F`, `M` a matrix over `F` with `|M i j| ≤ 1` and `|det M| = 1`, and `q = p^D` in
characteristic `p`. If `s^q = M y^q + δ` with `|δ_i| < R^q`, then `s` is a Gauss tuple of radius
`R` over `F`. -/
theorem isGaussTuple_of_pow_eq_mulVec_add {p : ℕ} [Fact p.Prime] [CharP (HahnSeries ℝ κ) p]
    [Fintype ι] [DecidableEq ι] {y s δ : ι → HahnSeries ℝ κ} {R : ℝ≥0}
    (hy : IsGaussTuple F y fun _ => R) {M : Matrix ι ι F}
    (hM : ∀ i j, absVal (M i j : HahnSeries ℝ κ) ≤ 1)
    (hdet : absVal (M.det : HahnSeries ℝ κ) = 1) {D : ℕ}
    (hs : ∀ i, s i ^ p ^ D =
      (M.map ((↑) : F → HahnSeries ℝ κ)).mulVec (fun j => y j ^ p ^ D) i + δ i)
    (hδ : ∀ i, absVal (δ i) < R ^ p ^ D) : IsGaussTuple F s fun _ => R := by
  have hq : p ^ D ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have ha := (hy.pow hq).aeval_of_isPolydiscAut (isPolydiscAut_linear (r := R ^ p ^ D) hM hdet)
  have hae : ∀ i, aeval (fun j => y j ^ p ^ D) (∑ j, C (M i j) * X j) =
      (M.map ((↑) : F → HahnSeries ℝ κ)).mulVec (fun j => y j ^ p ^ D) i := fun i => by
    simp [Matrix.mulVec, dotProduct, IntermediateField.algebraMap_apply]
  have hpos : ∀ i, 0 < R ^ p ^ D := fun i => lt_of_le_of_lt zero_le (hδ i)
  set θm : ℝ≥0 := Finset.univ.sup fun i => absVal (δ i) / R ^ p ^ D
  have hθ : θm < 1 := (Finset.sup_lt_iff (by simp)).2 fun i _ => (div_lt_one (hpos i)).2 (hδ i)
  refine IsGaussTuple.of_pow (p := p) (m := D) (isGaussTuple_of_strict_perturbation ha
    (c₀ := fun i => s i ^ p ^ D) (fun i => ?_) hθ)
  have h1 : absVal (aeval (fun j => y j ^ p ^ D) (∑ j, C (M i j) * X j)) = R ^ p ^ D :=
    ha.absVal_eq i
  change absVal (s i ^ p ^ D - aeval (fun j => y j ^ p ^ D) (∑ j, C (M i j) * X j)) ≤
    θm * absVal (aeval (fun j => y j ^ p ^ D) (∑ j, C (M i j) * X j))
  rw [h1, hae, hs i, add_sub_cancel_left, ← div_le_iff₀ (hpos i)]
  exact Finset.le_sup (f := fun i => absVal (δ i) / R ^ p ^ D) (Finset.mem_univ i)

end Singularity.Charts
