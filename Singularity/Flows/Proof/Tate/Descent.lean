/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Singularity.Flows.Proof.Tate.ArcBound
import Singularity.Flows.Proof.Tate.FibreSpectrum

/-!
# Descent of a function constant on the fibres of a distinguished series

For the leaf route of Statement F (issue #1434, item R-W), let `E` be a complete ultrametric normed
field, algebraically closed of characteristic `p`, and `H` a series in one variable that is
distinguished of degree `D` with tail bound `0 < θ < 1`. If a restricted series `f` takes the same
value at any two points of the closed unit disc where `H` takes the same value, then a power
`f ^ q` with `q = p ^ v` and `v` the exponent of `p` in `D` is a restricted series in `H`: there is
`b` in `E⟨T⟩` with `b(H(μ)) = f(μ) ^ q`. This is `Singularity.Tate.FibreDescent`.

## Main results

* `Singularity.Nat.choose_pow_mul_not_dvd`: `p` does not divide `C(D, q)` when `q` is the exact
  power of `p` dividing `D > 0`.
* `Singularity.Tate.IsDistinguished.exists_mem_fibre`: the series `h` has a zero on the closed
  unit disc.
* `Singularity.Tate.IsDistinguished.charpoly_eq_X_sub_C_pow`: a matrix of multiplication by `f`
  on `E⟨X⟩ / (h)` in the basis `1, X, ..., X^(D-1)` has characteristic polynomial `(X - a)^D`
  when `f` takes the value `a` at every zero of `h` on the closed unit disc.
* `Singularity.Tate.exists_pow_comp_of_fibreConst`: the descent `FibreDescent p E`.

## Proof

Divide `f X^j` by `H` for `j < D`: `f X^j = ∑_{i < D} M_ij(H) X^i` with `M_ij` in `E⟨T⟩`. For
`‖y‖ < 1` the fibre algebra `E⟨X⟩ / (H - y)` has the basis `1, X, ..., X^(D-1)`, and since
`c(H) - c(y)` is a multiple of `H - y`, the matrix `M(y)` is the matrix of multiplication by `f`.
Each root `r` of its characteristic polynomial is in the spectrum of the class of `f`. That class is
`g([X])` for the polynomial `g = ∑ M_i0(y) X^i`, so by the spectral mapping theorem `r = g(μ)` for
some `μ` in the spectrum of `[X]`, which is a zero of `H - y` on the closed unit disc. Evaluation at
`μ` factors through the fibre algebra, so `g(μ) = f(μ)`, and fibre constancy makes all roots one
value `a`. Hence the characteristic polynomial is `(X - a)^D`, and the coefficient of
`X^(D - q)` is `(-a)^q C(D, q)`. By Lucas's theorem `C(D, q)` is prime to `p`, and the
characteristic polynomial of `M(y)` is that of `M` with coefficients evaluated at `y`, so
`b = (-1)^q C(D, q)⁻¹` times the coefficient of `X^(D - q)` in the characteristic polynomial of
`M` works.
-/

open MvPowerSeries Polydisc
open scoped Polynomial

namespace Singularity

/-- **Lucas input.** If `q = p ^ v` is the exact power of the prime `p` dividing `D > 0`, then `p`
does not divide `C(D, q)`: it is `D / q` modulo `p`. -/
theorem Nat.choose_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) (D : ℕ) (hD : 0 < D) :
    ¬ p ∣ D.choose (p ^ D.factorization p) := by
  have := Fact.mk hp
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := D.factorization p)
    (a := D / p ^ D.factorization p) (b := 1)
  rw [Nat.ordProj_mul_ordCompl_eq_self, mul_one, Nat.choose_one_right] at h
  exact fun hd => Nat.not_dvd_ordCompl hp hD.ne' ((Nat.ModEq.dvd_iff h dvd_rfl).1 hd)

namespace Tate

variable {E : Type*} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

namespace IsDistinguished

variable {D : ℕ} {θ : ℝ} {h : tateAlgebra E (Fin 1)}

/-- For `h` distinguished of degree `D > 0`, the class of `X` in `E⟨X⟩ / (h)` has nonempty
spectrum, since the quotient is a nonzero finite dimensional algebra over `E`. -/
theorem spectrum_mk_X_nonempty [IsAlgClosed E]
    (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (spectrum E (Ideal.Quotient.mk (Ideal.span {h}) tateX)).Nonempty := by
  have : Nontrivial (tateAlgebra E (Fin 1) ⧸ Ideal.span {h}) :=
    nontrivial_of_ne _ _ ((hh.quotientBasis hθ0 hθ1).ne_zero ⟨0, hh.pos_degree⟩)
  have : FiniteDimensional E (tateAlgebra E (Fin 1) ⧸ Ideal.span {h}) :=
    Module.Finite.of_basis (hh.quotientBasis hθ0 hθ1)
  exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional E _

/-- A distinguished `h` has a zero on the closed unit disc. -/
theorem exists_mem_fibre [IsAlgClosed E]
    (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ μ : E, ‖μ‖ ≤ 1 ∧ eval (fun _ => μ) (h : MvPowerSeries (Fin 1) E) = 0 := by
  obtain ⟨μ, hμ⟩ := hh.spectrum_mk_X_nonempty hθ0 hθ1
  exact ⟨μ, norm_le_one_and_eval_eq_zero_of_mem_spectrum hμ⟩

/-- **The characteristic polynomial on a fibre.** Let `A` be the matrix of multiplication by `F`
on `E⟨X⟩ / (h)` in the basis `1, X, ..., X^(D-1)`. If `F` takes the value `a` at every zero of `h`
on the closed unit disc, then the characteristic polynomial of `A` is `(X - a)^D`. -/
theorem charpoly_eq_X_sub_C_pow [IsAlgClosed E]
    (hh : IsDistinguished (h : MvPowerSeries (Fin 1) E) D θ) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {F : tateAlgebra E (Fin 1)} {A : Matrix (Fin D) (Fin D) E}
    (hA : ∀ j : Fin D, Ideal.Quotient.mk (Ideal.span {h}) (F * tateX ^ (j : ℕ)) =
      ∑ i, A i j • Ideal.Quotient.mk (Ideal.span {h}) (tateX ^ (i : ℕ)))
    {a : E} (ha : ∀ μ : E, ‖μ‖ ≤ 1 → eval (fun _ => μ) (h : MvPowerSeries (Fin 1) E) = 0 →
      eval (fun _ => μ) (F : MvPowerSeries (Fin 1) E) = a) :
    A.charpoly = (Polynomial.X - Polynomial.C a) ^ D := by
  classical
  have hD := hh.pos_degree
  have hL : Algebra.leftMulMatrix (hh.quotientBasis hθ0 hθ1)
      (Ideal.Quotient.mk (Ideal.span {h}) F) = A := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, quotientBasis_apply, ← map_mul, hA j]
    simp only [← quotientBasis_apply hh hθ0 hθ1, Module.Basis.repr_sum_self]
  -- the class of `F` is a polynomial in the class of `X`
  set g : E[X] := ∑ i : Fin D, Polynomial.C (A i ⟨0, hD⟩) * Polynomial.X ^ (i : ℕ) with hg
  have hF : Ideal.Quotient.mk (Ideal.span {h}) F =
      Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {h}) tateX) g := by
    have h0 := hA ⟨0, hD⟩
    simp only [Fin.val_mk, pow_zero, mul_one] at h0
    rw [h0, hg, map_sum]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  -- at a zero `μ` of `h`, evaluation factors through the quotient, so `g(μ) = F(μ) = a`
  have hev : ∀ μ : E, ‖μ‖ ≤ 1 → eval (fun _ => μ) (h : MvPowerSeries (Fin 1) E) = 0 →
      g.eval μ = a := fun μ hμ hμh => by
    let ψ := Ideal.Quotient.liftₐ (Ideal.span {h}) (evalAlgHom (fun _ : Fin 1 => μ) fun _ => hμ)
      fun x hx => by
        obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        rw [map_mul]
        exact mul_eq_zero_of_right _ hμh
    have h1 := congrArg ψ hF
    rw [← Polynomial.aeval_algHom_apply] at h1
    simp only [ψ, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk, AlgHom.coe_toRingHom] at h1
    have hX : evalAlgHom (fun _ : Fin 1 => μ) (fun _ => hμ) tateX = μ := eval_X _ 0
    rw [hX, Polynomial.coe_aeval_eq_eval] at h1
    rw [← h1]
    exact ha μ hμ hμh
  -- every root of the characteristic polynomial is `a`
  have hmonic := A.charpoly_monic
  have hroot : ∀ r ∈ A.charpoly.roots, r = a := fun r hr => by
    have hr' : r ∈ spectrum E (Algebra.leftMulMatrix (hh.quotientBasis hθ0 hθ1)
        (Ideal.Quotient.mk (Ideal.span {h}) F)) := by
      rw [hL, Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact (Polynomial.mem_roots hmonic.ne_zero).1 hr
    have hr'' := AlgHom.spectrum_apply_subset _ _ hr'
    rw [hF, spectrum.map_polynomial_aeval_of_nonempty _ _
      (hh.spectrum_mk_X_nonempty hθ0 hθ1)] at hr''
    obtain ⟨μ, hμ, rfl⟩ := hr''
    obtain ⟨hμ1, hμh⟩ := norm_le_one_and_eval_eq_zero_of_mem_spectrum hμ
    exact hev μ hμ1 hμh
  have hcard : Multiset.card A.charpoly.roots = A.charpoly.natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  have hdeg : A.charpoly.natDegree = D := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard,
    Multiset.eq_replicate.2 ⟨hcard.trans hdeg, hroot⟩, Multiset.map_replicate,
    Multiset.prod_replicate]

end IsDistinguished

/-- **Descent along a distinguished series.** Over an algebraically closed complete ultrametric
field of characteristic `p`, a restricted `f` constant on the fibres of a distinguished `H` on the
closed unit disc has `f ^ q = b(H)` on the disc, for `q = p ^ v` the exact power of `p` dividing the
degree of `H` and some `b` in `E⟨T⟩`. -/
theorem exists_pow_comp_of_fibreConst {p : ℕ} [CharP E p] [Fact p.Prime] [IsAlgClosed E] :
    FibreDescent p E := by
  classical
  intro H D θ hH hθ0 hθ1 _ f hfR hf
  have hD := hH.pos_degree
  have hτ : IsAdmissibleSubst 1 (fun _ : Fin 1 => H) :=
    fun _ => ⟨hH.norm_coeff_le_one, hH.norm_constantCoeff_lt.le⟩
  obtain ⟨Ht, hHt⟩ : ∃ Ht : tateAlgebra E (Fin 1), (Ht : MvPowerSeries (Fin 1) E) = H :=
    ⟨⟨H, hH.restricted⟩, rfl⟩
  set φ := compAlgHom hτ (fun _ => hH.restricted) with hφ
  have hφX : φ tateX = Ht := Subtype.ext (by
    rw [hHt]
    show comp NormedField.valuation _ (X 0) = H
    rw [← MvPolynomial.coe_X, comp_coe_valuation, MvPolynomial.aeval_X])
  -- divide `f X^j` by `H`
  have hdiv : ∀ j : Fin D, ∃ c : Fin D → tateAlgebra E (Fin 1),
      ⟨f, hfR⟩ * tateX ^ (j : ℕ) = ∑ i, φ (c i) * tateX ^ (i : ℕ) := fun j => by
    set g : tateAlgebra E (Fin 1) := ⟨f, hfR⟩ * tateX ^ (j : ℕ)
    obtain ⟨c, hcR, -, hc⟩ := hH.exists_eq_sum_comp hθ0 hθ1 g.2
      (norm_coeff_le_supNorm (IsRestrictedSeries.isBoundedSeries g.2))
    exact ⟨fun i => ⟨c i, hcR i⟩, Subtype.ext (hc.trans (by rw [Finset.sum_range]; push_cast; rfl))⟩
  choose c hc using hdiv
  set M : Matrix (Fin D) (Fin D) (tateAlgebra E (Fin 1)) := Matrix.of fun i j => c j i with hM
  set q := p ^ D.factorization p with hq
  have hqD : q ≤ D := Nat.ordProj_le p hD.ne'
  have hu : ((-1) ^ q * (D.choose q : E)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (by rw [Ne, CharP.cast_eq_zero_iff E p]; exact Nat.choose_pow_mul_not_dvd Fact.out D hD)
  set b : tateAlgebra E (Fin 1) :=
    M.charpoly.coeff (D - q) * algebraMap E _ ((-1) ^ q * (D.choose q : E))⁻¹ with hb
  refine ⟨D.factorization p, b, IsRestrictedSeries.isBoundedSeries b.2, fun y hy => ?_⟩
  -- the fibre over `y`
  have hh : IsDistinguished ((Ht - algebraMap E _ y : tateAlgebra E (Fin 1)) :
      MvPowerSeries (Fin 1) E) D θ := by
    convert hH.sub_C hy using 1
    simp [hHt, MvPowerSeries.algebraMap_apply]
  have hfib : ∀ μ : E, (hμ : ‖μ‖ ≤ 1) → (evalAlgHom (fun _ : Fin 1 => μ) (fun _ => hμ)
      (Ht - algebraMap E _ y) = 0 ↔ eval (fun _ => μ) H = y) := fun μ hμ => by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero, ← hHt]
    rfl
  -- `c(H)` is `c(y)` modulo `H - y`
  have hmod : ∀ g, Ideal.Quotient.mk (Ideal.span {Ht - algebraMap E _ y}) (φ g) =
      algebraMap E _ (evalAlgHom (fun _ : Fin 1 => y) (fun _ => hy.le) g) := fun g => by
    obtain ⟨K, hK⟩ := exists_eq_eval_add_mul g hy.le
    conv_lhs => rw [hK]
    rw [map_add, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes, hφX, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul, add_zero,
      Ideal.Quotient.mk_algebraMap]
    rfl
  have hA : ∀ j : Fin D, Ideal.Quotient.mk (Ideal.span {Ht - algebraMap E _ y})
      (⟨f, hfR⟩ * tateX ^ (j : ℕ)) = ∑ i, (M.map (evalAlgHom (fun _ : Fin 1 => y)
        (fun _ => hy.le))) i j • Ideal.Quotient.mk (Ideal.span {Ht - algebraMap E _ y})
          (tateX ^ (i : ℕ)) := fun j => by
    rw [hc j, map_sum]
    simp only [map_mul, hmod, Algebra.smul_def, Matrix.map_apply, hM, Matrix.of_apply]
  obtain ⟨μ0, hμ0, hμ0h⟩ := hh.exists_mem_fibre hθ0 hθ1
  have hP := hh.charpoly_eq_X_sub_C_pow hθ0 hθ1 hA (a := eval (fun _ => μ0) f)
    fun μ hμ hμh => hf (fun _ => μ) (fun _ => μ0) hμ hμ0
      (((hfib μ hμ).1 hμh).trans ((hfib μ0 hμ0).1 hμ0h).symm)
  -- read off the coefficient of `X^(D - q)`
  have h2 : M.charpoly.map (evalAlgHom (fun _ : Fin 1 => y) (fun _ => hy.le)).toRingHom =
      (Polynomial.X - Polynomial.C (eval (fun _ => μ0) f)) ^ D := by
    rw [← Matrix.charpoly_map]
    exact hP
  have h3 : (M.charpoly.map (evalAlgHom (fun _ : Fin 1 => y) (fun _ => hy.le)).toRingHom).coeff
      (D - q) = (-eval (fun _ => μ0) f) ^ q * (D.choose q : E) := by
    rw [h2, sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow,
      Nat.sub_sub_self hqD, Nat.choose_symm hqD]
  rw [Polynomial.coeff_map] at h3
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h3
  refine ⟨fun _ => μ0, hμ0, (hfib μ0 hμ0).1 hμ0h, ?_⟩
  show evalAlgHom (fun _ : Fin 1 => y) (fun _ => hy.le) b = _
  rw [hb, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, h3, neg_pow,
    show ∀ u v w : E, u * v * w * (u * w)⁻¹ = v * (u * w * (u * w)⁻¹) from
      fun u v w => by ring, mul_inv_cancel₀ hu, mul_one]

end Tate

end Singularity
