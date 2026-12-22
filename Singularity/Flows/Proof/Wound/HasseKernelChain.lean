/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.HasseKernelSetting

/-!
# The chain rule and the projection for the kernel layers

This file is part of item F36 of the plan for the proof of Statement F (issue #1434), the generic form of the kernel layers of item A3 (rule R1a of the W10 paper, §7 of the A0 spike).
In the layer setting of an iterative Hasse-Schmidt map `θ` (`Singularity/Flows/Proof/Wound/HasseKernelSetting.lean`), the derivation `D = θ_{p^k}` of the kernel of level `k` satisfies the Leibniz rule and the chain rule for polynomials and series in series of the kernel of level `k`, and it kills the projection `Σ_(i<p) (-y)^i E^i f / i!` for `E = g θ_(p^k)` when `g θ_(p^k)(y) = 1`.

## Main results

* `Singularity.HasseSchmidtMap.IsLayerSetting.coeff_pow_mul`: the Leibniz rule for `θ_(p^k)` on the kernel of level `k`.
* `Singularity.HasseSchmidtMap.IsLayerSetting.coeff_pow_subst`: the chain rule for `θ_(p^k)` on the kernel of level `k`.
* `Singularity.HasseSchmidtMap.IsLayerSetting.coeff_layerProj`: `θ_(p^k)` kills the projection.

## Proof

The chain rule holds for polynomials by the Leibniz rule, and for series since `θ_m` lowers orders by at most `m`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace HasseSchmidtMap

variable {P : Type*} [Field P] {d : ℕ} {p : ℕ}

namespace IsLayerSetting

variable {θ : HasseSchmidtMap (MvPowerSeries (Fin d) P)} (hθ : θ.IsLayerSetting)
include hθ

/-- The Leibniz rule for `θ_(p^k)` on the kernel of level `k`. -/
theorem coeff_pow_mul [Fact p.Prime] {k : ℕ} {f g : MvPowerSeries (Fin d) P}
    (hf : θ.IsKernel p k f) (hg : θ.IsKernel p k g) :
    θ.coeff (p ^ k) (f * g) =
      f * θ.coeff (p ^ k) g + g * θ.coeff (p ^ k) f :=
  congrArg Subtype.val ((hθ.layerDerivation p k).leibniz ⟨f, hf⟩ ⟨g, hg⟩)

/-- The chain rule for `θ_(p^k)` and a polynomial in series of the kernel of level `k`. -/
private theorem coeff_aeval [Fact p.Prime] {k r : ℕ}
    {c : Fin (r + 1) → MvPowerSeries (Fin d) P} (hck : ∀ l, θ.IsKernel p k (c l))
    (Q : MvPolynomial (Fin (r + 1)) P) :
    θ.IsKernel p k (MvPolynomial.aeval c Q) ∧ θ.coeff (p ^ k) (MvPolynomial.aeval c Q) =
      ∑ l, MvPolynomial.aeval c (MvPolynomial.pderiv l Q) * θ.coeff (p ^ k) (c l) := by
  have hp : p.Prime := Fact.out
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C]
    refine ⟨hθ.mem_kernelSubalgebra.1
      ((θ.kernelSubalgebra p hθ.fixesConstants k).algebraMap_mem a), ?_⟩
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      hθ.fixesConstants (p ^ k) a, ite_eq_right (pow_pos hp.pos k).ne']
    simp
  | add Q Q' hQ hQ' =>
    rw [map_add]
    refine ⟨hθ.mem_kernelSubalgebra.1 (add_mem (hθ.mem_kernelSubalgebra.2 hQ.1)
      (hθ.mem_kernelSubalgebra.2 hQ'.1)), ?_⟩
    simp only [map_add, hQ.2, hQ'.2, add_mul, Finset.sum_add_distrib]
  | mul_X Q m hQ =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine ⟨hθ.mem_kernelSubalgebra.1 (mul_mem (hθ.mem_kernelSubalgebra.2 hQ.1)
      (hθ.mem_kernelSubalgebra.2 (hck m))), ?_⟩
    have hX : ∑ l, MvPolynomial.aeval c (MvPolynomial.pderiv l
        (MvPolynomial.X m : MvPolynomial (Fin (r + 1)) P)) * θ.coeff (p ^ k) (c l) =
          θ.coeff (p ^ k) (c m) := by
      rw [Finset.sum_eq_single m (fun l _ hl => by
          rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hl), map_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ m) h), MvPolynomial.pderiv_X_self, map_one, one_mul]
    have e : ∀ l, MvPolynomial.aeval c (MvPolynomial.pderiv l (Q * MvPolynomial.X m)) *
        θ.coeff (p ^ k) (c l) =
          MvPolynomial.aeval c (MvPolynomial.pderiv l Q) * θ.coeff (p ^ k) (c l) * c m +
          MvPolynomial.aeval c Q * (MvPolynomial.aeval c (MvPolynomial.pderiv l
            (MvPolynomial.X m : MvPolynomial (Fin (r + 1)) P)) * θ.coeff (p ^ k) (c l)) :=
      fun l => by
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
        ring
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hX, hθ.coeff_pow_mul hQ.1 (hck m), hQ.2]
    ring

/-- **The chain rule.** If the series `c_l` have constant terms `0` and lie in the kernel of level
`k`, then `θ_(p^k)(G(c)) = Σ_l (∂_l G)(c) θ_(p^k)(c_l)`. -/
theorem coeff_pow_subst [Fact p.Prime] {k r : ℕ}
    {c : Fin (r + 1) → MvPowerSeries (Fin d) P} (hc0 : ∀ l, constantCoeff (c l) = 0)
    (hck : ∀ l, θ.IsKernel p k (c l)) (G : MvPowerSeries (Fin (r + 1)) P) :
    θ.coeff (p ^ k) (subst c G) =
      ∑ l, subst c (pderiv l G) * θ.coeff (p ^ k) (c l) := by
  have hS := hasSubst_of_constantCoeff_zero hc0
  have hord (F : MvPowerSeries (Fin (r + 1)) P) : F.order ≤ (subst c F).order := by
    have h1 : (1 : ℕ∞) ≤ ⨅ l, (c l).order :=
      le_iInf fun l => one_le_order_iff_constCoeff_eq_zero.mpr (hc0 l)
    calc F.order = 1 * F.order := (one_mul _).symm
      _ ≤ (⨅ l, (c l).order) * F.order := mul_le_mul' h1 le_rfl
      _ ≤ (subst c F).order := le_order_subst hS F
  ext u
  set N := p ^ k + u.degree + 2 with hN
  set Q : MvPolynomial (Fin (r + 1)) P := truncTotal N G with hQ
  set R := G - (Q : MvPowerSeries (Fin (r + 1)) P) with hR
  have hRo : ((N : ℕ) : ℕ∞) ≤ R.order := nat_le_order fun d hd => by
    rw [hR, map_sub, MvPolynomial.coeff_coe, hQ, coeff_truncTotal _ hd, sub_self]
  have hpoly : θ.coeff (p ^ k) (subst c (Q : MvPowerSeries (Fin (r + 1)) P)) =
      ∑ l, subst c (pderiv l (Q : MvPowerSeries (Fin (r + 1)) P)) *
        θ.coeff (p ^ k) (c l) := by
    rw [subst_coe, (hθ.coeff_aeval hck Q).2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pderiv_coe, subst_coe]
  have h1 : MvPowerSeries.coeff u (θ.coeff (p ^ k) (subst c R)) = 0 :=
    hθ.coeff_coeff_eq_zero (p ^ k) (N := N) (fun v hv => coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast hv) (hRo.trans (hord R)))) (by omega)
  have h2 (l : Fin (r + 1)) :
      MvPowerSeries.coeff u (subst c (pderiv l R) * θ.coeff (p ^ k) (c l)) = 0 := by
    apply coeff_of_lt_order
    have h3 : ((p ^ k + u.degree + 1 : ℕ) : ℕ∞) ≤ (pderiv l R).order :=
      nat_le_order fun d hd => by
        rw [coeff_pderiv, coeff_of_lt_order, zero_mul]
        refine lt_of_lt_of_le ?_ hRo
        have : (d + Finsupp.single l 1).degree < N := by
          rw [map_add, Finsupp.degree_single]
          omega
        exact_mod_cast this
    refine lt_of_lt_of_le ?_ ((h3.trans (hord _)).trans (le_self_add.trans le_order_mul))
    exact_mod_cast (by omega : u.degree < p ^ k + u.degree + 1)
  have hG : G = (Q : MvPowerSeries (Fin (r + 1)) P) + R := (add_sub_cancel _ _).symm
  rw [hG, subst_add hS, map_add, hpoly, map_add, h1, add_zero]
  simp only [map_add (pderiv _), subst_add hS, add_mul, Finset.sum_add_distrib]
  rw [map_add,
    map_sum (MvPowerSeries.coeff u) (fun l => subst c (pderiv l R) * θ.coeff (p ^ k) (c l)),
    Finset.sum_eq_zero fun l _ => h2 l, add_zero]

variable (p) in
/-- On the kernel of level `k`, `E` is the derivation `g D`. -/
private theorem coe_smul_layerDerivation_pow_apply [Fact p.Prime] {k : ℕ}
    (g f : θ.kernelSubalgebra p hθ.fixesConstants k) (i : ℕ) :
    (((g • hθ.layerDerivation p k).toLinearMap ^ i) f : MvPowerSeries (Fin d) P) =
      (θ.layerOp p k g)^[i] f := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]
    rfl

theorem isKernel_layerOp_iterate [Fact p.Prime] {k : ℕ} {g f : MvPowerSeries (Fin d) P}
    (hg : θ.IsKernel p k g) (hf : θ.IsKernel p k f) (i : ℕ) :
    θ.IsKernel p k ((θ.layerOp p k g)^[i] f) := by
  rw [← hθ.coe_smul_layerDerivation_pow_apply p ⟨g, hg⟩ ⟨f, hf⟩ i]
  exact Subtype.prop _

theorem isKernel_layerProj [Fact p.Prime] {k : ℕ} {y g f : MvPowerSeries (Fin d) P}
    (hy : θ.IsKernel p k y) (hg : θ.IsKernel p k g) (hf : θ.IsKernel p k f) :
    θ.IsKernel p k (θ.layerProj p k y g f) :=
  sum_mem fun i _ => Subalgebra.smul_mem _ (mul_mem (pow_mem (neg_mem
    (hθ.mem_kernelSubalgebra.2 hy)) i) (hθ.mem_kernelSubalgebra.2
      (hθ.isKernel_layerOp_iterate hg hf i))) _

/-- If `g θ_(p^k)(y) = 1`, then `θ_(p^k)` kills the projection `Σ_(i<p) (-y)^i E^i f / i!`. -/
theorem coeff_layerProj [ExpChar P p] [Fact p.Prime] {k : ℕ} {y g f : MvPowerSeries (Fin d) P}
    (hy : θ.IsKernel p k y) (hg : θ.IsKernel p k g) (hf : θ.IsKernel p k f)
    (hgy : g * θ.coeff (p ^ k) y = 1) :
    θ.coeff (p ^ k) (θ.layerProj p k y g f) = 0 := by
  have hp : p.Prime := Fact.out
  have : CharP P p := (expChar_prime_iff (R := P) hp).1 inferInstance
  have : CharP (θ.kernelSubalgebra p hθ.fixesConstants k) p :=
    charP_of_injective_algebraMap
      (algebraMap P (θ.kernelSubalgebra p hθ.fixesConstants k)).injective p
  have : IsDomain (MvPowerSeries (Fin d) P) := NoZeroDivisors.to_isDomain _
  obtain ⟨y, rfl⟩ : ∃ y' : θ.kernelSubalgebra p hθ.fixesConstants k,
      (y' : MvPowerSeries (Fin d) P) = y :=
    ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g' : θ.kernelSubalgebra p hθ.fixesConstants k,
      (g' : MvPowerSeries (Fin d) P) = g :=
    ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f' : θ.kernelSubalgebra p hθ.fixesConstants k,
      (f' : MvPowerSeries (Fin d) P) = f :=
    ⟨⟨f, hf⟩, rfl⟩
  have hgy' : g * hθ.layerDerivation p k y = 1 := Subtype.ext hgy
  have h0 := derivation_apply_sum_neg_pow_mul_eq_zero p (g • hθ.layerDerivation p k)
    (derivation_smul_pow_char_eq_zero p (hθ.layerDerivation p k) (hθ.layerDerivation_pow_char p k)
      hgy')
    (y := y) (by rw [Derivation.smul_apply, smul_eq_mul, hgy']) f
  rw [Derivation.smul_apply, smul_eq_mul] at h0
  set F : θ.kernelSubalgebra p hθ.fixesConstants k := ∑ i ∈ Finset.range p, ((i.factorial : P)⁻¹) •
    ((-y) ^ i * ((g • hθ.layerDerivation p k).toLinearMap ^ i) f) with hFdef
  have hF : θ.layerProj p k y g f = (F : MvPowerSeries (Fin d) P) := by
    rw [hFdef, layerProj, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.coe_smul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg,
      hθ.coe_smul_layerDerivation_pow_apply p]
  have hDF : hθ.layerDerivation p k F = 0 := by
    calc hθ.layerDerivation p k F = (g * hθ.layerDerivation p k y) * hθ.layerDerivation p k F := by
          rw [hgy', one_mul]
      _ = 0 := by rw [mul_comm g, mul_assoc, h0, mul_zero]
  rw [hF, ← hθ.coe_layerDerivation p]
  exact congrArg Subtype.val hDF

end IsLayerSetting

end HasseSchmidtMap

end Singularity
