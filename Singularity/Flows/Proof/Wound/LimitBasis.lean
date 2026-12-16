/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Flows.Proof.Large.RescaledMatrix
import Singularity.Flows.Proof.Level.Isometric.SupField
import Singularity.Flows.Proof.Wound.EtaleDefs

/-!
# Values and orthonormal `p`-bases in the rescaled ultralimit

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input ET2 (the
distance bound of a wound frame). It collects the facts about the rescaled ultralimit
`Singularity.LargeField.Rescaled.Lim w t U` that the proof of ET2 feeds into
`Singularity.Wound.UnitriangularNormLeOneOfWound`. The file lives under `Wound` because the last
result is stated with `Singularity.Wound.IsAlmostOrthonormalPBasis` from `Wound/EtaleDefs.lean`.

## Main results

* `Singularity.LargeField.Rescaled.limVal_residueLift`: the residue lift has value `1` on nonzero
  residues.
* `Singularity.LargeField.Rescaled.charP_lim`: the limit of fields of characteristic `p` has
  characteristic `p`.
* `Singularity.LargeField.Rescaled.exists_limVal_eq_forall_pow`: every value is taken by an
  element with all `p ^ e`-th roots, when this holds in each field.
* `Singularity.LargeField.Rescaled.isOrthonormalPBasis_mk_of_almost`: almost orthonormal
  `p`-bases with constants `R n` such that `R n ^ (1 / t n) → 1` have an orthonormal limit. The
  rescaled inequality `|a_J|^p ≤ R |∑ a_I^p u^I|` passes to the limit, and the coefficients of an
  expansion lie in the growth subring, so `Singularity.Polydisc.isOrthonormalPBasis_of_pow_le`
  applies to the top subfield.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology
open scoped NNReal

namespace Singularity.LargeField.Rescaled

universe u

variable {H : ℕ → Type u} [∀ n, Field (H n)] {w : ∀ n, Valuation (H n) ℝ≥0} {t : ℕ → ℝ}
  [hpos : Fact (∀ n, 0 < t n)] {U : Ultrafilter ℕ}

/-- A sequence whose rescaled value is `r` along `U` has value `r` in the limit. -/
theorem limVal_mk_of_eventually_eq {x : growth w t U} {r : ℝ≥0}
    (h : ∀ᶠ n in (U : Filter ℕ), scaled w t x n = r) : limVal w t U (mk x) = r :=
  (limVal_mk w t U x).trans (nu_eq w t U (tendsto_const_nhds.congr' (h.mono fun _ hn => hn.symm)))

/-- The residue lift has value `1` on nonzero residues. -/
theorem limVal_residueLift {E : Type*} [Field E] {v : Valuation E ℝ≥0} {T : ∀ n, E →+* H n}
    {hT : ∀ n x, w n (T n x) = v x} (ht : Tendsto t U (𝓝 0)) {x : LargeField.ResidueField v}
    (hx : x ≠ 0) : limVal w t U (residueLift T hT ht x) = 1 := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  have hy : v y = 1 := le_antisymm ((v.mem_valuationSubring_iff _).1 y.2) (not_lt.1 fun hlt =>
    hx ((IsLocalRing.residue_eq_zero_iff _).2 ((Valuation.mem_maximalIdeal_iff (v := v)).2 hlt)))
  rw [residueLift_residue]
  refine limVal_mk_of_eventually_eq (Eventually.of_forall fun n => ?_)
  show w n (T n y) ^ (t n)⁻¹ = 1
  rw [hT, hy, NNReal.one_rpow]

/-- The rescaled ultralimit of fields of characteristic `p` has characteristic `p`. -/
theorem charP_lim (p : ℕ) [Fact p.Prime] [∀ n, CharP (H n) p] : CharP (Lim w t U) p := by
  refine (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_
  have h : (p : growth w t U) = 0 :=
    growth_ext fun n => by rw [map_natCast, map_zero, CharP.cast_eq_zero]
  rw [← map_natCast (mk : growth w t U →+* Lim w t U) p, h, map_zero]

/-- Every value is the value in the limit of an element with all `p ^ e`-th roots, when every
value is the value of such an element in each `H n`. -/
theorem exists_limVal_eq_forall_pow {p : ℕ} (hp : 0 < p)
    (h : ∀ n (r : ℝ≥0), ∃ x : H n, w n x = r ∧ ∀ e : ℕ, ∃ y, y ^ p ^ e = x) (r : ℝ≥0) :
    ∃ x : Lim w t U, limVal w t U x = r ∧ ∀ e : ℕ, ∃ y, y ^ p ^ e = x := by
  choose x hxv hxr using fun n => h n (r ^ t n)
  have hX : (x : ∀ n, H n) ∈ growth w t U :=
    mem_growth_of_le w t U (C := r) (Eventually.of_forall fun n => (hxv n).le)
  refine ⟨mk ⟨x, hX⟩, limVal_mk_of_eventually_eq (Eventually.of_forall fun n => ?_), fun e => ?_⟩
  · show w n (x n) ^ (t n)⁻¹ = r
    rw [hxv, ← NNReal.rpow_mul, mul_inv_cancel₀ (hpos.out n).ne', NNReal.rpow_one]
  choose y hy using fun n => hxr n e
  have hY : (y : ∀ n, H n) ∈ growth w t U := by
    refine mem_growth_of_le w t U (C := max 1 r) (Eventually.of_forall fun n => ?_)
    by_contra hlt
    rw [not_le] at hlt
    have h1 : 1 ≤ max 1 r ^ t n := NNReal.one_le_rpow (le_max_left _ _) (hpos.out n).le
    have h2 := hlt.trans_le (le_self_pow₀ (h1.trans hlt.le) (pow_ne_zero e hp.ne'))
    rw [← map_pow, hy, hxv] at h2
    exact h2.not_ge (NNReal.rpow_le_rpow (le_max_right _ _) (hpos.out n).le)
  refine ⟨mk ⟨y, hY⟩, ?_⟩
  rw [← map_pow]
  exact congrArg mk (Subtype.ext (funext fun n => hy n))

section Basis

variable {p : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]

omit hpos in
/-- The inequality of an almost orthonormal `p`-basis, rescaled by `1 / t n`. -/
private theorem scaled_pow_le {R : ℕ → ℝ≥0} {a s : ∀ n, H n} {n : ℕ} (ht : 0 < t n)
    (h : w n (a n) ^ p ≤ R n * w n (s n)) :
    scaled w t a n ^ p ≤ R n ^ (t n)⁻¹ * scaled w t s n := by
  have h' := NNReal.rpow_le_rpow h (inv_nonneg.2 ht.le)
  rwa [NNReal.mul_rpow, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, mul_comm, NNReal.rpow_mul,
    NNReal.rpow_natCast] at h'

/-- The combination `∑_α a_α^p x^α` over the growth subring, at `n`. -/
private theorem evalAt_sum {u : ∀ n, σ → H n} {x : σ → growth w t U}
    (hx : ∀ s n, evalAt n (x s) = u n s) (a : (σ → Fin p) → growth w t U) (n : ℕ) :
    evalAt n (∑ α, a α ^ p * ∏ k, x k ^ (α k : ℕ)) =
      ∑ α, evalAt n (a α) ^ p * ∏ k, u n k ^ (α k : ℕ) := by
  simp only [map_sum, map_mul, map_pow, map_prod, hx]

variable {u : ∀ n, σ → H n} {R : ℕ → ℝ≥0}
  (hu : ∀ n, Wound.IsAlmostOrthonormalPBasis (w n) p (u n) (R n))
  (hR : Tendsto (fun n => R n ^ (t n)⁻¹) U (𝓝 1))
  {x : σ → growth w t U} (hx : ∀ s n, evalAt n (x s) = u n s)

include hu hR hx in
/-- The inequality of the almost orthonormal `p`-bases passes to the limit. -/
private theorem limVal_pow_le (a : (σ → Fin p) → Lim w t U) (α₀ : σ → Fin p) :
    limVal w t U (a α₀) ^ p ≤ limVal w t U (∑ α, a α ^ p * ∏ k, mk (x k) ^ (α k : ℕ)) := by
  choose A hA using fun α => Ideal.Quotient.mk_surjective (a α)
  set S := ∑ α, A α ^ p * ∏ k, x k ^ (α k : ℕ)
  have hS : mk S = ∑ α, a α ^ p * ∏ k, mk (x k) ^ (α k : ℕ) := by
    simp only [S, map_sum, map_mul, map_pow, map_prod, hA]
  rw [← hS, ← hA α₀]
  refine le_of_tendsto_of_tendsto' ((tendsto_limVal w t U (A α₀)).pow p)
    (by simpa using hR.mul (tendsto_limVal w t U S)) fun n => ?_
  refine scaled_pow_le (R := R) (s := (S : ∀ n, H n)) (hpos.out n) ?_
  have h := (hu n).2.2 (fun α => evalAt n (A α)) α₀
  rw [← evalAt_sum hx A n] at h
  exact h

include hu hR hx in
/-- Every element of the limit is a combination `∑_α a_α^p x^α`. -/
private theorem exists_eq_sum [Fact p.Prime] (y : Lim w t U) :
    ∃ a : (σ → Fin p) → Lim w t U, y = ∑ α, a α ^ p * ∏ k, mk (x k) ^ (α k : ℕ) := by
  obtain ⟨Y, rfl⟩ := Ideal.Quotient.mk_surjective y
  choose c hc using fun n => (hu n).2.1 ((Y : ∀ n, H n) n)
  obtain ⟨C, hC⟩ := Y.2
  have hR2 : ∀ᶠ n in (U : Filter ℕ), R n ^ (t n)⁻¹ ≤ 2 :=
    hR.eventually (ge_mem_nhds (by norm_num))
  have hA : ∀ α, (fun n => c n α) ∈ growth w t U := fun α =>
    ⟨max 1 (2 * C), (hC.and hR2).mono fun n hn => by
      have h := (scaled_pow_le (p := p) (a := fun n => c n α) (s := (Y : ∀ n, H n))
        (hpos.out n) (by rw [hc n]; exact (hu n).2.2 (c n) α)).trans (mul_le_mul' hn.2 hn.1)
      rcases le_or_gt (scaled w t (fun n => c n α) n) 1 with h1 | h1
      · exact h1.trans (le_max_left _ _)
      · exact (le_self_pow₀ h1.le (Fact.out : p.Prime).ne_zero).trans
          (h.trans (le_max_right _ _))⟩
  have hY : Y = ∑ α, (⟨_, hA α⟩ : growth w t U) ^ p * ∏ k, x k ^ (α k : ℕ) :=
    growth_ext fun n => by
      rw [evalAt_sum hx]
      exact hc n
  refine ⟨fun α => mk ⟨_, hA α⟩, ?_⟩
  rw [hY]
  simp only [map_sum, map_mul, map_pow, map_prod]

include hu hx in
/-- The limit family has value `1`. -/
private theorem limVal_mk_eq_one [Fact p.Prime] (hR : Tendsto (fun n => R n ^ (t n)⁻¹) U (𝓝 1))
    (s : σ) :
    limVal w t U (mk (x s)) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine le_antisymm (le_of_tendsto' (tendsto_limVal w t U (x s)) fun n => ?_) ?_
  · show w n (evalAt n (x s)) ^ (t n)⁻¹ ≤ 1
    rw [hx]
    exact NNReal.rpow_le_one ((hu n).1 s) (inv_nonneg.2 (hpos.out n).le)
  set e : σ → Fin p := Pi.single s 1
  have h := limVal_pow_le hu hR hx (fun α => if α = e then 1 else 0) e
  have hsum : ∑ α : σ → Fin p, (if α = e then (1 : Lim w t U) else 0) ^ p *
      ∏ k, mk (x k) ^ (α k : ℕ) = mk (x s) := by
    rw [Finset.sum_eq_single e
      (fun β _ hβ => by simp [hβ, (Fact.out : p.Prime).ne_zero])
      (by simp), ite_eq_left rfl, one_pow, one_mul, Finset.prod_eq_single s
      (fun k _ hk => by simp [e, Pi.single_eq_of_ne hk]) (by simp)]
    simp [e, Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
  rwa [ite_eq_left rfl, map_one, one_pow, hsum] at h

include hu hR hx in
/-- **Limits of almost orthonormal `p`-bases.** If `u n` is an almost orthonormal `p`-basis of
`H n` with constant `R n` and `R n ^ (1 / t n) → 1` along `U`, the limit family is an orthonormal
`p`-basis of the rescaled ultralimit. -/
theorem isOrthonormalPBasis_mk_of_almost [Fact p.Prime] [CharP (Lim w t U) p] :
    IsOrthonormalPBasis p (limVal w t U) fun s => mk (x s) := by
  have hval := limVal_mk_eq_one hu hx hR
  have h := Polydisc.isOrthonormalPBasis_of_pow_le (val := limVal w t U)
    (L := (⊤ : Subfield (Lim w t U))) (τ := fun s => ⟨mk (x s), Subfield.mem_top _⟩) hval
    (fun a _ α₀ => limVal_pow_le hu hR hx a α₀)
    (fun y _ => (exists_eq_sum hu hR hx y).imp fun a ha => ⟨fun _ => Subfield.mem_top _, ha⟩)
  refine ⟨⟨h.1.1.map Subfield.topEquiv, fun a => ?_⟩, hval⟩
  simpa only [Valuation.comap_apply, map_sum, map_mul, map_pow, map_prod,
    Subfield.subtype_apply] using
    h.1.2 fun α => ⟨a α, Subfield.mem_top _⟩

end Basis

end Singularity.LargeField.Rescaled
