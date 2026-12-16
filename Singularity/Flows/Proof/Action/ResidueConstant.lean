/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.ResidueLift
import Singularity.Flows.Proof.Level.HullDefs

/-!
# The residue constants of a tangent setting

This file is a step of item F41 of the plan for Statement F (issue #1434). It proves the residue
hypothesis of the curve setting of a level (`Singularity.Arc.CurveSetting.ofLevel`): for every
`g ≠ 0` in `K`, some power `η(g)^(p^e)` is congruent to an element of `K'` to within less than
its absolute value.

* Residues in the frame field. Let `x_a` be the vectors of an orthonormal flag frame. An element
  of absolute value at most `1` in the closure of `K'[η(K)]` is the value at `x` of a restricted
  series with coefficients in `K'` of absolute value at most `1`, so its residue lies in the field
  `E` generated over the residues `κ'` of `K'` by the residues of the `x_a`.
* Relative perfectness. Normalize `η(g)` by `c₀ ∈ P₀` of the same absolute value. The
  approximations `∑ b_s a_s^(p^N)` of `g` with `b_s ∈ B₀` show that the residue `ρ` of
  `η(g) / c₀` lies in the field generated over `κ'` by the `p^N`-th powers of `E`, for every `N`.
* Algebraicity. An element of a field of characteristic `p` that lies in the field generated
  over `F` by the `p^N`-th powers of a finitely generated extension `F(S)`, for every `N`, is
  algebraic over `F` (`Singularity.isAlgebraic_of_forall_mem_adjoin_pow`, in
  `Singularity/Flows/Proof/Action/ResidueLift.lean`). So `ρ` is algebraic over `κ'`.
* Separable power. Some `ρ^(p^e)` is a simple root of a separable polynomial over `κ'`. A lift of
  it to `K'` has `(η(g) / c₀)^(p^e)` as an approximate simple root, and the residue hypothesis of
  the tangent setting gives an element of `K'` close to it.

## Main results

* `Singularity.Hull.TangentSetting.isAlgebraic_res_div`: the residues of the elements
  `η(g) / c₀` with `c₀ ∈ P₀` of the same absolute value are algebraic over the residues of `K'`.
* `Singularity.Hull.TangentSetting.exists_pow_sub_lt`: the residue hypothesis of
  `Singularity.Arc.CurveSetting.ofLevel`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

noncomputable section

universe u

namespace Singularity

namespace LargeField

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0}

variable (v) in
/-- The elements of absolute value at most `1` whose residues lie in a subring `R` of the residue
field, a subring of `P`. -/
def resPreimage (R : Subring (ResidueField v)) : Subring P where
  carrier := {y | v y ≤ 1 ∧ res v y ∈ R}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by rw [map_mul]; exact mul_le_one' ha hb, by rw [res_mul ha hb]; exact R.mul_mem ha' hb'⟩
  one_mem' := ⟨by rw [map_one], by rw [res_one]; exact R.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨(v.map_add a b).trans (max_le ha hb), by rw [res_add ha hb]; exact R.add_mem ha' hb'⟩
  zero_mem' := ⟨by rw [map_zero]; exact zero_le, by rw [res_zero]; exact R.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨by rwa [Valuation.map_neg], by rw [res_neg ha]; exact R.neg_mem ha'⟩

theorem mem_resPreimage {R : Subring (ResidueField v)} {y : P} :
    y ∈ resPreimage v R ↔ v y ≤ 1 ∧ res v y ∈ R :=
  Iff.rfl

end LargeField

namespace Hull

open Polydisc LargeField MvPowerSeries

section Tangent

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}

namespace TangentSetting

/-- **Residues in the frame field.** An element `y` of absolute value at most `1` in the closure
of `K'[η(K)]` has its residue in the field generated over the residues of `K'` by the residues of
the vectors `x_a` of an orthonormal flag frame. The value of a restricted series at `x` is within
less than `1` of a finite partial sum. -/
theorem res_mem_adjoin (T : TangentSetting p w η n n' j) (F : OrthonormalFlagFrame T) {y : P}
    (hy : y ∈ T.adjoinClosure) (hy1 : w y ≤ 1) :
    res w y ∈ IntermediateField.adjoin (resSubfield w T.K')
      (Set.range fun a => res w (flagVec F.A η F.h a)) := by
  set E := IntermediateField.adjoin (resSubfield w T.K')
    (Set.range fun a => res w (flagVec F.A η F.h a))
  obtain ⟨c, -, hc, hval⟩ := F.exists_series y hy
  obtain ⟨S, hS⟩ := hval 1 one_pos
  have hmem : (∑ u ∈ S, coeff u c * u.prod fun i e => flagVec F.A η F.h i ^ e) ∈
      resPreimage w E.toSubalgebra.toSubring := by
    refine sum_mem fun u _ => mul_mem ?_ ?_
    · have h1 := (hc u).2.trans hy1
      exact mem_resPreimage.2
        ⟨h1, E.algebraMap_mem
          (⟨res w (coeff u c), coeff u c, (hc u).1, h1, rfl⟩ : resSubfield w T.K')⟩
    · rw [Finsupp.prod]
      exact prod_mem fun i _ => pow_mem (mem_resPreimage.2
        ⟨(F.valuation_vec i).le, IntermediateField.subset_adjoin (resSubfield w T.K')
          (Set.range fun a => res w (flagVec F.A η F.h a)) (Set.mem_range_self i)⟩) _
  rw [(res_eq_res_iff hy1 (mem_resPreimage.1 hmem).1).2 (hS S (Finset.Subset.refl S))]
  exact (mem_resPreimage.1 hmem).2

/-- **Relative perfectness of the residues.** Let `c₀ ∈ P₀` have the absolute value of `η(g)`
for some `g ≠ 0`. For every `N`, the residue of `η(g) / c₀` lies in the field generated over the
residues of `K'` by the `p^N`-th powers of the field of `res_mem_adjoin`. Each term
`η(b_s) η(a_s)^(p^N) / c₀` of an approximation of `g` from `exists_approx` with absolute value
`|c₀|` is `(η(b_s) / d_s) (η(a_s) / f_s)^(p^N) (d_s f_s^(p^N) / c₀)` with `d_s, f_s ∈ P₀`, a
product of a residue of `K'`, a `p^N`-th power of a residue in the frame field and a residue of
`K'`. -/
theorem res_div_mem_adjoin_pow (T : TangentSetting p w η n n' j) [Fact p.Prime]
    (F : OrthonormalFlagFrame T) (g : K) (c₀ : P) (hc₀ : c₀ ∈ T.P₀) (hv : w (η g) = w c₀)
    (hg : g ≠ 0) (N : ℕ) :
    res w (η g / c₀) ∈ IntermediateField.adjoin (resSubfield w T.K')
      ((fun y => y ^ p ^ N) '' (IntermediateField.adjoin (resSubfield w T.K')
        (Set.range fun a => res w (flagVec F.A η F.h a)) : Set (LargeField.ResidueField w))) := by
  set E' := IntermediateField.adjoin (resSubfield w T.K')
    ((fun y => y ^ p ^ N) '' (IntermediateField.adjoin (resSubfield w T.K')
      (Set.range fun a => res w (flagVec F.A η F.h a)) : Set (LargeField.ResidueField w)))
  set R := resPreimage w E'.toSubalgebra.toSubring
  have hwc : 0 < w c₀ := by
    rw [← hv]
    exact w.pos_iff.2 ((map_ne_zero η).2 hg)
  have hc0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hwc
    exact lt_irrefl _ hwc
  have hK' : ∀ z ∈ T.K', w z = 1 → z ∈ R := fun z hz h1 =>
    mem_resPreimage.2 ⟨h1.le, E'.algebraMap_mem ⟨res w z, z, hz, h1.le, rfl⟩⟩
  have hsmall : ∀ z, w z < w c₀ → z / c₀ ∈ R := fun z hz => by
    have h1 : w (z / c₀) < 1 := by
      rw [map_div₀, div_lt_one hwc]
      exact hz
    exact mem_resPreimage.2 ⟨h1.le, by rw [(res_eq_zero_iff h1.le).2 h1]; exact E'.zero_mem⟩
  obtain ⟨r, b, a, hb, hle, hlt⟩ := T.exists_approx g N hg
  have hterm : ∀ s, η (b s * a s ^ p ^ N) / c₀ ∈ R := by
    intro s
    rcases (hle s).lt_or_eq with hlt' | heq
    · exact hsmall _ (hlt'.trans_eq hv)
    rw [hv, map_mul, map_pow, map_mul, map_pow] at heq
    rw [map_mul, map_pow]
    obtain ⟨d, hd, hwd⟩ := T.exists_valuation_eq (w (η (b s)))
    obtain ⟨f, hf, hwf⟩ := T.exists_valuation_eq (w (η (a s)))
    have hbd : w (η (b s)) ≠ 0 := fun h => by
      rw [h, zero_mul] at heq
      exact hwc.ne heq
    have had : w (η (a s)) ≠ 0 := fun h => by
      rw [h, zero_pow (pow_pos (Fact.out : p.Prime).pos N).ne', mul_zero] at heq
      exact hwc.ne heq
    have hd0 : d ≠ 0 := fun h => hbd (by rw [← hwd, h, map_zero])
    have hf0 : f ≠ 0 := fun h => had (by rw [← hwf, h, map_zero])
    have hfac : η (b s) * η (a s) ^ p ^ N / c₀ =
        η (b s) / d * (η (a s) / f) ^ p ^ N * (d * f ^ p ^ N / c₀) := by
      rw [div_pow]
      field_simp
    rw [hfac]
    refine mul_mem (mul_mem ?_ ?_) ?_
    · exact hK' _ (div_mem (T.map_mem_K' _ (hb s)) (T.P₀_le hd))
        (by rw [map_div₀, hwd, div_self hbd])
    · have h1 : w (η (a s) / f) = 1 := by rw [map_div₀, hwf, div_self had]
      have hcl : η (a s) / f ∈ T.adjoinClosure := by
        rw [div_eq_mul_inv]
        refine subset_valuedClosure _ (mul_mem ?_ ?_)
        · exact Subring.subset_closure (Or.inr ⟨a s, rfl⟩)
        · exact Subring.subset_closure (Or.inl (inv_mem (T.P₀_le hf)))
      refine mem_resPreimage.2 ⟨by rw [map_pow, h1, one_pow], ?_⟩
      rw [res_pow h1.le]
      exact IntermediateField.subset_adjoin _ _ ⟨_, T.res_mem_adjoin F hcl h1.le, rfl⟩
    · exact hK' _ (div_mem (mul_mem (T.P₀_le hd) (pow_mem (T.P₀_le hf) _)) (T.P₀_le hc₀))
        (by rw [map_div₀, map_mul, map_pow, hwd, hwf, heq, div_self hwc.ne'])
  have hsplit : η g / c₀ =
      η (g - ∑ s, b s * a s ^ p ^ N) / c₀ + ∑ s, η (b s * a s ^ p ^ N) / c₀ := by
    rw [← Finset.sum_div, ← add_div, ← map_sum, ← map_add, sub_add_cancel]
  rw [hsplit]
  exact (mem_resPreimage.1 (add_mem (hsmall _ (hlt.trans_eq hv)) (sum_mem fun s _ => hterm s))).2

/-- **Residue algebraicity.** Let `c₀ ∈ P₀` have the absolute value of `η(g)` for some `g ≠ 0`.
The residue of `η(g) / c₀` is algebraic over the residues of `K'`: by `res_div_mem_adjoin_pow`
it lies, for every `N`, in the field generated by the `p^N`-th powers of a finitely generated
extension, so `Singularity.isAlgebraic_of_forall_mem_adjoin_pow` applies. -/
theorem isAlgebraic_res_div (T : TangentSetting p w η n n' j) [Fact p.Prime]
    (F : OrthonormalFlagFrame T) (g : K) (c₀ : P) (hc₀ : c₀ ∈ T.P₀) (hv : w (η g) = w c₀)
    (hg : g ≠ 0) :
    IsAlgebraic (LargeField.resSubfield w T.K') (LargeField.res w (η g / c₀)) := by
  have : CharP P p := (expChar_prime_iff P Fact.out).1 inferInstance
  have : CharP (LargeField.ResidueField w) p := charP_residueField p
  exact isAlgebraic_of_forall_mem_adjoin_pow p (Set.finite_range _)
    (T.res_div_mem_adjoin_pow F g c₀ hc₀ hv hg)

/-- **The residue constants of a tangent setting.** For every `g ≠ 0` in `K` there are `e` and
`c ∈ K'` with `|η(g)^(p^e) - c| < |η(g)|^(p^e)`. Take `c₀ ∈ P₀` with `|c₀| = |η(g)|`. The residue
`ρ` of `η(g) / c₀` is algebraic over the residues of `K'` (`isAlgebraic_res_div`), so some
`ρ^(p^e)` is a root of a separable polynomial over them. Lift this polynomial to `K'`: then
`(η(g) / c₀)^(p^e)` is an approximate simple root, and `exists_sub_lt_one` gives `c' ∈ K'` within
less than `1` of it. Put `c = c₀^(p^e) c'`. -/
theorem exists_pow_sub_lt (T : TangentSetting p w η n n' j) [Fact p.Prime]
    (F : OrthonormalFlagFrame T) :
    ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ T.K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e := by
  intro g hg
  have : CharP P p := (expChar_prime_iff P Fact.out).1 inferInstance
  have : CharP (LargeField.ResidueField w) p := charP_residueField p
  have : CharP (resSubfield w T.K') p :=
    ((algebraMap (resSubfield w T.K') (LargeField.ResidueField w)).charP_iff_charP p).2
      inferInstance
  have hwpos : 0 < w (η g) := w.pos_iff.2 ((map_ne_zero η).2 hg)
  obtain ⟨c₀, hc₀, hwc₀⟩ := T.exists_valuation_eq (w (η g))
  have hc0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hwc₀
    exact hwpos.ne hwc₀
  have hx₀ : w (η g / c₀) = 1 := by rw [map_div₀, hwc₀, div_self hwpos.ne']
  have halg := T.isAlgebraic_res_div F g c₀ hc₀ hwc₀.symm hg
  obtain ⟨e, g₁, hsep, hexp⟩ := Polynomial.exists_separable_of_irreducible p
    (minpoly.irreducible halg.isIntegral) (Fact.out : p.Prime).ne_zero
  have hroot : Polynomial.aeval (res w (η g / c₀) ^ p ^ e) g₁ = 0 := by
    rw [← Polynomial.expand_aeval, hexp, minpoly.aeval]
  have hder := hsep.aeval_derivative_ne_zero hroot
  obtain ⟨G, hGc, hG⟩ := exists_lift_of_resSubfield g₁
  have hx1 : w ((η g / c₀) ^ p ^ e) = 1 := by rw [map_pow, hx₀, one_pow]
  have hrx : res w ((η g / c₀) ^ p ^ e) = res w (η g / c₀) ^ p ^ e := res_pow hx₀.le _
  obtain ⟨hev, hdev, hrev, hrdev⟩ := hG _ hx1.le
  have hxmem : (η g / c₀) ^ p ^ e ∈ T.K' ⊔ η.fieldRange.toSubfield := by
    refine pow_mem (div_mem ?_ ?_) _
    · exact (le_sup_right : η.fieldRange.toSubfield ≤ T.K' ⊔ η.fieldRange.toSubfield)
        (AlgHom.mem_fieldRange.2 ⟨g, rfl⟩)
    · exact (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) (T.P₀_le hc₀)
  obtain ⟨c', hc', hlt⟩ := T.exists_sub_lt_one _ hxmem G hGc hx1.le
    (by rw [← res_eq_zero_iff hev, hrev, hrx]; exact hroot)
    (by rw [← res_ne_zero_iff hdev, hrdev, hrx]; exact hder)
  refine ⟨e, c₀ ^ p ^ e * c', mul_mem (pow_mem (T.P₀_le hc₀) _) hc', ?_⟩
  have hsub : η g ^ p ^ e - c₀ ^ p ^ e * c' = c₀ ^ p ^ e * ((η g / c₀) ^ p ^ e - c') := by
    rw [div_pow]
    field_simp
  rw [hsub, map_mul, map_pow, hwc₀]
  exact mul_lt_of_lt_one_right (pow_pos hwpos _) hlt

end TangentSetting

end Tangent

end Hull

end Singularity
