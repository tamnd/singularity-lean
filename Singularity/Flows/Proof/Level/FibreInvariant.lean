/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.FibreHull
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Model.VirtualBase

/-!
# Invariance of the fibre hull expansion

This file is item F20b of the plan for Statement F (issue #1434), part 5a. Let `S` be a power
series model at level `j` over a state frame, and let `D` be fibre hull data of `S` for `π ≠ 0`
(`Singularity.Model.PowerSeriesModel.FibreHullData`) with expansion `ex`. It proves the field
`unitNorm_invariant` of a polydisc hull for `ex`: every isometry `g` of a big extension `Q` of `P`
that fixes `η(M)` preserves the sup norms of the combinations `∑_s c_s ex(h_s)`, when it is
applied to the coefficients `c_s`.

## The argument

Let `φ, i : P → Q` be isometric embeddings that agree on `η(M)`. The image of `Φ` under `φ` is a
system of virtual coordinates over `φ ∘ η` on `M`, which agrees with `i ∘ η` there, so by the
uniqueness of virtual coordinates (`Singularity.Model.IsVirtualCoordinates.exists_subst_eq`) the
image of `ex` under `i` is a substitution `i(ex(h)) = φ(Φ(h))(β)` with `β(0) = 0` and coefficients
of `β` at most `|π|`, since those of `ex(h)` outside the constant term are at most `|π| |η(h)|`. The
base members `t_m`, `m < j`, have constant expansions, so `β_m = 0` for `m < j`
(`Singularity.Model.PowerSeriesModel.eq_zero_of_subst_base`). The shrunk fibre restriction is the
substitution of `0` for the base variables and of `π Y_l` for `X_{j+l}`
(`Singularity.Model.subst_shrinkFibre`), and `ex(c) = Ψ` for the automorphism `c` of the fibre hull
data. So `i(ex(h)) = φ(ex(h))(γ)` with `γ = φ(c)(π⁻¹ β_fib)`, whose coefficients are at most `1` and
whose constant terms vanish. The argument only uses the constant terms, the bound on the nonconstant
coefficients and the base field, so it applies to every `k`-algebra map in place of `i ∘ ex` with
these properties. A substitution of such a family does not increase sup norms on the closed unit
polydisc, so

  `|∑_s c_s i(ex(h_s))| ≤ |∑_s c_s φ(ex(h_s))|`.

For an isometry `g` of `Q` fixing `η(M)` take `φ = g ∘ i` with the coefficients `g(c_s)`, and
`φ = g⁻¹ ∘ i` with the coefficients `c_s`; since `g` keeps sup norms the two inequalities give the
equality.

## Main results

* `Singularity.Model.subst_killCompl` and `Singularity.Model.subst_shrinkFibre`: substitutions after
  a restriction to some of the variables, and after the shrunk fibre restriction.
* `Singularity.Model.PowerSeriesModel.FibreHullData.exists_subst_eq_of_constantCoeff`: a
  `k`-algebra map `Ψ'` with the constant terms `φ(η(h))` of the image of `ex` under an isometric
  embedding `φ`, nonconstant coefficients at most `|π| |η(h)|` and constant on the base field is
  an integral substitution `Ψ'(h) = φ(ex(h))(γ)`.
* `Singularity.Model.PowerSeriesModel.FibreHullData.exists_subst_map_eq`: the images of `ex` under
  two isometric embeddings agreeing on `η(M)` differ by an integral substitution.
* `Singularity.Model.PowerSeriesModel.FibreHullData.isInvariantExpansion`: the expansion of fibre
  hull data satisfies the field `unitNorm_invariant` of a polydisc hull.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull

section Subst

variable {R : Type*} [CommRing R] {σ τ υ : Type*}

/-- A substitution after the restriction to the variables in the image of `e` is the substitution
of a family that agrees with the first one on the image of `e` and vanishes off it. -/
theorem subst_killCompl (e : σ ↪ τ) {δ : σ → MvPowerSeries υ R} {a : τ → MvPowerSeries υ R}
    (ha : HasSubst a) (hae : ∀ s, a (e s) = δ s) (ha0 : ∀ t, t ∉ Set.range e → a t = 0)
    (F : MvPowerSeries τ R) : subst δ (killCompl e F) = subst a F := by
  classical
  have h1 : subst a (rename e (killCompl e F)) = subst δ (killCompl e F) := by
    rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) ha]
    congr 1
    funext s
    rw [Function.comp_apply, subst_X ha, hae]
  have h2 : subst a (F - rename e (killCompl e F)) = 0 := by
    ext x
    rw [coeff_subst ha, map_zero]
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    by_cases hd : ∃ t ∈ d.support, t ∉ Set.range e
    · obtain ⟨t, ht, hte⟩ := hd
      rw [Finsupp.prod, Finset.prod_eq_zero ht (by
        rw [ha0 t hte, zero_pow (Finsupp.mem_support_iff.1 ht)]), map_zero, smul_zero]
    · push Not at hd
      obtain ⟨d', rfl⟩ : ∃ d', Finsupp.embDomain e d' = d :=
        ⟨_, Finsupp.embDomain_comapDomain fun t ht => hd t ht⟩
      rw [map_sub, coeff_embDomain_rename, coeff_killCompl, sub_self, zero_smul]
  have h3 := congrArg (substAlgHom ha) (sub_add_cancel F (rename e (killCompl e F)))
  rw [map_add, substAlgHom_apply, substAlgHom_apply, substAlgHom_apply, h2, zero_add, h1] at h3
  exact h3

variable {n j : ℕ}

/-- A substitution after the shrunk fibre restriction is the substitution of a family which is
`π δ_l` at the fibre variable `X_{j+l}` and `0` at the base variables. -/
theorem subst_shrinkFibre (π : R) {δ : Fin (n - j) → MvPowerSeries υ R}
    (hδ : ∀ l, constantCoeff (δ l) = 0) {a : Fin n → MvPowerSeries υ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (hae : ∀ l, a (fibreEmb n j l) = π • δ l)
    (ha0 : ∀ i : Fin n, (i : ℕ) < j → a i = 0) (F : MvPowerSeries (Fin n) R) :
    subst δ (shrinkFibre n j π F) = subst a F := by
  have hδs : HasSubst δ := hasSubst_of_constantCoeff_zero hδ
  have hX : HasSubst ((fun _ : Fin (n - j) => π) • (X : Fin (n - j) → MvPowerSeries _ R)) :=
    hasSubst_of_constantCoeff_zero fun l => by simp
  rw [shrinkFibre, AlgHom.comp_apply, rescaleAlgHom_apply, rescale_eq_subst,
    subst_comp_subst_apply hX hδs]
  have e : (fun l => subst δ (((fun _ : Fin (n - j) => π) •
      (X : Fin (n - j) → MvPowerSeries _ R)) l)) = fun l => π • δ l := by
    funext l
    show subst δ (π • (X l : MvPowerSeries (Fin (n - j)) R)) = π • δ l
    rw [subst_smul hδs, subst_X hδs]
  rw [e]
  refine subst_killCompl _ (hasSubst_of_constantCoeff_zero ha) hae (fun i hi => ha0 i ?_) F
  by_contra hij
  exact hi ⟨(fibreEquiv n j).symm ⟨i, not_lt.1 hij⟩, by
    change ((fibreEquiv n j) ((fibreEquiv n j).symm ⟨i, _⟩)).1 = i
    rw [Equiv.apply_symm_apply]⟩

/-- The shrunk fibre restriction commutes with maps of the coefficients. -/
theorem map_shrinkFibre {R' : Type*} [CommRing R'] (φ : R →+* R') (π : R)
    (F : MvPowerSeries (Fin n) R) :
    MvPowerSeries.map φ (shrinkFibre n j π F) =
      shrinkFibre n j (φ π) (MvPowerSeries.map φ F) := by
  ext I
  rw [coeff_map, coeff_shrinkFibre, coeff_shrinkFibre, coeff_map, map_mul, map_pow]

end Subst

section Norm

variable {k P Q σ : Type*} [Field k] [Field P] [Field Q] [Algebra k Q] {w' : Valuation Q ℝ≥0}

/-- An isometric automorphism `g` keeps the sup norm of a combination, applied to its coefficients
and composed with the embedding of the series. -/
theorem unitNorm_sum_map_comp (g : Q ≃ₐ[k] Q) (hg : ∀ x, w' (g x) = w' x) (ψ ψ' : P →+* Q)
    (hψ : ∀ x, ψ' x = g (ψ x)) {r : ℕ} (c : Fin r → Q) (f : Fin r → MvPowerSeries σ P) :
    unitNorm w' (∑ s, g (c s) • MvPowerSeries.map ψ' (f s)) =
      unitNorm w' (∑ s, c s • MvPowerSeries.map ψ (f s)) := by
  rw [← unitNorm_map (g : Q →+* Q) hg (∑ s, c s • MvPowerSeries.map ψ (f s)), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  ext u
  simp only [coeff_smul, coeff_map, map_mul, hψ]
  rfl

end Norm

section Invariant

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j s : ℕ} {t : Fin n → K}

namespace PowerSeriesModel

namespace FibreHullData

variable {S : PowerSeriesModel p w η t j} {π : P} (D : S.FibreHullData π)

/-- Every coefficient of `ex(h)` has absolute value at most `|η(h)|`. -/
theorem valuation_coeff_ex_le (h : S.M) (u : Fin (n - j) →₀ ℕ) :
    w (coeff u (D.ex h)) ≤ w (η h) := by
  by_cases hu : u = 0
  · rw [hu, coeff_zero_eq_constantCoeff_apply, D.constantCoeff_ex]
  · exact (D.valuation_coeff_le h u hu).trans
      (mul_le_of_le_one_left zero_le D.κ_lt_one.le)

variable [Fact p.Prime] [CharP K p]

/-- **Maps with the constant terms of the expansion are substitutions into it.** Let `φ : P → Q`
be an isometric embedding and `Ψ'` a `k`-algebra map from `M` to series over `Q` in the hull
variables, with constant terms `φ(η(h))`, nonconstant coefficients at most `|π| |η(h)|`, and
constant on the base field. Then `Ψ'(h) = φ(ex(h))(γ)` for a family `γ` of series with constant
terms `0` and coefficients of absolute value at most `1`. -/
theorem exists_subst_eq_of_constantCoeff (hS : StateFrame k p v t s) (hπ : π ≠ 0) {Q : Type u}
    [Field Q] [Algebra k Q] [CharP Q p] {w' : Valuation Q ℝ≥0} (φ : P →ₐ[k] Q)
    (hφ : ∀ x, w' (φ x) = w x) (Ψ' : S.M →ₐ[k] MvPowerSeries (Fin (n - j)) Q)
    (hΨ0 : ∀ h, constantCoeff (Ψ' h) = φ (η h))
    (hΨρ : ∀ h u, u ≠ 0 → w' (coeff u (Ψ' h)) ≤ w π * w (η h))
    (hΨb : ∀ h : S.M, (h : K) ∈ baseField k t j → Ψ' h = C (φ (η h))) :
    ∃ γ : Fin (n - j) → MvPowerSeries (Fin (n - j)) Q, (∀ l, constantCoeff (γ l) = 0) ∧
      (∀ l u, w' (coeff u (γ l)) ≤ 1) ∧ ∀ h, subst γ (MvPowerSeries.map (φ : P →+* Q) (D.ex h)) =
        Ψ' h := by
  have hπ' : w π ≠ 0 := (Valuation.ne_zero_iff w).2 hπ
  -- The map `Ψ'` is a substitution into the image of `Φ` under `φ`.
  have hρ : ∀ (h : S.M) u, u ≠ 0 → w' (coeff u (Ψ' h)) ≤
      w π * w' (((φ.comp η).comp S.M.val) h) := fun h u hu => by
    change _ ≤ w π * w' (φ (η h))
    rw [hφ]
    exact hΨρ h u hu
  obtain ⟨β, hβ0, hβle, hβ⟩ := (S.map φ hφ).isVirtualCoordinates.exists_subst_eq
    ((S.map φ hφ).pDegreeLE hS) Ψ' hΨ0 hρ
  -- The base components vanish.
  have hbase : ∀ b : BaseIndex n j, β b = 0 :=
    eq_zero_of_subst_base hS (S.map φ hφ) hβ0 fun b => by
      rw [hβ]
      exact hΨb ⟨t b, S.base_mem b⟩ (IntermediateField.subset_adjoin _ _ ⟨b.1, b.2, rfl⟩)
  -- The substitution `γ = φ(c)(π⁻¹ β_fib)`.
  have hφπ : φ π ≠ 0 := (map_ne_zero φ).2 hπ
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin (n - j) → MvPowerSeries (Fin (n - j)) Q,
      ∀ l, δ l = (φ π)⁻¹ • β (fibreEmb n j l) := ⟨_, fun _ => rfl⟩
  have hδ0 : ∀ l, constantCoeff (δ l) = 0 := fun l => by
    rw [hδ l, smul_eq_C_mul, map_mul, hβ0, mul_zero]
  have hδ1 : ∀ l u, w' (coeff u (δ l)) ≤ 1 := fun l u => by
    rw [hδ l, coeff_smul, map_mul, map_inv₀, hφ]
    calc (w π)⁻¹ * w' (coeff u (β (fibreEmb n j l))) ≤ (w π)⁻¹ * w π :=
          mul_le_mul_of_nonneg_left (hβle _ u) zero_le
      _ = 1 := inv_mul_cancel₀ hπ'
  have hδs : HasSubst δ := hasSubst_of_constantCoeff_zero hδ0
  have hc0 : ∀ l, constantCoeff (MvPowerSeries.map (φ : P →+* Q) (D.c l)) = 0 := fun l => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      D.constantCoeff_c, map_zero]
  have hcs : HasSubst fun l => MvPowerSeries.map (φ : P →+* Q) (D.c l) :=
    hasSubst_of_constantCoeff_zero hc0
  have hv : IsNonarchimedean (seminormOfValuation w' (RingHom.id Q)) :=
    isNonarchimedean_seminormOfValuation w'
  have hδb : ∀ l, IsGaussBounded (seminormOfValuation w' (RingHom.id Q)) 1 (δ l) := fun l =>
    ⟨1, fun u => by rw [gaussTerm_one]; exact_mod_cast hδ1 l u⟩
  have hδn : ∀ l, gaussNorm (seminormOfValuation w' (RingHom.id Q)) 1 (δ l) ≤
      (1 : Fin (n - j) → ℝ) l := fun l =>
    gaussNorm_le_of_forall_le zero_le_one fun u => by
      rw [gaussTerm_one]; exact_mod_cast hδ1 l u
  refine ⟨fun l => subst δ (MvPowerSeries.map (φ : P →+* Q) (D.c l)), fun l =>
    constantCoeff_subst_eq_zero hδs hδ0 (hc0 l), fun l u => ?_, fun h => ?_⟩
  · have hcb : IsGaussBounded (seminormOfValuation w' (RingHom.id Q)) 1
        (MvPowerSeries.map (φ : P →+* Q) (D.c l)) :=
      ⟨1, fun u => by
        rw [gaussTerm_one, coeff_map]
        change ((w' (φ _) : ℝ≥0) : ℝ) ≤ 1
        rw [hφ]
        exact_mod_cast D.isUnitPolydiscAutomorphism.1 l u⟩
    have h1 := (gaussTerm_subst_le hv (fun _ => zero_lt_one) hδs hδb hδn hcb u).trans
      (gaussNorm_le_of_forall_le zero_le_one fun u' => by
        rw [gaussTerm_one, coeff_map]
        change ((w' (φ _) : ℝ≥0) : ℝ) ≤ 1
        rw [hφ]
        exact_mod_cast D.isUnitPolydiscAutomorphism.1 l u')
    exact_mod_cast (gaussTerm_one w' _ u).symm.trans_le h1
  · rw [← subst_comp_subst_apply hcs hδs,
      ← map_subst (hasSubst_of_constantCoeff_zero D.constantCoeff_c), D.subst_c,
      shrunkFibre_apply, map_shrinkFibre]
    rw [subst_shrinkFibre ((φ : P →+* Q) π) hδ0 hβ0 (fun l => by
      rw [hδ l, smul_smul, show (φ : P →+* Q) π * (φ π)⁻¹ = 1 from mul_inv_cancel₀ hφπ,
        one_smul]) (fun i hi => hbase ⟨i, hi⟩)]
    exact hβ h

/-- **Two images of the expansion differ by an integral substitution.** Let `i, φ : P → Q` be
isometric embeddings agreeing on `η(M)`. Then `i(ex(h)) = φ(ex(h))(γ)` for a family `γ` of series
with constant terms `0` and coefficients of absolute value at most `1`. -/
theorem exists_subst_map_eq (hS : StateFrame k p v t s) (hπ : π ≠ 0) {Q : Type u} [Field Q]
    [Algebra k Q] [CharP Q p] {w' : Valuation Q ℝ≥0} (i φ : P →ₐ[k] Q)
    (hi : ∀ x, w' (i x) = w x) (hφ : ∀ x, w' (φ x) = w x)
    (hφη : ∀ h : S.M, φ (η h) = i (η h)) :
    ∃ γ : Fin (n - j) → MvPowerSeries (Fin (n - j)) Q, (∀ l, constantCoeff (γ l) = 0) ∧
      (∀ l u, w' (coeff u (γ l)) ≤ 1) ∧ ∀ h, subst γ (MvPowerSeries.map (φ : P →+* Q) (D.ex h)) =
        MvPowerSeries.map (i : P →+* Q) (D.ex h) := by
  refine D.exists_subst_eq_of_constantCoeff hS hπ φ hφ ((mapAlgHom i).comp D.ex)
    (fun h => ?_) (fun h u hu => ?_) (fun h hh => ?_)
  · change constantCoeff (MvPowerSeries.map (i : P →+* Q) (D.ex h)) = φ (η h)
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      D.constantCoeff_ex]
    exact (hφη h).symm
  · change w' (coeff u (MvPowerSeries.map (i : P →+* Q) (D.ex h))) ≤ _
    rw [coeff_map]
    change w' (i _) ≤ _
    rw [hi]
    exact D.valuation_coeff_le_pi h u hu
  · change MvPowerSeries.map (i : P →+* Q) (D.ex h) = _
    rw [D.ex_of_mem h hh, map_C]
    exact congrArg C (hφη h).symm

/-- **Comparison of sup norms.** Let `i, φ : P → Q` be isometric embeddings agreeing on `η(M)`.
Then `|∑_s c_s i(ex(h_s))| ≤ |∑_s c_s φ(ex(h_s))|` on the closed unit polydisc. -/
theorem unitNorm_le_map (hS : StateFrame k p v t s) (hπ : π ≠ 0) {Q : Type u} [Field Q]
    [Algebra k Q] [CharP Q p] {w' : Valuation Q ℝ≥0} (i φ : P →ₐ[k] Q)
    (hi : ∀ x, w' (i x) = w x) (hφ : ∀ x, w' (φ x) = w x)
    (hφη : ∀ h : S.M, φ (η h) = i (η h)) {r : ℕ} (c : Fin r → Q) (h : Fin r → S.M) :
    unitNorm w' (∑ s, c s • MvPowerSeries.map (i : P →+* Q) (D.ex (h s))) ≤
      unitNorm w' (∑ s, c s • MvPowerSeries.map (φ : P →+* Q) (D.ex (h s))) := by
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := D.exists_subst_map_eq hS hπ i φ hi hφ hφη
  have hγs : HasSubst γ := hasSubst_of_constantCoeff_zero hγ0
  have e : ∑ s, c s • MvPowerSeries.map (i : P →+* Q) (D.ex (h s)) =
      subst γ (∑ s, c s • MvPowerSeries.map (φ : P →+* Q) (D.ex (h s))) := by
    rw [← substAlgHom_apply hγs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, substAlgHom_apply, hγ]
  have hb : IsGaussBounded (seminormOfValuation w' (RingHom.id Q)) 1
      (∑ s, c s • MvPowerSeries.map (φ : P →+* Q) (D.ex (h s))) := by
    refine isUnitBounded_of_le (C := ∑ s, w' (c s) * w (η (h s))) fun u => ?_
    rw [map_sum]
    refine w'.map_sum_le fun s _ => ?_
    rw [coeff_smul, coeff_map, map_mul]
    change w' (c s) * w' (φ _) ≤ _
    rw [hφ]
    exact (mul_le_mul_of_nonneg_left (D.valuation_coeff_ex_le _ u) zero_le).trans
      (Finset.single_le_sum (f := fun s => w' (c s) * w (η (h s))) (fun _ _ => zero_le)
        (Finset.mem_univ s))
  rw [e]
  exact gaussNorm_subst_le (isNonarchimedean_seminormOfValuation w') (fun _ => zero_lt_one) hγs
    (fun l => ⟨1, fun u => (gaussTerm_one w' _ u).trans_le (by exact_mod_cast hγ1 l u)⟩)
    (fun l => gaussNorm_le_of_forall_le zero_le_one fun u =>
      (gaussTerm_one w' _ u).trans_le (by exact_mod_cast hγ1 l u)) hb

/-- **Invariance of the fibre hull expansion** (item F20b, part 5a). Over a state frame, the
expansion of fibre hull data for `π ≠ 0` satisfies the field `unitNorm_invariant` of a polydisc
hull: every isometry of a big extension fixing `η(M)` preserves the sup norms of the combinations
of the series `ex(h)`. -/
theorem isInvariantExpansion [CharP P p] (hS : StateFrame k p v t s) (hπ : π ≠ 0) :
    IsInvariantExpansion w η D.ex := by
  intro E g hg r c h
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have hgi : ∀ x, E.val ((g.toAlgHom.comp E.i) x) = w x := fun x => by
    change E.val (g (E.i x)) = w x
    rw [hg.1, E.val_i]
  have hgη : ∀ h : S.M, (g.toAlgHom.comp E.i) (η h) = E.i (η h) := fun h =>
    hg.2 _ ⟨h, rfl⟩
  have hg' : ∀ x, E.val (g.symm x) = E.val x := fun x => by
    rw [← hg.1 (g.symm x), AlgEquiv.apply_symm_apply]
  have hgi' : ∀ x, E.val ((g.symm.toAlgHom.comp E.i) x) = w x := fun x => by
    change E.val (g.symm (E.i x)) = w x
    rw [hg', E.val_i]
  have hgη' : ∀ h : S.M, (g.symm.toAlgHom.comp E.i) (η h) = E.i (η h) := fun h => by
    change g.symm (E.i (η h)) = E.i (η h)
    rw [AlgEquiv.symm_apply_eq]
    exact (hg.2 _ ⟨h, rfl⟩).symm
  refine le_antisymm ?_ ?_
  · calc unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (D.ex (h s)))
        ≤ unitNorm E.val (∑ s, g (c s) •
            MvPowerSeries.map ((g.toAlgHom.comp E.i : P →ₐ[k] E.Q) : P →+* E.Q) (D.ex (h s))) :=
          D.unitNorm_le_map hS hπ E.i _ E.val_i hgi hgη (fun s => g (c s)) h
      _ = _ := unitNorm_sum_map_comp g hg.1 _ _ (fun _ => rfl) c _
  · calc unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (D.ex (h s)))
        ≤ unitNorm E.val (∑ s, c s •
            MvPowerSeries.map ((g.symm.toAlgHom.comp E.i : P →ₐ[k] E.Q) : P →+* E.Q)
              (D.ex (h s))) :=
          D.unitNorm_le_map hS hπ E.i _ E.val_i hgi' hgη' c h
      _ = _ := (unitNorm_sum_map_comp g hg.1 _ _ (fun x => by
          change E.i x = g (g.symm (E.i x))
          rw [AlgEquiv.apply_symm_apply]) c _).symm

end FibreHullData

end PowerSeriesModel

end Invariant

end Model

end Singularity
