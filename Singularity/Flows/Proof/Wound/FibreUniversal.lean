/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.FibreInvariant
import Singularity.Flows.Proof.Wound.FibreRestrict

/-!
# The fibre restriction of virtual coordinates is a universal fibre

Part of the leaf route to `Singularity.Model.ExistsFibreSystem` in the plan for Statement F (issue
#1434). Let `Φ : F → P[[X_0, ..., X_{n-1}]]` be virtual coordinates over `η`, where `P` has
characteristic `p` and `F` has relative `p`-degree at most `n` over `k`, and let `t` be a
separating transcendence basis of `F` over `k` with `n` members such that for `m < j` the series
`Φ(t_m)` only involves the base variables `X_0, ..., X_{j-1}`. This file proves that the
restriction of `Φ` to the fibre variables (`Singularity.Model.fibreRestrict`) is a universal fibre
over the field `k(t_0, ..., t_{j-1})` for the fibre members `t_j, ..., t_{n-1}`.

The restriction is a contractive fibre over that field and its linear part on the fibre members is
invertible (`Proof/Wound/FibreRestrict.lean`). For the factorisation, let `Ψ'` be a contractive
fibre over the field of the base members in an isometric extension `i : P → Q`. It is a
substitution `Ψ'(h) = i(Φ(h))(β)` of integral series `β` without constant terms
(`Singularity.Model.IsVirtualCoordinates.exists_subst_eq_of_isContractiveFibre`). For `b < j` the
series `Ψ'(t_b)` is constant, so `i(Φ(t_b))(β)` is constant. Since the `i(Φ(t_b))` only involve the
base variables and their linear parts in these variables are independent, an induction on the
degree shows `β_b = 0` for `b < j`: in degree `d` the coefficients of the constants
`i(Φ(t_b))(β)` are the products of the invertible base block with the coefficients of the `β_m` in
degree `d` (`Singularity.Model.coeff_subst_base`). A substitution that vanishes on the base
variables factors through the restriction to the fibre variables
(`Singularity.Model.subst_killCompl`), which gives `Ψ'(h) = i(Φ_fib(h))(β_fib)`.

## Main results

* `Singularity.Model.eq_zero_of_subst_eq_C_of_det_ne_zero`: a substitution without constant terms
  that makes series in the base variables with an invertible base block constant vanishes on the
  base variables.
* `Singularity.Model.IsVirtualCoordinates.exists_subst_fibreRestrict`: contractive fibres over the
  base members factor through the fibre restriction.
* `Singularity.Model.IsVirtualCoordinates.isUniversalFibre_fibreRestrict`: the fibre restriction is
  a universal fibre over the base members for the fibre members.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal
open scoped Matrix

universe u

namespace Singularity

namespace Model

open Polydisc

section Base

variable {Q : Type*} [Field Q] {n j : ℕ}

/-- **A substitution that makes the base series constant vanishes on the base variables.** Let
`G_b`, `b < j`, be series in the base variables whose matrix of coefficients of `X_m`, `m < j`,
has nonzero determinant, and let `β` be series with constant terms `0` such that every `G_b(β)` is
constant. Then `β_b = 0` for every `b < j`. -/
theorem eq_zero_of_subst_eq_C_of_det_ne_zero {G : BaseIndex n j → MvPowerSeries (Fin n) Q}
    (hG : ∀ b, G b ∈ varsIn {m : Fin n | (m : ℕ) < j})
    (hdet : (Matrix.of fun a b : BaseIndex n j => coeff (Finsupp.single b.1 1) (G a)).det ≠ 0)
    {τ : Type*} {β : Fin n → MvPowerSeries τ Q} (hβ0 : ∀ i, constantCoeff (β i) = 0)
    (hβ : ∀ b, subst β (G b) = C (constantCoeff (G b))) (b : BaseIndex n j) : β b = 0 := by
  classical
  have key : ∀ d : ℕ, ∀ (m : BaseIndex n j) (u : τ →₀ ℕ), u.degree < d → coeff u (β m) = 0 := by
    intro d
    induction d with
    | zero => exact fun m u hu => absurd hu (Nat.not_lt_zero _)
    | succ d ih =>
      intro m u hu
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
      · exact ih m u hu
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [(Finsupp.degree_eq_zero_iff u).1 hu, coeff_zero_eq_constantCoeff_apply, hβ0]
      have hu0 : u ≠ 0 := by
        intro h
        rw [h, map_zero] at hu
        omega
      have hv : (Matrix.of fun a b : BaseIndex n j => coeff (Finsupp.single b.1 1) (G a)) *ᵥ
          (fun m => coeff u (β m)) = 0 := by
        funext a
        have h1 := congrArg (coeff u) (hβ a)
        rw [coeff_subst_base (hG a) hβ0 hd ih hu, coeff_C, ite_eq_right hu0] at h1
        exact h1
      exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) m
  ext u
  rw [key (u.degree + 1) b u (Nat.lt_succ_self _), map_zero]

end Base

section Universal

variable {k F P : Type u} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p n j : ℕ}
  {w : Valuation P ℝ≥0} {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries (Fin n) P}

namespace IsVirtualCoordinates

variable [Fact p.Prime] [CharP P p]

/-- **Contractive fibres over the base members factor through the fibre restriction.** For a
separating transcendence basis `t` whose base members have expansions in the base variables only,
every contractive fibre over the field of the base members, in an isometric extension `Q` of `P`
and in any number of variables, is a substitution of the fibre restriction of the virtual
coordinates by integral series without constant terms. -/
theorem exists_subst_fibreRestrict (hΦ : IsVirtualCoordinates p w η Φ)
    (hdeg : PDegreeLE k F p n) {t : Fin n → F} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) F]
    (hbase : ∀ m : Fin n, (m : ℕ) < j → Φ (t m) ∈ varsIn {m' : Fin n | (m' : ℕ) < j})
    {Q : Type u} [Field Q] [Algebra k Q] {w' : Valuation Q ℝ≥0} (i : P →ₐ[k] Q)
    (hi : ∀ x, w' (i x) = w x) {m' : ℕ} {Ψ' : F →ₐ[k] MvPowerSeries (Fin m') Q}
    (hΨ' : IsContractiveFibre w' (IntermediateField.adjoin k (t '' {m | (m : ℕ) < j}))
      (i.comp η) Ψ') :
    ∃ τ : Fin (n - j) → MvPowerSeries (Fin m') Q,
      (∀ l, constantCoeff (τ l) = 0 ∧ ∀ u, w' (coeff u (τ l)) ≤ 1) ∧
        ∀ h, Ψ' h = subst τ (MvPowerSeries.map (i : P →+* Q) (fibreRestrict j Φ h)) := by
  obtain ⟨β, hβ, hβΨ⟩ := hΦ.exists_subst_eq_of_isContractiveFibre hdeg i hi hΨ'
  have hdet := (hΦ.det_base_ne_zero_and_det_fibre_ne_zero hdeg ht hbase).1
  have hG : ∀ b : BaseIndex n j,
      MvPowerSeries.map (i : P →+* Q) (Φ (t b)) ∈ varsIn {m : Fin n | (m : ℕ) < j} :=
    fun b => map_mem_varsIn _ (hbase b b.2)
  have hdetQ : (Matrix.of fun a b : BaseIndex n j => coeff (Finsupp.single b.1 1)
      (MvPowerSeries.map (i : P →+* Q) (Φ (t a)))).det ≠ 0 := by
    have e : (Matrix.of fun a b : BaseIndex n j => coeff (Finsupp.single b.1 1)
        (MvPowerSeries.map (i : P →+* Q) (Φ (t a)))) = (i : P →+* Q).mapMatrix
          (Matrix.of fun a b : BaseIndex n j => coeff (Finsupp.single b.1 1) (Φ (t a))) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coeff_map]
    rw [e, ← RingHom.map_det]
    exact (map_ne_zero _).2 hdet
  have hβb : ∀ b : BaseIndex n j, β b = 0 := by
    refine eq_zero_of_subst_eq_C_of_det_ne_zero hG hdetQ (fun l => (hβ l).1) fun b => ?_
    have hb : (t b : F) ∈ IntermediateField.adjoin k (t '' {m | (m : ℕ) < j}) :=
      IntermediateField.subset_adjoin _ _ ⟨b, b.2, rfl⟩
    rw [← hβΨ, hΨ'.eq_C _ hb, constantCoeff_map, hΦ.constantCoeff_eq]
    rfl
  refine ⟨fun l => β (fibreEmb n j l), fun l => hβ _, fun h => ?_⟩
  rw [hβΨ h, fibreRestrict_apply, ← killCompl_map]
  refine (subst_killCompl (fibreEmb n j) (hasSubst_of_constantCoeff_zero fun l => (hβ l).1)
    (fun _ => rfl) (fun m hm => hβb ⟨m, ?_⟩) _).symm
  by_contra hmj
  exact hm ⟨(fibreEquiv n j).symm ⟨m, not_lt.1 hmj⟩, by
    change ((fibreEquiv n j) ((fibreEquiv n j).symm ⟨m, _⟩)).1 = m
    rw [Equiv.apply_symm_apply]⟩

/-- **The fibre restriction of virtual coordinates is a universal fibre.** For a separating
transcendence basis `t` of `F` over `k` with `n` members such that `Φ(t_m)` only involves the base
variables for `m < j`, the restriction of the virtual coordinates to the fibre variables is a
universal fibre over the field generated by the base members `t_m`, `m < j`, for the fibre members
`t_j, ..., t_{n-1}`. -/
theorem isUniversalFibre_fibreRestrict (hΦ : IsVirtualCoordinates p w η Φ)
    (hdeg : PDegreeLE k F p n) {t : Fin n → F} (ht : AlgebraicIndependent k t)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) F)
    (hbase : ∀ m : Fin n, (m : ℕ) < j → Φ (t m) ∈ varsIn {m' : Fin n | (m' : ℕ) < j}) :
    IsUniversalFibre w (IntermediateField.adjoin k (t '' {m | (m : ℕ) < j})) η
      (fun l : Fin (n - j) => t ⟨j + l, by have := l.2; omega⟩) (fibreRestrict j Φ) where
  isContractiveFibre := hΦ.isContractiveFibre_fibreRestrict hbase
  det_ne_zero := by
    have := hsep
    have he : ∀ l : Fin (n - j), fibreEmb n j l = ⟨j + l, by have := l.2; omega⟩ :=
      fun l => Fin.ext (Nat.add_comm _ _)
    simpa only [he] using (hΦ.det_base_ne_zero_and_det_fibre_ne_zero hdeg ht hbase).2
  factor _ _ _ _ i hi _ _ hΨ' :=
    have := hsep
    hΦ.exists_subst_fibreRestrict hdeg ht hbase i hi hΨ'

end IsVirtualCoordinates

end Universal

end Model

end Singularity
