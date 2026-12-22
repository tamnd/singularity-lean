/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChartDescentAxes
import Singularity.Frames.CodimWitness
import Singularity.Frames.TorusCoefficients

/-!
# The expansion along the torus and the chain is a nest of axes

For Statement P (node SG0V10110G), item P7, on issue #1432. Let `A` be a link frame with function field `K`, `τ` a torus expansion of `A` and `θ_0, …, θ_{r-1}` flows in one variable. The coefficients of the expansion `Θ(f)` of `f` along the torus and the flows (`LinkFrame.expansion`) are the nested coefficients (`nestCoeff`) of the `r + n` flows `θ_{r-1}, …, θ_0, τ_0, …, τ_{n-1}` in one variable, applied in this order. Here `τ_j` is the axis of `τ`: `τ` with `X_i` set to `0` for `i ≠ j`. So the results on nests of flows in one variable apply to the expansion.

## Main definitions

* `botAlgHom θ`: a ring map `L → L⟦X⟧` as an algebra map over the prime subfield of `L`.
* `LinkFrame.expansionAxes A τ θ`: the flows `θ_{r-1}, …, θ_0, τ_0, …, τ_{n-1}`.
* `LinkFrame.expansionIndex A`: the matching reindexing of the exponents.

## Main results

* `nestCoeff_succ_last`, `nestCoeff_append`: a nested coefficient applies the last flow last, and splits along an appended family of flows.
* `nestHom_mul_prod`: if each `ψ_j` has `ψ_j(f) (1 + T)^(a_j) = f (1 + T)^(b_j)`, the nest has `nestHom ψ f ∏ (1 + X_j)^(a_j) = f ∏ (1 + X_j)^(b_j)`.
* `LinkFrame.iterCoeff_eq_nestCoeff`: the coefficients of the expansion along flows are nested coefficients, in reverse order.
* `LinkFrame.IsTorusExpansion.coeff_eq_nestCoeff`: the coefficients of a torus expansion are the nested coefficients of its axes.
* `LinkFrame.IsTorusExpansion.coeff_expansion_eq_nestCoeff`: the coefficients of `Θ(f)` are the nested coefficients of the expansion axes.

## The proof

A ring map `L → L⟦X⟧` fixes the prime subfield, since the elements `x` it sends to the constant `x` form a subfield. The torus identity comes from the uniqueness of the torus expansion (`IsTorusExpansion.unique`): the nest of the axes of `τ` is a torus expansion. Indeed `τ_j(f) (1 + T)^((-ℓ_j)⁺) = f (1 + T)^((ℓ_j)⁺)` for `f ∈ K_ℓ` (`IsTorusExpansion.axis`), and the nest turns these relations in one variable into the relation in `n` variables, by induction on `n` through the splitting `L⟦X_0, …, X_n⟧ ≅ L⟦X_1, …, X_n⟧⟦X_0⟧`. The rest is reindexing: `iterCoeff` applies `θ_0` last, while `nestCoeff` applies its first flow first.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries

universe u

namespace Singularity.Charts.ValuedField

section Bot

variable {L : Type u} [Field L]

/-- A ring map `θ : L → L⟦X⟧` sends every element of the prime subfield to its constant. -/
private theorem eq_C_of_mem_bot (θ : L →+* PowerSeries L) {c : L} (hc : c ∈ (⊥ : Subfield L)) :
    θ c = C c := by
  let S : Subfield L :=
    { carrier := {x | θ x = C x}
      mul_mem' := fun {x y} (hx : θ x = C x) (hy : θ y = C y) => by
        change θ (x * y) = C (x * y)
        rw [map_mul, map_mul, hx, hy]
      one_mem' := by
        change θ 1 = C 1
        rw [map_one, map_one]
      add_mem' := fun {x y} (hx : θ x = C x) (hy : θ y = C y) => by
        change θ (x + y) = C (x + y)
        rw [map_add, map_add, hx, hy]
      zero_mem' := by
        change θ 0 = C 0
        rw [map_zero, map_zero]
      neg_mem' := fun {x} (hx : θ x = C x) => by
        change θ (-x) = C (-x)
        rw [map_neg, map_neg, hx]
      inv_mem' := fun x (hx : θ x = C x) => by
        change θ x⁻¹ = C x⁻¹
        rcases eq_or_ne x 0 with rfl | h0
        · rw [inv_zero, map_zero, map_zero]
        have h : C x * θ x⁻¹ = 1 := by rw [← hx, ← map_mul, mul_inv_cancel₀ h0, map_one]
        calc θ x⁻¹ = C x⁻¹ * (C x * θ x⁻¹) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]
          _ = C x⁻¹ := by rw [h, mul_one] }
  exact (bot_le (a := S)) hc

/-- A ring map `θ : L → L⟦X⟧` as an algebra map over the prime subfield `⊥` of `L`, which it
fixes. -/
noncomputable def botAlgHom (θ : L →+* PowerSeries L) : L →ₐ[(⊥ : Subfield L)] PowerSeries L :=
  { θ with
    commutes' := fun c => by
      change θ (c : L) = _
      rw [eq_C_of_mem_bot θ c.2, PowerSeries.algebraMap_apply]
      rfl }

/-- `botAlgHom θ` is `θ`. -/
theorem botAlgHom_apply (θ : L →+* PowerSeries L) (f : L) : botAlgHom θ f = θ f := rfl

end Bot

section Nest

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- **A nested coefficient applies the last flow last.** -/
theorem nestCoeff_succ_last {d : ℕ} (ψ : Fin (d + 1) → (L →ₐ[k] PowerSeries L))
    (e : Fin (d + 1) →₀ ℕ) (f : L) :
    nestCoeff ψ e f = coeff (e (Fin.last d)) (ψ (Fin.last d) (nestCoeff (fun i => ψ i.castSucc)
      (e.comapDomain Fin.castSucc (Fin.castSucc_injective d).injOn) f)) := by
  simp only [nestCoeff, List.finRange_succ_last, List.foldl_append, List.foldl_map,
    List.foldl_cons, List.foldl_nil, Finsupp.comapDomain_apply]

/-- **A nested coefficient splits along an appended family:** the flows `ψ` are applied first, then
the flows `ψ'`. -/
theorem nestCoeff_append {c r : ℕ} (ψ : Fin c → (L →ₐ[k] PowerSeries L))
    (ψ' : Fin r → (L →ₐ[k] PowerSeries L)) (e : Fin (c + r) →₀ ℕ) (f : L) :
    nestCoeff (Fin.append ψ ψ') e f =
      nestCoeff ψ' (e.comapDomain (Fin.natAdd c) (Fin.natAdd_injective _ _).injOn)
        (nestCoeff ψ (e.comapDomain (Fin.castAdd r) (Fin.castAdd_injective _ _).injOn) f) := by
  have h : List.finRange (c + r) =
      (List.finRange c).map (Fin.castAdd r) ++ (List.finRange r).map (Fin.natAdd c) := by
    simp only [List.finRange, List.ofFn_add, List.map_ofFn]
    rfl
  simp only [nestCoeff, h, List.foldl_append, List.foldl_map, Fin.append_left, Fin.append_right,
    Finsupp.comapDomain_apply]

/-- **The nest of torus-like flows.** If every flow `ψ_j` has `ψ_j(f) (1 + T)^(a_j) = f (1 + T)^(b_j)`,
then `nestHom ψ f ∏_j (1 + X_j)^(a_j) = f ∏_j (1 + X_j)^(b_j)`. -/
theorem nestHom_mul_prod : ∀ {d : ℕ} (ψ : Fin d → (L →ₐ[k] PowerSeries L)) (a b : Fin d → ℕ)
    {f : L}, (∀ j, ψ j f * (1 + X) ^ a j = C f * (1 + X) ^ b j) →
    nestHom ψ f * ∏ j, (1 + MvPowerSeries.X j) ^ a j =
      MvPowerSeries.C f * ∏ j, (1 + MvPowerSeries.X j) ^ b j
  | 0, ψ, a, b, f, _ => by
    rw [Fin.prod_univ_zero, Fin.prod_univ_zero]
    rfl
  | d + 1, ψ, a, b, f, h => by
    have h0 := congrArg (PowerSeries.map (nestHom fun i => ψ i.succ)) (h 0)
    simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C] at h0
    have ih := nestHom_mul_prod (fun i => ψ i.succ) (fun i => a i.succ) (fun i => b i.succ)
      fun i => h i.succ
    have hP : ∀ e : Fin (d + 1) → ℕ,
        MvPowerSeries.finSuccEquiv L d (∏ j, (1 + MvPowerSeries.X j) ^ e j) =
          (1 + X) ^ e 0 * C (∏ j : Fin d, (1 + MvPowerSeries.X j) ^ e j.succ) := fun e => by
      simp only [Fin.prod_univ_succ, map_mul, map_prod, map_pow, map_add, map_one,
        MvPowerSeries.finSuccEquiv_X_zero, MvPowerSeries.finSuccEquiv_X_succ]
    apply (MvPowerSeries.finSuccEquiv L d).injective
    rw [map_mul, map_mul, hP a, hP b, nestHom_succ, AlgEquiv.apply_symm_apply,
      MvPowerSeries.finSuccEquiv_C]
    calc _ = PowerSeries.map (nestHom fun i => ψ i.succ) (ψ 0 f) * (1 + X) ^ a 0 *
          C (∏ j : Fin d, (1 + MvPowerSeries.X j) ^ a j.succ) := by ring
      _ = C ((nestHom fun i => ψ i.succ) f * ∏ j : Fin d, (1 + MvPowerSeries.X j) ^ a j.succ) *
          (1 + X) ^ b 0 := by rw [h0, map_mul]; ring
      _ = _ := by rw [ih, map_mul]; ring

end Nest

end Singularity.Charts.ValuedField

namespace Singularity.LinkFrame

open Singularity.Charts.ValuedField

/-- The expansion along flows is a nest in reverse order, for any family of nested flows and
exponents that match `θ` and `α` reversed. -/
private theorem iterCoeff_eq_nestCoeff_of {K : Type u} [Field K] :
    ∀ {c : ℕ} (θ : Fin c → (K →+* PowerSeries K)) (α : Fin c → ℕ)
      (ψ : Fin c → (K →ₐ[(⊥ : Subfield K)] PowerSeries K)) (e : Fin c →₀ ℕ),
      (∀ i, ψ i = botAlgHom (θ i.rev)) → (∀ i, e i = α i.rev) →
      ∀ f, iterCoeff θ α f = nestCoeff ψ e f
  | 0, θ, α, ψ, e, _, _, f => by
    simp only [iterCoeff, nestCoeff, List.finRange_zero, List.foldl_nil]
  | c + 1, θ, α, ψ, e, hψ, he, f => by
    rw [nestCoeff_succ_last, he, hψ, Fin.rev_last, botAlgHom_apply, iterCoeff,
      iterCoeff_eq_nestCoeff_of (Fin.tail θ) (Fin.tail α) (fun i => ψ i.castSucc)
        (e.comapDomain Fin.castSucc (Fin.castSucc_injective c).injOn)
        (fun i => by rw [hψ, Fin.rev_castSucc]; rfl)
        (fun i => by rw [Finsupp.comapDomain_apply, he, Fin.rev_castSucc]; rfl) f]

/-- **The expansion along flows is a nest** (item P7). `iterCoeff` applies `θ_0` last, so its
coefficient at `α` is the nested coefficient of `θ_{c-1}, …, θ_0` at `α` reversed. -/
theorem iterCoeff_eq_nestCoeff {K : Type u} [Field K] {c : ℕ} (θ : Fin c → (K →+* PowerSeries K))
    (α : Fin c →₀ ℕ) (f : K) :
    iterCoeff θ α f = nestCoeff (fun i => botAlgHom (θ i.rev))
      (α.comapDomain Fin.rev Fin.rev_injective.injOn) f :=
  iterCoeff_eq_nestCoeff_of θ α _ _ (fun _ => rfl) (fun _ => rfl) f

variable {k : Type u} [Field k]

/-- A torus expansion is the nest of its axes. -/
private theorem IsTorusExpansion.eq_nestHom {A : LinkFrame.{u} k}
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) : τ = nestHom fun j => botAlgHom ((torusAxis j).comp τ) :=
  hτ.unique fun ℓ f hf => nestHom_mul_prod _ _ _ fun j => hτ.axis j ℓ f hf

/-- **The torus expansion is a nest** (item P7): the coefficients of `τ(f)` are the nested
coefficients of the axes `τ_j = torusAxis j ∘ τ`. -/
theorem IsTorusExpansion.coeff_eq_nestCoeff {A : LinkFrame.{u} k}
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) (β : Fin A.rank →₀ ℕ) (f : A.X.functionField) :
    MvPowerSeries.coeff β (τ f) = nestCoeff (fun j => botAlgHom ((torusAxis j).comp τ)) β f := by
  rw [← coeff_nestHom, ← hτ.eq_nestHom]

/-- The axes of the expansion along the torus and the flows `θ`: the flows `θ_{r-1}, …, θ_0`, then
the axes `τ_0, …, τ_{n-1}` of the torus expansion. -/
noncomputable def expansionAxes (A : LinkFrame.{u} k)
    (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField)
    (θ : Fin A.chainLength → (A.X.functionField →+* PowerSeries A.X.functionField)) :
    Fin (A.chainLength + A.rank) →
      (A.X.functionField →ₐ[(⊥ : Subfield A.X.functionField)] PowerSeries A.X.functionField) :=
  Fin.append (fun i => botAlgHom (θ i.rev)) fun j => botAlgHom ((torusAxis j).comp τ)

/-- The exponents of the expansion along the torus and the chain, reindexed to match
`expansionAxes`: the chain exponents reversed, then the torus exponents. -/
noncomputable def expansionIndex (A : LinkFrame.{u} k) :
    ((Fin A.rank ⊕ Fin A.chainLength) →₀ ℕ) ≃ (Fin (A.chainLength + A.rank) →₀ ℕ) :=
  (Finsupp.domCongr ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv))).toEquiv

private theorem expansionIndex_castAdd (A : LinkFrame.{u} k) (d : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ)
    (i : Fin A.chainLength) : A.expansionIndex d (Fin.castAdd A.rank i) = d (Sum.inr i.rev) := by
  simp [expansionIndex, Finsupp.equivMapDomain_apply]

private theorem expansionIndex_natAdd (A : LinkFrame.{u} k) (d : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ)
    (j : Fin A.rank) : A.expansionIndex d (Fin.natAdd A.chainLength j) = d (Sum.inl j) := by
  simp [expansionIndex, Finsupp.equivMapDomain_apply]

/-- **The expansion along the torus and the chain is a nest** (item P7): the coefficient of `Θ(f)`
at `d` is the nested coefficient of the expansion axes at the reindexed `d`. -/
theorem IsTorusExpansion.coeff_expansion_eq_nestCoeff {A : LinkFrame.{u} k}
    {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ)
    (θ : Fin A.chainLength → (A.X.functionField →+* PowerSeries A.X.functionField))
    (d : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ) (f : A.X.functionField) :
    MvPowerSeries.coeff d (A.expansion τ f θ) =
      nestCoeff (A.expansionAxes τ θ) (A.expansionIndex d) f := by
  have h1 : ∀ i, (A.expansionIndex d).comapDomain (Fin.castAdd A.rank)
      (Fin.castAdd_injective _ _).injOn i = (Finsupp.sumFinsuppEquivProdFinsupp d).2 i.rev :=
    fun i => by
      rw [Finsupp.comapDomain_apply, expansionIndex_castAdd, Finsupp.snd_sumFinsuppEquivProdFinsupp]
  have h2 : (A.expansionIndex d).comapDomain (Fin.natAdd A.chainLength)
      (Fin.natAdd_injective _ _).injOn = (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
    ext j
    rw [Finsupp.comapDomain_apply, expansionIndex_natAdd, Finsupp.fst_sumFinsuppEquivProdFinsupp]
  rw [expansionAxes, nestCoeff_append, h2,
    ← iterCoeff_eq_nestCoeff_of θ _ _ _ (fun _ => rfl) h1, ← hτ.coeff_eq_nestCoeff]
  rfl

end Singularity.LinkFrame
