/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightFlatPinVisible
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.PairSymmetry
import Singularity.Charts.CorankZero

/-!
# Tight `C♭`: the pinned datum

Let `D` be a marked datum of `C♭` and `z_i`, one for each marked translation `α_l` with `l = pin i`, a Gauss tuple over `K(a)` of radii `ρ_l`. This file builds the datum `D⁺ = Charts.Datum.pinExtend` of the pinned extension, without its flows: it has the same `K₀`, `a` and `γ`, the elements `(T, z)`, so that its field is `K(z)`, and as translations the unmarked translations of `D`, each extended to `K(z)` so that it fixes `z`. The flows, the model and the set `Ψ⁺` are parameters. With the model `A[z]` and the set `Ψ⁺` of `Charts.Datum.pinΨ`, which contains `Ψ`, the `z_i` and a witness of tightness for each pin below its cap, `D⁺` has all the static fields of a datum of `C♭` (`Charts.Datum.isFlatDatum_pinExtend`) and of a pin shape (`Charts.Datum.isPinShape_pinExtend`). The witnesses are the hypothesis of the visibility clause at a pin (`Charts.Datum.exists_mem_pinΨ_isTightWitness`).

## The proof

A map `α : K → K⟦X⟧` with constant coefficient the identity extends to `K(z)` fixing `z` when `z` is algebraically independent over `K` (`Charts.extendTupleHom`). The integral model of `α` over `A`, with constant `d`, gives one of the extension over `A[z]` with the same `d`: the rescaled series `α(f)(dX)` has coefficients in `R_{A[z]}` for `f ∈ A` and for `f = z_i`, hence for `f ∈ A[z]` and then for `f ∈ R_{A[z]}` (Lemma 21.1.8(b), `Charts.rescale_mem_of_mem_adjoin` and `Charts.rescale_mem_of_mem_localRing`). The tuple `a` stays Gauss of radius `1` over `K(z)`, since `(a, z)` is a Gauss tuple over `K` and the order of a Gauss tuple can be swapped.

## Main definitions and results

* `Charts.extendTupleAlgHom`: the extension of a `k`-algebra map `L → L⟦X⟧` to `L(a)` that fixes `a`.
* `Charts.castAlgHom`: such a map moved along an equality of subfields.
* `Charts.Datum.Marking.unpin`, `Charts.Datum.Marking.unpinIndex`: the unmarked translations, in increasing order.
* `Charts.Datum.pinExtend`: the pinned datum `D⁺`.
* `Charts.Datum.pinΨ`: the set `Ψ ∪ {z_i} ∪ {witnesses} ∪ {1}`.
* `Charts.Datum.isFlatDatum_pinExtend`: `D⁺` is a datum of `C♭`, given its flows and its fullness.
* `Charts.Datum.isPinShape_pinExtend`: `D⁺` is a pin shape of `D`, given its flows.
* `Charts.Datum.exists_mem_pinΨ_isTightWitness`: each pin below its cap has a witness in `Ψ⁺`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Extension

variable {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*}

open Classical in
/-- The extension of the `k`-algebra map `α : L → L⟦X⟧` to `L(a)` that fixes `a`, when `α` has constant coefficient the identity and `a` is algebraically independent over `L` (`Charts.extendTupleHom`); otherwise the constant map `f ↦ f`. -/
noncomputable def extendTupleAlgHom (α : L →ₐ[k] PowerSeries L) (a : ι → HahnSeries ℝ κ) :
    adjoinTuple L a →ₐ[k] PowerSeries (adjoinTuple L a) :=
  if h : (∀ f, PowerSeries.constantCoeff (α f) = f) ∧ AlgebraicIndependent L a then
    { toRingHom := extendTupleHom α.toRingHom h.1 h.2
      commutes' := fun r => by
        have e : algebraMap k (adjoinTuple L a) r = inclAdjoinTuple L a (algebraMap k L r) :=
          ((IntermediateField.inclusion (le_adjoinTuple L a)).commutes r).symm
        change extendTupleHom α.toRingHom h.1 h.2 (algebraMap k (adjoinTuple L a) r) = _
        rw [e, extendTupleHom_incl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
          PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, PowerSeries.map_C, ← e] }
  else IsScalarTower.toAlgHom k (adjoinTuple L a) (PowerSeries (adjoinTuple L a))

theorem coe_extendTupleAlgHom {α : L →ₐ[k] PowerSeries L} {a : ι → HahnSeries ℝ κ}
    (hα : ∀ f, PowerSeries.constantCoeff (α f) = f) (hind : AlgebraicIndependent L a) :
    ⇑(extendTupleAlgHom α a) = ⇑(extendTupleHom α.toRingHom hα hind) := by
  rw [extendTupleAlgHom, dite_eq_left ⟨hα, hind⟩]
  rfl

/-- A `k`-algebra map `L' → L'⟦X⟧`, read on `L` along `L = L'`. -/
noncomputable def castAlgHom {L L' : IntermediateField k (HahnSeries ℝ κ)} (h : L = L')
    (α : L' →ₐ[k] PowerSeries L') : L →ₐ[k] PowerSeries L :=
  (PowerSeries.mapAlgHom ((IntermediateField.equivOfEq h).symm : L' →ₐ[k] L)).comp
    (α.comp (IntermediateField.equivOfEq h : L →ₐ[k] L'))

theorem seriesCoeff_castAlgHom {L L' : IntermediateField k (HahnSeries ℝ κ)} (h : L = L')
    (α : L' →ₐ[k] PowerSeries L') (e : ℕ) (f : HahnSeries ℝ κ) :
    seriesCoeff L (castAlgHom h α) e f = seriesCoeff L' α e f := by
  subst h
  rfl

theorem hasIntegralModel_castAlgHom {L L' : IntermediateField k (HahnSeries ℝ κ)} (h : L = L')
    {B : Subalgebra k (HahnSeries ℝ κ)} {α : L' →ₐ[k] PowerSeries L'}
    (hα : HasIntegralModel L' B α) : HasIntegralModel L B (castAlgHom h α) := by
  subst h
  convert hα using 1
  exact AlgHom.ext fun x => PowerSeries.ext fun n => rfl

/-- **Integral models extend to `A[a]`.** If `α` has an integral model over the affine model `A ⊆ L` and `a` is algebraically independent over `L`, then the extension of `α` to `L(a)` that fixes `a` has an integral model over `A[a]`, with the same constant `d`. -/
theorem hasIntegralModel_extendTupleAlgHom {α : L →ₐ[k] PowerSeries L}
    {a : ι → HahnSeries ℝ κ} {A : Subalgebra k (HahnSeries ℝ κ)}
    (hAL : (A : Set (HahnSeries ℝ κ)) ⊆ L)
    (hα : HasIntegralModel L A α) (hind : AlgebraicIndependent L a) :
    HasIntegralModel (adjoinTuple L a)
      (Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range a)) (extendTupleAlgHom α a) := by
  obtain ⟨hα0, d, hdA, hd0, hd⟩ := hα
  set A' := Algebra.adjoin k ((A : Set (HahnSeries ℝ κ)) ∪ Set.range a)
  have hAA' : A ≤ A' := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hSL : (A : Set (HahnSeries ℝ κ)) ∪ Set.range a ⊆ adjoinTuple L a :=
    Set.union_subset (fun x hx => le_adjoinTuple L a (hAL hx))
      (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple L a i)
  have hA'L : (A' : Set (HahnSeries ℝ κ)) ⊆ adjoinTuple L a := fun x hx =>
    Algebra.adjoin_le (S := (adjoinTuple L a).toSubalgebra) hSL hx
  have hdL : d ∈ L := by
    obtain ⟨x, hx, s, hs, -, rfl⟩ := hdA
    exact div_mem (hAL hx) (hAL hs)
  have hcoe := coe_extendTupleAlgHom hα0 hind
  have hβ0 := constantCoeff_extendTupleHom α.toRingHom hα0 hind
  refine ⟨fun f => by rw [hcoe]; exact hβ0 f, d, Monomialization.localRing_mono hAA' hdA, hd0,
    fun f hf e => ?_⟩
  set v : adjoinTuple L a := ⟨d, le_adjoinTuple L a hdL⟩
  have hk : ∀ c : k, extendTupleHom α.toRingHom hα0 hind (algebraMap k (adjoinTuple L a) c) =
      PowerSeries.C (algebraMap k (adjoinTuple L a) c) := by
    intro c
    rw [← congrFun hcoe, AlgHom.commutes, PowerSeries.algebraMap_apply]
  have hgen : ∀ x : adjoinTuple L a, (x : HahnSeries ℝ κ) ∈ (A : Set (HahnSeries ℝ κ)) ∪
      Set.range a → PowerSeries.rescale v (extendTupleHom α.toRingHom hα0 hind x) ∈
        seriesSubring (adjoinTuple L a) (localRing A') := by
    rintro x (hx | ⟨i, hi⟩)
    · refine mem_seriesSubring.2 fun e => ?_
      rw [coe_coeff_rescale]
      have h1 : seriesCoeff (adjoinTuple L a) (extendTupleHom α.toRingHom hα0 hind) e x =
          seriesCoeff L α e x :=
        seriesCoeff_extendTupleHom _ hα0 hind (hAL hx) e
      rw [h1]
      exact Monomialization.localRing_mono hAA' (hd _ (Monomialization.mem_localRing_of_mem hx) e)
    · obtain rfl : x = genAdjoinTuple L a i := Subtype.ext hi.symm
      refine mem_seriesSubring.2 fun e => ?_
      rw [extendTupleHom_gen, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with he
      · subst he
        rw [pow_zero, one_mul]
        exact Monomialization.mem_localRing_of_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
      · rw [mul_zero]
        exact zero_mem _
  have hfL : f ∈ adjoinTuple L a := by
    obtain ⟨x, hx, s, hs, -, rfl⟩ := hf
    exact div_mem (hA'L hx) (hA'L hs)
  have hmem := rescale_mem_of_mem_localRing hβ0 hA'L
    (fun x hx => rescale_mem_of_mem_adjoin hk hSL hgen x hx) ⟨f, hfL⟩ hf e
  rw [coe_coeff_rescale] at hmem
  rw [hcoe]
  exact hmem

end Extension

namespace Datum

namespace Marking

variable {D : Datum k κ} (M : D.Marking)

/-- The `i`-th unmarked translation, in increasing order. -/
noncomputable def unpin (i : Fin (M.Λᶜ).card) : Fin D.m :=
  (M.Λᶜ).orderEmbOfFin rfl i

theorem unpin_notMem (i : Fin (M.Λᶜ).card) : M.unpin i ∉ M.Λ :=
  Finset.mem_compl.1 ((M.Λᶜ).orderEmbOfFin_mem rfl i)

/-- The position of an unmarked translation among the unmarked translations. -/
noncomputable def unpinIndex {l : Fin D.m} (hl : l ∉ M.Λ) : Fin (M.Λᶜ).card :=
  ((M.Λᶜ).orderIsoOfFin rfl).symm ⟨l, Finset.mem_compl.2 hl⟩

theorem unpin_unpinIndex {l : Fin D.m} (hl : l ∉ M.Λ) : M.unpin (M.unpinIndex hl) = l := by
  rw [unpin, ← Finset.coe_orderIsoOfFin_apply, unpinIndex, OrderIso.apply_symm_apply]

end Marking

/-- **The pinned datum `D⁺`** with flows `g'`, model `A'` and finite set `Ψ'`: the field `K₀` and the tuple `a`, the constant `γ`, the elements `(T, z)`, and as translations the unmarked translations `α_l` of `D`, each extended to `K(z)` so that it fixes `z`, with their charts, directions and caps. The charts are not read by `C♭`. -/
noncomputable def pinExtend (D : Datum k κ) (M : D.Marking) (z : Fin M.Λ.card → HahnSeries ℝ κ)
    (q' : ℕ) (g' : Fin q' → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (A' : Subalgebra k (HahnSeries ℝ κ))
    (Ψ' : Finset (HahnSeries ℝ κ)) : Datum k κ where
  K₀ := D.K₀
  j := D.j + M.Λ.card
  T := Fin.append D.T z
  N := D.N
  a := D.a
  q := q'
  g := g'
  m := (M.Λᶜ).card
  σ i := D.σ (M.unpin i)
  dir i := D.dir (M.unpin i)
  α i := castAlgHom (adjoinTuple_adjoinTuple_append D.K₀ D.T z).symm
    (extendTupleAlgHom (D.α (M.unpin i)) z)
  cap i := D.cap (M.unpin i)
  γ := D.γ
  A := A'
  Ψ := Ψ'

section PinExtend

variable {D : Datum k κ} {M : D.Marking} {z : Fin M.Λ.card → HahnSeries ℝ κ} {q' : ℕ}
  {g' : Fin q' → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {A' : Subalgebra k (HahnSeries ℝ κ)}
  {Ψ' : Finset (HahnSeries ℝ κ)}

/-- The field of `D⁺` is `K(z)`. -/
theorem field_pinExtend : (D.pinExtend M z q' g' A' Ψ').field = adjoinTuple D.field z :=
  (adjoinTuple_adjoinTuple_append D.K₀ D.T z).symm

/-- On `K`, the `i`-th translation of `D⁺` is the `i`-th unmarked translation of `D`. -/
theorem seriesCoeff_pinExtend {i : Fin (M.Λᶜ).card}
    (hα : ∀ f, PowerSeries.constantCoeff (D.α (M.unpin i) f) = f)
    (hind : AlgebraicIndependent D.field z) {f : HahnSeries ℝ κ} (hf : f ∈ D.field) (e : ℕ) :
    seriesCoeff (D.pinExtend M z q' g' A' Ψ').field ((D.pinExtend M z q' g' A' Ψ').α i) e f =
      seriesCoeff D.field (D.α (M.unpin i)) e f := by
  refine (seriesCoeff_castAlgHom (adjoinTuple_adjoinTuple_append D.K₀ D.T z).symm _ e f).trans ?_
  rw [coe_extendTupleAlgHom hα hind]
  exact seriesCoeff_extendTupleHom _ hα hind hf e

/-- The translations of `D⁺` fix `z`. -/
theorem seriesCoeff_pinExtend_z {i : Fin (M.Λᶜ).card}
    (hα : ∀ f, PowerSeries.constantCoeff (D.α (M.unpin i) f) = f)
    (hind : AlgebraicIndependent D.field z) (j : Fin M.Λ.card) (e : ℕ) :
    seriesCoeff (D.pinExtend M z q' g' A' Ψ').field ((D.pinExtend M z q' g' A' Ψ').α i) e (z j) =
      if e = 0 then z j else 0 := by
  refine (seriesCoeff_castAlgHom (adjoinTuple_adjoinTuple_append D.K₀ D.T z).symm _ e
    (z j)).trans ?_
  rw [coe_extendTupleAlgHom hα hind, seriesCoeff,
    extendTupleHom_fix _ hα hind j, PowerSeries.coeff_C, ofAmbient_of_mem (mem_adjoinTuple _ z j)]
  split_ifs <;> rfl

/-- `(T, z)` is algebraically independent over `K₀`. -/
theorem algebraicIndependent_pinExtend (hT : AlgebraicIndependent D.K₀ D.T)
    (hz : AlgebraicIndependent D.field z) :
    AlgebraicIndependent (D.pinExtend M z q' g' A' Ψ').K₀ (D.pinExtend M z q' g' A' Ψ').T := by
  change AlgebraicIndependent D.K₀ (Fin.append D.T z)
  have hle : ∀ x ∈ Algebra.adjoin D.K₀ (Set.range D.T), x ∈ D.field := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact mem_adjoinTuple _ _ i
    | algebraMap r => exact le_adjoinTuple D.K₀ D.T r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let f : Algebra.adjoin D.K₀ (Set.range D.T) →+* D.field :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hz' : AlgebraicIndependent (Algebra.adjoin D.K₀ (Set.range D.T)) z :=
    AlgebraicIndependent.of_ringHom_of_comp_eq (x := z) f (RingHom.id (HahnSeries ℝ κ)) hz
      (fun x y h => Subtype.ext (congrArg Subtype.val h :)) (RingHom.ext fun _ => rfl)
  have hs := (AlgebraicIndependent.sumElim_iff.2 ⟨hT, hz'⟩).comp
    (Sum.swap ∘ finSumFinEquiv.symm) (Sum.swap_leftInverse.injective.comp finSumFinEquiv.symm.injective)
  convert hs using 1
  funext x
  induction x using Fin.addCases with
  | left i => simp
  | right i => simp

/-- `a` is a Gauss tuple of radius `1` over `K(z)`. -/
theorem gauss_pinExtend {ρ : Fin M.Λ.card → ℝ≥0} (ha : IsGaussTuple D.field D.a fun _ => 1)
    (hz : IsGaussTuple (adjoinTuple D.field D.a) z ρ) :
    IsGaussTuple (D.pinExtend M z q' g' A' Ψ').field (D.pinExtend M z q' g' A' Ψ').a
      fun _ => 1 := by
  rw [field_pinExtend]
  exact (ha.sumElim hz).sumElim_swap.of_sumElim

/-- `A[z]` is an affine model of `K(z)`. -/
theorem model_pinExtend (hA : IsAffineModelIn D.field D.A) (hz : ∀ i, absVal (z i) ≤ 1) :
    IsAffineModelIn (D.pinExtend M z q' g' A' Ψ').field
      (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range z)) := by
  rw [field_pinExtend]
  exact isAffineModelIn_adjoinTuple hA hz

/-- Each translation of `D⁺` has an integral model over `A[z]`. -/
theorem integralModel_pinExtend (hA : IsAffineModelIn D.field D.A) {i : Fin (M.Λᶜ).card}
    (hα : HasIntegralModel D.field D.A (D.α (M.unpin i))) (hind : AlgebraicIndependent D.field z) :
    HasIntegralModel (D.pinExtend M z q' g' A' Ψ').field
      (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range z))
      ((D.pinExtend M z q' g' A' Ψ').α i) :=
  hasIntegralModel_castAlgHom (adjoinTuple_adjoinTuple_append D.K₀ D.T z).symm
    (hasIntegralModel_extendTupleAlgHom hA.2.1 hα hind)

end PinExtend

section Witness

open Classical in
/-- A witness of tightness of the `i`-th marked translation at its floor, if one exists, and `1` otherwise. -/
noncomputable def pinWitness (D : Datum k κ) (M : D.Marking) (i : Fin M.Λ.card) :
    HahnSeries ℝ κ :=
  if h : ∃ f ∈ D.field, f ≠ 0 ∧ IsTightWitness D.field (D.α (M.pin i)) (M.ρ (M.pin i)) f then
    h.choose else 1

open Classical in
/-- The set `Ψ⁺ = Ψ ∪ {z_i} ∪ {witnesses} ∪ {1}` of the pinned datum. -/
noncomputable def pinΨ (D : Datum k κ) (M : D.Marking) (z : Fin M.Λ.card → HahnSeries ℝ κ) :
    Finset (HahnSeries ℝ κ) :=
  D.Ψ ∪ Finset.univ.image z ∪ Finset.univ.image (pinWitness D M) ∪ {1}

variable {D : Datum k κ} {M : D.Marking} {z : Fin M.Λ.card → HahnSeries ℝ κ}

theorem subset_pinΨ : D.Ψ ⊆ pinΨ D M z := fun _ h => by simp [pinΨ, h]

theorem mem_pinΨ_z (i : Fin M.Λ.card) : z i ∈ pinΨ D M z := by simp [pinΨ]

theorem one_mem_pinΨ : (1 : HahnSeries ℝ κ) ∈ pinΨ D M z := by simp [pinΨ]

theorem pinWitness_mem (i : Fin M.Λ.card) : pinWitness D M i ∈ pinΨ D M z := by simp [pinΨ]

theorem pinWitness_spec (i : Fin M.Λ.card) : pinWitness D M i ∈ D.field ∧ pinWitness D M i ≠ 0 := by
  rw [pinWitness]
  split_ifs with h
  · exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  · exact ⟨one_mem _, one_ne_zero⟩

/-- The elements of `Ψ⁺` are nonzero elements of `K(z)`, when those of `Ψ` are nonzero elements of `K` and the `z_i` are nonzero. -/
theorem mem_pinΨ (hΨ : ∀ ψ ∈ D.Ψ, ψ ∈ D.field ∧ ψ ≠ 0) (hz : ∀ i, z i ≠ 0) :
    ∀ ψ ∈ pinΨ D M z, ψ ∈ adjoinTuple D.field z ∧ ψ ≠ 0 := by
  intro ψ h
  simp only [pinΨ, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton] at h
  rcases h with ((h | ⟨i, rfl⟩) | ⟨i, rfl⟩) | rfl
  · exact ⟨le_adjoinTuple _ z (hΨ ψ h).1, (hΨ ψ h).2⟩
  · exact ⟨mem_adjoinTuple _ z i, hz i⟩
  · exact ⟨le_adjoinTuple _ z (pinWitness_spec i).1, (pinWitness_spec i).2⟩
  · exact ⟨one_mem _, one_ne_zero⟩

/-- **Witnesses in `Ψ⁺`.** In a tight-flat datum, each pin below its cap has a witness of tightness at its floor in `Ψ⁺`: the hypothesis of the visibility clause at a pin (`Charts.Datum.IsPinShape.pin_visible`). -/
theorem exists_mem_pinΨ_isTightWitness {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ}
    (hD : D.IsTightFlatDatum G n M) (i : Fin M.Λ.card)
    (hlt : M.ρ (M.pin i) < D.cap (M.pin i)) :
    ∃ f ∈ pinΨ D M z, f ∈ D.field ∧ IsTightWitness D.field (D.α (M.pin i)) (M.ρ (M.pin i)) f := by
  have h := hD.exists_isTightWitness (M.pin_mem i) hlt
  refine ⟨pinWitness D M i, pinWitness_mem i, ?_⟩
  rw [pinWitness, dite_eq_left h]
  exact ⟨h.choose_spec.1, h.choose_spec.2.2⟩

end Witness

section Assembly

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {D : Datum k κ}
  {M : D.Marking} {z : Fin M.Λ.card → HahnSeries ℝ κ} {q' : ℕ}
  {g' : Fin q' → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

theorem algebraicIndependent_of_gauss (hD : D.IsMarkedFlatDatum G n M)
    (hz : IsGaussTuple (adjoinTuple D.field D.a) z fun i => M.ρ (M.pin i)) :
    AlgebraicIndependent D.field z :=
  (hz.mono (le_adjoinTuple _ _)).algebraicIndependent fun i => hD.floor_pos _ (M.pin_mem i)

/-- **`D⁺` is a datum of `C♭`.** Let `D` be a marked datum of `C♭` and `z` a Gauss tuple over `K(a)` of the floors of the marked translations. With the model `A[z]` and the set `Ψ⁺`, the pinned datum satisfies the hypotheses of `C♭`, once its flows are generic flows with group laws over `(K(z), a)`, some flow is a torus flow for each of `(T, z)` over `K₀`, and `K(z)` is full. -/
theorem isFlatDatum_pinExtend (hD : D.IsMarkedFlatDatum G n M)
    (hz : IsGaussTuple (adjoinTuple D.field D.a) z fun i => M.ρ (M.pin i))
    (hfull : IsFull (adjoinTuple D.field z))
    (hflow : ∀ t, IsGenericFlow G (adjoinTuple D.field z) D.a (g' t))
    (hlaw : ∀ t, HasGroupLaw (adjoinTuple D.field z) D.a (g' t))
    (htor : ∀ i, ∃ t, IsTorusFlow D.K₀ (Fin.append D.T z) i D.a (g' t)) :
    (D.pinExtend M z q' g' (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪ Set.range z))
      (pinΨ D M z)).IsFlatDatum G n := by
  have hF := hD.flat
  have hind := algebraicIndependent_of_gauss hD hz
  have hzabs : ∀ i, absVal (z i) = M.ρ (M.pin i) := hz.absVal_eq
  exact
  { fg := hF.fg
    trdeg_le := hF.trdeg_le
    lm := hF.lm
    algebraicIndependent := algebraicIndependent_pinExtend hF.algebraicIndependent hind
    full := by rw [field_pinExtend]; exact hfull
    N_pos := hF.N_pos
    gauss := gauss_pinExtend hF.gauss hz
    flow := fun t => by rw [field_pinExtend]; exact hflow t
    groupLaw := fun t => by rw [field_pinExtend]; exact hlaw t
    torus := htor
    integralModel := fun i => integralModel_pinExtend hF.model (hF.integralModel _) hind
    cap_pos := fun i => hF.cap_pos _
    cap_lt_one := fun i => hF.cap_lt_one _
    one_lt_γ := hF.one_lt_γ
    model := model_pinExtend hF.model fun i => by
      rw [hzabs]
      exact (hD.floor_le_cap _ (M.pin_mem i)).trans (hF.cap_lt_one _).le
    Ψ_mem := by
      rw [field_pinExtend]
      refine mem_pinΨ hF.Ψ_mem fun i h => ?_
      have := hzabs i
      rw [h, map_zero] at this
      exact (hD.floor_pos _ (M.pin_mem i)).ne this }

/-- **`D⁺` is a pin shape of `D`.** Let `D` be a marked datum of `C♭` and `z` a Gauss tuple over `K(a)` of the floors of the marked translations. With the model `A[z]` and the set `Ψ⁺`, the pinned datum is a pin shape of `D`, with the unmarked translations in increasing order, once its flows `g'_{ext t}` extend the `g_t` and fix `z`, and `g'_{tor i}` is a torus flow for `z_i` over `K`. -/
theorem isPinShape_pinExtend (hD : D.IsMarkedFlatDatum G n M)
    (hz : IsGaussTuple (adjoinTuple D.field D.a) z fun i => M.ρ (M.pin i))
    {ext : Fin D.q → Fin q'} {tor : Fin M.Λ.card → Fin q'}
    (hext : ∀ t, ∀ f ∈ D.field, g' (ext t) f = D.g t f) (hextz : ∀ t i, g' (ext t) (z i) = z i)
    (htor : ∀ i, ∀ f ∈ D.field, g' (tor i) f = f)
    (htorz : ∀ i, ∃ i', g' (tor i) (z i) = z i * (1 + D.a i'))
    (htor' : ∀ i i', i' ≠ i → g' (tor i) (z i') = z i') :
    IsPinShape D M z (D.pinExtend M z q' g' (Algebra.adjoin k ((D.A : Set (HahnSeries ℝ κ)) ∪
      Set.range z)) (pinΨ D M z)) ext tor fun _ hl => M.unpinIndex hl := by
  have hF := hD.flat
  have hind := algebraicIndependent_of_gauss hD hz
  exact
  { gauss := hz
    field_eq := field_pinExtend
    N_eq := rfl
    a_eq := HEq.rfl
    A_le := le_rfl
    A_den := ⟨1, D.A.one_mem, one_mem_pinΨ, fun x hx => ⟨0, by rwa [pow_zero, mul_one]⟩⟩
    Ψ_subset := subset_pinΨ
    z_mem_Ψ := mem_pinΨ_z
    ext_eq := hext
    ext_fix := hextz
    tor_fix := htor
    tor_mul := htorz
    tor_other := htor'
    cap_eq := fun l hl => by
      change D.cap (M.unpin (M.unpinIndex hl)) = _
      rw [M.unpin_unpinIndex hl]
    coeff_eq := fun l hl f hf e => by
      rw [seriesCoeff_pinExtend (hF.integralModel _).1 hind hf, M.unpin_unpinIndex hl]
    coeff_z := fun i j e => seriesCoeff_pinExtend_z (hF.integralModel _).1 hind j e }

end Assembly

end Datum

end Charts

end Singularity
