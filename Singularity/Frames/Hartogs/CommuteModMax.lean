/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Hartogs.Substitution
import Singularity.Frames.Hartogs.Translate

/-!
# Commuting flows modulo the maximal ideal

This file starts step (G19b) of item PC.7f of the plan for Statement P (issue #1432). Let `z` be a local subring of a field `K` and let `φ : K → K[[X]]` and `α : K → K[[Y]]` be flows that preserve `z`, with finitely many variables. Let `g` be a family of series in `K[[Y, X]]` with constant terms `0` and `g_i ≡ X_i` modulo `m_z`, and suppose the double expansion of `α` then `φ` is that of `φ` then `α` after the substitution `X ↦ g`.

* `Singularity.Hartogs.coeff_subst_substFamily_mem`: the substitution `X ↦ g` keeps series over `z` over `z`, and modulo `m_z` it is the swap of the two blocks of variables.
* `Singularity.Hartogs.coeff_mem_translateIdeal`: if the positive degree coefficients of `α(f)`, `f ∈ z`, lie in `m_z`, then they lie in the translate prime `P` of `φ`.

The proof of the second reads both sides of the commutation modulo `m_z`: the coefficient of `Y^a X^e` in the double expansion of `α` then `φ` is the coefficient of `X^e` in `φ` of the coefficient of `Y^a` of `α(f)`, and modulo `m_z` it equals the coefficient of `X^e Y^a` in the double expansion of `φ` then `α`, which is the coefficient of `Y^a` in `α` of a member of `z`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σX σY : Type*}

/-- The coefficient of `Y^a X^e` after the swap of the two blocks is the coefficient of `X^e Y^a`. -/
theorem coeff_rename_sumComm (F : MvPowerSeries (σX ⊕ σY) K) (a : σY →₀ ℕ) (e : σX →₀ ℕ) :
    coeff ((sumSplit σY σX).symm (a, e)) (rename (Equiv.sumComm σX σY).toEmbedding F) =
      coeff ((sumSplit σX σY).symm (e, a)) F := by
  have h : (sumSplit σY σX).symm (a, e) =
      ((sumSplit σX σY).symm (e, a)).embDomain (Equiv.sumComm σX σY).toEmbedding := by
    ext l
    rcases l with l | l
    · change _ = Finsupp.embDomain _ _ ((Equiv.sumComm σX σY).toEmbedding (Sum.inr l))
      rw [Finsupp.embDomain_apply_self]
      simp [sumSplit]
    · change _ = Finsupp.embDomain _ _ ((Equiv.sumComm σX σY).toEmbedding (Sum.inl l))
      rw [Finsupp.embDomain_apply_self]
      simp [sumSplit]
  rw [h, coeff_embDomain_rename]

variable [Finite σX] [Finite σY]

/-- **Substitution modulo `m_z`.** If `g_i ≡ X_i` modulo `m_z` and `F` is a series over `z`, then `F(g, Y)` is a series over `z` and `F(g, Y) ≡ F(X, Y)` modulo `m_z`, read with the blocks of variables swapped. -/
theorem coeff_subst_substFamily_mem (z : LocalSubring K) {g : σX → MvPowerSeries (σY ⊕ σX) K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgX : ∀ i d, coeff d (g i - X (Sum.inr i)) ∈ maxSet z)
    {F : MvPowerSeries (σX ⊕ σY) K} (hF : ∀ d, coeff d F ∈ z.toSubring) (d : σY ⊕ σX →₀ ℕ) :
    coeff d (subst (substFamily g) F) ∈ z.toSubring ∧
      coeff d (subst (substFamily g) F - rename (Equiv.sumComm σX σY).toEmbedding F) ∈
        maxSet z := by
  classical
  have hXz : ∀ i d, coeff d (X (Sum.inr i) : MvPowerSeries (σY ⊕ σX) K) ∈ z.toSubring :=
    fun i d => by
      rw [coeff_X]
      split_ifs
      exacts [z.toSubring.one_mem, z.toSubring.zero_mem]
  have hgz : ∀ i, g i ∈ (MvPowerSeries.map z.toSubring.subtype).range := fun i =>
    (mem_range_map_subtype_iff _ _).2 fun d => by
      have h := z.toSubring.add_mem (mem_of_mem_maxSet (hgX i d)) (hXz i d)
      rwa [← map_add, sub_add_cancel] at h
  choose g' hg' using hgz
  obtain ⟨F', rfl⟩ := (mem_range_map_subtype_iff _ F).2 hF
  set G' : σX ⊕ σY → MvPowerSeries (σY ⊕ σX) z.toSubring := Sum.elim g' fun j => X (Sum.inl j)
    with hG'_def
  have hG' : HasSubst G' := hasSubst_of_constantCoeff_zero fun j => by
    rcases j with i | j
    · show constantCoeff (g' i) = 0
      have h := hg0 i
      rw [← hg' i, ← coeff_zero_eq_constantCoeff_apply, coeff_map] at h
      apply Subtype.ext
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact h
    · show constantCoeff (X (Sum.inl j)) = 0
      rw [constantCoeff_X]
  have hmap : substFamily g = fun j => MvPowerSeries.map z.toSubring.subtype (G' j) := by
    funext j
    rcases j with i | j
    · exact (hg' i).symm
    · show X (Sum.inl j) = MvPowerSeries.map _ (X (Sum.inl j))
      rw [map_X]
  have hsub : subst (substFamily g) (MvPowerSeries.map z.toSubring.subtype F') =
      MvPowerSeries.map z.toSubring.subtype (subst G' F') := by
    rw [map_subst hG', hmap]
  rw [hsub, rename_map, ← map_sub, coeff_map, coeff_map]
  refine ⟨(coeff d (subst G' F')).2, ⟨coeff d (subst G' F' - rename (Equiv.sumComm σX σY).toEmbedding F'),
    ?_, rfl⟩⟩
  have hres : (fun j => MvPowerSeries.map (IsLocalRing.residue z.toSubring) (G' j)) =
      X ∘ (Equiv.sumComm σX σY).toEmbedding := by
    funext j
    rcases j with i | j
    · have h1 : g i - X (Sum.inr i) =
          MvPowerSeries.map z.toSubring.subtype (g' i - X (Sum.inr i)) := by
        rw [map_sub, map_X, hg' i]
      show MvPowerSeries.map _ (g' i) = X (Sum.inr i)
      ext n
      have h2 := hgX i n
      rw [h1, coeff_map] at h2
      have h3 := (IsLocalRing.residue_eq_zero_iff _).2 ((coe_mem_maxSet_iff _).1 h2)
      rw [map_sub, map_sub, sub_eq_zero] at h3
      rw [← map_X (f := IsLocalRing.residue z.toSubring) (Sum.inr i), coeff_map, coeff_map, h3]
    · show MvPowerSeries.map _ (X (Sum.inl j)) = X (Sum.inl j)
      rw [map_X]
  rw [SetLike.mem_coe, ← IsLocalRing.residue_eq_zero_iff,
    ← coeff_map (f := IsLocalRing.residue z.toSubring),
    map_sub, map_subst hG', hres,
    ← rename_eq_subst, rename_map, sub_self, map_zero]

/-- **Step (G19b), the key lemma.** If `φ` and `α` preserve `z`, the substitution `X ↦ g` with `g ≡ X` modulo `m_z` carries the double expansion of `φ` then `α` to that of `α` then `φ`, and the positive degree coefficients of `α(f)`, `f ∈ z`, lie in `m_z`, then they lie in the translate prime of `φ`. -/
theorem coeff_mem_translateIdeal (φ : K →ₐ[k] MvPowerSeries σX K)
    (α : K →ₐ[k] MvPowerSeries σY K) (z : LocalSubring K) (hφz : PreservesSubring φ z.toSubring)
    (hαz : PreservesSubring α z.toSubring) {g : σX → MvPowerSeries (σY ⊕ σX) K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgX : ∀ i d, coeff d (g i - X (Sum.inr i)) ∈ maxSet z)
    (hcomm : ∀ f, doubleExpand α φ f = subst (substFamily g) (doubleExpand φ α f))
    (hα : ∀ f ∈ z.toSubring, ∀ d ≠ 0, coeff d (α f) ∈ maxSet z)
    {f : K} (hf : f ∈ z.toSubring) {a : σY →₀ ℕ} (ha : a ≠ 0) :
    (⟨coeff a (α f), hαz f hf a⟩ : z.toSubring) ∈ translateIdeal φ z hφz := by
  rw [mem_translateIdeal]
  show ∀ e, coeff e (φ (coeff a (α f))) ∈ maxSet z
  intro e
  have hA₂ : ∀ n, coeff n (doubleExpand φ α f) ∈ z.toSubring := fun n => by
    rw [doubleExpand_apply, coeff_extendCoeffwise]
    exact hαz _ (hφz f hf _) _
  obtain ⟨-, h⟩ := coeff_subst_substFamily_mem z hg0 hgX hA₂ ((sumSplit σY σX).symm (a, e))
  have h₁ : coeff e (φ (coeff a (α f))) =
      coeff ((sumSplit σY σX).symm (a, e)) (doubleExpand α φ f) := by
    rw [doubleExpand_apply, coeff_extendCoeffwise, AddEquiv.apply_symm_apply]
    rfl
  have h₂ : coeff ((sumSplit σY σX).symm (a, e))
      (rename (Equiv.sumComm σX σY).toEmbedding (doubleExpand φ α f)) =
        coeff a (α (coeff e (φ f))) := by
    rw [coeff_rename_sumComm, doubleExpand_apply, coeff_extendCoeffwise,
      AddEquiv.apply_symm_apply]
    rfl
  have h₄ : coeff ((sumSplit σY σX).symm (a, e))
      (rename (Equiv.sumComm σX σY).toEmbedding (doubleExpand φ α f)) ∈ maxSet z := by
    rw [h₂]
    exact hα _ (hφz f hf e) a ha
  have h₃ := add_mem_maxSet h h₄
  rwa [← map_add, sub_add_cancel, ← hcomm, ← h₁] at h₃

end Singularity.Hartogs
