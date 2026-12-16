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
* `Singularity.Hartogs.coeff_mem_maxSet_genericTranslate`: step (G19b), `α` then preserves the generic translate `ξ` of `z`, and the positive degree coefficients of `α(f)`, `f ∈ ξ`, lie in `m_ξ`.
* `Singularity.Hartogs.coeff_div_mem_maxSet_genericTranslate`: step (G19b) for unit multiples, if `φ(m)` and `α(m)` are unit multiples of `m` over `z` and the positive degree coefficients of `α(m)/m` lie in `m_z`, then they lie in `m_ξ`.

The proof of the second reads both sides of the commutation modulo `m_z`: the coefficient of `Y^a X^e` in the double expansion of `α` then `φ` is the coefficient of `X^e` in `φ` of the coefficient of `Y^a` of `α(f)`, and modulo `m_z` it equals the coefficient of `X^e Y^a` in the double expansion of `φ` then `α`, which is the coefficient of `Y^a` in `α` of a member of `z`.

For `f = a / b` in `ξ`, with `a, b ∈ z` and `b ∉ P`, the element `b` is a unit of `ξ` and `α(b) = b T` with `T ≡ 1` modulo `m_ξ`, so `α(f) ≡ f` modulo `m_ξ`. For a unit multiple `m`, with `φ(m) = m V` and `α(m) = m U`, dividing the commutation of `m` by `m` gives `V(X) U(Y, X ↦ φ) = U(Y) V(X, Y ↦ α)(g)`. Modulo `m_z` the right side is `V`, so `U(Y, X ↦ φ) ≡ 1`, which puts the positive degree coefficients of `U` in `P`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- If `F ≡ F₀` and `G ≡ G₀` modulo `m_w`, with all four series over `w`, then `F G ≡ F₀ G₀`. -/
theorem coeff_mul_sub_mul_mem_maxSet {σ : Type*} {w : LocalSubring K}
    {F F₀ G G₀ : MvPowerSeries σ K} (hG : ∀ d, coeff d G ∈ w.toSubring)
    (hF₀ : ∀ d, coeff d F₀ ∈ w.toSubring) (hF : ∀ d, coeff d (F - F₀) ∈ maxSet w)
    (hGG : ∀ d, coeff d (G - G₀) ∈ maxSet w) (d : σ →₀ ℕ) :
    coeff d (F * G - F₀ * G₀) ∈ maxSet w := by
  have h : F * G - F₀ * G₀ = G * (F - F₀) + F₀ * (G - G₀) := by ring
  rw [h, map_add]
  exact add_mem_maxSet (coeff_mul_mem_maxSet hG hF d) (coeff_mul_mem_maxSet hF₀ hGG d)

/-- A series over `w` with constant term `1` and its other coefficients in `m_w` has an inverse of the same kind. -/
theorem exists_mul_eq_one_of_sub_one_mem {σ : Type*} {w : LocalSubring K} {T : MvPowerSeries σ K}
    (hT : ∀ d, coeff d T ∈ w.toSubring) (hT1 : constantCoeff T = 1)
    (hTm : ∀ d, coeff d (T - 1) ∈ maxSet w) :
    ∃ S : MvPowerSeries σ K, T * S = 1 ∧ (∀ d, coeff d S ∈ w.toSubring) ∧
      ∀ d, coeff d (S - 1) ∈ maxSet w := by
  obtain ⟨S, hS, hTS⟩ := exists_mul_eq_one_of_mem_range ((mem_range_map_subtype_iff _ _).2 hT)
    (by rw [hT1]; exact one_ne_zero) (by rw [hT1, inv_one]; exact w.toSubring.one_mem)
  have hSw := (mem_range_map_subtype_iff _ _).1 hS
  refine ⟨S, hTS, hSw, fun d => ?_⟩
  have h : S - 1 = S * (0 - (T - 1)) := by linear_combination hTS
  rw [h]
  refine coeff_mul_mem_maxSet hSw (fun n => ?_) d
  rw [map_sub, map_zero]
  exact sub_mem_maxSet (zero_mem_maxSet w) (hTm n)

variable {φ : K →ₐ[k] MvPowerSeries σX K} {α : K →ₐ[k] MvPowerSeries σY K}
  {z : LocalSubring K} {hφz : PreservesSubring φ z.toSubring}

/-- Under the hypotheses of `Singularity.Hartogs.coeff_mem_translateIdeal`, `α(f) ≡ f` modulo the maximal ideal of the generic translate `ξ`, for every `f ∈ ξ`. -/
theorem coeff_sub_C_mem_maxSet_genericTranslate (hα0 : ∀ f, constantCoeff (α f) = f)
    (hαz : PreservesSubring α z.toSubring) {g : σX → MvPowerSeries (σY ⊕ σX) K}
    (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgX : ∀ i d, coeff d (g i - X (Sum.inr i)) ∈ maxSet z)
    (hcomm : ∀ f, doubleExpand α φ f = subst (substFamily g) (doubleExpand φ α f))
    (hα : ∀ f ∈ z.toSubring, ∀ d ≠ 0, coeff d (α f) ∈ maxSet z)
    {f : K} (hf : f ∈ (genericTranslate φ z hφz).toSubring) (d : σY →₀ ℕ) :
    coeff d (α f - C f) ∈ maxSet (genericTranslate φ z hφz) := by
  classical
  set ξ := genericTranslate φ z hφz
  have hzξ : ∀ c ∈ z.toSubring, c ∈ ξ.toSubring := fun c hc => le_genericTranslate hc
  have hKL : ∀ c ∈ z.toSubring, ∀ n, coeff n (α c - C c) ∈ maxSet ξ := fun c hc n => by
    rw [map_sub, coeff_C]
    split_ifs with hn
    · rw [hn, coeff_zero_eq_constantCoeff_apply, hα0, sub_self]
      exact zero_mem_maxSet ξ
    · rw [sub_zero]
      exact mem_maxSet_genericTranslate
        (coeff_mem_translateIdeal φ α z hφz hαz hg0 hgX hcomm hα hc hn)
  obtain ⟨a, b, hb, hab⟩ := mem_genericTranslate.1 hf
  have hb0 : (b : K) ≠ 0 := fun h => hb (by
    rw [show b = 0 from Subtype.ext h]
    exact Ideal.zero_mem _)
  have hbinv := inv_mem_genericTranslate hb
  set T := C (b : K)⁻¹ * α b with hT_def
  have hTm : ∀ n, coeff n (T - 1) ∈ maxSet ξ := fun n => by
    have h : T - 1 = C (b : K)⁻¹ * (α b - C (b : K)) := by
      rw [hT_def, mul_sub, ← map_mul, inv_mul_cancel₀ hb0, map_one]
    rw [h, coeff_C_mul]
    exact mul_mem_maxSet hbinv (hKL b b.2 n)
  have hT : ∀ n, coeff n T ∈ ξ.toSubring := fun n => by
    rw [hT_def, coeff_C_mul]
    exact ξ.toSubring.mul_mem hbinv (hzξ _ (hαz b b.2 n))
  have hT1 : constantCoeff T = 1 := by
    rw [hT_def, map_mul, constantCoeff_C, hα0, inv_mul_cancel₀ hb0]
  obtain ⟨S, hTS, hS, hSm⟩ := exists_mul_eq_one_of_sub_one_mem hT hT1 hTm
  have hαa : α a = α b * α f := by rw [← map_mul, ← hab]
  have hCf : (C f : MvPowerSeries σY K) = C (b : K)⁻¹ * C (a : K) := by
    rw [← map_mul, hab, inv_mul_cancel_left₀ hb0]
  have h : α f - C f = C (b : K)⁻¹ * (α a * S - C (a : K) * 1) := by
    rw [hCf, hαa]
    rw [hT_def] at hTS
    linear_combination (-(α f)) * hTS
  rw [h, coeff_C_mul]
  refine mul_mem_maxSet hbinv ?_
  refine coeff_mul_sub_mul_mem_maxSet hS (fun n => ?_) (hKL a a.2) hSm d
  rw [coeff_C]
  split_ifs
  exacts [hzξ _ a.2, ξ.toSubring.zero_mem]

/-- **Step (G19b), the generic translate.** Under the hypotheses of `Singularity.Hartogs.coeff_mem_translateIdeal`, `α` preserves the generic translate `ξ` of `z`, and the positive degree coefficients of `α(f)`, `f ∈ ξ`, lie in `m_ξ`. -/
theorem coeff_mem_maxSet_genericTranslate (φ : K →ₐ[k] MvPowerSeries σX K)
    (α : K →ₐ[k] MvPowerSeries σY K) (hα0 : ∀ f, constantCoeff (α f) = f) (z : LocalSubring K)
    (hφz : PreservesSubring φ z.toSubring) (hαz : PreservesSubring α z.toSubring)
    (g : σX → MvPowerSeries (σY ⊕ σX) K) (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgX : ∀ i d, coeff d (g i - X (Sum.inr i)) ∈ maxSet z)
    (hcomm : ∀ f, doubleExpand α φ f = subst (substFamily g) (doubleExpand φ α f))
    (hα : ∀ f ∈ z.toSubring, ∀ d ≠ 0, coeff d (α f) ∈ maxSet z) :
    PreservesSubring α (genericTranslate φ z hφz).toSubring ∧
      ∀ f ∈ (genericTranslate φ z hφz).toSubring, ∀ d ≠ 0,
        coeff d (α f) ∈ maxSet (genericTranslate φ z hφz) := by
  classical
  have h := fun f hf d =>
    coeff_sub_C_mem_maxSet_genericTranslate (hφz := hφz) hα0 hαz hg0 hgX hcomm hα (f := f) hf d
  refine ⟨fun f hf d => ?_, fun f hf d hd => ?_⟩
  · have h' := (genericTranslate φ z hφz).toSubring.add_mem (mem_of_mem_maxSet (h f hf d))
      (show coeff d (C f) ∈ (genericTranslate φ z hφz).toSubring by
        rw [coeff_C]
        split_ifs
        exacts [hf, Subring.zero_mem _])
    rwa [← map_add, sub_add_cancel] at h'
  · have h' := h f hf d
    rwa [map_sub, coeff_C, ite_eq_right hd, sub_zero] at h'

/-- **Step (G19b), the unit multiples.** Under the hypotheses of `Singularity.Hartogs.coeff_mem_maxSet_genericTranslate`, if `φ(m)` and `α(m)` are unit multiples of `m` over `z` and the positive degree coefficients of `α(m)/m` lie in `m_z`, then they lie in `m_ξ`. -/
theorem coeff_div_mem_maxSet_genericTranslate (φ : K →ₐ[k] MvPowerSeries σX K)
    (α : K →ₐ[k] MvPowerSeries σY K) (hα0 : ∀ f, constantCoeff (α f) = f) (z : LocalSubring K)
    (hφz : PreservesSubring φ z.toSubring) (hαz : PreservesSubring α z.toSubring)
    (g : σX → MvPowerSeries (σY ⊕ σX) K) (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hgX : ∀ i d, coeff d (g i - X (Sum.inr i)) ∈ maxSet z)
    (hcomm : ∀ f, doubleExpand α φ f = subst (substFamily g) (doubleExpand φ α f))
    (hα : ∀ f ∈ z.toSubring, ∀ d ≠ 0, coeff d (α f) ∈ maxSet z) {m : K} (hm0 : m ≠ 0)
    (hφm : MapsToUnitMultiple φ z.toSubring m) (hαm : MapsToUnitMultiple α z.toSubring m)
    (hαm' : ∀ d ≠ 0, coeff d (α m) / m ∈ maxSet z) :
    ∀ d ≠ 0, coeff d (α m) / m ∈ maxSet (genericTranslate φ z hφz) := by
  classical
  obtain ⟨V, hVz, hV1, hφV⟩ := hφm
  obtain ⟨U, hUz, hU1, hαU⟩ := hαm
  have hUd : ∀ d, coeff d (α m) / m = coeff d U := fun d => by
    rw [hαU, coeff_C_mul, mul_div_cancel_left₀ _ hm0]
  have hU : ∀ d, coeff d (U - 1) ∈ maxSet z := fun d => by
    rw [map_sub, coeff_one]
    split_ifs with hd
    · rw [hd, coeff_zero_eq_constantCoeff_apply, hU1, sub_self]
      exact zero_mem_maxSet z
    · rw [sub_zero, ← hUd]
      exact hαm' d hd
  have hs : HasSubst (substFamily g) := hasSubst_of_constantCoeff_zero fun j => by
    rcases j with i | j
    · exact hg0 i
    · exact constantCoeff_X _
  have e1 : (φ : K →+* MvPowerSeries σX K) m = C m * V := hφV
  have e2 : (α : K →+* MvPowerSeries σY K) m = C m * U := hαU
  have hid : rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) V *
      extendCoeffwise (φ : K →+* MvPowerSeries σX K) U =
      rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) U *
        subst (substFamily g) (extendCoeffwise (α : K →+* MvPowerSeries σY K) V) := by
    have : IsDomain (MvPowerSeries (σY ⊕ σX) K) := NoZeroDivisors.to_isDomain _
    have hC : (C m : MvPowerSeries (σY ⊕ σX) K) ≠ 0 := fun h => hm0 (by
      simpa using congrArg constantCoeff h)
    have h := hcomm m
    rw [doubleExpand_apply, doubleExpand_apply, hαU, hφV, map_mul, map_mul,
      extendCoeffwise_C_eq_rename, extendCoeffwise_C_eq_rename, e1, e2, map_mul, map_mul,
      rename_C, rename_C, subst_mul hs, subst_mul hs, subst_C, subst_substFamily_rename g hs,
      mul_assoc, mul_assoc] at h
    exact mul_left_cancel₀ hC h
  have hKz : ∀ c ∈ z.toSubring, ∀ n, coeff n (α c - C c) ∈ maxSet z := fun c hc n => by
    rw [map_sub, coeff_C]
    split_ifs with hn
    · rw [hn, coeff_zero_eq_constantCoeff_apply, hα0, sub_self]
      exact zero_mem_maxSet z
    · rw [sub_zero]
      exact hα c hc n hn
  have hVt : ∀ n, coeff n (extendCoeffwise (α : K →+* MvPowerSeries σY K) V) ∈ z.toSubring :=
    fun n => hαz _ (hVz _) _
  have hS := coeff_subst_substFamily_mem z hg0 hgX hVt
  have hsw : ∀ n, coeff n (rename (Equiv.sumComm σX σY).toEmbedding
      (extendCoeffwise (α : K →+* MvPowerSeries σY K) V) -
        rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) V) ∈ maxSet z := fun n => by
    obtain ⟨⟨a, e⟩, rfl⟩ := (sumSplit σY σX).symm.surjective n
    rw [map_sub, coeff_rename_sumComm, coeff_rename_inr, coeff_extendCoeffwise,
      AddEquiv.apply_symm_apply]
    have h := hKz _ (hVz e) a
    rw [map_sub, coeff_C] at h
    exact h
  have hR : ∀ n, coeff n (rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) U *
      subst (substFamily g) (extendCoeffwise (α : K →+* MvPowerSeries σY K) V) -
        1 * rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) V) ∈ maxSet z := by
    refine coeff_mul_sub_mul_mem_maxSet (fun n => (hS n).1) (fun n => ?_) (fun n => ?_)
      (fun n => ?_)
    · rw [coeff_one]
      split_ifs
      exacts [z.toSubring.one_mem, z.toSubring.zero_mem]
    · obtain ⟨⟨a, e⟩, rfl⟩ := (sumSplit σY σX).symm.surjective n
      rw [← map_one (rename (Function.Embedding.inl : σY ↪ σY ⊕ σX)), ← map_sub, coeff_rename_inl]
      split_ifs
      exacts [hU a, zero_mem_maxSet z]
    · have h := add_mem_maxSet (hS n).2 (hsw n)
      rwa [← map_add, sub_add_sub_cancel] at h
  obtain ⟨W, hWr, hVW⟩ := exists_mul_eq_one_of_mem_range ((mem_range_map_subtype_iff _ _).2 hVz)
    (by rw [hV1]; exact one_ne_zero) (by rw [hV1, inv_one]; exact z.toSubring.one_mem)
  have hWz := (mem_range_map_subtype_iff _ _).1 hWr
  have hWr' : ∀ n, coeff n (rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) W) ∈ z.toSubring :=
    fun n => by
      obtain ⟨⟨a, e⟩, rfl⟩ := (sumSplit σY σX).symm.surjective n
      rw [coeff_rename_inr]
      split_ifs
      exacts [hWz e, z.toSubring.zero_mem]
  have hWV : rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) W *
      rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) V = 1 :=
    (map_mul _ W V).symm.trans (by rw [mul_comm, hVW, map_one])
  have hUt : ∀ n, coeff n (extendCoeffwise (φ : K →+* MvPowerSeries σX K) U - 1) ∈ maxSet z :=
    fun n => by
      have h : extendCoeffwise (φ : K →+* MvPowerSeries σX K) U - 1 =
          rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) W *
            (rename (Function.Embedding.inl : σY ↪ σY ⊕ σX) U *
              subst (substFamily g) (extendCoeffwise (α : K →+* MvPowerSeries σY K) V) -
                1 * rename (Function.Embedding.inr : σX ↪ σY ⊕ σX) V) := by
        rw [← hid]
        linear_combination (1 - extendCoeffwise (φ : K →+* MvPowerSeries σX K) U) * hWV
      rw [h]
      exact coeff_mul_mem_maxSet hWr' hR n
  intro d hd
  rw [hUd]
  have hP : (⟨coeff d U, hUz d⟩ : z.toSubring) ∈ translateIdeal φ z hφz := by
    rw [mem_translateIdeal]
    show ∀ e, coeff e (φ (coeff d U)) ∈ maxSet z
    intro e
    have h := hUt ((sumSplit σY σX).symm (d, e))
    have hne : (sumSplit σY σX).symm (d, e) ≠ 0 := fun h0 => hd (by
      simpa using congrArg (fun n => (sumSplit σY σX n).1) h0)
    rwa [map_sub, coeff_extendCoeffwise, AddEquiv.apply_symm_apply, coeff_one, ite_eq_right hne,
      sub_zero] at h
  exact mem_maxSet_genericTranslate hP

end Singularity.Hartogs
