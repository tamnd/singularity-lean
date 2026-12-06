/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.Valuation.Integral

/-!
# Separable residue fields and rational places

Let `k` be a field of characteristic `p`. This file proves the field theory of note 32, Lemma 4.5 and Lemma 5.4.

* Lemma 4.5, field part. If `κ / k` is separable, then `k ∩ κ ^ p = k ^ p`: an element of `k` that is a `p`-th power in `κ` is a `p`-th power in `k` (`exists_pow_eq_of_pow_eq`). Separable means separable in the sense of the Stacks project, Tag 030O, part 2 (`Algebra.IsTranscendentalSeparable`): each finitely generated subextension has a separating transcendence basis. An algebraic separable extension (`Algebra.IsSeparable`) is an example. The key step is that an element of `κ` that is algebraic over `k` is separable over `k` (`isSeparable_of_isTranscendentalSeparable`).
* Lemma 4.5, valuation part. Let `V` be a valuation subring of a field `K` that contains `k`, with residue field `κ_V`. Assume that `k ∩ κ_V ^ p = k ^ p`, for example because `κ_V / k` is separable or because `V` is a rational place. Let `a ∈ k` with `a ∉ k ^ p`. Then `a` is not a `p`-th power in `K` (`not_pow_eq_of_residue`), and the residue of `a` is not a `p`-th power in `κ_V` (`residue_not_pow_eq_of_residue`). By Volume 9, Proposition 14.10.11 of the handbook, this is the statement that the step `k ⊂ k(a ^ (1/p))` is inert.
* Lemma 5.4, first claim. If `V` is a rational place of `K / k` (the map `k → κ_V` is surjective), then `k` is algebraically closed in `K` (`mem_range_of_isIntegral_of_rational`). The key step is that a nonzero element of the maximal ideal of `V` is not algebraic over `k` (`eq_zero_of_isIntegral_of_mem_maximalIdeal`).
* Lemma 5.4, part (b). For a rational place each step `k ⊂ k(a ^ (1/p))` with `a ∉ k ^ p` is inert (`not_pow_eq_of_rational`, `residue_not_pow_eq_of_rational`).

## What is not proved here

Lemma 4.5 also says that `κ_{ν'} = κ_ν(α) = κ_ν ⊗_k k'` and that `κ_{ν'} / k'` is separable. Lemma 5.4, part (a), says that for a finite separable `k₂ / k` the valuation has exactly one extension to `K[k₂]`, and that it is rational over `k₂`. These claims need the extension of valuations to a finite extension and the henselization, and they are not in this file.

* Target: G7, sub-target G7.2.2.
* Handbook: Volume 9, Proposition 14.10.11 and Corollary 14.12.9 (the inert inseparable case). The new statements are planned for Volume 9, Section 14.10 (tamnd/singularity-handbook#1278).
* Status: proved, with no hypothesis beyond the statement.
* Source: note 32 (the ground field step), Lemma 4.5, Lemma 5.4 and item 3 of the Lean list in Section 8; issue #1291; tracking issue #1238.

## Main results

* `mem_range_of_isSeparable_of_pow_mem`: a separable element whose `p`-th power is in `k` is in `k`.
* `isSeparable_of_isTranscendentalSeparable`: in a separable extension, each algebraic element is separable.
* `exists_pow_eq_of_pow_eq`, `exists_pow_eq_iff`: `k ∩ κ ^ p = k ^ p` for a separable extension `κ / k`. `exists_pow_eq_of_pow_eq_of_isSeparable` is the case of an algebraic separable extension.
* `not_pow_eq_of_residue`, `residue_not_pow_eq_of_residue`: the valuation part of Lemma 4.5.
* `not_pow_eq_of_separable`, `residue_not_pow_eq_of_separable`: the same for a separable residue field.
* `eq_zero_of_isIntegral_of_mem_maximalIdeal`, `mem_range_of_isIntegral_of_rational`: Lemma 5.4, first claim.
* `not_pow_eq_of_rational`, `residue_not_pow_eq_of_rational`: Lemma 5.4, part (b).
-/

namespace Singularity.General.G7GroundField

open IsLocalRing IntermediateField Polynomial

section Field

variable {k κ : Type*} [Field k] [Field κ] [Algebra k κ]

/-- Let `k` have exponential characteristic `p`. If `b` is separable over `k` and `b ^ p` is in `k`, then `b` is in `k`. The field `k⟮b⟯` is separable and purely inseparable over `k`, so it is `k`. -/
theorem mem_range_of_isSeparable_of_pow_mem (p : ℕ) [ExpChar k p] {b : κ} (hb : IsSeparable k b)
    (h : b ^ p ∈ (algebraMap k κ).range) : b ∈ (algebraMap k κ).range := by
  have : IsPurelyInseparable k k⟮b⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem k κ p).2 ⟨1, by simpa using h⟩
  have : Algebra.IsSeparable k k⟮b⟯ := (isSeparable_adjoin_simple_iff_isSeparable k κ).2 hb
  have hb' : b ∈ k⟮b⟯ := mem_adjoin_simple_self k b
  rw [eq_bot_of_isPurelyInseparable_of_isSeparable k⟮b⟯, mem_bot] at hb'
  obtain ⟨c, hc⟩ := hb'
  exact ⟨c, hc⟩

/-- **Algebraic elements of a separable extension are separable.** Let `κ / k` be separable in the sense of the Stacks project, Tag 030O, part 2. If `b ∈ κ` is algebraic over `k`, then `b` is separable over `k`. The field `k⟮b⟯` is finite over `k`, so it has a separating transcendence basis, and this basis is empty because `k⟮b⟯` is algebraic over `k`. -/
theorem isSeparable_of_isTranscendentalSeparable [Algebra.IsTranscendentalSeparable k κ] {b : κ}
    (hb : IsIntegral k b) : IsSeparable k b := by
  have : FiniteDimensional k k⟮b⟯ := adjoin.finiteDimensional hb
  have : Algebra.IsSeparablyGenerated k k⟮b⟯ :=
    Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated k⟮b⟯ inferInstance
  have : Algebra.IsSeparable k k⟮b⟯ :=
    (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic k k⟮b⟯).2
      ⟨inferInstance, inferInstance⟩
  exact (isSeparable_adjoin_simple_iff_isSeparable k κ).1 this

/-- **Note 32, Lemma 4.5, field part.** Let `k` have characteristic a prime `p`, and let `κ / k` be separable. If an element `c` of `k` is a `p`-th power in `κ`, then it is a `p`-th power in `k`. So `k ∩ κ ^ p = k ^ p`. -/
theorem exists_pow_eq_of_pow_eq [Algebra.IsTranscendentalSeparable k κ] {p : ℕ} (hp : p.Prime)
    [CharP k p] {c : k} {b : κ} (h : b ^ p = algebraMap k κ c) : ∃ d : k, d ^ p = c := by
  have : ExpChar k p := ExpChar.prime hp
  have hint : IsIntegral k b :=
    ⟨X ^ p - C c, monic_X_pow_sub_C c hp.ne_zero, by simp [h]⟩
  obtain ⟨d, hd⟩ := mem_range_of_isSeparable_of_pow_mem p
    (isSeparable_of_isTranscendentalSeparable hint) ⟨c, h.symm⟩
  refine ⟨d, (algebraMap k κ).injective ?_⟩
  rw [map_pow, hd, h]

/-- **Note 32, Lemma 4.5, field part, as an equivalence.** For `κ / k` separable and `c ∈ k`, `c` is a `p`-th power in `κ` if and only if it is a `p`-th power in `k`. -/
theorem exists_pow_eq_iff [Algebra.IsTranscendentalSeparable k κ] {p : ℕ} (hp : p.Prime)
    [CharP k p] (c : k) : (∃ b : κ, b ^ p = algebraMap k κ c) ↔ ∃ d : k, d ^ p = c :=
  ⟨fun ⟨_, hb⟩ => exists_pow_eq_of_pow_eq hp hb, fun ⟨d, hd⟩ => ⟨algebraMap k κ d, by
    rw [← map_pow, hd]⟩⟩

/-- **Note 32, Lemma 4.5, field part, for an algebraic separable extension.** An algebraic separable extension is separable in the sense of the Stacks project, Tag 030O, part 2. -/
theorem exists_pow_eq_of_pow_eq_of_isSeparable [Algebra.IsSeparable k κ] {p : ℕ} (hp : p.Prime)
    [CharP k p] {c : k} {b : κ} (h : b ^ p = algebraMap k κ c) : ∃ d : k, d ^ p = c :=
  have : Algebra.IsTranscendentalSeparable k κ :=
    ((Algebra.isSeparable_iff_isTranscendentalSeparable_and_isAlgebraic k κ).1 inferInstance).1
  exists_pow_eq_of_pow_eq hp h

end Field

section Valuation

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K) [Algebra k V]
  [IsScalarTower k V K]

/-- A nonzero element of `k` maps to an element of valuation `1`. -/
theorem valuation_algebraMap_eq_one {c : k} (hc : c ≠ 0) : V.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (algebraMap k V c) := (Units.mk0 c hc).isUnit.map (algebraMap k V)
  rw [V.valuation_eq_one_iff] at hu
  rwa [IsScalarTower.algebraMap_apply k V K]

/-- **Note 32, Lemma 4.5, valuation part.** Let `V` be a valuation subring of `K` that contains `k`, and let `p` be a prime. Assume that each element of `k` that is a `p`-th power in the residue field `κ_V` is a `p`-th power in `k`. If `a ∈ k` is not a `p`-th power in `k`, then `a` is not a `p`-th power in `K`. If `f ^ p = a`, then `f` has valuation `1`, so `f ∈ V`, and the residue of `f` is a `p`-th root of the residue of `a`. -/
theorem not_pow_eq_of_residue {p : ℕ} (hp : p.Prime)
    (hres : ∀ c : k, (∃ b : ResidueField V, b ^ p = algebraMap k (ResidueField V) c) →
      ∃ d : k, d ^ p = c)
    {a : k} (ha : ∀ c : k, c ^ p ≠ a) (f : K) : f ^ p ≠ algebraMap k K a := by
  intro hf
  have ha0 : a ≠ 0 := fun h => ha 0 (by rw [h, zero_pow hp.ne_zero])
  have hv : V.valuation f = 1 := by
    have h1 := valuation_algebraMap_eq_one V ha0
    rw [← hf, map_pow] at h1
    exact (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).1 h1
  have hfV : f ∈ V := (V.valuation_le_one_iff f).1 hv.le
  obtain ⟨d, hd⟩ := hres a ⟨residue V ⟨f, hfV⟩, by
    rw [← map_pow, IsScalarTower.algebraMap_apply k V (ResidueField V)]
    congr 1
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, Subtype.coe_mk, hf, IsScalarTower.algebraMap_apply k V K]
    rfl⟩
  exact ha d hd

omit [Algebra k K] [IsScalarTower k V K] in
/-- **Note 32, Lemma 4.5, the step is inert.** Under the hypothesis of `not_pow_eq_of_residue`, the residue of `a` is not a `p`-th power in `κ_V`. By Volume 9, Proposition 14.10.11 of the handbook, the step `k ⊂ k(a ^ (1/p))` is then inert. -/
theorem residue_not_pow_eq_of_residue {p : ℕ}
    (hres : ∀ c : k, (∃ b : ResidueField V, b ^ p = algebraMap k (ResidueField V) c) →
      ∃ d : k, d ^ p = c)
    {a : k} (ha : ∀ c : k, c ^ p ≠ a) (b : ResidueField V) :
    b ^ p ≠ algebraMap k (ResidueField V) a := fun hb =>
  let ⟨d, hd⟩ := hres a ⟨b, hb⟩
  ha d hd

/-- **Note 32, Lemma 4.5, for a separable residue field.** If `κ_V / k` is separable and `a ∈ k` is not a `p`-th power in `k`, then `a` is not a `p`-th power in `K`. -/
theorem not_pow_eq_of_separable [Algebra.IsTranscendentalSeparable k (ResidueField V)] {p : ℕ}
    (hp : p.Prime) [CharP k p] {a : k} (ha : ∀ c : k, c ^ p ≠ a) (f : K) :
    f ^ p ≠ algebraMap k K a :=
  not_pow_eq_of_residue V hp (fun _ ⟨_, hb⟩ => exists_pow_eq_of_pow_eq hp hb) ha f

omit [Algebra k K] [IsScalarTower k V K] in
/-- **Note 32, Lemma 4.5, for a separable residue field: the step is inert.** If `κ_V / k` is separable and `a ∈ k` is not a `p`-th power in `k`, then the residue of `a` is not a `p`-th power in `κ_V`. -/
theorem residue_not_pow_eq_of_separable [Algebra.IsTranscendentalSeparable k (ResidueField V)]
    {p : ℕ} (hp : p.Prime) [CharP k p] {a : k} (ha : ∀ c : k, c ^ p ≠ a) (b : ResidueField V) :
    b ^ p ≠ algebraMap k (ResidueField V) a :=
  residue_not_pow_eq_of_residue V (fun _ ⟨_, hb⟩ => exists_pow_eq_of_pow_eq hp hb) ha b

/-- An element of `V` that is integral over `k` and lies in the maximal ideal of `V` is `0`. Its minimal polynomial over `k` has a nonzero constant term if the element is nonzero, and the constant term maps to `0` in the residue field. -/
theorem eq_zero_of_isIntegral_of_mem_maximalIdeal {g : V} (hg : IsIntegral k (g : K))
    (hm : g ∈ maximalIdeal V) : g = 0 := by
  by_contra hne
  have hne' : (g : K) ≠ 0 := fun h => hne (Subtype.ext h)
  have hP : aeval g (minpoly k (g : K)) = 0 := by
    apply Subtype.ext
    have h := minpoly.aeval k (g : K)
    rw [ZeroMemClass.coe_zero, ← h]
    exact (Polynomial.aeval_algebraMap_apply K g (minpoly k (g : K))).symm.trans
      (by rw [show algebraMap V K g = (g : K) from rfl])
  have hr : residue V g = 0 := (residue_eq_zero_iff g).2 hm
  have h0 : aeval (residue V g) (minpoly k (g : K)) = 0 := by
    rw [← ResidueField.algebraMap_eq, Polynomial.aeval_algebraMap_apply, hP, map_zero]
  rw [hr, ← coeff_zero_eq_aeval_zero', map_eq_zero_iff _ (algebraMap k (ResidueField V)).injective] at h0
  exact minpoly.coeff_zero_ne_zero hg hne' h0

/-- **Note 32, Lemma 5.4, first claim.** Let `V` be a rational place of `K / k`: the map `k → κ_V` is surjective. Then `k` is algebraically closed in `K`: each element `f` of `K` that is integral over `k` lies in the image of `k`. The element `f` is integral over `V`, so it lies in `V`. Let `c ∈ k` have the residue of `f`. Then `f - c` is integral over `k` and lies in the maximal ideal of `V`, so it is `0`. -/
theorem mem_range_of_isIntegral_of_rational
    (hrat : Function.Surjective (algebraMap k (ResidueField V))) {f : K} (hf : IsIntegral k f) :
    f ∈ (algebraMap k K).range := by
  have hfV' : IsIntegral V f := hf.tower_top
  have hI : Valuation.Integers V.valuation V :=
    ⟨Subtype.val_injective, fun x => V.valuation_le_one x,
      fun x hx => ⟨⟨x, (V.valuation_le_one_iff x).1 hx⟩, rfl⟩⟩
  have hfmem : f ∈ V := (V.valuation_le_one_iff f).1 (hI.isIntegral_iff_v_le_one.1 hfV')
  set g : V := ⟨f, hfmem⟩ with hg'
  have hg : (g : K) = f := rfl
  obtain ⟨c, hc⟩ := hrat (residue V g)
  have hm : g - algebraMap k V c ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff, map_sub, ← hc, IsScalarTower.algebraMap_apply k V (ResidueField V),
      ResidueField.algebraMap_eq, sub_self]
  have hint : IsIntegral k ((g - algebraMap k V c : V) : K) := by
    have h1 : ((g - algebraMap k V c : V) : K) = f - algebraMap k K c := by
      rw [AddSubgroupClass.coe_sub, IsScalarTower.algebraMap_apply k V K, hg]
      rfl
    rw [h1]
    exact hf.sub isIntegral_algebraMap
  have h0 := eq_zero_of_isIntegral_of_mem_maximalIdeal V hint hm
  refine ⟨c, ?_⟩
  rw [← hg, IsScalarTower.algebraMap_apply k V K, sub_eq_zero.1 h0]
  rfl

omit [Algebra k K] [IsScalarTower k V K] in
/-- For a rational place, each element of `k` that is a `p`-th power in `κ_V` is a `p`-th power in `k`. -/
theorem exists_pow_eq_of_rational (hrat : Function.Surjective (algebraMap k (ResidueField V)))
    {p : ℕ} (c : k) (h : ∃ b : ResidueField V, b ^ p = algebraMap k (ResidueField V) c) :
    ∃ d : k, d ^ p = c := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨d, rfl⟩ := hrat b
  exact ⟨d, (algebraMap k (ResidueField V)).injective (by rw [map_pow, hb])⟩

/-- **Note 32, Lemma 5.4, part (b).** For a rational place `V` of `K / k` and `a ∈ k` that is not a `p`-th power in `k`, `a` is not a `p`-th power in `K`. -/
theorem not_pow_eq_of_rational (hrat : Function.Surjective (algebraMap k (ResidueField V)))
    {p : ℕ} (hp : p.Prime) {a : k} (ha : ∀ c : k, c ^ p ≠ a) (f : K) : f ^ p ≠ algebraMap k K a :=
  not_pow_eq_of_residue V hp (exists_pow_eq_of_rational V hrat) ha f

omit [Algebra k K] [IsScalarTower k V K] in
/-- **Note 32, Lemma 5.4, part (b): the step is inert.** For a rational place `V` of `K / k` and `a ∈ k` that is not a `p`-th power in `k`, the residue of `a` is not a `p`-th power in `κ_V`. -/
theorem residue_not_pow_eq_of_rational (hrat : Function.Surjective (algebraMap k (ResidueField V)))
    {p : ℕ} {a : k} (ha : ∀ c : k, c ^ p ≠ a) (b : ResidueField V) :
    b ^ p ≠ algebraMap k (ResidueField V) a :=
  residue_not_pow_eq_of_residue V (exists_pow_eq_of_rational V hrat) ha b

end Valuation

end Singularity.General.G7GroundField
