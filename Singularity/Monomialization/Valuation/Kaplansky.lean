/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.SetTheory.Cardinal.Order
import Singularity.Monomialization.Valuation.Extension

/-!
# Immediate extensions and limits of pseudo-Cauchy sequences

This file proves Theorem 4.6.4(a) and one direction of Corollary 4.6.5(a) of Volume 10 of the handbook, for the definitions of `Singularity/Monomialization/Valuation/Extension.lean`. The other direction of Corollary 4.6.5(a) is proved from Theorem 4.6.4(c) and (d), which are a named input here.

## Main results

* `Singularity.Monomialization.exists_isPseudoCauchy_isPseudoLimit`: Theorem 4.6.4(a). Let `(L, w) / (K, v)` be immediate and `x ∈ L \ K`. Then `x` is a limit of a pseudo-Cauchy sequence in `K` that has no limit in `K`.
* `Singularity.Monomialization.ApproxRecord.noMaxOrder`: the first statement of Theorem 4.6.4(a), in the form used for the sequence: the set `w(x - K)` has no largest element.
* `Singularity.Monomialization.isMaximallyComplete_of_forall_exists_isPseudoLimit`: Corollary 4.6.5(a), the direction "if". If every pseudo-Cauchy sequence in `K` has a limit in `K`, then `(K, v)` is maximal.
* `Singularity.Monomialization.isMaximallyComplete_iff`: Corollary 4.6.5(a), given the named input.
* `Singularity.Monomialization.SatisfiesHypothesisA`: Definition 5.2.1, Kaplansky's hypothesis A.
* `Singularity.Monomialization.IsMaximalImmediateExtension`: a maximal immediate extension.

## Named inputs

* `Singularity.Monomialization.KaplanskyLimitExtension`: Theorem 4.6.4(c) and (d). A pseudo-Cauchy sequence in `K` without a limit in `K` has a limit in an immediate extension of `K`.
* `Singularity.Monomialization.KaplanskyUniqueness`: Kaplansky's uniqueness theorem, Appendix A.4.15 [Kap42, Theorem 5], cited by the book.

## The proof

The book takes a well-ordered cofinal subset of `w(x - K)`. Here the sequence is indexed by the records of a well-ordering of `K`. Fix a well-ordering `≺` of `K` (`WellOrderingRel`). An element `c ∈ K` is a record (`ApproxRecord`) if `w(x - c) > w(x - c')` in additive notation for all `c' ≺ c`. Two distinct records have distinct values, and the records are ordered by their values. A record that comes later in this order comes later for `≺`, so the order is a well-order. By induction along `≺`, every `c ∈ K` is beaten by a record, so the values of the records are cofinal in `w(x - K)`. The sequence is `c ↦ c` on the records. The rest is the argument of the book.

## What is not proved

Parts (b), (c) and (d) of Theorem 4.6.4 are not proved here. The direction "only if" of Corollary 4.6.5(a) uses (c) and (d) through the named input `KaplanskyLimitExtension`. Corollary 4.6.5(b) is not proved. Corollary 4.6.5(c) is in `Singularity/Monomialization/Valuation/MaximalImmediate.lean`. Kaplansky's uniqueness theorem for maximal immediate extensions under hypothesis A [Kap42, Theorem 5] is cited by the book as Appendix A.4.15, and it is the named input `KaplanskyUniqueness`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
-/

open IsLocalRing

universe u v w

namespace Singularity.Monomialization

section Immediate

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

/-- An extension with `e = 1` has no new values: every nonzero `z ∈ L` has the value of some `d ∈ K`. -/
theorem exists_valuation_eq_of_ramificationIndex_eq_one (h : ramificationIndex K W = 1) {z : L}
    (hz : z ≠ 0) : ∃ d : K, W.valuation (algebraMap K L d) = W.valuation z := by
  have hmem : Units.mk0 z hz ∈ W.unitGroup ⊔ (Units.map (algebraMap K L : K →* L)).range := by
    rw [Subgroup.index_eq_one.mp h]
    exact Subgroup.mem_top _
  obtain ⟨u, hu, g, ⟨k, rfl⟩, hug⟩ := Subgroup.mem_sup.mp hmem
  refine ⟨k, ?_⟩
  have hz' : (u : L) * algebraMap K L k = z := by simpa using congr_arg Units.val hug
  rw [← hz', map_mul, (W.mem_unitGroup_iff u).mp hu, one_mul]

/-- An extension with `f = 1` has no new residues: every residue of `W` is the residue of an element of `K`. -/
theorem exists_residue_eq_of_inertiaDegree_eq_one (h : inertiaDegree K W = 1)
    (r : ResidueField W) :
    ∃ k : K, ∃ hk : algebraMap K L k ∈ W, residue W ⟨algebraMap K L k, hk⟩ = r := by
  obtain ⟨⟨s, hs⟩, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' (1 : ResidueField W) one_ne_zero).mp h r
  have hsr : s = r := by rw [← hc, Algebra.smul_def, mul_one]; rfl
  subst hsr
  clear hc
  induction hs using Subfield.closure_induction with
  | mem _ hx =>
    obtain ⟨⟨y, hyW⟩, ⟨k, rfl⟩, rfl⟩ := hx
    exact ⟨k, hyW, rfl⟩
  | one => exact ⟨1, by simp, by rw [← map_one (residue W)]; congr 1; exact Subtype.ext (map_one _)⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨k₁, hk₁, rfl⟩ := h₁
    obtain ⟨k₂, hk₂, rfl⟩ := h₂
    have hk : algebraMap K L (k₁ + k₂) ∈ W := by rw [map_add]; exact add_mem hk₁ hk₂
    exact ⟨k₁ + k₂, hk, by rw [← map_add]; congr 1; exact Subtype.ext (map_add _ _ _)⟩
  | neg _ _ h₁ =>
    obtain ⟨k, hk, rfl⟩ := h₁
    have hk' : algebraMap K L (-k) ∈ W := by rw [map_neg]; exact neg_mem hk
    exact ⟨-k, hk', by rw [← map_neg]; congr 1; exact Subtype.ext (map_neg _ _)⟩
  | mul _ _ _ _ h₁ h₂ =>
    obtain ⟨k₁, hk₁, rfl⟩ := h₁
    obtain ⟨k₂, hk₂, rfl⟩ := h₂
    have hk : algebraMap K L (k₁ * k₂) ∈ W := by rw [map_mul]; exact mul_mem hk₁ hk₂
    exact ⟨k₁ * k₂, hk, by rw [← map_mul]; congr 1; exact Subtype.ext (map_mul _ _ _)⟩
  | inv _ _ h₁ =>
    obtain ⟨k, hk, rfl⟩ := h₁
    by_cases h0 : residue W ⟨algebraMap K L k, hk⟩ = 0
    · rw [h0, inv_zero]
      exact ⟨0, by simp, by rw [← map_zero (residue W)]; congr 1; exact Subtype.ext (map_zero _)⟩
    have hunit : IsUnit (⟨algebraMap K L k, hk⟩ : W) := by
      by_contra hn
      exact h0 ((residue_eq_zero_iff _).mpr hn)
    have hv : W.valuation (algebraMap K L k) = 1 := (W.valuation_eq_one_iff _).mp hunit
    have hk0 : algebraMap K L k ≠ 0 := fun h => by simp [h] at hv
    have hinv : algebraMap K L k⁻¹ ∈ W := (W.valuation_le_one_iff _).mp (by simp [map_inv₀, hv])
    refine ⟨k⁻¹, hinv, (inv_eq_of_mul_eq_one_right ?_).symm⟩
    rw [← map_mul, ← map_one (residue W)]
    congr 1
    exact Subtype.ext (by simp [hk0])

/-- An extension with `f = 1`: every `y ∈ L` of value `1` is approximated by some `u ∈ K` with `w(y - u) < 1`. -/
theorem exists_valuation_sub_lt_one (h : inertiaDegree K W = 1) {y : L}
    (hy : W.valuation y = 1) : ∃ u : K, W.valuation (y - algebraMap K L u) < 1 := by
  have hyW : y ∈ W := (W.valuation_le_one_iff y).mp hy.le
  obtain ⟨u, hu, he⟩ := exists_residue_eq_of_inertiaDegree_eq_one h (residue W ⟨y, hyW⟩)
  refine ⟨u, ?_⟩
  have hmem : (⟨y, hyW⟩ - ⟨algebraMap K L u, hu⟩ : W) ∈ maximalIdeal W := by
    rw [← residue_eq_zero_iff, map_sub, he, sub_self]
  exact (W.valuation_lt_one_iff _).mp hmem

/-- **Theorem 4.6.4(a), first statement.** Let `(L, w) / (K, v)` be immediate and `x ∈ L \ K`. Every approximation `c ∈ K` of `x` is beaten by another one: `w(x - c') < w(x - c)` in multiplicative notation. So `w(x - K)` has no largest element. -/
theorem exists_valuation_sub_lt (hW : IsImmediate K W) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) (c : K) :
    ∃ c' : K, W.valuation (x - algebraMap K L c') < W.valuation (x - algebraMap K L c) := by
  have hz : x - algebraMap K L c ≠ 0 := fun h => hx ⟨c, (sub_eq_zero.mp h).symm⟩
  obtain ⟨d, hd⟩ := exists_valuation_eq_of_ramificationIndex_eq_one hW.1 hz
  have hd0 : W.valuation (algebraMap K L d) ≠ 0 := by
    rw [hd]
    exact (Valuation.ne_zero_iff _).mpr hz
  have hfd : algebraMap K L d ≠ 0 := fun h => hd0 (by rw [h, map_zero])
  obtain ⟨u, hu⟩ := exists_valuation_sub_lt_one hW.2 (y := (x - algebraMap K L c) / algebraMap K L d)
    (by rw [map_div₀, hd, div_self (hd ▸ hd0)])
  refine ⟨c + u * d, ?_⟩
  have heq : x - algebraMap K L (c + u * d) =
      ((x - algebraMap K L c) / algebraMap K L d - algebraMap K L u) * algebraMap K L d := by
    rw [sub_mul, div_mul_cancel₀ _ hfd, map_add, map_mul]
    ring
  rw [heq, map_mul, hd]
  simpa using mul_lt_mul_of_pos_right hu (zero_lt_iff.mpr (hd ▸ hd0))

end Immediate

section Record

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L)
  (x : L)

/-- The records of the approximations of `x ∈ L` by `K`, for a fixed well-ordering `≺` of `K` (`WellOrderingRel`): the elements `c ∈ K` with `w(x - c) < w(x - c')` for all `c' ≺ c`, in multiplicative notation. They index the pseudo-Cauchy sequence of Theorem 4.6.4(a). -/
@[ext]
structure ApproxRecord where
  /-- The element of `K`. -/
  val : K
  /-- It approximates `x` strictly better than every earlier element of `K`. -/
  lt : ∀ c, WellOrderingRel c val →
    W.valuation (x - algebraMap K L val) < W.valuation (x - algebraMap K L c)

variable {K W x}

/-- Two records with the same value are equal. -/
theorem ApproxRecord.eq_of_valuation_eq {t t' : ApproxRecord K W x}
    (h : W.valuation (x - algebraMap K L t.val) = W.valuation (x - algebraMap K L t'.val)) :
    t = t' := by
  rcases trichotomous_of WellOrderingRel t.val t'.val with h' | h' | h'
  · exact absurd h (t'.lt _ h').ne'
  · exact ApproxRecord.ext h'
  · exact absurd h (t.lt _ h').ne

/-- The records are ordered by their values: a later record approximates `x` better. -/
noncomputable instance : LinearOrder (ApproxRecord K W x) :=
  LinearOrder.lift' (fun t => OrderDual.toDual (W.valuation (x - algebraMap K L t.val)))
    fun _ _ h => ApproxRecord.eq_of_valuation_eq h

/-- A record `t'` is later than `t` if it approximates `x` strictly better. -/
theorem ApproxRecord.lt_iff {t t' : ApproxRecord K W x} :
    t < t' ↔ W.valuation (x - algebraMap K L t'.val) < W.valuation (x - algebraMap K L t.val) :=
  Iff.rfl

/-- A later record comes later for the well-ordering of `K`. -/
theorem ApproxRecord.wellOrderingRel_of_lt {t t' : ApproxRecord K W x} (h : t < t') :
    WellOrderingRel t.val t'.val := by
  rcases trichotomous_of WellOrderingRel t.val t'.val with h' | h' | h'
  · exact h'
  · exact absurd (ApproxRecord.ext h') h.ne
  · exact absurd (t.lt _ h') (lt_asymm (ApproxRecord.lt_iff.mp h))

/-- The records are well ordered. -/
instance : WellFoundedLT (ApproxRecord K W x) :=
  Subrelation.wf (q := fun t t' : ApproxRecord K W x => t < t')
    (fun h => ApproxRecord.wellOrderingRel_of_lt h)
    (InvImage.wf ApproxRecord.val WellOrderingRel.isWellOrder.wf)

/-- The successor of a record. -/
noncomputable instance : SuccOrder (ApproxRecord K W x) :=
  SuccOrder.ofLinearWellFoundedLT _

variable (W x) in
/-- The records are cofinal: every `c ∈ K` is beaten or matched by a record. -/
theorem ApproxRecord.exists_le (c : K) :
    ∃ t : ApproxRecord K W x,
      W.valuation (x - algebraMap K L t.val) ≤ W.valuation (x - algebraMap K L c) := by
  induction c using WellOrderingRel.isWellOrder.wf.induction with
  | _ c ih =>
  by_cases hc : ∀ c', WellOrderingRel c' c →
      W.valuation (x - algebraMap K L c) < W.valuation (x - algebraMap K L c')
  · exact ⟨⟨c, hc⟩, le_rfl⟩
  push Not at hc
  obtain ⟨c', hc', hle⟩ := hc
  obtain ⟨t, ht⟩ := ih c' hc'
  exact ⟨t, ht.trans hle⟩

/-- There is a record, since `0` is beaten or matched by one. -/
instance : Nonempty (ApproxRecord K W x) :=
  (ApproxRecord.exists_le W x 0).elim fun t _ => ⟨t⟩

/-- For an immediate extension and `x ∉ K`, there is no last record. -/
theorem ApproxRecord.noMaxOrder (hW : IsImmediate K W) (hx : x ∉ Set.range (algebraMap K L)) :
    NoMaxOrder (ApproxRecord K W x) :=
  ⟨fun t => by
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt hW hx t.val
    obtain ⟨t', ht'⟩ := ApproxRecord.exists_le W x c
    exact ⟨t', ApproxRecord.lt_iff.mpr (ht'.trans_lt hc)⟩⟩

/-- For records `t < t'`, `w(t' - t) = w(x - t)`. -/
theorem ApproxRecord.valuation_sub_of_lt {t t' : ApproxRecord K W x} (h : t < t') :
    W.valuation (algebraMap K L t'.val - algebraMap K L t.val) =
      W.valuation (x - algebraMap K L t.val) := by
  have := W.valuation.map_sub_eq_of_lt_left (ApproxRecord.lt_iff.mp h)
  rwa [sub_sub_sub_cancel_left] at this

end Record

section PseudoCauchy

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]
  {ι : Type*} [LinearOrder ι]

/-- Equivalent valuations have the same pseudo-Cauchy sequences. -/
theorem isPseudoCauchy_iff_of_isEquiv {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    {v₁ : Valuation K Γ₀} {v₂ : Valuation K Γ₁} (h : v₁.IsEquiv v₂) (a : ι → K) :
    IsPseudoCauchy v₁ a ↔ IsPseudoCauchy v₂ a :=
  forall₃_congr fun _ _ _ => imp_congr_right fun _ => imp_congr_right fun _ =>
    Valuation.IsEquiv.lt_iff_lt h

variable [SuccOrder ι]

/-- Equivalent valuations have the same limits in `K` of a sequence. -/
theorem isPseudoLimit_iff_of_isEquiv {Γ₁ : Type*} [LinearOrderedCommGroupWithZero Γ₁]
    {v₁ : Valuation K Γ₀} {v₂ : Valuation K Γ₁} (h : v₁.IsEquiv v₂) (a : ι → K) (y : K) :
    IsPseudoLimit v₁ a y ↔ IsPseudoLimit v₂ a y :=
  exists_congr fun _ => forall_congr' fun _ => imp_congr_right fun _ => Valuation.IsEquiv.eq_iff h

/-- An element `y ∈ K` is a limit of a sequence for the restriction of `w` to `K` if and only if its image in `L` is a limit for `w`. -/
theorem isPseudoLimit_comap_iff (w : Valuation L Γ₀) (a : ι → K) (y : K) :
    IsPseudoLimit (w.comap (algebraMap K L)) a y ↔ IsPseudoLimit w a (algebraMap K L y) := by
  simp only [IsPseudoLimit, Valuation.comap_apply, map_sub, Algebra.algebraMap_self,
    RingHom.id_apply]

/-- If `W` extends the valuation ring of `v`, the restriction of `w` to `K` is equivalent to `v`. -/
theorem isEquiv_comap_of_isExtension {v : Valuation K Γ₀} {W : ValuationSubring L}
    (h : IsExtension v.valuationSubring W) : (W.valuation.comap (algebraMap K L)).IsEquiv v := by
  refine (Valuation.isEquiv_iff_valuationSubring _ _).mpr ?_
  rw [← h]
  ext y
  simp [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap,
    ValuationSubring.valuation_le_one_iff]

end PseudoCauchy

section Kaplansky

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  {Γ₀ : Type w} [LinearOrderedCommGroupWithZero Γ₀]

/-- **Theorem 4.6.4(a) (Kaplansky).** Let `(L, w) / (K, v)` be immediate and `x ∈ L \ K`. Then `x` is a limit of a pseudo-Cauchy sequence in `K` that has no limit in `K`. The sequence is indexed by the records `ApproxRecord K W x`. -/
theorem exists_isPseudoCauchy_isPseudoLimit {v : Valuation K Γ₀} {W : ValuationSubring L}
    (hext : IsExtension v.valuationSubring W) (hW : IsImmediate K W) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : SuccOrder ι) (_ : WellFoundedLT ι)
      (_ : NoMaxOrder ι) (_ : Nonempty ι) (a : ι → K),
      IsPseudoCauchy v a ∧ IsPseudoLimit W.valuation a x ∧ ∀ y : K, ¬ IsPseudoLimit v a y := by
  have := ApproxRecord.noMaxOrder hW hx
  have he := isEquiv_comap_of_isExtension hext
  refine ⟨ApproxRecord K W x, inferInstance, inferInstance, inferInstance, this, inferInstance,
    ApproxRecord.val, (isPseudoCauchy_iff_of_isEquiv he _).mp fun ρ σ τ h₁ h₂ => ?_,
    ⟨Classical.arbitrary _, fun ρ _ => (ApproxRecord.valuation_sub_of_lt (Order.lt_succ ρ)).symm⟩,
    fun y hy => ?_⟩
  · simp only [Valuation.comap_apply, map_sub]
    rw [ApproxRecord.valuation_sub_of_lt h₂, ApproxRecord.valuation_sub_of_lt h₁]
    exact ApproxRecord.lt_iff.mp h₁
  obtain ⟨ρ₀, hρ₀⟩ := (isPseudoLimit_comap_iff _ _ _).mp ((isPseudoLimit_iff_of_isEquiv he _ _).mpr hy)
  obtain ⟨t, ht⟩ := ApproxRecord.exists_le W x y
  set σ := Order.succ (max ρ₀ t)
  have hσ : max ρ₀ t < σ := Order.lt_succ _
  have h₁ : W.valuation (x - algebraMap K L σ.val) < W.valuation (x - algebraMap K L y) :=
    (ApproxRecord.lt_iff.mp ((le_max_right _ _).trans_lt hσ)).trans_le ht
  have h₂ : W.valuation (algebraMap K L y - algebraMap K L σ.val) <
      W.valuation (x - algebraMap K L y) := by
    rw [hρ₀ σ ((le_max_left _ _).trans hσ.le), ApproxRecord.valuation_sub_of_lt (Order.lt_succ σ)]
    exact h₁
  have := W.valuation.map_sub_lt h₁ h₂
  rw [sub_sub_sub_cancel_right] at this
  exact lt_irrefl _ this

/-- **Corollary 4.6.5(a), the direction "if".** If every pseudo-Cauchy sequence in `(K, v)` has a limit in `K`, then `(K, v)` is maximal. The sequences are indexed by well ordered types in the universe of `K`. -/
theorem isMaximallyComplete_of_forall_exists_isPseudoLimit (v : Valuation K Γ₀)
    (h : ∀ (ι : Type u) [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι] [NoMaxOrder ι]
      [Nonempty ι] (a : ι → K), IsPseudoCauchy v a → ∃ y, IsPseudoLimit v a y) :
    IsMaximallyComplete v.valuationSubring := by
  intro L _ _ W hext hW x
  by_contra hx
  obtain ⟨ι, _, _, _, _, _, a, hc, -, hno⟩ := exists_isPseudoCauchy_isPseudoLimit hext hW hx
  obtain ⟨y, hy⟩ := h ι a hc
  exact hno y hy

variable (K) in
/-- **Theorem 4.6.4(c) and (d) (Kaplansky [Kap42, Theorems 2 and 3])**, as a named input, in the form used by Corollary 4.6.5(a). Every pseudo-Cauchy sequence in `(K, v)` without a limit in `K` has a limit `x` in an immediate extension `(L, w)` of `(K, v)`. The book proves it with `L = K(T)` for a sequence of transcendental type (part (c)) and cites [Kap42, Theorem 3] for `L = K(a)`, `a` a root of a polynomial of least degree, for a sequence of algebraic type (part (d)). The ℕ-indexed forms of [Kap42, Theorems 2 and 3] are in `Singularity/Valuation/Kaplansky`. -/
def KaplanskyLimitExtension (v : Valuation K Γ₀) : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι] [NoMaxOrder ι] [Nonempty ι]
    (a : ι → K), IsPseudoCauchy v a → (∀ y, ¬ IsPseudoLimit v a y) →
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (W : ValuationSubring L) (x : L),
      IsExtension v.valuationSubring W ∧ IsImmediate K W ∧ IsPseudoLimit W.valuation a x

/-- **Corollary 4.6.5(a).** Given Theorem 4.6.4(c) and (d) (`KaplanskyLimitExtension`), the valued field `(K, v)` is maximal if and only if every pseudo-Cauchy sequence in `K` has a limit in `K`. The direction "if" does not use the named input: `isMaximallyComplete_of_forall_exists_isPseudoLimit`. -/
theorem isMaximallyComplete_iff (v : Valuation K Γ₀) (hK : KaplanskyLimitExtension K v) :
    IsMaximallyComplete v.valuationSubring ↔
      ∀ (ι : Type u) [LinearOrder ι] [SuccOrder ι] [WellFoundedLT ι] [NoMaxOrder ι]
        [Nonempty ι] (a : ι → K), IsPseudoCauchy v a → ∃ y, IsPseudoLimit v a y := by
  refine ⟨fun hmax ι _ _ _ _ _ a ha => ?_, isMaximallyComplete_of_forall_exists_isPseudoLimit v⟩
  by_contra hno
  push Not at hno
  obtain ⟨L, _, _, W, x, hext, hW, hx⟩ := hK ι a ha hno
  obtain ⟨y, rfl⟩ := hmax L W hext hW x
  exact hno y ((isPseudoLimit_iff_of_isEquiv (isEquiv_comap_of_isExtension hext) _ _).mp
    ((isPseudoLimit_comap_iff _ _ _).mpr hx))

end Kaplansky

section Uniqueness

variable {K : Type u} [Field K]

/-- **Definition 5.2.1, hypothesis A** of Kaplansky, for a valued field `(K, v)` of characteristic `p`. The value group `Γ_v` is `p`-divisible, and every equation `X^{p^n} + b_{n-1} X^{p^{n-1}} + ⋯ + b_0 X + b = 0` with `n ≥ 1` and coefficients in `κ_v` has a root in `κ_v`. The value group is written multiplicatively, so `p`-divisible means that every element is a `p`-th power. -/
def SatisfiesHypothesisA (V : ValuationSubring K) (p : ℕ) : Prop :=
  (∀ γ : V.ValueGroupˣ, ∃ δ : V.ValueGroupˣ, δ ^ p = γ) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ (b : Fin n → ResidueField V) (c : ResidueField V),
      ∃ x : ResidueField V, x ^ p ^ n + ∑ i : Fin n, b i * x ^ p ^ (i : ℕ) + c = 0

/-- The valued field `(L, w)` is a maximal immediate extension of `(K, v)` (Section 4.6): `w` extends `v`, the extension is immediate, and `(L, w)` is maximal (Definition 4.6.3). -/
def IsMaximalImmediateExtension {L : Type u} [Field L] [Algebra K L] (V : ValuationSubring K)
    (W : ValuationSubring L) : Prop :=
  IsExtension V W ∧ IsImmediate K W ∧ IsMaximallyComplete W

/-- **Kaplansky's uniqueness theorem**, Appendix A.4.15 [Kap42, Theorem 5], stated in the book as Theorem 5.2.4. Let `(E, v)` be a valued field of characteristic `p` that satisfies hypothesis A (Definition 5.2.1, `SatisfiesHypothesisA`). Then any two maximal immediate extensions of `E` are isomorphic over `E` as valued fields, and every immediate extension of `E` embeds over `E`, as a valued field, into every maximal immediate extension of `E`. A valued isomorphism `σ` or embedding `φ` is one along which the valuation ring of the target pulls back to the valuation ring of the source. The book cites the first statement and derives the second from it and Corollary 4.6.5(c). Neither is in Mathlib. This is a definition of a proposition. -/
def KaplanskyUniqueness : Prop :=
  ∀ (E : Type u) [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] (V : ValuationSubring E),
    SatisfiesHypothesisA V p →
      (∀ (M₁ M₂ : Type u) [Field M₁] [Algebra E M₁] [Field M₂] [Algebra E M₂]
        (W₁ : ValuationSubring M₁) (W₂ : ValuationSubring M₂),
        IsMaximalImmediateExtension V W₁ → IsMaximalImmediateExtension V W₂ →
          ∃ σ : M₁ ≃ₐ[E] M₂, W₂.comap (σ : M₁ →+* M₂) = W₁) ∧
      ∀ (L M : Type u) [Field L] [Algebra E L] [Field M] [Algebra E M]
        (W : ValuationSubring L) (W' : ValuationSubring M),
        IsExtension V W → IsImmediate E W → IsMaximalImmediateExtension V W' →
          ∃ φ : L →ₐ[E] M, W'.comap (φ : L →+* M) = W

end Uniqueness

end Singularity.Monomialization
