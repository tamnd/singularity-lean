/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Monomialization.Valuation.Kaplansky

/-!
# Maximal immediate extensions

Corollary 4.6.5(c) of Volume 10 of the handbook: every valued field `(K, v)` has a maximal immediate extension. The book proves it from Krull's bound on the cardinality of the immediate extensions, Appendix A.4.14 [Kru32], and Zorn's lemma. Krull's bound is proved here (`exists_forall_isImmediate_mk_le`).

## Main results

* `Singularity.Monomialization.isImmediate_iff`: an extension `(L, w) / (K, v)` is immediate if and only if every nonzero `y ∈ L` has some `c ∈ K` with `w(y - c) < w(y)`, in multiplicative notation.
* `Singularity.Monomialization.IsImmediate.trans`: an immediate extension of an immediate extension is immediate.
* `Singularity.Monomialization.exists_forall_isImmediate_mk_le`: Krull's bound, Appendix A.4.14. The immediate extensions of a field have bounded cardinality.
* `Singularity.Monomialization.exists_isMaximalImmediateExtension`: Corollary 4.6.5(c).
* `Singularity.Monomialization.KaplanskyUniqueness.exists_algHom`: Theorem 5.2.4, second statement, from the first statement and Corollary 4.6.5(c).

## Named inputs

* `Singularity.Monomialization.KaplanskyUniqueness`: Appendix A.4.15 [Kap42, Theorem 5], the first statement of Theorem 5.2.4, used for its second statement.

## The proof

Krull's bound. For `y ∈ L` choose a leading approximation `c ∈ K` with `w(y - c) < w(y)` (`leadApprox`), which exists for `y ≠ 0` as `L / K` is immediate. Two elements with the same leading approximation are equal or have a difference of smaller value. Along a well-ordered type `ι`, the term of `y` at `α` is the leading approximation of `y - r`, for a chosen `r` whose terms before `α` are those of `y` (`krullSeq`). If `y ≠ r` have the same terms, the values of the remainders of `y` decrease strictly, so their leading approximations embed `ι` into `K ∪ {none}`. For `|ι| > |K| + 1` this is impossible, so `L` embeds into the functions `ι → K ∪ {none}`.

Corollary 4.6.5(c). The book places the immediate extensions of `K` on subsets of a fixed set `X ⊇ K` with `|X \ K| > Θ`. Here the fixed set is an algebraically closed field `Ω ⊇ K` whose transcendence degree over `K` is greater than `Θ` and `ℵ₀`. A candidate (`ImmediateCandidate`) is an intermediate field `E` of `Ω / K` with a valuation ring of `E`, given as a subset of `Ω`, that extends `v` and is immediate over `K`. Candidates are ordered by being valued subfields (`ImmediateCandidate.Le`), and the union of a chain is a candidate. Zorn's lemma gives a maximal candidate `(M, u)`. An immediate extension `(M', u')` of `(M, u)` is immediate over `K`, so `|M'| ≤ Θ`. Since `trdeg_K M ≤ |M| ≤ Θ`, the degree `trdeg_M Ω` is greater than `Θ`. So `M'` embeds into `Ω` over `M`, and its image is a candidate above `(M, u)`. By maximality, `M' = M`.

## References

* [Kap42] I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* [Kru32] W. Krull, Allgemeine Bewertungstheorie, J. Reine Angew. Math. 167 (1932).
-/

open IsLocalRing Cardinal

universe u v w

namespace Singularity.Monomialization

section Immediate

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

/-- **Theorem 4.6.4(a), first statement**, as a criterion. An extension `(L, w) / (K, v)` is immediate if and only if every nonzero `y ∈ L` has an approximation `c ∈ K` with `w(y - c) < w(y)`, in multiplicative notation. -/
theorem isImmediate_iff : IsImmediate K W ↔
    ∀ y : L, y ≠ 0 → ∃ c : K, W.valuation (y - algebraMap K L c) < W.valuation y := by
  constructor
  · intro hW y hy
    by_cases hr : y ∈ Set.range (algebraMap K L)
    · obtain ⟨c, rfl⟩ := hr
      exact ⟨c, by rwa [sub_self, map_zero, zero_lt_iff, Valuation.ne_zero_iff]⟩
    · simpa using exists_valuation_sub_lt hW hr 0
  intro h
  refine ⟨Subgroup.index_eq_one.mpr (eq_top_iff.mpr fun z _ => ?_), ?_⟩
  · obtain ⟨c, hc⟩ := h z z.ne_zero
    have hcz : W.valuation (algebraMap K L c) = W.valuation z :=
      Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hcz
      exact z.ne_zero hcz
    have hu : z * (Units.map (algebraMap K L : K →* L) (Units.mk0 c hc0))⁻¹ ∈ W.unitGroup := by
      rw [W.mem_unitGroup_iff]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_mk0, map_mul, map_inv₀, hcz]
      exact mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr z.ne_zero)
    have hc : Units.map (algebraMap K L : K →* L) (Units.mk0 c hc0) ∈
        (Units.map (algebraMap K L : K →* L)).range := ⟨_, rfl⟩
    have := Subgroup.mul_mem_sup hu hc
    rwa [inv_mul_cancel_right] at this
  · refine (finrank_eq_one_iff_of_nonzero' (1 : ResidueField W) one_ne_zero).mpr fun r => ?_
    obtain ⟨y, rfl⟩ := residue_surjective r
    by_cases hy : IsUnit y
    · have hv : W.valuation y = 1 := (W.valuation_eq_one_iff _).mp hy
      have hy0 : (y : L) ≠ 0 := fun h => by simp [h] at hv
      obtain ⟨c, hc⟩ := h y hy0
      rw [hv] at hc
      have hcv : W.valuation (algebraMap K L c) = 1 := by
        rw [← hv]
        exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap, hv])
      have hcW : algebraMap K L c ∈ W := (W.valuation_le_one_iff _).mp hcv.le
      refine ⟨⟨residue W ⟨_, hcW⟩, Subfield.subset_closure ⟨⟨_, hcW⟩, ⟨c, rfl⟩, rfl⟩⟩, ?_⟩
      rw [Algebra.smul_def, mul_one]
      show residue W ⟨_, hcW⟩ = residue W y
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
      refine (W.valuation_lt_one_iff _).mpr ?_
      show W.valuation (algebraMap K L c - y) < 1
      rwa [Valuation.map_sub_swap]
    · refine ⟨0, ?_⟩
      rw [zero_smul, eq_comm]
      exact (residue_eq_zero_iff _).mpr hy

/-- An immediate extension of an immediate extension is immediate: if `(M, u) / (K, v)` and `(L, w) / (M, u)` are immediate, so is `(L, w) / (K, v)`. -/
theorem IsImmediate.trans {M : Type w} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    {U : ValuationSubring M} (hU : IsImmediate K U) (hW : IsExtension U W)
    (hWU : IsImmediate M W) : IsImmediate K W := by
  have hequiv := isEquiv_comap_of_isExtension (v := U.valuation)
    (by rwa [U.valuationSubring_valuation])
  refine isImmediate_iff.mpr fun y hy => ?_
  obtain ⟨z, hz⟩ := isImmediate_iff.mp hWU y hy
  have hzy : W.valuation (algebraMap M L z) = W.valuation y :=
    Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, eq_comm, Valuation.zero_iff] at hzy
    exact hy hzy
  obtain ⟨c, hc⟩ := isImmediate_iff.mp hU z hz0
  have hc' : W.valuation (algebraMap M L (z - algebraMap K M c)) < W.valuation y :=
    hzy ▸ hequiv.lt_iff_lt.mpr hc
  refine ⟨c, ?_⟩
  have heq : y - algebraMap K L c =
      (y - algebraMap M L z) + algebraMap M L (z - algebraMap K M c) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    ring
  rw [heq]
  exact Valuation.map_add_lt _ hz hc'

end Immediate

section Embedding

variable {E : Type u} [Field E]

/-- An extension `L / E` embeds over `E` into an algebraically closed extension `Ω` of `E` once a transcendence basis of `L / E` has the size of an algebraically independent family of `Ω`. -/
theorem nonempty_algHom_of_isTranscendenceBasis {L : Type v} {Ω : Type w} [Field L] [Field Ω]
    [Algebra E L] [Algebra E Ω] [IsAlgClosed Ω] {ι : Type*} {x : ι → L}
    (hx : IsTranscendenceBasis E x) {y : ι → Ω} (hy : AlgebraicIndependent E y) :
    Nonempty (L →ₐ[E] Ω) := by
  let A := Algebra.adjoin E (Set.range x)
  let ψ : A →ₐ[E] Ω := (MvPolynomial.aeval y).comp hx.1.aevalEquiv.symm.toAlgHom
  have hψ : Function.Injective ψ :=
    (algebraicIndependent_iff_injective_aeval.mp hy).comp hx.1.aevalEquiv.symm.injective
  let _ : Algebra A Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower E A Ω := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  have : FaithfulSMul A Ω := (faithfulSMul_iff_algebraMap_injective A Ω).mpr hψ
  have := hx.isAlgebraic
  exact ⟨(IsAlgClosed.lift : L →ₐ[A] Ω).restrictScalars E⟩

/-- An extension `L / E` embeds over `E` into an algebraically closed extension `Ω` of `E` with `|L| ≤ trdeg_E Ω`. -/
theorem nonempty_algHom_of_cardinalMk_le {L Ω : Type v} [Field L] [Field Ω] [Algebra E L]
    [Algebra E Ω] [IsAlgClosed Ω] (h : #L ≤ Algebra.trdeg E Ω) : Nonempty (L →ₐ[E] Ω) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E Ω
  obtain ⟨f⟩ := (Cardinal.le_def s t).mp ((mk_set_le s).trans (h.trans ht.cardinalMk_eq_trdeg.ge))
  exact nonempty_algHom_of_isTranscendenceBasis hs (ht.1.comp f f.injective)

end Embedding

section Krull

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {W : ValuationSubring L}

variable (K) in
open Classical in
/-- A leading approximation of `y ∈ L` from `K`: some `c ∈ K` with `w(y - c) < w(y)` in multiplicative notation, if there is one, and `none` otherwise. -/
noncomputable def leadApprox (W : ValuationSubring L) (y : L) : Option K :=
  if h : ∃ c : K, W.valuation (y - algebraMap K L c) < W.valuation y then some h.choose else none

/-- For an immediate extension, the leading approximation of `y` is `none` only for `y = 0`. -/
theorem leadApprox_eq_none_iff (hW : IsImmediate K W) {y : L} : leadApprox K W y = none ↔ y = 0 := by
  constructor
  · intro h
    by_contra hy
    obtain ⟨c, hc⟩ := isImmediate_iff.mp hW y hy
    rw [leadApprox, dite_eq_left ⟨c, hc⟩] at h
    exact Option.some_ne_none _ h
  · rintro rfl
    rw [leadApprox, dite_eq_right]
    rintro ⟨c, hc⟩
    simp at hc

/-- A leading approximation `c` of `y` has `w(y - c) < w(y)`. -/
theorem valuation_sub_lt_of_leadApprox_eq_some {y : L} {c : K} (h : leadApprox K W y = some c) :
    W.valuation (y - algebraMap K L c) < W.valuation y := by
  unfold leadApprox at h
  by_cases hc : ∃ c : K, W.valuation (y - algebraMap K L c) < W.valuation y
  · rw [dite_eq_left hc, Option.some_inj] at h
    subst h
    exact hc.choose_spec
  · rw [dite_eq_right hc] at h
    cases h

/-- A leading approximation `c` of `y` has `w(c) = w(y)`. -/
theorem valuation_eq_of_leadApprox_eq_some {y : L} {c : K} (h : leadApprox K W y = some c) :
    W.valuation (algebraMap K L c) = W.valuation y := by
  have := valuation_sub_lt_of_leadApprox_eq_some h
  rw [Valuation.map_sub_swap] at this
  exact Valuation.map_eq_of_sub_lt _ this

/-- For an immediate extension, two elements `y ≠ z` with the same leading approximation have `w(y - z) < w(y)`. -/
theorem eq_or_valuation_sub_lt_of_leadApprox_eq (hW : IsImmediate K W) {y z : L}
    (h : leadApprox K W y = leadApprox K W z) : y = z ∨ W.valuation (y - z) < W.valuation y := by
  by_cases hy : y = 0
  · have hz := (leadApprox_eq_none_iff hW).2 hy
    rw [h, leadApprox_eq_none_iff hW] at hz
    exact Or.inl (hy.trans hz.symm)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (mt (leadApprox_eq_none_iff hW).1 hy)
  have h₁ := valuation_sub_lt_of_leadApprox_eq_some hc
  have h₂ := valuation_sub_lt_of_leadApprox_eq_some (h.symm.trans hc)
  have e₁ := valuation_eq_of_leadApprox_eq_some hc
  have e₂ := valuation_eq_of_leadApprox_eq_some (h.symm.trans hc)
  refine Or.inr ?_
  have : y - z = (y - algebraMap K L c) - (z - algebraMap K L c) := by ring
  rw [this]
  refine (Valuation.map_sub _ _ _).trans_lt (max_lt h₁ ?_)
  rw [← e₁, e₂]
  exact h₂

variable (K) in
/-- The transfinite sequence of leading approximations in the proof of Krull's bound, indexed by a well-ordered type `ι`. Its term `krullSeq K W α y` is the leading approximation of `y - r`, for a chosen `r ∈ L` whose terms before `α` are those of `y`. -/
noncomputable def krullSeq {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (W : ValuationSubring L) :
    ι → L → Option K :=
  wellFounded_lt.fix (C := fun _ ↦ L → Option K) fun α rec y ↦
    leadApprox K W (y - Classical.epsilon fun r ↦ ∀ β (h : β < α), rec β h r = rec β h y)

variable (K) in
/-- The element of `L` chosen at the step `α` of `krullSeq`: an element whose terms before `α` are those of `y`. -/
noncomputable def krullRep {ι : Type*} [LinearOrder ι] [WellFoundedLT ι] (W : ValuationSubring L)
    (α : ι) (y : L) : L :=
  Classical.epsilon fun r ↦ ∀ β < α, krullSeq K W β r = krullSeq K W β y

section Seq

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]

theorem krullSeq_eq (α : ι) (y : L) :
    krullSeq K W α y = leadApprox K W (y - krullRep K W α y) := by
  rw [krullSeq, WellFounded.fix_eq]
  rfl

theorem krullSeq_krullRep (α : ι) (y : L) :
    ∀ β < α, krullSeq K W β (krullRep K W α y) = krullSeq K W β y :=
  Classical.epsilon_spec (p := fun r ↦ ∀ β < α, krullSeq K W β r = krullSeq K W β y)
    ⟨y, fun _ _ ↦ rfl⟩

theorem krullRep_congr {α : ι} {y z : L} (h : ∀ β < α, krullSeq K W β y = krullSeq K W β z) :
    krullRep K W α y = krullRep K W α z := by
  have : (fun r ↦ ∀ β < α, krullSeq K W β r = krullSeq K W β y) =
      fun r ↦ ∀ β < α, krullSeq K W β r = krullSeq K W β z :=
    funext fun r ↦ propext (forall₂_congr fun β hβ ↦ by rw [h β hβ])
  unfold krullRep
  rw [this]

/-- If the terms of `r` and `y` agree up to `α`, then `r = y` or `w(y - r)` is smaller than the value of the remainder `y - krullRep K W α y`. -/
theorem eq_or_valuation_sub_lt_krullRep (hW : IsImmediate K W) {α : ι} {y r : L}
    (h : ∀ β ≤ α, krullSeq K W β r = krullSeq K W β y) :
    y = r ∨ W.valuation (y - r) < W.valuation (y - krullRep K W α y) := by
  have hs : krullRep K W α r = krullRep K W α y := krullRep_congr fun β hβ ↦ h β hβ.le
  have h' := h α le_rfl
  rw [krullSeq_eq, krullSeq_eq, hs] at h'
  rcases eq_or_valuation_sub_lt_of_leadApprox_eq hW h'.symm with h'' | h''
  · exact Or.inl (sub_left_injective h'')
  · rw [sub_sub_sub_cancel_right] at h''
    exact Or.inr h''

/-- The values of the remainders `y - krullRep K W α y` decrease strictly with `α` until a remainder is `0`. -/
theorem sub_krullRep_eq_zero_or_lt (hW : IsImmediate K W) {β α : ι} (hβα : β < α) (y : L) :
    y - krullRep K W α y = 0 ∨
      W.valuation (y - krullRep K W α y) < W.valuation (y - krullRep K W β y) := by
  rcases eq_or_valuation_sub_lt_krullRep hW (α := β) (y := y) (r := krullRep K W α y)
    (fun γ hγ ↦ krullSeq_krullRep α y γ (hγ.trans_lt hβα)) with h | h
  · exact Or.inl (sub_eq_zero.2 h)
  · exact Or.inr h

end Seq

/-- For an immediate extension `L` of `K` and a well-ordered type `ι` with `|K| + 1 < |ι|`, an element of `L` is determined by its sequence of leading approximations. If `y ≠ r` have the same sequence, the remainders of `y` are all nonzero, so their values decrease strictly, and their leading approximations give an injection of `ι` into `K ∪ {none}`. -/
theorem krullSeq_injective (hW : IsImmediate K W) {ι : Type u} [LinearOrder ι] [WellFoundedLT ι]
    (hι : #(Option K) < #ι) : Function.Injective fun (y : L) (α : ι) ↦ krullSeq K W α y := by
  intro y r hyr
  by_contra hne
  have hlt (α : ι) : W.valuation (y - r) < W.valuation (y - krullRep K W α y) :=
    (eq_or_valuation_sub_lt_krullRep hW fun β _ ↦ (congrFun hyr β).symm).resolve_left hne
  have hne0 (α : ι) : y - krullRep K W α y ≠ 0 := by
    intro h0
    have := hlt α
    rw [h0, map_zero] at this
    exact not_lt_zero this
  have hanti : StrictAnti fun α ↦ W.valuation (y - krullRep K W α y) :=
    fun β α hβα ↦ (sub_krullRep_eq_zero_or_lt hW hβα y).resolve_left (hne0 α)
  have hinj : Function.Injective fun α : ι ↦ krullSeq K W α y := by
    intro α β hαβ
    have hαβ' : leadApprox K W (y - krullRep K W α y) = leadApprox K W (y - krullRep K W β y) := by
      rw [← krullSeq_eq, ← krullSeq_eq]
      exact hαβ
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (mt (leadApprox_eq_none_iff hW).1 (hne0 α))
    apply hanti.injective
    change W.valuation _ = W.valuation _
    rw [← valuation_eq_of_leadApprox_eq_some hc,
      ← valuation_eq_of_leadApprox_eq_some (hαβ'.symm.trans hc)]
  exact (mk_le_of_injective hinj).not_gt hι

/-- **Krull's bound for immediate extensions**, Appendix A.4.14 [Kru32]. For every field `K` there is a cardinal `Θ` such that every immediate extension of `K`, for any valuation, has cardinality at most `Θ`. Take `ι` well-ordered of cardinality `(|K| + 1)⁺`. An element of an immediate extension is determined by its sequence of leading approximations indexed by `ι` (`krullSeq_injective`), so `Θ = |ι → K ∪ {none}|` works. -/
theorem exists_forall_isImmediate_mk_le (K : Type u) [Field K] : ∃ Θ : Cardinal.{u},
    ∀ (L : Type u) [Field L] [Algebra K L] (W : ValuationSubring L), IsImmediate K W → #L ≤ Θ := by
  let ι := (Order.succ #(Option K)).ord.ToType
  refine ⟨#(ι → Option K), fun L _ _ W hW ↦ mk_le_of_injective (krullSeq_injective hW ?_)⟩
  rw [Cardinal.mk_ord_toType]
  exact Order.lt_succ _

end Krull

section Candidate

variable {K : Type u} [Field K] (Ω : Type v) [Field Ω] [Algebra K Ω] (V : ValuationSubring K)

/-- A candidate for Zorn's lemma in the proof of Corollary 4.6.5(c): an intermediate field `E` of `Ω / K` with a valuation ring of `E`, given as a subset `O` of `Ω`, that extends `v` and is immediate over `K` in the form of `isImmediate_iff`. For `y ≠ c`, the condition `y / (y - c) ∉ O` says `w(y - c) < w(y)`. -/
structure ImmediateCandidate where
  /-- The field of the candidate. -/
  E : IntermediateField K Ω
  /-- The valuation ring of the candidate, as a subset of `Ω`. -/
  O : Set Ω
  /-- The valuation ring lies in the field. -/
  subset : O ⊆ E
  /-- The valuation ring contains `1`. -/
  one_mem : (1 : Ω) ∈ O
  /-- The valuation ring is closed under addition. -/
  add_mem {a b : Ω} : a ∈ O → b ∈ O → a + b ∈ O
  /-- The valuation ring is closed under multiplication. -/
  mul_mem {a b : Ω} : a ∈ O → b ∈ O → a * b ∈ O
  /-- The valuation ring is closed under negation. -/
  neg_mem {a : Ω} : a ∈ O → -a ∈ O
  /-- The valuation ring contains every element of the field or its inverse. -/
  mem_or_inv_mem (x : Ω) : x ∈ E → x ∈ O ∨ x⁻¹ ∈ O
  /-- The valuation ring extends `V`. -/
  algebraMap_mem_iff (k : K) : algebraMap K Ω k ∈ O ↔ k ∈ V
  /-- The extension is immediate over `K`. -/
  exists_approx (y : Ω) : y ∈ E → ∃ k : K, y = algebraMap K Ω k ∨ y / (y - algebraMap K Ω k) ∉ O

variable {Ω V}

namespace ImmediateCandidate

/-- The order of the candidates: `p` is below `q` if the field of `p` lies in the field of `q`, and the valuation ring of `p` is the valuation ring of `q` cut down to the field of `p`. -/
def Le (p q : ImmediateCandidate Ω V) : Prop :=
  p.E ≤ q.E ∧ p.O = q.O ∩ p.E

/-- The order of the candidates is reflexive. -/
theorem Le.refl (p : ImmediateCandidate Ω V) : p.Le p :=
  ⟨le_rfl, (Set.inter_eq_left.mpr p.subset).symm⟩

/-- The order of the candidates is transitive. -/
theorem Le.trans {p q s : ImmediateCandidate Ω V} (h₁ : p.Le q) (h₂ : q.Le s) : p.Le s := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  rw [h₁.2, h₂.2, Set.inter_assoc, Set.inter_eq_right.mpr (SetLike.coe_subset_coe.mpr h₁.1)]

/-- Below a candidate, the valuation ring is smaller. -/
theorem Le.subset {p q : ImmediateCandidate Ω V} (h : p.Le q) : p.O ⊆ q.O := fun x hx => by
  rw [h.2] at hx
  exact hx.1

/-- The valuation ring of a candidate contains `0`. -/
theorem zero_mem (p : ImmediateCandidate Ω V) : (0 : Ω) ∈ p.O := by
  simpa using p.add_mem p.one_mem (p.neg_mem p.one_mem)

/-- Two members of a chain of candidates are comparable. -/
theorem le_total_of_isChain {C : Set (ImmediateCandidate Ω V)} (hC : IsChain Le C)
    {p q : ImmediateCandidate Ω V} (hp : p ∈ C) (hq : q ∈ C) : p.Le q ∨ q.Le p := by
  rcases eq_or_ne p q with rfl | hne
  · exact Or.inl (Le.refl p)
  · exact hC hp hq hne

/-- Two elements of valuation rings of members of a chain lie in the valuation ring of one member. -/
theorem exists_mem_mem_of_isChain {C : Set (ImmediateCandidate Ω V)} (hC : IsChain Le C)
    {p q : ImmediateCandidate Ω V} (hp : p ∈ C) (hq : q ∈ C) {a b : Ω} (ha : a ∈ p.O)
    (hb : b ∈ q.O) : ∃ s ∈ C, a ∈ s.O ∧ b ∈ s.O := by
  rcases le_total_of_isChain hC hp hq with h | h
  · exact ⟨q, hq, h.subset ha, hb⟩
  · exact ⟨p, hp, ha, h.subset hb⟩

/-- The union of the fields of a nonempty chain of candidates. -/
theorem mem_iSup_of_isChain {C : Set (ImmediateCandidate Ω V)} (hC : IsChain Le C)
    (hne : C.Nonempty) {x : Ω} : x ∈ ⨆ p : C, p.1.E ↔ ∃ p ∈ C, x ∈ p.E := by
  have : Nonempty C := hne.to_subtype
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed, Set.mem_iUnion]
  · simp only [Subtype.exists, SetLike.mem_coe, exists_prop]
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    rcases le_total_of_isChain hC hp hq with h | h
    · exact ⟨⟨q, hq⟩, h.1, le_rfl⟩
    · exact ⟨⟨p, hp⟩, le_rfl, h.1⟩

variable (V) in
/-- The candidate `(K, v)` itself. -/
def base : ImmediateCandidate Ω V where
  E := ⊥
  O := algebraMap K Ω '' (V : Set K)
  subset := by
    rintro _ ⟨k, -, rfl⟩
    exact IntermediateField.algebraMap_mem _ k
  one_mem := ⟨1, V.one_mem, map_one _⟩
  add_mem := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, V.add_mem _ _ ha hb, map_add _ a b⟩
  mul_mem := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, V.mul_mem _ _ ha hb, map_mul _ a b⟩
  neg_mem := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, V.neg_mem _ ha, map_neg _ a⟩
  mem_or_inv_mem x hx := by
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hx
    rcases V.mem_or_inv_mem k with h | h
    · exact Or.inl ⟨k, h, rfl⟩
    · exact Or.inr ⟨k⁻¹, h, map_inv₀ _ k⟩
  algebraMap_mem_iff k := (algebraMap K Ω).injective.mem_set_image
  exists_approx y hy := by
    obtain ⟨k, rfl⟩ := IntermediateField.mem_bot.mp hy
    exact ⟨k, Or.inl rfl⟩

/-- The union of a nonempty chain of candidates. -/
def sup (C : Set (ImmediateCandidate Ω V)) (hC : IsChain Le C) (hne : C.Nonempty) :
    ImmediateCandidate Ω V where
  E := ⨆ p : C, p.1.E
  O := ⋃ p : C, p.1.O
  subset x hx := by
    obtain ⟨⟨p, hp⟩, hx⟩ := Set.mem_iUnion.mp hx
    exact (mem_iSup_of_isChain hC hne).mpr ⟨p, hp, p.subset hx⟩
  one_mem := by
    obtain ⟨p, hp⟩ := hne
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, p.one_mem⟩
  add_mem ha hb := by
    obtain ⟨⟨p, hp⟩, ha⟩ := Set.mem_iUnion.mp ha
    obtain ⟨⟨q, hq⟩, hb⟩ := Set.mem_iUnion.mp hb
    obtain ⟨s, hs, ha, hb⟩ := exists_mem_mem_of_isChain hC hp hq ha hb
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, s.add_mem ha hb⟩
  mul_mem ha hb := by
    obtain ⟨⟨p, hp⟩, ha⟩ := Set.mem_iUnion.mp ha
    obtain ⟨⟨q, hq⟩, hb⟩ := Set.mem_iUnion.mp hb
    obtain ⟨s, hs, ha, hb⟩ := exists_mem_mem_of_isChain hC hp hq ha hb
    exact Set.mem_iUnion.mpr ⟨⟨s, hs⟩, s.mul_mem ha hb⟩
  neg_mem ha := by
    obtain ⟨⟨p, hp⟩, ha⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, p.neg_mem ha⟩
  mem_or_inv_mem x hx := by
    obtain ⟨p, hp, hx⟩ := (mem_iSup_of_isChain hC hne).mp hx
    exact (p.mem_or_inv_mem x hx).imp (fun h => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩)
      fun h => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, h⟩
  algebraMap_mem_iff k := by
    constructor
    · intro h
      obtain ⟨⟨p, hp⟩, h⟩ := Set.mem_iUnion.mp h
      exact (p.algebraMap_mem_iff k).mp h
    · intro h
      obtain ⟨p, hp⟩ := hne
      exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, (p.algebraMap_mem_iff k).mpr h⟩
  exists_approx y hy := by
    obtain ⟨p, hp, hy⟩ := (mem_iSup_of_isChain hC hne).mp hy
    obtain ⟨k, h | h⟩ := p.exists_approx y hy
    · exact ⟨k, Or.inl h⟩
    refine ⟨k, Or.inr fun hmem => h ?_⟩
    obtain ⟨⟨q, hq⟩, hmem⟩ := Set.mem_iUnion.mp hmem
    rcases le_total_of_isChain hC hp hq with hpq | hqp
    · rw [hpq.2]
      exact ⟨hmem, p.E.div_mem hy (p.E.sub_mem hy (p.E.algebraMap_mem k))⟩
    · exact hqp.subset hmem

/-- Every member of a nonempty chain of candidates is below its union. -/
theorem le_sup {C : Set (ImmediateCandidate Ω V)} (hC : IsChain Le C) (hne : C.Nonempty)
    {p : ImmediateCandidate Ω V} (hp : p ∈ C) : p.Le (sup C hC hne) := by
  refine ⟨fun x hx => (mem_iSup_of_isChain hC hne).mpr ⟨p, hp, hx⟩,
    Set.Subset.antisymm (fun x hx => ⟨Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hx⟩, p.subset hx⟩) ?_⟩
  rintro x ⟨hx, hxE⟩
  obtain ⟨⟨q, hq⟩, hx⟩ := Set.mem_iUnion.mp hx
  rcases le_total_of_isChain hC hp hq with h | h
  · rw [h.2]
    exact ⟨hx, hxE⟩
  · exact h.subset hx

variable (Ω V) in
/-- **Zorn's lemma** for the candidates: there is a maximal candidate. -/
theorem exists_maximal : ∃ m : ImmediateCandidate Ω V, ∀ p, m.Le p → p.Le m :=
  exists_maximal_of_chains_bounded
    (fun C hC => C.eq_empty_or_nonempty.elim
      (fun h => ⟨base V, fun p hp => by simp [h] at hp⟩)
      fun hne => ⟨sup C hC hne, fun _ hp => le_sup hC hne hp⟩)
    fun h₁ h₂ => h₁.trans h₂

/-- The valuation ring of the field of a candidate. -/
def toValuationSubring (p : ImmediateCandidate Ω V) : ValuationSubring p.E where
  carrier := {x | (x : Ω) ∈ p.O}
  mul_mem' ha hb := p.mul_mem ha hb
  one_mem' := p.one_mem
  add_mem' ha hb := p.add_mem ha hb
  zero_mem' := p.zero_mem
  neg_mem' ha := p.neg_mem ha
  mem_or_inv_mem' x := by
    show (x : Ω) ∈ p.O ∨ ((x⁻¹ : p.E) : Ω) ∈ p.O
    rw [IntermediateField.coe_inv]
    exact p.mem_or_inv_mem x x.2

/-- The valuation ring of a candidate extends `V`. -/
theorem isExtension (p : ImmediateCandidate Ω V) : IsExtension V p.toValuationSubring := by
  ext k
  exact p.algebraMap_mem_iff k

/-- The valuation ring of a candidate is immediate over `K`. -/
theorem isImmediate (p : ImmediateCandidate Ω V) : IsImmediate K p.toValuationSubring := by
  refine isImmediate_iff.mpr fun y hy => ?_
  obtain ⟨k, h | h⟩ := p.exists_approx y y.2
  · refine ⟨k, ?_⟩
    have h0 : y - algebraMap K p.E k = 0 := sub_eq_zero.mpr (Subtype.ext h)
    rwa [h0, map_zero, zero_lt_iff, Valuation.ne_zero_iff]
  refine ⟨k, ?_⟩
  have hmem : y / (y - algebraMap K p.E k) ∉ p.toValuationSubring := h
  have hne : y - algebraMap K p.E k ≠ 0 := by
    intro h0
    apply hmem
    rw [h0, div_zero]
    exact zero_mem _
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀, not_le,
    lt_div_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hne)), one_mul] at hmem
  exact hmem

/-- The image of an immediate extension `(L, w)` of `(K, v)` under an embedding `φ : L → Ω` over `K` is a candidate. -/
def ofAlgHom {L : Type w} [Field L] [Algebra K L] {W : ValuationSubring L} (hW : IsExtension V W)
    (hi : IsImmediate K W) (φ : L →ₐ[K] Ω) : ImmediateCandidate Ω V where
  E := φ.fieldRange
  O := φ '' (W : Set L)
  subset := by
    rintro _ ⟨l, -, rfl⟩
    exact AlgHom.mem_fieldRange.mpr ⟨l, rfl⟩
  one_mem := ⟨1, W.one_mem, map_one φ⟩
  add_mem := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, W.add_mem _ _ ha hb, map_add φ a b⟩
  mul_mem := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, W.mul_mem _ _ ha hb, map_mul φ a b⟩
  neg_mem := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, W.neg_mem _ ha, map_neg φ a⟩
  mem_or_inv_mem x hx := by
    obtain ⟨l, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    exact (W.mem_or_inv_mem l).imp (fun h => ⟨l, h, rfl⟩) fun h => ⟨l⁻¹, h, map_inv₀ φ l⟩
  algebraMap_mem_iff k := by
    have hφ : Function.Injective φ := (φ : L →+* Ω).injective
    rw [← φ.commutes k, hφ.mem_set_image, ← hW]
    rfl
  exists_approx y hy := by
    have hφ : Function.Injective φ := (φ : L →+* Ω).injective
    obtain ⟨l, rfl⟩ := AlgHom.mem_fieldRange.mp hy
    rcases eq_or_ne l 0 with rfl | hl
    · exact ⟨0, Or.inl (by simp)⟩
    obtain ⟨k, hk⟩ := isImmediate_iff.mp hi l hl
    refine ⟨k, ?_⟩
    rcases eq_or_ne (l - algebraMap K L k) 0 with h0 | h0
    · left
      rw [← φ.commutes k, sub_eq_zero.mp h0]
    right
    rw [← φ.commutes k, ← map_sub, ← map_div₀, hφ.mem_set_image]
    intro hm
    have := (W.valuation_le_one_iff _).mpr hm
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0))] at this
    exact this.not_gt hk

end ImmediateCandidate

end Candidate

section Existence

variable {K : Type u} [Field K]

/-- **Corollary 4.6.5(c), maximal immediate extensions** [Kap42, Theorem 4], [Kru32]. Every valued field `(K, v)` has a maximal immediate extension: an immediate extension `(M, u)` that is maximal. The book proves it from Krull's bound, Appendix A.4.14 (`exists_forall_isImmediate_mk_le`), and Zorn's lemma. -/
theorem exists_isMaximalImmediateExtension (V : ValuationSubring K) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (W : ValuationSubring M),
      IsMaximalImmediateExtension V W := by
  obtain ⟨Θ, hΘ⟩ := exists_forall_isImmediate_mk_le K
  let κ : Cardinal.{u} := Order.succ (max Θ ℵ₀)
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial κ.out K))
  have hκ : κ ≤ Algebra.trdeg K Ω := by
    have h₁ := (MvPolynomial.algebraicIndependent_X κ.out K).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial κ.out K) (FractionRing (MvPolynomial κ.out K)))
      (IsFractionRing.injective _ _)
    have h₂ := h₁.map' (f := IsScalarTower.toAlgHom K (FractionRing (MvPolynomial κ.out K)) Ω)
      (algebraMap (FractionRing (MvPolynomial κ.out K)) Ω).injective
    simpa only [mk_out] using h₂.cardinalMk_le_trdeg
  obtain ⟨m, hm⟩ := ImmediateCandidate.exists_maximal Ω V
  have hext := m.isExtension
  have himm := m.isImmediate
  refine ⟨m.E, inferInstance, inferInstance, m.toValuationSubring, hext, himm, ?_⟩
  intro L _ _ WL hWL hiL
  have hWL' : WL.comap (algebraMap m.E L) = m.toValuationSubring := hWL
  let _ : Algebra K L := ((algebraMap m.E L).comp (algebraMap K m.E)).toAlgebra
  have : IsScalarTower K m.E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hextL : IsExtension V WL := by
    rw [IsExtension, show algebraMap K L = (algebraMap m.E L).comp (algebraMap K m.E) from rfl,
      ← ValuationSubring.comap_comap, hWL']
    exact hext
  have himmL : IsImmediate K WL := himm.trans hWL hiL
  have htr : max Θ ℵ₀ < Algebra.trdeg m.E Ω := by
    by_contra h
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K m.E
    have h₁ : Algebra.trdeg K m.E ≤ max Θ ℵ₀ := by
      rw [← hs.cardinalMk_eq_trdeg]
      exact (mk_set_le s).trans ((hΘ m.E _ himm).trans (le_max_left _ _))
    have h₂ := add_le_of_le (le_max_right Θ ℵ₀) h₁ (not_lt.mp h)
    rw [trdeg_add_eq] at h₂
    exact absurd (hκ.trans h₂) (not_le.mpr (Order.lt_succ _))
  obtain ⟨φ⟩ := nonempty_algHom_of_cardinalMk_le
    (((hΘ L WL himmL).trans (le_max_left _ _)).trans htr.le)
  have hφ : Function.Injective φ := (φ : L →+* Ω).injective
  have hmq : m.Le (ImmediateCandidate.ofAlgHom hextL himmL (φ.restrictScalars K)) := by
    refine ⟨fun x hx => AlgHom.mem_fieldRange.mpr ⟨algebraMap m.E L ⟨x, hx⟩, φ.commutes _⟩, ?_⟩
    ext x
    constructor
    · intro hx
      have hxE := m.subset hx
      refine ⟨⟨algebraMap m.E L ⟨x, hxE⟩, ?_, φ.commutes _⟩, hxE⟩
      show (⟨x, hxE⟩ : m.E) ∈ WL.comap (algebraMap m.E L)
      rw [hWL']
      exact hx
    · rintro ⟨⟨l, hl, hlx⟩, hxE⟩
      obtain rfl : l = algebraMap m.E L ⟨x, hxE⟩ := hφ (hlx.trans (φ.commutes (⟨x, hxE⟩ : m.E)).symm)
      have : (⟨x, hxE⟩ : m.E) ∈ WL.comap (algebraMap m.E L) := hl
      rw [hWL'] at this
      exact this
  intro l
  obtain ⟨x, hx⟩ : ∃ x : m.E, (x : Ω) = φ l :=
    ⟨⟨φ l, (hm _ hmq).1 (AlgHom.mem_fieldRange.mpr ⟨l, rfl⟩)⟩, rfl⟩
  exact ⟨x, hφ ((φ.commutes x).trans hx)⟩

end Existence

section Kaplansky

variable {E : Type u} [Field E]

/-- **Theorem 5.2.4, second statement**, from Kaplansky's uniqueness theorem (the first statement, the named input `KaplanskyUniqueness`) and Corollary 4.6.5(c). Let `(E, v)` be a valued field of characteristic `p` that satisfies hypothesis A. Then every immediate extension `(L, w)` of `E` embeds over `E`, as a valued field, into every maximal immediate extension `(M, u)` of `E`: there is `φ : L → M` over `E` with `u ∘ φ` having valuation ring that of `w`. As in the book, `L` has a maximal immediate extension `M'` by Corollary 4.6.5(c), `M' / E` is immediate and maximal, and uniqueness gives an isomorphism `M' → M` over `E`, whose restriction to `L` is `φ`. -/
theorem KaplanskyUniqueness.exists_algHom (hK : KaplanskyUniqueness.{u}) {p : ℕ} [Fact p.Prime] [CharP E p] {V : ValuationSubring E} (hA : SatisfiesHypothesisA V p)
    {L M : Type u} [Field L] [Algebra E L] [Field M] [Algebra E M] {W : ValuationSubring L}
    {W' : ValuationSubring M} (hW : IsExtension V W) (hiW : IsImmediate E W)
    (hW' : IsMaximalImmediateExtension V W') :
    ∃ φ : L →ₐ[E] M, W'.comap (φ : L →+* M) = W := by
  obtain ⟨N, _, _, U, hU, hiU, hmU⟩ := exists_isMaximalImmediateExtension W
  have hU' : U.comap (algebraMap L N) = W := hU
  let _ : Algebra E N := ((algebraMap L N).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hextN : IsExtension V U := by
    rw [IsExtension, IsScalarTower.algebraMap_eq E L N, ← ValuationSubring.comap_comap, hU']
    exact hW
  obtain ⟨σ, hσ⟩ := hK E p V hA N M U W' ⟨hextN, hiW.trans hU hiU, hmU⟩ hW'
  refine ⟨σ.toAlgHom.comp (IsScalarTower.toAlgHom E L N), ?_⟩
  ext x
  exact (Iff.of_eq (congrArg (fun S => algebraMap L N x ∈ S) hσ)).trans
    (Iff.of_eq (congrArg (fun S => x ∈ S) hU'))

end Kaplansky

end Singularity.Monomialization
