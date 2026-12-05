/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8KernelTwoMethod
import Singularity.Valuation.T8FiniteFundamental
import Singularity.Valuation.T8LUReg
import Singularity.Valuation.ZariskiRiemannClosure

/-!
# The Uniformity Lemma: the patching property P and the good set

Target T8, milestone S16, issue #686. This file formalizes the items U1 to U7 of the referee report on the research note on the Uniformity Lemma UL in dimension 4 (`plans/referee-ul.md`, Section 8). The results go into Section 12.19 of Volume 9 of the handbook, in the subsection after Remark 12.19.18, "What the Uniformity Lemma is equivalent to".

The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`, and the projective normal models are `T8FiniteFundamental.IsProjectiveNormalModel`. The Zariski-Riemann space is `ZariskiRiemann k K`.

## Main definitions

* `PatchingOn k 𝒰`: the property `P(𝒰)`. For each projective normal model `M` there is a projective normal model `W` that dominates `M`, keeps the regular centers on `M`, and gives a regular center to each member of `𝒰`.
* `WeakResolution k K`: `Res^w(K)` in valuation form. Each projective normal model is dominated by a projective normal model on which each valuation of `K/k` has a regular center.
* `RationalUniformityDichotomy k`: the implication (1) to (4) of the theorem on the rational function field `k(x_1, ..., x_4)`. It is proved on paper in the handbook. It is a definition of a proposition, and the library does not prove it.

## Main results

* U1: `patchingOn_singleton_iff` (`P({V})` is `LU^reg(V)`), `PatchingOn.mono`, `patchingOn_empty`.
* U2: `PatchingOn.union`, `patchingOn_biUnion`. The property P holds for finite unions.
* U3: `regularPreservingLULocal_iff`. The note's form of `LU^reg_loc(ω)` (an open neighbourhood `𝒩` of `ω` with `P(𝒩)`) is the library form `T8KernelTwoMethod.RegularPreservingLULocal`, if a projective normal model exists. The forward half `exists_patchingOn_of_regularPreservingLULocal` needs no hypothesis.
* U4: `patchingOn_image_of_isCompact`. If each point of a compact set `Q` has `LU^reg_loc`, then `P(Q)` holds.
* U5: `ZariskiRiemann.mem_of_isOpen_of_le`, `ZariskiRiemann.top_mem_of_isOpen` (open sets are stable under generization and contain the trivial valuation `ω_0`), `algebraMap_mem_of_hasRegularCenterOn`, `regularPreservingLULocal_of_le` and `regularPreservingLULocal_top` (the good set is stable under generization, so it contains `ω_0` if it is not empty), and `isOpen_setOf_regularPreservingLULocal` (the good set is open).
* U6: `ZariskiRiemann.isClosed_singleton_iff`, `ZariskiRiemann.exists_isClosed_singleton_le`, `ZariskiRiemann.eq_univ_of_isOpen_of_closedPoints`, `patchingOn_range_of_closedPoints`. It is sufficient to know `LU^reg_loc` at the closed points.
* U7: `weakResolution_iff_patchingOn`. `Res^w(K)` is `P(ZR(K/k))`.
* `patchingOn_singleton_of_hasLUIso`: `LU^iso(V)` gives `P({V})` (with `T8LUReg.regularPreservingLU_of_hasLUIso`).

## The choices

* The library already has `T8KernelTwoMethod.RegularPreservingLULocal`. This file does not define a second form. It proves that the form of the note is equivalent (U3).
* The closed points are given by the order: a point is closed if and only if no other point is contained in it (`ZariskiRiemann.isClosed_singleton_iff`). The description of the closed points as the valuations with a residue field algebraic over `k` is not in this file.
* `WeakResolution` is in valuation form. The step "each point of `W` is regular" needs the fact that each point of a model is the center of a valuation, and the library does not have it.
* The transport of `P` along an automorphism of `K/k` (item L7 of the note) is not in this file. It needs transport lemmas for models along a ring isomorphism.

## References

* The research note `plans/research-ul.md`, Definitions 1.1 and 1.3, Lemma 1.2, Proposition 1.4, Propositions 3.1, 3.2, Corollary 3.4, Theorem 3.5, Proposition 4.1 and Corollary 4.2, and its referee report `plans/referee-ul.md`, Section 8.
* The handbook, Volume 9, Section 12.19, the items after Remark 12.19.18.
-/

universe u

namespace Singularity

/-! ### The Zariski-Riemann space: generization and closed points -/

namespace ZariskiRiemann

variable {A : Type*} {K : Type*} [CommRing A] [Field K] [Algebra A K]

/-- **Open sets are stable under generization** (Proposition 3.1 of the note, part 2). Let `U` be open in `ZR(K/A)`, let `W ∈ U`, and let `W ⊆ V`. Then `V ∈ U`, because `W` is in the closure of `{V}`. -/
theorem mem_of_isOpen_of_le {U : Set (ZariskiRiemann A K)} (hU : IsOpen U)
    {V W : ZariskiRiemann A K} (hW : W ∈ U)
    (hle : W.toValuationSubring ≤ V.toValuationSubring) : V ∈ U := by
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff.mp (mem_closure_singleton_iff.mpr hle) U hU hW
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ hxU

/-- **Each nonempty open set contains the trivial valuation** (Proposition 3.1 of the note, part 2). The trivial valuation `ω_0 = K` contains each point. -/
theorem top_mem_of_isOpen {U : Set (ZariskiRiemann A K)} (hU : IsOpen U) (hne : U.Nonempty) :
    top A K ∈ U := by
  obtain ⟨W, hW⟩ := hne
  exact mem_of_isOpen_of_le hU hW le_top

/-- **The closed points** (handbook Proposition 12.19.24, part 1, in the order form; Proposition 4.1 of the note, part 1). A point `V` of `ZR(K/A)` is closed if and only if each point that is contained in `V` is equal to `V`. -/
theorem isClosed_singleton_iff {V : ZariskiRiemann A K} :
    IsClosed ({V} : Set (ZariskiRiemann A K)) ↔
      ∀ W : ZariskiRiemann A K, W.toValuationSubring ≤ V.toValuationSubring → W = V := by
  rw [← closure_eq_iff_isClosed, closure_singleton]
  constructor
  · intro h W hW
    have hW' : W ∈ {W : ZariskiRiemann A K | W.toValuationSubring ≤ V.toValuationSubring} := hW
    rw [h] at hW'
    exact hW'
  · intro h
    ext W
    refine ⟨fun hW => Set.mem_singleton_iff.mpr (h W hW), fun hW => ?_⟩
    rw [Set.mem_singleton_iff.mp hW]
    exact le_refl V.toValuationSubring

/-- **Each point specializes to a closed point** (handbook Proposition 12.19.24, part 2; Proposition 4.1 of the note, part 2). For each point `V` of `ZR(K/A)` there is a closed point `W` with `W ⊆ V`. The closure of `{V}` is closed and not empty, and the space is compact and `T_0`. -/
theorem exists_isClosed_singleton_le (V : ZariskiRiemann A K) :
    ∃ W : ZariskiRiemann A K, IsClosed ({W} : Set (ZariskiRiemann A K)) ∧
      W.toValuationSubring ≤ V.toValuationSubring := by
  obtain ⟨W, hW, hWc⟩ :=
    isClosed_closure.exists_closed_singleton (Set.singleton_nonempty V).closure
  exact ⟨W, hWc, mem_closure_singleton_iff.mp hW⟩

/-- **An open set that contains all closed points is the whole space** (handbook Proposition 12.19.24, part 3; Proposition 4.1 of the note, part 3). -/
theorem eq_univ_of_isOpen_of_closedPoints {U : Set (ZariskiRiemann A K)} (hU : IsOpen U)
    (h : ∀ x : ZariskiRiemann A K, IsClosed ({x} : Set _) → x ∈ U) : U = Set.univ := by
  refine Set.eq_univ_of_forall fun V => ?_
  obtain ⟨W, hWc, hWV⟩ := exists_isClosed_singleton_le V
  exact mem_of_isOpen_of_le hU (h W hWc) hWV

end ZariskiRiemann

namespace T8Uniformity

open T8Statements T8Models T8FiniteFundamental T8KernelTwoMethod T8LUReg

/-! ### The property P -/

section Definitions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- **The property `P(𝒰)`** (Definition 1.1 of the note, Section 12.19 of Volume 9 of the handbook). For each projective normal model `M` there is a projective normal model `W` that dominates `M`, such that each valuation with a regular center on `M` has a regular center on `W`, and each member of `𝒰` has a regular center on `W`. -/
def PatchingOn (𝒰 : Set (ValuationSubring K)) : Prop :=
  ∀ M : Set (Subalgebra k K), IsProjectiveNormalModel k M →
    ∃ W : Set (Subalgebra k K), IsProjectiveNormalModel k W ∧ ModelDominates W M ∧
      (∀ U : ValuationSubring K, HasRegularCenterOn U M → HasRegularCenterOn U W) ∧
      ∀ U ∈ 𝒰, HasRegularCenterOn U W

variable (k K) in
/-- **`Res^w(K)` in valuation form** (Proposition 1.4 of the note, part 5, Section 12.19 of Volume 9 of the handbook). Each projective normal model `M` is dominated by a projective normal model `W` on which each valuation of `K/k` has a regular center. -/
def WeakResolution : Prop :=
  ∀ M : Set (Subalgebra k K), IsProjectiveNormalModel k M →
    ∃ W : Set (Subalgebra k K), IsProjectiveNormalModel k W ∧ ModelDominates W M ∧
      ∀ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) → HasRegularCenterOn V W

end Definitions

/-! ### U1 and U2: subsets and finite unions -/

section Patching

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **`P` for one valuation is `LU^reg`** (the paragraph after Definition 1.1 of the note, and after Definition 12.19.19 of the handbook). The two statements are the same up to the order of the clauses. -/
theorem patchingOn_singleton_iff (V : ValuationSubring K) :
    PatchingOn k ({V} : Set (ValuationSubring K)) ↔ RegularPreservingLU k V := by
  constructor
  · intro h M hM
    obtain ⟨W, hW, hd, hp, hr⟩ := h M hM
    exact ⟨W, hW, hd, hr V rfl, hp⟩
  · intro h M hM
    obtain ⟨W, hW, hd, hV, hp⟩ := h M hM
    refine ⟨W, hW, hd, hp, fun U hU => ?_⟩
    rw [Set.mem_singleton_iff.mp hU]
    exact hV

/-- **`P` passes to subsets** (Lemma 1.2 of the note, part 1). -/
theorem PatchingOn.mono {𝒰 𝒰' : Set (ValuationSubring K)} (h : PatchingOn k 𝒰)
    (hsub : 𝒰' ⊆ 𝒰) : PatchingOn k 𝒰' := by
  intro M hM
  obtain ⟨W, hW, hd, hp, hr⟩ := h M hM
  exact ⟨W, hW, hd, hp, fun U hU => hr U (hsub hU)⟩

/-- **`P(∅)` holds** (handbook Lemma 12.19.20, part 3): take `W = M`. -/
theorem patchingOn_empty : PatchingOn k (∅ : Set (ValuationSubring K)) :=
  fun M hM => ⟨M, hM, Fidelity.modelDominates_refl M, fun _ hU => hU, fun _ hU => hU.elim⟩

/-- **`P` holds for the union of two sets** (Lemma 1.2 of the note, part 2). Apply `P(𝒰₁)` to `M` to get `W₁`, then `P(𝒰₂)` to `W₁` to get `W₂`. The members of `𝒰₁` have a regular center on `W₁`, so on `W₂`. -/
theorem PatchingOn.union {𝒰₁ 𝒰₂ : Set (ValuationSubring K)} (h₁ : PatchingOn k 𝒰₁)
    (h₂ : PatchingOn k 𝒰₂) : PatchingOn k (𝒰₁ ∪ 𝒰₂) := by
  intro M hM
  obtain ⟨W₁, hW₁, hd₁, hp₁, hr₁⟩ := h₁ M hM
  obtain ⟨W₂, hW₂, hd₂, hp₂, hr₂⟩ := h₂ W₁ hW₁
  refine ⟨W₂, hW₂, modelDominates_trans hd₂ hd₁, fun U hU => hp₂ U (hp₁ U hU), ?_⟩
  rintro U (hU | hU)
  · exact hp₂ U (hr₁ U hU)
  · exact hr₂ U hU

/-- **`P` holds for finite unions** (Lemma 1.2 of the note, part 2). -/
theorem patchingOn_biUnion {ι : Type*} (s : Finset ι) (𝒰 : ι → Set (ValuationSubring K))
    (h : ∀ i ∈ s, PatchingOn k (𝒰 i)) : PatchingOn k (⋃ i ∈ s, 𝒰 i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine patchingOn_empty.mono fun x hx => ?_
    simp at hx
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **`LU^iso` gives `P` for one valuation.** This is `T8LUReg.regularPreservingLU_of_hasLUIso` with `patchingOn_singleton_iff`. -/
theorem patchingOn_singleton_of_hasLUIso {V : ValuationSubring K} (h : HasLUIso k V) :
    PatchingOn k ({V} : Set (ValuationSubring K)) :=
  (patchingOn_singleton_iff V).mpr (regularPreservingLU_of_hasLUIso h)

end Patching

/-! ### U3 and U4: `LU^reg_loc` and compact sets -/

section Local

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **`LU^reg_loc(ω)` gives an open neighbourhood with `P`** (the forward half of `regularPreservingLULocal_iff`). Forget the model `M₁`. -/
theorem exists_patchingOn_of_regularPreservingLULocal {ω : ValuationSubring K}
    (h : RegularPreservingLULocal k K ω) :
    ∃ 𝒩 : Set (ValuationSubring K), ω ∈ 𝒩 ∧
      IsOpen {w : ZariskiRiemann k K | w.toValuationSubring ∈ 𝒩} ∧ PatchingOn k 𝒩 := by
  obtain ⟨-, -, -, -, 𝒩, hω, -, hopen, hpatch⟩ := h
  refine ⟨𝒩, hω, hopen, fun M hM => ?_⟩
  obtain ⟨M', h₁, h₂, h₃, h₄, h₅⟩ := hpatch M hM.1 hM.2
  exact ⟨M', ⟨h₁, h₂⟩, h₃, h₄, h₅⟩

/-- **The form of the note of `LU^reg_loc(ω)` is the library form** (Definition 3.10 of the research note on K2 in method form, handbook Definition 12.19.10). If a projective normal model exists, then `RegularPreservingLULocal k K ω` holds if and only if `ω` has an open neighbourhood `𝒩` in `ZR(K/k)` with `P(𝒩)`. For the backward direction, apply `P(𝒩)` to the given model and take its output for `M₁`. -/
theorem regularPreservingLULocal_iff
    (h₀ : ∃ M : Set (Subalgebra k K), IsProjectiveNormalModel k M) (ω : ValuationSubring K) :
    RegularPreservingLULocal k K ω ↔
      ∃ 𝒩 : Set (ValuationSubring K), ω ∈ 𝒩 ∧
        IsOpen {w : ZariskiRiemann k K | w.toValuationSubring ∈ 𝒩} ∧ PatchingOn k 𝒩 := by
  refine ⟨exists_patchingOn_of_regularPreservingLULocal, ?_⟩
  rintro ⟨𝒩, hω, hopen, hP⟩
  obtain ⟨M₀, hM₀⟩ := h₀
  obtain ⟨W, hW, -, -, hr⟩ := hP M₀ hM₀
  refine ⟨W, hW.1, hW.2, hr ω hω, 𝒩, hω, hr, hopen, fun M hM hMp => ?_⟩
  obtain ⟨M', hM', hd, hp, hr'⟩ := hP M ⟨hM, hMp⟩
  exact ⟨M', hM'.1, hM'.2, hd, hp, hr'⟩

/-- **`P` for a compact set of good points** (Lemma 1.2 of the note, part 3, and Proposition 1.4, part 2). Let `Q` be a compact subset of `ZR(K/k)`, and let each point of `Q` have `LU^reg_loc`. Then `P(Q)` holds. The open neighbourhoods of the points of `Q` cover `Q`. A finite subcover gives `P` for a finite union, which contains `Q`. -/
theorem patchingOn_image_of_isCompact {Q : Set (ZariskiRiemann k K)} (hQ : IsCompact Q)
    (h : ∀ ω ∈ Q, RegularPreservingLULocal k K ω.toValuationSubring) :
    PatchingOn k (ZariskiRiemann.toValuationSubring '' Q) := by
  have h' : ∀ ω : Q, ∃ 𝒩 : Set (ValuationSubring K), (ω : ZariskiRiemann k K).toValuationSubring ∈ 𝒩 ∧
      IsOpen {w : ZariskiRiemann k K | w.toValuationSubring ∈ 𝒩} ∧ PatchingOn k 𝒩 :=
    fun ω => exists_patchingOn_of_regularPreservingLULocal (h ω ω.2)
  choose 𝒩 hmem hopen hP using h'
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover
    (fun i => {w : ZariskiRiemann k K | w.toValuationSubring ∈ 𝒩 i}) hopen
    (fun ω hω => Set.mem_iUnion.mpr ⟨⟨ω, hω⟩, hmem _⟩)
  refine (patchingOn_biUnion t 𝒩 fun i _ => hP i).mono ?_
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨i, hi, hωi⟩ := Set.mem_iUnion₂.mp (ht hω)
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hωi⟩

end Local

/-! ### U5: generization and the trivial valuation -/

section Generization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **A valuation with a regular center contains `k`** (a direct consequence of the definition of a regular center). The chart `B` with `B ⊆ V` is a `k`-subalgebra, so it contains the image of `k`. -/
theorem algebraMap_mem_of_hasRegularCenterOn {V : ValuationSubring K}
    {M : Set (Subalgebra k K)} (h : HasRegularCenterOn V M) (c : k) : algebraMap k K c ∈ V := by
  obtain ⟨B, -, hB, -⟩ := h
  exact hB ⟨algebraMap k K c, B.algebraMap_mem c⟩

/-- **The members of the open set of `LU^reg_loc(ω)` have `LU^reg_loc`** (Proposition 1.4 of the note, part 1). Each member `V` of the set `𝒩` for `ω` has `LU^reg_loc(V)` with the same `M₁` and `𝒩`. -/
theorem exists_isOpen_of_regularPreservingLULocal {ω : ValuationSubring K}
    (h : RegularPreservingLULocal k K ω) :
    ∃ 𝒩 : Set (ValuationSubring K), ω ∈ 𝒩 ∧
      IsOpen {w : ZariskiRiemann k K | w.toValuationSubring ∈ 𝒩} ∧
      ∀ V ∈ 𝒩, RegularPreservingLULocal k K V := by
  obtain ⟨M₁, h₁, h₁p, -, 𝒩, hω, hreg, hopen, hpatch⟩ := h
  exact ⟨𝒩, hω, hopen, fun V hV => ⟨M₁, h₁, h₁p, hreg V hV, 𝒩, hV, hreg, hopen, hpatch⟩⟩

/-- **The good set is open** (Proposition 1.4 of the note, part 1). The set of the points of `ZR(K/k)` with `LU^reg_loc` is open. -/
theorem isOpen_setOf_regularPreservingLULocal :
    IsOpen {w : ZariskiRiemann k K | RegularPreservingLULocal k K w.toValuationSubring} := by
  rw [isOpen_iff_forall_mem_open]
  intro w hw
  obtain ⟨𝒩, hω, hopen, hgood⟩ := exists_isOpen_of_regularPreservingLULocal hw
  exact ⟨_, fun x hx => hgood _ hx, hopen, hω⟩

/-- **The good set is stable under generization** (Proposition 3.2 of the note). If `ω` has `LU^reg_loc` and `ω ⊆ V`, then `V` has `LU^reg_loc`, with the same `M₁` and `𝒩`. The point `ω` is in the open set of `𝒩`, so `V` is in it. -/
theorem regularPreservingLULocal_of_le {ω V : ValuationSubring K}
    (h : RegularPreservingLULocal k K ω) (hle : ω ≤ V) : RegularPreservingLULocal k K V := by
  have hk : ∀ c : k, algebraMap k K c ∈ ω := by
    obtain ⟨_, _, _, hω₁, _⟩ := h
    exact algebraMap_mem_of_hasRegularCenterOn hω₁
  obtain ⟨𝒩, hω, hopen, hgood⟩ := exists_isOpen_of_regularPreservingLULocal h
  have hV := ZariskiRiemann.mem_of_isOpen_of_le hopen
    (W := ZariskiRiemann.mk ω hk) (V := ZariskiRiemann.mk V fun c => hle (hk c)) hω hle
  exact hgood V hV

/-- **`LU^reg_loc` for one valuation gives `LU^reg_loc(ω_0)`** (Corollary 3.4 of the note, first half). The trivial valuation `ω_0 = K` contains each valuation. -/
theorem regularPreservingLULocal_top {ω : ValuationSubring K}
    (h : RegularPreservingLULocal k K ω) : RegularPreservingLULocal k K ⊤ :=
  regularPreservingLULocal_of_le h le_top

end Generization

/-! ### U6 and U7: closed points and `Res^w` -/

section ClosedPoints

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **It is sufficient to know `LU^reg_loc` at the closed points** (Corollary 4.2 of the note, part 1). If each closed point of `ZR(K/k)` has `LU^reg_loc`, then `P(ZR(K/k))` holds. Each point contains a closed point, so it has `LU^reg_loc` (`regularPreservingLULocal_of_le`), and the space is compact. -/
theorem patchingOn_range_of_closedPoints
    (h : ∀ x : ZariskiRiemann k K, IsClosed ({x} : Set _) →
      RegularPreservingLULocal k K x.toValuationSubring) :
    PatchingOn k (Set.range (fun w : ZariskiRiemann k K => w.toValuationSubring)) := by
  rw [← Set.image_univ]
  refine patchingOn_image_of_isCompact isCompact_univ fun V _ => ?_
  obtain ⟨W, hWc, hWV⟩ := ZariskiRiemann.exists_isClosed_singleton_le V
  exact regularPreservingLULocal_of_le (h W hWc) hWV

/-- **`Res^w(K)` is `P(ZR(K/k))`** (Proposition 1.4 of the note, part 5, valuation side). For the forward direction, the preservation clause is automatic: each valuation with a regular center on `M` contains `k` (`algebraMap_mem_of_hasRegularCenterOn`), so it has a regular center on `W`. -/
theorem weakResolution_iff_patchingOn :
    WeakResolution k K ↔
      PatchingOn k (Set.range (fun w : ZariskiRiemann k K => w.toValuationSubring)) := by
  constructor
  · intro h M hM
    obtain ⟨W, hW, hd, hr⟩ := h M hM
    refine ⟨W, hW, hd, fun U hU => hr U (algebraMap_mem_of_hasRegularCenterOn hU), ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hr _ w.algebraMap_mem
  · intro h M hM
    obtain ⟨W, hW, hd, -, hr⟩ := h M hM
    exact ⟨W, hW, hd, fun V hV => hr V ⟨ZariskiRiemann.mk V hV, rfl⟩⟩

/-- **The good set is everything if it contains the closed points** (Corollary 4.2 of the note, part 1, with U7). If each closed point of `ZR(K/k)` has `LU^reg_loc`, then `Res^w(K)` holds. -/
theorem weakResolution_of_closedPoints
    (h : ∀ x : ZariskiRiemann k K, IsClosed ({x} : Set _) →
      RegularPreservingLULocal k K x.toValuationSubring) : WeakResolution k K :=
  weakResolution_iff_patchingOn.mpr (patchingOn_range_of_closedPoints h)

end ClosedPoints

/-! ### The rational case: a named statement -/

/-- **The rational case of the Uniformity Lemma, (1) gives (4)** (Theorem 3.5 of the note, handbook Theorem 12.19.22, the theorem on `k(x_1, ..., x_4)` in Section 12.19 of Volume 9 of the handbook, after Remark 12.19.18). Let `k` be infinite and let `K = k(x_1, ..., x_4)`. If one valuation of `K/k` has `LU^reg_loc`, then `Res^w(K)` holds. This is proved on paper in the handbook, and the referee report on the note checks the proof. It is not an open conjecture. The proof uses the action of the automorphisms of `K/k` on `ZR(K/k)`, which is not in the library, so it is a definition of a proposition here, and the library does not prove it. -/
def RationalUniformityDichotomy (k : Type u) [Field k] : Prop :=
  Infinite k →
    (∃ ω : ValuationSubring (FractionRing (MvPolynomial (Fin 4) k)),
      RegularPreservingLULocal k (FractionRing (MvPolynomial (Fin 4) k)) ω) →
    WeakResolution k (FractionRing (MvPolynomial (Fin 4) k))

end T8Uniformity

end Singularity
