/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Singularity.Monomialization.PBasis.DifferentialsSeparable
import Singularity.Monomialization.PBasis.MacLaneInfinite
import Singularity.Monomialization.PBasis.RelativeFrobenius

/-!
# `p`-bases of any cardinality and differentials

This file proves Theorem 3.3.4 of Volume 10 of the handbook for `p`-bases that need not be finite. Let `K` be a field of characteristic `p` and `B` a `p`-basis of `K` in the sense of Definition 3.2.1, finite or not (`Singularity.IsPBasisSet`). The absolute differentials are `Ω_K = Ω[K⁄ℤ]` and the absolute derivations into a `K`-vector space `M` are `Derivation ℤ K M`. For a finite `p`-basis the same results are in `Singularity.Monomialization.PBasis.Differentials` and `Singularity.Monomialization.PBasis.DifferentialsSeparable`.

## Main results

* `Singularity.IsPBasisSet.exists_derivation`: for every family `(c_b)_{b ∈ B}` in `K` there is a derivation `D : K → K` with `D b = c_b` (part (a), existence).
* `Singularity.IsPBasisSet.kaehlerBasis`: the differentials `db`, `b ∈ B`, are a basis of `Ω_K`, so `Ω_K = ⊕_{b ∈ B} K db` (part (a)).
* `Singularity.IsPBasisSet.derivationEquiv`: `D ↦ (D b)_b` is an isomorphism `Der(K, M) ≅ M^B` (part (a)).
* `Singularity.IsPBasisSet.existsUnique_derivation`: for every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b` (part (a)).
* `Singularity.IsPBasisSet.rank_kaehlerDifferential` and `Singularity.pDegree_eq_toENat_rank_kaehlerDifferential`: `dim_K Ω_K = |B|`, and `pdeg K = dim_K Ω_K` in `ℕ∞` (part (a)).
* `Singularity.isPIndependentSet_iff_linearIndependent_kaehlerD`: a subset `S ⊆ K` is `p`-independent if and only if the `ds`, `s ∈ S`, are linearly independent in `Ω_K` (part (b)).
* `Singularity.isPBasisSet_iff_kaehlerD`: `S` is a `p`-basis if and only if the `ds`, `s ∈ S`, are a basis of `Ω_K` (part (b)).
* `Singularity.isTranscendentalSeparable_iff_injective_mapBaseChange`: for any extension `K / k` of fields of characteristic `p`, the natural map `K ⊗_k Ω_k → Ω_K` is injective if and only if `K / k` is separable (part (c), first claim). The second claim of part (c) is `Singularity.kaehlerDifferentialQuotientEquiv`.

## The proof

Uniqueness in part (a) holds because `K = K^p(B)` and the differential of an element of `K^p(B)` lies in the span of the `db` (`Singularity.kaehlerD_mem_span_of_mem_adjoin`). For existence the book writes down `D` with the expansion `f = ∑_α f_α^p b^α`. Here a derivation `D : K → K` with `D b = c_b` is the second component of a ring map `K → K[ε] = K ⊕ K ε`, `ε^2 = 0`, that lifts the identity of `K` and sends `b` to `b + c_b ε`. Such a lift exists by Lemma 3.2.11 for a `p`-basis of any cardinality (`Singularity.IsPBasisSet.existsUnique_lift`), since `ε^p = 0`. These derivations show that the `db` are linearly independent, and they span `Ω_K` by uniqueness, so they are a basis. Part (b) follows as in the book: a `p`-independent set extends to a `p`-basis (Theorem 3.2.3(a)), and if `s ∈ K^p(S ∖ {s})` then `ds` lies in the span of the other `ds'`. For part (c), the `1 ⊗ db`, `b` in a `p`-basis `B` of `k`, are a basis of `K ⊗_k Ω_k`, so the map is injective if and only if the `db` are independent in `Ω_K`, that is, by part (b), if and only if the image of `B` is `p`-independent in `K`; by Mac Lane's criterion (Theorem 3.2.7, `Singularity.macLane_tfae_set`) this is separability.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Module Singularity.Algebra Cardinal

namespace Singularity

section Field

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p] {B : Set K}

/-- **Derivations with prescribed values on a `p`-basis exist** (Theorem 3.3.4(a) of Volume 10 of the handbook, existence, with `M = K`). Let `B` be a `p`-basis of `K` of any cardinality. For every family `(c_b)_{b ∈ B}` in `K` there is a derivation `D : K → K` with `D b = c_b`. Lemma 3.2.11 (`IsPBasisSet.existsUnique_lift`) applied to the projection `K[ε] → K` of the dual numbers, whose kernel `K ε` has `(a ε)^p = 0`, gives a ring map `φ : K → K[ε]` lifting the identity with `φ b = b + c_b ε`; its `ε`-component is `D`. -/
theorem IsPBasisSet.exists_derivation (hB : IsPBasisSet (⊥ : Subfield K) p B) (c : B → K) :
    ∃ D : Derivation ℤ K K, ∀ b : B, D b = c b := by
  have hp2 : 2 ≤ p := hp.out.two_le
  let π : TrivSqZeroExt K K →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom
  have : CharP (TrivSqZeroExt K K) p :=
    charP_of_injective_ringHom (f := TrivSqZeroExt.inlHom K K) TrivSqZeroExt.inl_injective p
  have hker : ∀ a ∈ RingHom.ker π, a ^ p = 0 := by
    intro a ha
    have ha' : a.fst = 0 := ha
    have hsq : a ^ 2 = 0 := by
      rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq a, ha', TrivSqZeroExt.inl_zero, zero_add, sq,
        TrivSqZeroExt.inr_mul_inr]
    rw [← Nat.add_sub_cancel' hp2, pow_add, hsq, zero_mul]
  obtain ⟨φ, ⟨hφ, hφb⟩, -⟩ :=
    hB.existsUnique_lift π (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩) hker
    (RingHom.id K) (fun b => TrivSqZeroExt.inl (b : K) + TrivSqZeroExt.inr (c b)) fun b => by
      simp [π]
  have hfst : ∀ x, (φ x).fst = x := fun x => RingHom.congr_fun hφ x
  let D₀ : K →+ K :=
    { toFun := fun x => (φ x).snd
      map_zero' := by simp
      map_add' := fun x y => by simp }
  refine ⟨Derivation.mk' D₀.toIntLinearMap fun x y => ?_, fun b => ?_⟩
  · change (φ (x * y)).snd = x • (φ y).snd + y • (φ x).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, smul_eq_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, mul_comm (φ x).snd]
  · change (φ b).snd = c b
    simp [hφb]

/-- The differentials `db`, `b ∈ B`, of a `p`-basis `B` of any cardinality are linearly independent in `Ω_K` (Theorem 3.3.4(a) of Volume 10 of the handbook). If `∑ g_b db = 0`, the derivation `D` with `D b' = δ_{b b'}` of `IsPBasisSet.exists_derivation` gives `g_b = 0`. -/
theorem IsPBasisSet.linearIndependent_kaehlerD (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    LinearIndependent K fun b : B => KaehlerDifferential.D ℤ K (b : K) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨D, hD⟩ := hB.exists_derivation fun b => if b = i then 1 else 0
  have h := congrArg D.liftKaehlerDifferential hg
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero, hD,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi] at h
  exact h

/-- The differentials `db`, `b ∈ B`, of a `p`-basis `B` of any cardinality span `Ω_K` (Theorem 3.3.4(a) of Volume 10 of the handbook). Since `K = K^p(B)`, every `dx` lies in the span of the `db` (`kaehlerD_mem_span_of_mem_adjoin`). -/
theorem IsPBasisSet.span_kaehlerD (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    ⊤ ≤ Submodule.span K (Set.range fun b : B => KaehlerDifferential.D ℤ K (b : K)) := by
  rw [← KaehlerDifferential.span_range_derivation ℤ K, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [SetLike.mem_coe, ← Set.image_eq_range]
  exact kaehlerD_mem_span_of_mem_adjoin (by rw [hB.2]; exact IntermediateField.mem_top)

/-- **The basis of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook) for a `p`-basis `B` of any cardinality: the differentials `db`, `b ∈ B`, are a basis of the absolute differentials `Ω_K = Ω[K⁄ℤ]`, so `Ω_K = ⊕_{b ∈ B} K db`. For a finite `p`-basis this is `Singularity.IsPBasis.kaehlerBasis`. -/
noncomputable def IsPBasisSet.kaehlerBasis (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    Basis B K Ω[K⁄ℤ] :=
  Basis.mk hB.linearIndependent_kaehlerD hB.span_kaehlerD

/-- The basis vectors of `IsPBasisSet.kaehlerBasis` are the differentials `db` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasisSet.kaehlerBasis_apply (hB : IsPBasisSet (⊥ : Subfield K) p B) (b : B) :
    hB.kaehlerBasis b = KaehlerDifferential.D ℤ K b :=
  Basis.mk_apply _ _ b

/-- **Derivations and families** (Theorem 3.3.4(a) of Volume 10 of the handbook) for a `p`-basis `B` of any cardinality. For a `K`-vector space `M`, `D ↦ (D b)_{b ∈ B}` is an isomorphism `Der(K, M) ≅ M^B`: the composite of `Der(K, M) ≅ Hom_K(Ω_K, M)` with the isomorphism `Hom_K(Ω_K, M) ≅ M^B` of the basis `db`. For a finite `p`-basis this is `Singularity.IsPBasis.derivationEquiv`. -/
noncomputable def IsPBasisSet.derivationEquiv (hB : IsPBasisSet (⊥ : Subfield K) p B)
    (M : Type*) [AddCommGroup M] [Module K M] : Derivation ℤ K M ≃ₗ[K] (B → M) :=
  (KaehlerDifferential.linearMapEquivDerivation ℤ K).symm ≪≫ₗ
    (hB.kaehlerBasis.constr K).symm

/-- The isomorphism `Der(K, M) ≅ M^B` sends `D` to `(D b)_b` (Theorem 3.3.4(a) of Volume 10 of the handbook). -/
theorem IsPBasisSet.derivationEquiv_apply (hB : IsPBasisSet (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (D : Derivation ℤ K M) (b : B) :
    hB.derivationEquiv M D b = D b := by
  change D.liftKaehlerDifferential (hB.kaehlerBasis b) = D b
  rw [IsPBasisSet.kaehlerBasis_apply, D.liftKaehlerDifferential_comp_D]

/-- **Derivations are free on a `p`-basis** (Theorem 3.3.4(a) of Volume 10 of the handbook) for a `p`-basis `B` of any cardinality. For a `K`-vector space `M` and every family `(c_b)_{b ∈ B}` in `M` there is a unique derivation `D : K → M` with `D b = c_b` for all `b ∈ B`. -/
theorem IsPBasisSet.existsUnique_derivation (hB : IsPBasisSet (⊥ : Subfield K) p B) {M : Type*}
    [AddCommGroup M] [Module K M] (c : B → M) :
    ∃! D : Derivation ℤ K M, ∀ b : B, D b = c b := by
  refine ⟨(hB.derivationEquiv M).symm c, fun b => ?_, fun D hD => ?_⟩
  · rw [← hB.derivationEquiv_apply, LinearEquiv.apply_symm_apply]
  · apply (hB.derivationEquiv M).injective
    rw [LinearEquiv.apply_symm_apply]
    funext b
    rw [hB.derivationEquiv_apply, hD]

/-- **The dimension of `Ω_K`** (Theorem 3.3.4(a) of Volume 10 of the handbook) for a `p`-basis `B` of any cardinality: `dim_K Ω_K = |B|`. -/
theorem IsPBasisSet.rank_kaehlerDifferential (hB : IsPBasisSet (⊥ : Subfield K) p B) :
    Module.rank K Ω[K⁄ℤ] = #B :=
  hB.kaehlerBasis.mk_eq_rank''.symm

variable (K p) in
/-- **`dim_K Ω_K = pdeg K`** (Theorem 3.3.4(a) of Volume 10 of the handbook) for every field `K` of characteristic `p`, with the dimension read in `ℕ∞`; both sides are `⊤` exactly when `K` has no finite `p`-basis. -/
theorem pDegree_eq_toENat_rank_kaehlerDifferential :
    pDegree K p = Cardinal.toENat (Module.rank K Ω[K⁄ℤ]) := by
  obtain ⟨B, hB⟩ := exists_isPBasisSet (⊥ : Subfield K) K p
  rw [hB.pDegree_eq, hB.rank_kaehlerDifferential]

/-- **Independent differentials give `p`-independence** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim, one direction) for any subset `S ⊆ K`. If the `ds`, `s ∈ S`, are linearly independent in `Ω_K`, then `S` is `p`-independent. Otherwise some `s ∈ S` lies in `K^p(S ∖ {s})` (`isPIndependentSet_iff`), and `ds` lies in the span of the other `ds'`. -/
theorem isPIndependentSet_of_linearIndependent_kaehlerD {S : Set K}
    (h : LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K)) :
    IsPIndependentSet (⊥ : Subfield K) p S := by
  rw [isPIndependentSet_iff]
  intro s hs hmem
  have himg : (fun t : S => KaehlerDifferential.D ℤ K (t : K)) '' {t | t ≠ ⟨s, hs⟩} =
      KaehlerDifferential.D ℤ K '' (S \ {s}) := by
    ext ω
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2, fun h => ht (Subtype.ext h)⟩, rfl⟩
    · rintro ⟨x, ⟨hxS, hxs⟩, rfl⟩
      exact ⟨⟨x, hxS⟩, fun h => hxs (congrArg Subtype.val h), rfl⟩
  exact h.notMem_span_image (x := ⟨s, hs⟩) (s := {t | t ≠ ⟨s, hs⟩}) (fun h => h rfl)
    (himg ▸ kaehlerD_mem_span_of_mem_adjoin hmem)

/-- **`p`-independence gives independent differentials** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim, other direction) for any subset `S ⊆ K`. A `p`-independent `S` extends to a `p`-basis `B'` (Theorem 3.2.3(a)), and the `db`, `b ∈ B'`, are a basis of `Ω_K` by part (a). -/
theorem IsPIndependentSet.linearIndependent_kaehlerD {S : Set K}
    (hS : IsPIndependentSet (⊥ : Subfield K) p S) :
    LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K) := by
  obtain ⟨B', hSB', hB'⟩ := hS.exists_isPBasisSet_superset
  exact hB'.linearIndependent_kaehlerD.comp (fun s : S => (⟨s, hSB' s.2⟩ : B')) fun a b hab =>
    Subtype.ext (by simpa using congrArg Subtype.val hab)

/-- **`p`-independence and differentials** (Theorem 3.3.4(b) of Volume 10 of the handbook, first claim) for any subset `S` of any field `K` of characteristic `p`: `S` is `p`-independent if and only if the differentials `ds`, `s ∈ S`, are linearly independent in `Ω_K`. For finite `S` and a finite `p`-basis this is `Singularity.isPIndependent_iff_linearIndependent_kaehlerD`. -/
theorem isPIndependentSet_iff_linearIndependent_kaehlerD (S : Set K) :
    IsPIndependentSet (⊥ : Subfield K) p S ↔
      LinearIndependent K fun s : S => KaehlerDifferential.D ℤ K (s : K) :=
  ⟨IsPIndependentSet.linearIndependent_kaehlerD,
    isPIndependentSet_of_linearIndependent_kaehlerD⟩

/-- **`p`-bases and bases of `Ω_K`** (Theorem 3.3.4(b) of Volume 10 of the handbook, second claim) for any subset `S` of any field `K` of characteristic `p`: `S` is a `p`-basis if and only if the differentials `ds`, `s ∈ S`, are a basis of `Ω_K`, that is, linearly independent and spanning. For the converse, `S` is `p`-independent by the first claim and extends to a `p`-basis `B' ⊇ S`; an element `b ∈ B' ∖ S` would have `db` in the span of the `ds`, against part (a) for `B'`. So `S = B'`. -/
theorem isPBasisSet_iff_kaehlerD (S : Set K) :
    IsPBasisSet (⊥ : Subfield K) p S ↔
      LinearIndependent K (fun s : S => KaehlerDifferential.D ℤ K (s : K)) ∧
        ⊤ ≤ Submodule.span K (Set.range fun s : S => KaehlerDifferential.D ℤ K (s : K)) := by
  refine ⟨fun hS => ⟨hS.linearIndependent_kaehlerD, hS.span_kaehlerD⟩,
    fun ⟨hli, hsp⟩ => ?_⟩
  obtain ⟨B', hSB', hB'⟩ :=
    (isPIndependentSet_of_linearIndependent_kaehlerD (p := p) hli).exists_isPBasisSet_superset
  suffices h : B' ⊆ S from (Set.Subset.antisymm hSB' h) ▸ hB'
  intro b hb
  by_contra hbS
  have himg : (fun t : B' => KaehlerDifferential.D ℤ K (t : K)) '' {t | (t : K) ∈ S} =
      Set.range fun s : S => KaehlerDifferential.D ℤ K (s : K) := by
    ext ω
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨⟨s, hSB' s.2⟩, s.2, rfl⟩
  exact hB'.linearIndependent_kaehlerD.notMem_span_image (x := ⟨b, hb⟩)
    (s := {t | (t : K) ∈ S}) hbS (himg ▸ hsp Submodule.mem_top)

end Field

section Extension

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **Theorem 3.3.4(c)** of Volume 10 of the handbook, first claim, for any extension `K / k` of fields of characteristic `p`, with no finiteness hypothesis: the natural map `K ⊗_k Ω_k → Ω_K` of absolute differentials is injective if and only if `K / k` is separable (Definition 3.2.2). Let `B` be a `p`-basis of `k` (Theorem 3.2.3(a)). The `1 ⊗ db`, `b ∈ B`, are a basis of `K ⊗_k Ω_k` and go to the `db` in `Ω_K`, so the map is injective if and only if these are linearly independent, that is, by part (b), if and only if the image of `B` is `p`-independent in `K`. By Mac Lane's criterion (Theorem 3.2.7) this is separability. For a finite `p`-basis of `k` and F-finite `K` this is `Singularity.injective_mapBaseChange_iff_isTranscendentalSeparable`. -/
theorem isTranscendentalSeparable_iff_injective_mapBaseChange (p : ℕ) [Fact p.Prime] [CharP k p]
    [CharP K p] :
    Algebra.IsTranscendentalSeparable k K ↔
      Function.Injective (KaehlerDifferential.mapBaseChange ℤ k K) := by
  obtain ⟨B, hB⟩ := exists_isPBasisSet (⊥ : Subfield k) k p
  set f := KaehlerDifferential.mapBaseChange ℤ k K
  set b := hB.kaehlerBasis.baseChange K
  let e : B ≃ algebraMap k K '' B := Equiv.Set.image _ B (algebraMap k K).injective
  have hfb :
      (fun s : algebraMap k K '' B => KaehlerDifferential.D ℤ K (s : K)) ∘ e = f ∘ b := by
    funext s
    change KaehlerDifferential.D ℤ K (algebraMap k K s) = f (b s)
    simp only [b, f, Basis.baseChange_apply, KaehlerDifferential.mapBaseChange_tmul, one_smul,
      IsPBasisSet.kaehlerBasis_apply, KaehlerDifferential.map_D]
  have hinj : Function.Injective f ↔ LinearIndependent K (f ∘ b) := by
    refine ⟨fun h => b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr h), fun hli => ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h0 : Finsupp.linearCombination K (f ∘ b) (b.repr x) = 0 := by
      rw [← Finsupp.apply_linearCombination, b.linearCombination_repr]
      exact LinearMap.mem_ker.mp hx
    exact b.repr.map_eq_zero_iff.mp (linearIndependent_iff.mp hli _ h0)
  rw [hinj, ← hfb, linearIndependent_equiv, ← isPIndependentSet_iff_linearIndependent_kaehlerD]
  have h13 := (macLane_tfae_set (k := k) (K := K) (p := p)).out 1 3
  have h23 := (macLane_tfae_set (k := k) (K := K) (p := p)).out 2 3
  rw [h13]
  exact ⟨fun h => h B hB, fun h => h23.mp ⟨B, hB, h⟩⟩

end Extension

end Singularity
