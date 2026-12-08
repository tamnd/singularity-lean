/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Degree
import Mathlib.FieldTheory.FinTrdeg

/-!
# The count of the `p`-degree

This file proves Theorem 3.2.4(a) and (c) of Volume 10 of the handbook.

(a) Let `x_1, ..., x_d` be algebraically independent over `k`, and let `K` be separable algebraic over `k(x_1, ..., x_d)`. If `B` is a finite `p`-basis of `k`, then `B ∪ {x_1, ..., x_d}` is a `p`-basis of `K`, so `pdeg K = d + pdeg k`. The book states this for `K = k(x_1, ..., x_d)`.

(c) If `k` is F-finite and `L / k` is finitely generated, then `pdeg L = trdeg_k L + pdeg k`.

The proof of (a) has three steps. The set `{x_i}` is a `p`-basis of `K` over `k` (Volume 1, Proposition 6.2.5, `Singularity.Algebra.isPBasis_of_algebraicIndependent`). The set `B` stays `p`-independent in `K`, since `k(x) / k` is purely transcendental and `K / k(x)` is separable algebraic (`Singularity.Algebra.MacLaneCriterion.preservesPIndep_adjoin` and the criterion of Mac Lane). Then the tower `K^p ⊆ K^p(B) = k K^p ⊆ K` gives `[K : K^p] = p^{|B|} p^d`, and `B ∪ {x_i}` generates `K` over `K^p` (`Singularity.isPBasis_union`). Part (c) follows from (a) and Theorem 3.2.4(b), since `L` is finite over `k(x)` for a transcendence basis `x`.

## Main results

* `Singularity.isPBasis_of_isPIndependent_of_adjoin_eq_top`: a finite `p`-independent set that generates `K` over `k K^p` is a `p`-basis.
* `Singularity.isPBasis_union`: a finite `p`-basis of `k` that stays `p`-independent in `K`, together with a finite `p`-basis of `K` over `k`, is a `p`-basis of `K`.
* `Singularity.isPBasis_union_of_algebraicIndependent`, `Singularity.pDegree_eq_card_add`, `Singularity.pDegree_adjoin_eq_card_add`: Theorem 3.2.4(a).
* `Singularity.pDegree_eq_card_add_of_isTranscendenceBasis`: Theorem 3.2.4(c), with a transcendence basis indexed by a finite type.
* `Singularity.pDegree_eq_trdeg_add`: Theorem 3.2.4(c), `pdeg L = trdeg_k L + pdeg k` for `L / k` essentially of finite type.
* `Singularity.isFFiniteField_of_essFiniteType`: Theorem 3.2.4(c), a finitely generated extension of an F-finite field is F-finite.
* `Singularity.finrank_frobenius_fieldRange_eq_pow`: `[K : K^p] = p ^ pdeg K` for an F-finite field `K` (Theorem 3.2.3(c)).
* `Singularity.pDegree_eq_of_isAbsolutePBasis`: a finite family that is an absolute `p`-basis has `pdeg K` members.
* `Singularity.finrank_frobenius_fieldRange_eq_pow_trdeg_add`, `Singularity.finrank_frobenius_fieldRange_eq_pow_add`: the rank count of Theorem 3.2.4(c), `[K : K^p] = p ^ (d + s)` for `d = trdeg_k K` and `s = pdeg k`.
* `Singularity.isPIndependent_of_map`: a finite set whose image under a field map is `p`-independent is `p`-independent.
* `Singularity.card_le_of_isPIndependent_of_isAlgebraic`, `Singularity.pDegree_le_of_isAlgebraic`: Theorem 3.2.4(e), `pdeg L ≤ pdeg M` for `L / M` algebraic and `M` F-finite.
* `Singularity.pDegree_le_trdeg_add`: `pdeg L ≤ trdeg_k L + pdeg k` when `trdeg_k L` is finite, without finite generation.

## What is not here

Part (d) of Theorem 3.2.4 is in `Singularity.Monomialization.PBasis.LocalDegree`, since it uses the dimension formula of `Singularity.Algebra.T6DimensionFormula`.
-/

open Module Singularity.Algebra Singularity.Algebra.MacLaneCriterion

namespace Singularity

variable {p : ℕ}

section Union

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A finite `p`-independent set `S` with `K = L(S)` for `L = k K^p` is a `p`-basis of `K` over `k`. -/
theorem isPBasis_of_isPIndependent_of_adjoin_eq_top [Fact p.Prime] {S : Finset K}
    (hS : IsPIndependent k p S)
    (htop : IntermediateField.adjoin (pSubring (K := K) k p) (S : Set K) = ⊤) : IsPBasis k p S := by
  refine ⟨hS, ?_⟩
  rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring, htop]
  intro x _
  trivial

/-- Let `B` be a finite `p`-basis of `k` whose image stays `p`-independent in `K`, and let `T` be a finite `p`-basis of `K` over `k`. Then the image of `B` and `T` are disjoint, and their union is a `p`-basis of `K`. -/
theorem isPBasis_union [hp : Fact p.Prime] [CharP k p] [CharP K p] [DecidableEq K] {B : Finset k}
    {T : Finset K} (hB : IsPBasis (⊥ : Subfield k) p B)
    (hBK : IsPIndependent (⊥ : Subfield K) p (B.image (algebraMap k K)))
    (hT : IsPBasis k p T) :
    IsPBasis (⊥ : Subfield K) p (B.image (algebraMap k K) ∪ T) ∧
      Disjoint (B.image (algebraMap k K)) T := by
  set Lp := pSubring (K := K) (⊥ : Subfield K) p
  set B' := B.image (algebraMap k K)
  set E := IntermediateField.adjoin Lp (B' : Set K)
  have hLpk : Lp ≤ pSubring (K := K) k p := by
    intro x hx
    obtain ⟨a, rfl⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := K)) x).mp hx
    exact pow_mem_pSubring a
  -- `E = k K^p`
  have hE : E.toSubalgebra.toSubring = pSubring (K := K) k p := by
    refine le_antisymm ?_ ?_
    · let A : Subalgebra Lp K :=
        { (pSubring (K := K) k p).toSubsemiring with algebraMap_mem' := fun c => hLpk c.2 }
      have hA : Algebra.adjoin Lp (B' : Set K) ≤ A := Algebra.adjoin_le fun x hx => by
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact Subring.subset_closure (Or.inl ⟨b, rfl⟩)
      intro x hx
      have hx' : x ∈ Algebra.adjoin Lp (B' : Set K) := by
        rw [← adjoin_toSubalgebra_pSubring]
        exact hx
      exact hA hx'
    · refine (Subring.closure_le (t := E.toSubalgebra.toSubring)).mpr ?_
      rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
      · have hc := hB.2 (Submodule.mem_top (x := c))
        induction hc using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨α, rfl⟩ := hy
          rw [pMonomial, map_prod]
          refine prod_mem fun b _ => ?_
          rw [map_pow]
          exact pow_mem (IntermediateField.subset_adjoin _ _
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ b.2))) _
        | zero => rw [map_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | smul c y _ hy =>
          rw [Subring.smul_def, smul_eq_mul, map_mul]
          refine mul_mem ?_ hy
          obtain ⟨a, ha⟩ := (SetLike.ext_iff.mp (pSubring_bot p (K := k)) (c : k)).mp c.2
          rw [← ha, frobenius_def, map_pow]
          exact E.algebraMap_mem ⟨_, pow_mem_pSubring _⟩
      · exact E.algebraMap_mem ⟨a ^ p, pow_mem_pSubring a⟩
  have hTE : finrank E K = p ^ T.card :=
    (finrank_subring_congr hE).trans (finrank_pSubring_eq hT)
  have hLE : finrank Lp E = p ^ B'.card := (isPIndependent_iff_finrank _).mp hBK
  have hLK : finrank Lp K = p ^ (B'.card + T.card) := by
    rw [pow_add, ← hLE, ← hTE, Module.finrank_mul_finrank]
  -- `B' ∪ T` generates `K` over `K^p`
  set S := B' ∪ T
  have hES : E ≤ IntermediateField.adjoin Lp (S : Set K) :=
    IntermediateField.adjoin.mono _ _ _ (by simp [S])
  have htop : IntermediateField.adjoin Lp (S : Set K) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rintro x -
    have hx := hT.2 (Submodule.mem_top (x := x))
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      refine prod_mem fun b _ => pow_mem (IntermediateField.subset_adjoin _ _ ?_) _
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ b.2)
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      rw [Subring.smul_def, smul_eq_mul]
      refine mul_mem (hES ?_) hy
      have hc : (c : K) ∈ E.toSubalgebra.toSubring := by rw [hE]; exact c.2
      exact hc
  have hle := finrank_adjoin_le (k := (⊥ : Subfield K)) (p := p) S
  rw [htop, IntermediateField.finrank_top', hLK] at hle
  have hcard : S.card ≤ B'.card + T.card := Finset.card_union_le _ _
  have hcard' : S.card = B'.card + T.card :=
    le_antisymm hcard ((Nat.pow_le_pow_iff_right hp.out.two_le).mp hle)
  refine ⟨isPBasis_of_isPIndependent_of_adjoin_eq_top ((isPIndependent_iff_finrank _).mpr ?_) htop, ?_⟩
  · rw [htop, IntermediateField.finrank_top', hLK, hcard']
  · rw [← Finset.card_union_eq_card_add_card]
    exact hcard'

end Union

section Transcendental

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Theorem 3.2.4(a): let `t_1, ..., t_d` be algebraically independent over `k`, and let `K` be separable algebraic over `k(t_1, ..., t_d)`. For a finite `p`-basis `B` of `k`, the images of `B` and the `t_i` are disjoint, and their union is a `p`-basis of `K`. -/
theorem isPBasis_union_of_algebraicIndependent [Fact p.Prime] [CharP k p] [CharP K p]
    [DecidableEq K] {σ : Type*} [Fintype σ] {t : σ → K} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    IsPBasis (⊥ : Subfield K) p (B.image (algebraMap k K) ∪ Finset.univ.image t) ∧
      Disjoint (B.image (algebraMap k K)) (Finset.univ.image t) := by
  have hD : PreservesPIndep p k K :=
    PreservesPIndep.trans (E := IntermediateField.adjoin k (Set.range t))
      (preservesPIndep_adjoin ht.to_subtype_range)
      (preservesPIndep_iff_isTranscendentalSeparable.mpr inferInstance)
  exact isPBasis_union hB (IsPIndependent.image_of_preservesPIndep hD hB.1)
    (isPBasis_of_algebraicIndependent ht)

/-- Theorem 3.2.4(a): if `t_1, ..., t_d` are algebraically independent over the F-finite field `k` and `K` is separable algebraic over `k(t_1, ..., t_d)`, then `pdeg K = d + pdeg k`. -/
theorem pDegree_eq_card_add [Fact p.Prime] [CharP k p] [CharP K p] (hk : IsFFiniteField k p)
    {σ : Type*} [Fintype σ] {t : σ → K} (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K] :
    pDegree K p = Fintype.card σ + pDegree k p := by
  classical
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hk
  obtain ⟨hU, hdisj⟩ := isPBasis_union_of_algebraicIndependent ht hB
  rw [IsPBasis.pDegree_eq hU, IsPBasis.pDegree_eq hB, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (algebraMap k K).injective,
    Finset.card_image_of_injective _ ht.injective, Finset.card_univ]
  push_cast
  exact add_comm _ _

end Transcendental

section FinitelyGenerated

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- The field `k(t)` is generated over `k` by the elements `t_i` seen inside `k(t)`. -/
private theorem adjoin_range_restrict_eq_top {ι : Type*} (t : ι → L) :
    IntermediateField.adjoin k (Set.range fun i =>
      (⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ :
        IntermediateField.adjoin k (Set.range t))) = ⊤ := by
  set E := IntermediateField.adjoin k (Set.range t)
  apply IntermediateField.map_injective E.val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

/-- Theorem 3.2.4(a) for the field `k(t)` inside `L`: if `t_1, ..., t_d` are algebraically independent over the F-finite field `k`, then `pdeg k(t) = d + pdeg k`. -/
theorem pDegree_adjoin_eq_card_add [Fact p.Prime] [CharP k p] [CharP L p]
    (hk : IsFFiniteField k p) {ι : Type*} [Fintype ι] {t : ι → L} (ht : AlgebraicIndependent k t) :
    pDegree (IntermediateField.adjoin k (Set.range t)) p = Fintype.card ι + pDegree k p := by
  set E := IntermediateField.adjoin k (Set.range t)
  have : CharP E p := (Algebra.charP_iff E L p).mpr inferInstance
  set t' : ι → E := fun i => ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ht' : AlgebraicIndependent k t' := AlgebraicIndependent.of_comp E.val ht
  have htop : IntermediateField.adjoin k (Set.range t') = ⊤ := adjoin_range_restrict_eq_top t
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t')) E := ⟨fun x => by
    have hx : x ∈ IntermediateField.adjoin k (Set.range t') := htop ▸ IntermediateField.mem_top
    exact isSeparable_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t'))⟩
  exact pDegree_eq_card_add hk ht'

/-- Theorem 3.2.4(c): let `k` be F-finite and let `L / k` be finitely generated. For a transcendence basis `t` of `L / k` indexed by a finite type, `pdeg L = |t| + pdeg k`. So `pdeg L = trdeg_k L + pdeg k`. -/
theorem pDegree_eq_card_add_of_isTranscendenceBasis [Fact p.Prime] [CharP k p] [CharP L p]
    [Algebra.EssFiniteType k L] (hk : IsFFiniteField k p) {ι : Type*} [Fintype ι] {t : ι → L}
    (ht : IsTranscendenceBasis k t) :
    pDegree L p = Fintype.card ι + pDegree k p := by
  set E := IntermediateField.adjoin k (Set.range t)
  have : CharP E p := (Algebra.charP_iff E L p).mpr inferInstance
  have : Algebra.IsAlgebraic E L := ht.isAlgebraic_field
  have : Algebra.EssFiniteType E L := .of_comp k E L
  have : Module.Finite E L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  rw [pDegree_eq_of_finite (M := E)]
  exact pDegree_adjoin_eq_card_add hk ht.1

/-- A finitely generated extension `L` of an F-finite field `k` is F-finite (Theorem 3.2.4(c)): `pdeg L = |t| + pdeg k` is finite for a finite transcendence basis `t`. -/
theorem isFFiniteField_of_essFiniteType [Fact p.Prime] [CharP k p] [CharP L p]
    [Algebra.EssFiniteType k L] (hk : IsFFiniteField k p) : IsFFiniteField L p := by
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis k L
  rw [← pDegree_lt_top_iff, pDegree_eq_card_add_of_isTranscendenceBasis hk ht]
  exact WithTop.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.2 hk⟩

end FinitelyGenerated

section Trdeg

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

/-- Theorem 3.2.4(c) in the form with the transcendence degree: let `k` be F-finite and let `L / k` be essentially of finite type, for example a finitely generated field extension. Then `pdeg L = trdeg_k L + pdeg k`. -/
theorem pDegree_eq_trdeg_add [Fact p.Prime] [CharP k p] [CharP L p] [Algebra.EssFiniteType k L]
    (hk : IsFFiniteField k p) :
    pDegree L p = (Algebra.trdeg k L).toNat + pDegree k p := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k L
  rw [pDegree_eq_card_add_of_isTranscendenceBasis hk hs, ← hs.cardinalMk_eq_trdeg,
    Cardinal.mk_fintype, Cardinal.toNat_natCast]

end Trdeg

section Rank

variable {K : Type*} [Field K]

/-- `[K : K^p]` is the same over the subfield and over the subring of `p`-th powers. -/
theorem finrank_frobenius_fieldRange_eq [ExpChar K p] :
    finrank (frobenius K p).fieldRange K = finrank (frobenius K p).range K := by
  rw [finrank, finrank, rank_frobenius_range_eq]

/-- For an F-finite field `K`, `[K : K^p] = p ^ pdeg K` (Theorem 3.2.3(c)). -/
theorem finrank_frobenius_fieldRange_eq_pow [Fact p.Prime] [CharP K p] (hK : IsFFiniteField K p) :
    finrank (frobenius K p).fieldRange K = p ^ (pDegree K p).toNat := by
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hK
  rw [finrank_frobenius_fieldRange_eq, finrank_frobenius_range_eq hB, IsPBasis.pDegree_eq hB,
    ENat.toNat_natCast]

/-- A finite family `τ` that is an absolute `p`-basis of `K` (`IsAbsolutePBasis`, Definition 3.2.1) has `pdeg K` members: `pdeg K = |ι|` (Theorem 3.2.3(b) and (c) for finite bases). -/
theorem pDegree_eq_of_isAbsolutePBasis [hp : Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
    {τ : ι → K} (h : IsAbsolutePBasis p τ) : pDegree K p = Fintype.card ι := by
  classical
  let b := Basis.mk h.1 h.2.ge
  have hfin : finrank (frobenius K p).fieldRange K = p ^ Fintype.card ι := by
    rw [finrank_eq_card_basis b, Fintype.card_fun, Fintype.card_fin]
  have hK : IsFFiniteField K p := by
    have : Module.Finite (frobenius K p).fieldRange K := .of_basis b
    rw [isFFiniteField_iff_rank_lt]
    exact Module.rank_lt_aleph0 _ _
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hK
  rw [finrank_frobenius_fieldRange_eq, finrank_frobenius_range_eq hB] at hfin
  rw [IsPBasis.pDegree_eq hB, Nat.pow_right_injective hp.out.two_le hfin]

end Rank

section Count

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Theorem 3.2.4(c), the rank count: let `k` be F-finite and let `K / k` be essentially of finite type, for example the function field of an integral scheme of finite type over `k`. Then `[K : K^p] = p ^ (trdeg_k K + pdeg k)`. -/
theorem finrank_frobenius_fieldRange_eq_pow_trdeg_add [Fact p.Prime] [CharP k p] [CharP K p]
    [Algebra.EssFiniteType k K] (hk : IsFFiniteField k p) :
    finrank (frobenius K p).fieldRange K =
      p ^ ((Algebra.trdeg k K).toNat + (pDegree k p).toNat) := by
  have hK : IsFFiniteField K p := by
    rw [← pDegree_lt_top_iff, pDegree_eq_trdeg_add hk]
    exact ENat.add_lt_top.mpr ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.mpr hk⟩
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp (pDegree_lt_top_iff.mpr hk).ne
  rw [finrank_frobenius_fieldRange_eq_pow hK,
    pDegree_eq_trdeg_add hk, ← hs, ← Nat.cast_add]
  simp only [ENat.toNat_natCast]

/-- Theorem 3.2.4(c), the rank count with named degrees: if `k` is F-finite with `pdeg k = s` and `K / k` is essentially of finite type with `trdeg_k K = d`, then `[K : K^p] = p ^ (d + s)`. -/
theorem finrank_frobenius_fieldRange_eq_pow_add [Fact p.Prime] [CharP k p] [CharP K p]
    [Algebra.EssFiniteType k K] (hk : IsFFiniteField k p) {d s : ℕ}
    (hd : Algebra.trdeg k K = d) (hs : pDegree k p = s) :
    finrank (frobenius K p).fieldRange K = p ^ (d + s) := by
  rw [finrank_frobenius_fieldRange_eq_pow_trdeg_add hk, hd, hs, Cardinal.toNat_natCast,
    ENat.toNat_natCast]

end Count

section Algebraic

universe u

/-- The image of `K^p` under a ring map `f : K → L` lies in `L^p`. -/
theorem map_mem_pSubring_bot [Fact p.Prime] {K L : Type*} [Field K] [Field L] [CharP K p] [CharP L p]
    (f : K →+* L) {x : K} (hx : x ∈ pSubring (⊥ : Subfield K) p) :
    f x ∈ pSubring (⊥ : Subfield L) p := by
  rw [pSubring_bot] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact ⟨f y, by simp [frobenius_def, map_pow]⟩

/-- A finite set `S` of `K` whose image under a ring map `f : K → L` is `p`-independent in `L` is `p`-independent in `K`: a relation over `K^p` maps to a relation over `L^p` (Theorem 3.2.4(e), proof). -/
theorem isPIndependent_of_map [hp : Fact p.Prime] {K L : Type*} [Field K] [Field L] [CharP K p]
    [CharP L p] (f : K →+* L) {S : Finset K}
    (h : IsPIndependent (⊥ : Subfield L) p (S.map ⟨f, f.injective⟩)) :
    IsPIndependent (⊥ : Subfield K) p S := by
  classical
  set e : K ↪ L := ⟨f, f.injective⟩
  let ψ : S ≃ S.map e := Equiv.ofBijective (fun a => ⟨e a, Finset.mem_map_of_mem e a.2⟩)
    ⟨fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab)), fun y => by
      obtain ⟨a, ha, hay⟩ := Finset.mem_map.mp y.2
      exact ⟨⟨a, ha⟩, Subtype.ext hay⟩⟩
  have hcomp : (fun α : S → Fin p => f (pMonomial S α)) =
      pMonomial (S.map e) ∘ fun α => α ∘ ψ.symm := by
    funext α
    simp only [pMonomial, map_prod, map_pow, Function.comp_apply]
    exact Fintype.prod_equiv ψ (fun a => f a ^ (α a : ℕ)) (fun y => (y : L) ^ (α (ψ.symm y) : ℕ))
      fun a => by simp [e, ψ]
  have hinj : Function.Injective fun α : S → Fin p => α ∘ ψ.symm := fun α β hαβ => by
    funext a
    simpa using congrFun hαβ (ψ a)
  have h' : LinearIndependent (pSubring (K := L) (⊥ : Subfield L) p)
      (fun α : S → Fin p => f (pMonomial S α)) := by
    rw [hcomp]
    exact LinearIndependent.comp h _ hinj
  rw [IsPIndependent, linearIndependent_iff']
  rw [linearIndependent_iff'] at h'
  intro s g hg i hi
  have := h' s (fun j => ⟨f (g j), map_mem_pSubring_bot f (g j).2⟩) (by
    have := congrArg f hg
    simpa [map_sum, Subring.smul_def, map_mul] using this) i hi
  exact Subtype.ext ((map_eq_zero f).mp (congrArg Subtype.val this))

/-- Theorem 3.2.4(e) of Volume 10 of the handbook, the key step: if `L / M` is algebraic and `M` is F-finite, then every finite `p`-independent subset `S` of `L` has at most `pdeg M` elements. The field `M' = M(S)` is finite over `M`, so `pdeg M' = pdeg M` (part (b)), and `S` is `p`-independent in `M'`. -/
theorem card_le_of_isPIndependent_of_isAlgebraic [hp : Fact p.Prime] {M L : Type u} [Field M]
    [Field L] [Algebra M L] [Algebra.IsAlgebraic M L] [CharP M p] [CharP L p]
    (hM : IsFFiniteField M p) {S : Finset L} (hS : IsPIndependent (⊥ : Subfield L) p S) :
    S.card ≤ (pDegree M p).toNat := by
  classical
  set M' := IntermediateField.adjoin M (S : Set L)
  have : FiniteDimensional M M' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hM' : IsFFiniteField M' p := (isFFiniteField_iff_of_finite (M := M) (L := M')).mpr hM
  let S' : Finset M' := S.subtype (· ∈ M')
  have hmap : S'.map ⟨(M'.val : M' →+* L), (M'.val : M' →+* L).injective⟩ = S := by
    convert Finset.subtype_map_of_mem (p := (· ∈ M')) (s := S)
      (fun x hx => IntermediateField.subset_adjoin M _ hx)
    rfl
  have hS' : IsPIndependent (⊥ : Subfield M') p S' :=
    isPIndependent_of_map (M'.val : M' →+* L) (hmap ▸ hS)
  have hcard : S'.card = S.card := by rw [← hmap, Finset.card_map]
  have hle := IsPIndependent.pow_card_le hM' hS'
  rw [← finrank_frobenius_fieldRange_eq, finrank_frobenius_fieldRange_eq_pow hM',
    pDegree_eq_of_finite (M := M), hcard] at hle
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hle

/-- Theorem 3.2.4(e) of Volume 10 of the handbook: if `L / M` is algebraic and `M` is F-finite, then `pdeg L ≤ pdeg M`. -/
theorem pDegree_le_of_isAlgebraic [hp : Fact p.Prime] {M L : Type u} [Field M] [Field L]
    [Algebra M L] [Algebra.IsAlgebraic M L] [CharP M p] [CharP L p] (hM : IsFFiniteField M p) :
    pDegree L p ≤ pDegree M p := by
  classical
  have hs : pDegree M p = ((pDegree M p).toNat : ℕ∞) :=
    (ENat.natCast_toNat (pDegree_lt_top_iff.mpr hM).ne).symm
  by_cases hL : IsFFiniteField L p
  · obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp hL
    rw [IsPBasis.pDegree_eq hB, hs]
    exact Nat.cast_le.mpr (card_le_of_isPIndependent_of_isAlgebraic hM hB.1)
  · obtain ⟨S, hS, hcard⟩ := exists_isPIndependent_card hL ((pDegree M p).toNat + 1)
    have := card_le_of_isPIndependent_of_isAlgebraic hM hS
    omega

/-- Theorem 3.2.4(c) and (e) without finite generation: if `k` is F-finite and `trdeg_k L` is finite, then `pdeg L ≤ trdeg_k L + pdeg k`. The field `L` is algebraic over `k(t)` for a finite transcendence basis `t`, and `pdeg k(t) = |t| + pdeg k`. -/
theorem pDegree_le_trdeg_add [Fact p.Prime] {k L : Type u} [Field k] [Field L] [Algebra k L]
    [CharP k p] [CharP L p] (hk : IsFFiniteField k p) (hL : Algebra.trdeg k L < Cardinal.aleph0) :
    pDegree L p ≤ (Algebra.trdeg k L).toNat + pDegree k p := by
  have : FinTrdeg k L := finTrdeg_iff_trdeg.2 hL
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k L
  set E := IntermediateField.adjoin k (Set.range ((↑) : s → L))
  have : CharP E p := (Algebra.charP_iff E L p).mpr inferInstance
  have : Algebra.IsAlgebraic E L := hs.isAlgebraic_field
  have hE := pDegree_adjoin_eq_card_add hk hs.1
  have hEf : IsFFiniteField E p := pDegree_lt_top_iff.mp (hE ▸
    ENat.add_lt_top.mpr ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.mpr hk⟩)
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Cardinal.toNat_natCast, ← hE]
  exact pDegree_le_of_isAlgebraic hEf

end Algebraic

end Singularity
