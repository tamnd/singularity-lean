/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finiteness
import Singularity.Flows.Known.FrobeniusDefect
import Singularity.Monomialization.PBasis.Degree
import Singularity.Monomialization.Valuation.Fundamental

/-!
# The extension `K / K^p` of a valued field

Let `K` be a field of characteristic `p` with a valuation ring `V`, value group `Γ_v` and residue field `κ_v`, and let `w` be the restriction of `v` to the subfield `K^p` of `p`-th powers. This file computes the numbers of Definition 4.4.2 of Volume 10 for `K / K^p`, following the proof of Proposition 19.2.4(b).

The value group of `w` is `{v(a^p)} = pΓ_v`, so `e(v / w) = |Γ_v / pΓ_v| = p^{e'(v)}`. An element `a^p` of `K^p` lies in `O_v` exactly when `a` does, so the residue field of `w` is `κ_v^p` and `f(v / w) = [κ_v : κ_v^p] = p^{pdeg κ_v}`. If `K` is F-finite, `[K : K^p] = p^{pdeg K}`. For `K / k` essentially of finite type over an F-finite field `k`, `pdeg K = trdeg_k K + pdeg k` (Theorem 3.2.4(c)), so the defect is `d(K / K^p) = p^{δ(v)}`, with `δ(v)` the Frobenius defect of Definition 19.2.3. The same fact about `a^p` shows that `v` is the only extension of `w` to `K`.

For a function field `K / k` and `v` trivial on `k`, Abhyankar's inequality makes `rr(v)` and `trdeg_k κ_v` finite, so `κ_v` is F-finite and `Γ_v / pΓ_v` is finite by Proposition 19.2.4(a), and the formula holds under the hypotheses of the book. The fundamental inequality `d ≥ 1` then gives `δ(v) ≥ 0`, and `K / K^p` is defectless exactly when `δ(v) = 0`, that is, by Proposition 19.2.4(c), when `cork(v) = 0`. The book takes `v` of rank one; the proofs do not use it.

## Main results

* `Singularity.finrank_frobenius_fieldRange`: `[K : K^p] = p^{pdeg K}` for `K` F-finite.
* `Singularity.ramificationIndex_frobenius`: `e(v / w) = |Γ_v / pΓ_v|`.
* `Singularity.ramificationIndex_frobenius_eq_pow`: `e(v / w) = p^{e'(v)}` if `Γ_v / pΓ_v` is finite.
* `Singularity.residueImage_frobenius`: the residue field of `w` in `κ_v` is `κ_v^p`.
* `Singularity.inertiaDegree_frobenius`: `f(v / w) = p^{pdeg κ_v}` for `κ_v` F-finite.
* `Singularity.hasUniqueExtension_frobenius`: Proposition 19.2.4(b), `v` is the only extension of `w` to `K`.
* `Singularity.defect_frobenius`: Proposition 19.2.4(b), `d(K / K^p) = p^{δ(v)}`, for `k` and `κ_v` F-finite, `K / k` essentially of finite type and `Γ_v / pΓ_v` finite.
* `Singularity.defect_frobenius_of_isFunctionField`: Proposition 19.2.4(b) under the hypotheses of the book, `k` F-finite, `K / k` a function field and `v` trivial on `k`.
* `Singularity.frobeniusDefect_nonneg`: Proposition 19.2.4(b), `δ(v) ≥ 0`.
* `Singularity.isDefectlessExtension_frobenius_iff`: Proposition 19.2.4(c), `K / K^p` is defectless if and only if `cork(v) = 0`.
-/

open IsLocalRing Module TensorProduct

universe u

namespace Singularity

variable (p : ℕ) [hp : Fact p.Prime]

section Extension

variable {K : Type*} [Field K] [CharP K p]

/-- `[K : K^p] = p^{pdeg K}` for an F-finite field `K` (Theorem 3.2.3(c)). -/
theorem finrank_frobenius_fieldRange (h : IsFFiniteField K p) :
    finrank (frobenius K p).fieldRange K = p ^ (pDegree K p).toNat := by
  obtain ⟨B, hB⟩ := isFFiniteField_iff_hasPBasis.mp h
  rw [IsPBasis.pDegree_eq hB, ENat.toNat_natCast]
  exact (finrank_frobenius_range_eq_toNat (p := p)).symm.trans (finrank_frobenius_range_eq hB)

variable (V : ValuationSubring K)

/-- Proposition 19.2.4(b), the value group: the ramification index of `v` over its restriction `w` to `K^p` is `|Γ_v / pΓ_v|`, since `Γ_w = pΓ_v`. -/
theorem ramificationIndex_frobenius :
    Monomialization.ramificationIndex (frobenius K p).fieldRange V =
      Nat.card (ModN (Additive V.ValueGroupˣ) p) := by
  set f : Kˣ →* V.ValueGroupˣ := Units.map (V.valuation : K →* V.ValueGroup) with hf
  have hker : f.ker = V.unitGroup := by
    ext x
    rw [MonoidHom.mem_ker, V.mem_unitGroup_iff, Units.ext_iff]
    rfl
  have hsurj : Function.Surjective f := fun γ => by
    obtain ⟨x, hx⟩ := V.valuation_surjective γ
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.ne_zero (hx.symm.trans (map_zero _))
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  have hmap : (Units.map (algebraMap (frobenius K p).fieldRange K :
      (frobenius K p).fieldRange →* K)).range.map f =
      (powMonoidHom p : V.ValueGroupˣ →* V.ValueGroupˣ).range := by
    ext γ
    simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 (u : (frobenius K p).fieldRange).2
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [map_zero] at hy
        exact u.ne_zero (Subtype.ext hy.symm)
      refine ⟨f (Units.mk0 y hy0), ?_⟩
      rw [← map_pow]
      congr 1
      ext
      exact hy
    · rintro ⟨γ, rfl⟩
      obtain ⟨y, rfl⟩ := hsurj γ
      have hy0 : ((⟨(y : K) ^ p, (y : K), rfl⟩ : (frobenius K p).fieldRange)) ≠ 0 :=
        fun h => pow_ne_zero p y.ne_zero (congrArg Subtype.val h)
      refine ⟨_, ⟨Units.mk0 _ hy0, rfl⟩, ?_⟩
      rw [← map_pow]
      exact congrArg f (Units.ext rfl)
  rw [Monomialization.ramificationIndex, sup_comm, ← hker, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ hsurj, hmap, ← Subgroup.index_toAddSubgroup]
  have hrange : (powMonoidHom p : V.ValueGroupˣ →* V.ValueGroupˣ).range.toAddSubgroup =
      (LinearMap.range (LinearMap.lsmul ℤ (Additive V.ValueGroupˣ) p)).toAddSubgroup := by
    ext a
    simp only [Additive.mem_toAddSubgroup, MonoidHom.mem_range, powMonoidHom_apply,
      Submodule.mem_toAddSubgroup, LinearMap.mem_range, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨Additive.ofMul y, by rw [natCast_zsmul, ← ofMul_pow, hy, ofMul_toMul]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.toMul, by rw [natCast_zsmul, toMul_nsmul]⟩
  rw [hrange]
  rfl

/-- Proposition 19.2.4(b), the value group: `e(v / w) = p^{e'(v)}` when `Γ_v / pΓ_v` is finite. -/
theorem ramificationIndex_frobenius_eq_pow
    [Module.Finite (ZMod p) (ModN (Additive V.ValueGroupˣ) p)] :
    Monomialization.ramificationIndex (frobenius K p).fieldRange V = p ^ frobeniusValueNumber p V := by
  rw [ramificationIndex_frobenius, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rfl

omit [CharP K p] in
/-- An element `a` of `K` with `a^p ∈ O_v` lies in `O_v`. -/
theorem mem_valuationSubring_of_pow_mem {a : K} (h : a ^ p ∈ V) : a ∈ V := by
  rw [← V.valuation_le_one_iff] at h ⊢
  rwa [map_pow, pow_le_one_iff hp.out.ne_zero] at h

/-- **Proposition 19.2.4(b)**, uniqueness: `v` is the only extension to `K` of its restriction `w` to `K^p`. A valuation ring `W` of `K` contains `a` exactly when it contains `a^p ∈ K^p`, so it is determined by its restriction to `K^p`. -/
theorem hasUniqueExtension_frobenius :
    Monomialization.HasUniqueExtension (frobenius K p).fieldRange
      (V.comap (algebraMap (frobenius K p).fieldRange K)) K := by
  refine ⟨V, rfl, fun W hW => ?_⟩
  have hW : W.comap (algebraMap (frobenius K p).fieldRange K) =
      V.comap (algebraMap (frobenius K p).fieldRange K) := hW
  ext a
  have key : ∀ U : ValuationSubring K, a ∈ U ↔
      (⟨a ^ p, a, rfl⟩ : (frobenius K p).fieldRange) ∈
        U.comap (algebraMap (frobenius K p).fieldRange K) :=
    fun U => ⟨fun h => pow_mem h p, mem_valuationSubring_of_pow_mem p U⟩
  rw [key W, key V, hW]

variable [CharP (ResidueField V) p]

/-- Proposition 19.2.4(b), the residue field: the residue field of the restriction `w` of `v` to `K^p` is `κ_v^p`, since `O_w` consists of the `p`-th powers of the elements of `O_v`. -/
theorem residueImage_frobenius :
    Monomialization.residueImage (frobenius K p).fieldRange V =
      (frobenius (ResidueField V) p).fieldRange := by
  have hset : residue V '' {x : V | (x : K) ∈ Set.range (algebraMap (frobenius K p).fieldRange K)} =
      ((frobenius (ResidueField V) p).fieldRange : Set (ResidueField V)) := by
    ext r
    rw [Set.mem_image, SetLike.mem_coe, RingHom.mem_fieldRange]
    constructor
    · rintro ⟨x, ⟨u, hu⟩, rfl⟩
      have hu' : (u : K) = x := hu
      obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.1 u.2
      have hyV : y ∈ V := mem_valuationSubring_of_pow_mem p V (by
        change frobenius K p y ∈ V
        rw [hy, hu']
        exact x.2)
      refine ⟨residue V ⟨y, hyV⟩, ?_⟩
      change residue V _ ^ p = _
      rw [← map_pow]
      congr 1
      ext
      rw [SubmonoidClass.coe_pow, ← hu', ← hy]
      rfl
    · rintro ⟨r, rfl⟩
      obtain ⟨z, rfl⟩ := residue_surjective r
      exact ⟨z ^ p, ⟨⟨(z : K) ^ p, (z : K), rfl⟩, (SubmonoidClass.coe_pow z p).symm⟩,
        map_pow _ _ _⟩
  rw [Monomialization.residueImage, hset, Subfield.closure_eq]

/-- Proposition 19.2.4(b), the residue field: `f(v / w) = [κ_v : κ_v^p] = p^{pdeg κ_v}` for `κ_v` F-finite. -/
theorem inertiaDegree_frobenius (hκ : IsFFiniteField (ResidueField V) p) :
    Monomialization.inertiaDegree (frobenius K p).fieldRange V =
      p ^ (pDegree (ResidueField V) p).toNat := by
  rw [Monomialization.inertiaDegree, residueImage_frobenius]
  exact finrank_frobenius_fieldRange p hκ

end Extension

/-- **Proposition 19.2.4(b)**, the defect: let `k` be F-finite and `K / k` essentially of finite type, for example a function field, and let `v` be a valuation of `K` with `κ_v` F-finite and `Γ_v / pΓ_v` finite. The defect of `K / K^p` for the restriction of `v` to `K^p` is `p^{δ(v)}`, where `δ(v) = trdeg_k K + pdeg k - e'(v) - pdeg κ_v`: we have `[K : K^p] = p^{pdeg K}` with `pdeg K = trdeg_k K + pdeg k`, `e = p^{e'(v)}` and `f = p^{pdeg κ_v}`. -/
theorem defect_frobenius {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP k p] [CharP K p]
    [Algebra.EssFiniteType k K] (hk : IsFFiniteField k p) (V : ValuationSubring K)
    [CharP (ResidueField V) p] (hκ : IsFFiniteField (ResidueField V) p)
    [Module.Finite (ZMod p) (ModN (Additive V.ValueGroupˣ) p)] :
    Monomialization.defect (frobenius K p).fieldRange V = (p : ℚ) ^ frobeniusDefect p k V := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, pDegree k p = d :=
    ⟨_, (ENat.natCast_toNat (pDegree_lt_top_iff.2 hk).ne).symm⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [Monomialization.defect, finrank_frobenius_fieldRange p (isFFiniteField_of_essFiniteType hk),
    pDegree_eq_trdeg_add hk, ramificationIndex_frobenius_eq_pow, inertiaDegree_frobenius p V hκ,
    frobeniusDefect, hd, ← Nat.cast_add, ENat.toNat_natCast, ENat.toNat_natCast]
  push_cast
  rw [zpow_sub₀ hp0, zpow_sub₀ hp0, div_div]
  norm_cast

/-- **Proposition 19.2.4(b)**, the defect, under the hypotheses of the book: for `k` F-finite, `K / k` a function field and `v` a valuation of `K` trivial on `k`, the defect of `K / K^p` is `p^{δ(v)}`. The residue field `κ_v` is F-finite and `Γ_v / pΓ_v` is finite by Proposition 19.2.4(a), since `rr(v)` and `trdeg_k κ_v` are finite by Abhyankar's inequality. -/
theorem defect_frobenius_of_isFunctionField {k K : Type u} [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] :
    Monomialization.defect (frobenius K p).fieldRange V = (p : ℚ) ^ frobeniusDefect p k V := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : CharP (ResidueField V) p := (Algebra.charP_iff k _ p).mp inferInstance
  obtain ⟨hr, hs⟩ := Cardinal.add_lt_aleph0_iff.mp
    ((abhyankar_inequality (k := k) V).trans_lt (trdeg_lt_aleph0 k K))
  rw [(TensorProduct.isBaseChange ℤ (Additive V.ValueGroupˣ) ℚ).rank_eq] at hr
  have := finite_modN_of_rank_lt_aleph0 (p := p) hr
  exact defect_frobenius p hk V (pDegree_lt_top_iff.mp ((pDegree_le_trdeg_add hk hs).trans_lt
    (ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.mpr hk⟩)))

/-- **Proposition 19.2.4(b)**: `δ(v) ≥ 0`, since the defect `p^{δ(v)}` of `K / K^p` is at least `1` by the fundamental inequality. -/
theorem frobeniusDefect_nonneg {k K : Type u} [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] :
    0 ≤ frobeniusDefect p k V := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : FiniteDimensional (frobenius K p).fieldRange K := Module.finite_of_finrank_pos (by
    rw [finrank_frobenius_fieldRange p (isFFiniteField_of_essFiniteType hk)]
    exact pow_pos hp.out.pos _)
  have h := Monomialization.one_le_defect (frobenius K p).fieldRange V
  rw [defect_frobenius_of_isFunctionField p hk hK V] at h
  exact (one_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt)).mp h

/-- **Proposition 19.2.4(c)**, the defect: `K / K^p` is defectless for `v` if and only if `cork(v) = 0`, that is, `rr(v) + s(v) = trdeg_k K`. -/
theorem isDefectlessExtension_frobenius_iff {k K : Type u} [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] :
    Monomialization.IsDefectlessExtension (frobenius K p).fieldRange V ↔
      Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) + Algebra.trdeg k (ResidueField V) =
        Algebra.trdeg k K := by
  have : CharP (ResidueField V) p := (Algebra.charP_iff k _ p).mp inferInstance
  rw [Monomialization.IsDefectlessExtension, defect_frobenius_of_isFunctionField p hk hK V,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg p) (by exact_mod_cast hp.out.one_lt.ne'),
    ← (abhyankar_inequality (k := k) V).not_lt_iff_eq, ← frobeniusDefect_pos_iff V hk hK]
  exact ⟨fun h => by simp [h],
    fun h => le_antisymm (not_lt.1 h) (frobeniusDefect_nonneg p hk hK V)⟩

end Singularity
