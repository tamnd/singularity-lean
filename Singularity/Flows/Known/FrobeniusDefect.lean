/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.FreeModule.ModN
import Singularity.Monomialization.PBasis.DegreeCount
import Singularity.Valuation.Abhyankar.ResidueField

/-!
# The Frobenius defect

This file proves Definition 19.2.3 and parts (a) and (c) of Proposition 19.2.4 of Volume 10. Let `k` be an F-finite field of characteristic `p`, `K / k` a function field with `n = trdeg_k K`, and `v` a valuation of `K` trivial on `k`, with value group `Γ_v`, residue field `κ_v`, rational rank `rr(v)` and `s(v) = trdeg_k κ_v`. The Frobenius numbers of `v` are

`e'(v) = dim_{𝔽_p} Γ_v / pΓ_v`, `s'(v) = pdeg κ_v`, `δ(v) = n + pdeg k - e'(v) - s'(v)`,

and `δ(v)` is the Frobenius defect of `v`.

Part (a) says `e'(v) ≤ rr(v)` and `s'(v) ≤ s(v) + pdeg k`. For the first, elements of `Γ_v` whose classes modulo `p` are independent over `𝔽_p` are independent over `ℤ`, since `Γ_v` is torsion free: a relation with integer coefficients that are not all divisible by `p` reduces to a relation modulo `p`, and a relation with coefficients all divisible by `p` can be divided by `p`. For the second, `κ_v` is algebraic over `k(z_1, …, z_s)` for a transcendence basis `z`, so `pdeg κ_v ≤ pdeg k(z) = s + pdeg k` by Theorem 3.2.4(a) and (e).

Part (c) says `δ(v) ≥ cork(v) = n - rr(v) - s(v)`, which follows from (a), and that `δ(v) > 0` exactly when `cork(v) > 0`, that is, when `rr(v) + s(v) < n`. If the corank is `0`, the case of equality of Abhyankar's inequality (Theorem 4.3.2) gives `Γ_v ≅ ℤ^{rr(v)}` and `κ_v` finitely generated over `k`, so `e'(v) = rr(v)` and `s'(v) = s(v) + pdeg k`, and `δ(v) = 0`.

The book takes `v` of rank one; the proofs do not use it. Part (b), the defect of `K / K^p`, is in `Singularity/Flows/FrobeniusExtension.lean`, which uses `finite_modN_of_rank_lt_aleph0`: `Γ_v / pΓ_v` is finite when `rr(v)` is.

## Main definitions

* `Singularity.frobeniusValueNumber p V`: the number `e'(v)` of Definition 19.2.3.
* `Singularity.frobeniusDefect p k V`: the Frobenius defect `δ(v)` of Definition 19.2.3, an integer.

## Main results

* `Singularity.linearIndependent_int_of_modN`: in a torsion free group, elements that are independent modulo `p` are independent over `ℤ`.
* `Singularity.finite_modN_of_rank_lt_aleph0`: for `G` torsion free of finite rank, `G / pG` is finite dimensional over `𝔽_p`.
* `Singularity.frobeniusValueNumber_le`: Proposition 19.2.4(a), `e'(v) ≤ rr(v)`.
* `Singularity.pDegree_le_trdeg_add`: Proposition 19.2.4(a), `pdeg κ ≤ trdeg_k κ + pdeg k`.
* `Singularity.sub_le_frobeniusDefect`: Proposition 19.2.4(c), `cork(v) ≤ δ(v)`.
* `Singularity.frobeniusDefect_pos_iff`: Proposition 19.2.4(c), `δ(v) > 0` if and only if `rr(v) + s(v) < trdeg_k K`.
-/

open IsLocalRing TensorProduct

universe u

namespace Singularity

section ModN

variable {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] {p : ℕ} [hp : Fact p.Prime]

/-- Let `G` be a torsion free abelian group. Elements of `G` whose classes in `G / pG` are linearly independent over `𝔽_p` are linearly independent over `ℤ`. -/
theorem linearIndependent_int_of_modN {ι : Type*} [Fintype ι] {γ : ι → G}
    (h : LinearIndependent (ZMod p) fun i => ModN.mkQ p (γ i)) : LinearIndependent ℤ γ := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  have key : ∀ (e : ℕ) (a : ι → ℤ), ∑ i, a i • γ i = 0 → ∀ i, (p : ℤ) ^ e ∣ a i := by
    intro e
    induction e with
    | zero => exact fun _ _ _ => by simp
    | succ e ih =>
      intro a ha
      have hdvd : ∀ i, (p : ℤ) ∣ a i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (a i) p).mp
        (h (fun i => (a i : ZMod p)) (by
          simpa [map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using congrArg (ModN.mkQ p) ha) i)
      choose b hb using hdvd
      have hb0 : ∑ i, b i • γ i = 0 := by
        have : (p : ℤ) • ∑ i, b i • γ i = 0 := by
          simpa [Finset.smul_sum, smul_smul, ← hb] using ha
        exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (by exact_mod_cast hp.out.ne_zero)).mp this
      intro i
      rw [hb i, pow_succ']
      exact mul_dvd_mul_left _ (ih b hb0 i)
  intro a ha i
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (key (a i).natAbs a ha i) ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp.out.one_lt

variable (G p) in
/-- Let `G` be a torsion free abelian group. Then `dim_{𝔽_p} G / pG ≤ rank_ℤ G`. -/
theorem finrank_modN_le_rank :
    (Module.finrank (ZMod p) (ModN G p) : Cardinal) ≤ Module.rank ℤ G := by
  by_cases hfin : Module.Finite (ZMod p) (ModN G p)
  · let b := Module.finBasis (ZMod p) (ModN G p)
    choose γ hγ using fun i => Submodule.mkQ_surjective _ (b i)
    have hli : LinearIndependent ℤ γ :=
      linearIndependent_int_of_modN (p := p) (by
        convert b.linearIndependent
        exact hγ _)
    simpa using hli.cardinal_lift_le_rank
  · rw [Module.finrank_of_not_finite hfin, Nat.cast_zero]
    exact zero_le

/-- Let `G` be a torsion free abelian group of finite rank. Then `G / pG` is finite dimensional over `𝔽_p`: by `linearIndependent_int_of_modN`, its dimension is at most `rank_ℤ G`. -/
theorem finite_modN_of_rank_lt_aleph0 (hG : Module.rank ℤ G < Cardinal.aleph0) :
    Module.Finite (ZMod p) (ModN G p) := by
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hG
  refine Module.rank_lt_aleph0_iff.mp ((rank_le (n := r) fun s hs => ?_).trans_lt
    (Cardinal.natCast_lt_aleph0))
  choose γ hγ using fun i : s => Submodule.mkQ_surjective _ (i : ModN G p)
  have hli : LinearIndependent ℤ γ := linearIndependent_int_of_modN (p := p) (by
    convert hs
    exact hγ _)
  simpa [hr] using hli.cardinal_le_rank

omit [IsAddTorsionFree G] in
variable (p) in
/-- If `G` is free over `ℤ` with a basis indexed by `ι`, then `dim_{𝔽_p} G / pG = |ι|`. -/
theorem finrank_modN_eq_of_basis {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ G) :
    Module.finrank (ZMod p) (ModN G p) = Fintype.card ι :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  Module.finrank_eq_card_basis (ModN.basis b)

end ModN

section PDegree

variable {p : ℕ} [Fact p.Prime] {k κ : Type u} [Field k] [Field κ] [Algebra k κ] [CharP k p]
  [CharP κ p]

/-- **Proposition 19.2.4(a)**, the residue field. Let `k` be F-finite and `κ / k` an extension of finite transcendence degree. Then `pdeg κ ≤ trdeg_k κ + pdeg k`. The field `κ` is algebraic over `k(z)` for a finite transcendence basis `z`, and `pdeg k(z) = trdeg_k κ + pdeg k` (Theorem 3.2.4(a) and (e)). -/
theorem pDegree_le_trdeg_add (hk : IsFFiniteField k p) (hκ : Algebra.trdeg k κ < Cardinal.aleph0) :
    pDegree κ p ≤ (Algebra.trdeg k κ).toNat + pDegree k p := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k κ
  have : Finite s := Cardinal.lt_aleph0_iff_finite.mp (hs.cardinalMk_eq_trdeg.trans_lt hκ)
  set E := IntermediateField.adjoin k (Set.range ((↑) : s → κ))
  have : CharP E p := (Algebra.charP_iff E κ p).mpr inferInstance
  have : Algebra.IsAlgebraic E κ := hs.isAlgebraic_field
  have hE : pDegree E p = (Algebra.trdeg k E).toNat + pDegree k p := pDegree_eq_trdeg_add hk
  have hEf : IsFFiniteField E p := isFFiniteField_of_essFiniteType hk
  have htr : Algebra.trdeg k E ≤ Algebra.trdeg k κ :=
    le_self_add.trans (trdeg_add_eq k E (A := κ)).le
  calc pDegree κ p ≤ pDegree E p := pDegree_le_of_isAlgebraic hEf
    _ ≤ (Algebra.trdeg k κ).toNat + pDegree k p := by
      rw [hE]
      exact add_le_add (by exact_mod_cast Cardinal.toNat_le_toNat htr hκ) le_rfl

/-- Theorem 3.2.4(c): if `k` is F-finite and `κ / k` is finitely generated, then `pdeg κ = trdeg_k κ + pdeg k`. -/
theorem pDegree_eq_trdeg_add_of_fg (hk : IsFFiniteField k p)
    (hκ : (⊤ : IntermediateField k κ).FG) :
    pDegree κ p = (Algebra.trdeg k κ).toNat + pDegree k p :=
  haveI := IntermediateField.fg_top_iff.mp hκ
  pDegree_eq_trdeg_add hk

end PDegree

section Valuation

variable (p : ℕ) {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **Definition 19.2.3**, the Frobenius number `e'(v) = dim_{𝔽_p} Γ_v / pΓ_v` of a valuation ring `V` of `K`. The value group is `V.ValueGroupˣ`, written multiplicatively, so `Γ_v / pΓ_v` is `ModN (Additive V.ValueGroupˣ) p`. -/
noncomputable def frobeniusValueNumber (V : ValuationSubring K) : ℕ :=
  Module.finrank (ZMod p) (ModN (Additive V.ValueGroupˣ) p)

variable (k) in
/-- **Definition 19.2.3**, the Frobenius defect `δ(v) = n + pdeg k - e'(v) - s'(v)` of a valuation ring `V` of `K` containing `k`, where `n = trdeg_k K` and `s'(v) = pdeg κ_v` is the `p`-degree of the residue field. It is an integer. -/
noncomputable def frobeniusDefect (V : ValuationSubring K) : ℤ :=
  (Algebra.trdeg k K).toNat + (pDegree k p).toNat - frobeniusValueNumber p V -
    (pDegree (ResidueField V) p).toNat

variable {p}

/-- **Proposition 19.2.4(a)**, the value group: `e'(v) ≤ rr(v)`. -/
theorem frobeniusValueNumber_le [Fact p.Prime] (V : ValuationSubring K) :
    (frobeniusValueNumber p V : Cardinal) ≤ Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) := by
  rw [(TensorProduct.isBaseChange ℤ (Additive V.ValueGroupˣ) ℚ).rank_eq]
  exact finrank_modN_le_rank _ p

variable [Fact p.Prime] [CharP k p] (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
  [CharP (ResidueField V) p]

/-- The numbers of Proposition 19.2.4 as natural numbers: for a function field `K / k` with `k` F-finite, the rational rank `r`, the residue transcendence degree `s` and the transcendence degree `n` are finite, with `r + s ≤ n`, and `e'(v) ≤ r` and `s'(v) ≤ s + pdeg k`. -/
private theorem frobenius_bounds (hk : IsFFiniteField k p) (hK : IsFunctionField k K) :
    ∃ r s n d : ℕ, Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = r ∧
      Algebra.trdeg k (ResidueField V) = s ∧ Algebra.trdeg k K = n ∧ pDegree k p = d ∧
      r + s ≤ n ∧ frobeniusValueNumber p V ≤ r ∧ pDegree (ResidueField V) p ≤ s + d := by
  have hle := abhyankar_inequality (k := k) V
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨hr, hs⟩ := Cardinal.add_lt_aleph0_iff.mp (hle.trans_lt (trdeg_lt_aleph0 k K))
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hr
  obtain ⟨s, hs⟩ := Cardinal.lt_aleph0.mp hs
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (pDegree_lt_top_iff.mpr hk).ne
  refine ⟨r, s, n, d, hr, hs, hn, hd.symm, ?_, ?_, ?_⟩
  · rw [hr, hs, hn] at hle
    exact_mod_cast hle
  · exact_mod_cast (frobeniusValueNumber_le V).trans_eq hr
  · have := pDegree_le_trdeg_add hk (hs.trans_lt Cardinal.natCast_lt_aleph0)
    rwa [hs, ← hd, Cardinal.toNat_natCast] at this

/-- **Proposition 19.2.4(c)**, the inequality: `cork(v) ≤ δ(v)`, where `cork(v) = trdeg_k K - rr(v) - s(v)`. -/
theorem sub_le_frobeniusDefect (hk : IsFFiniteField k p) (hK : IsFunctionField k K) :
    ((Algebra.trdeg k K).toNat : ℤ) - (Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)).toNat -
      (Algebra.trdeg k (ResidueField V)).toNat ≤ frobeniusDefect p k V := by
  obtain ⟨r, s, n, d, hr, hs, hn, hd, -, he, hs'⟩ := frobenius_bounds V hk hK
  obtain ⟨s', hs'e⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by simp) hs')
  rw [← hs'e] at hs'
  have hs'n : s' ≤ s + d := by exact_mod_cast hs'
  simp only [frobeniusDefect, hr, hs, hn, hd, ← hs'e, Cardinal.toNat_natCast, ENat.toNat_natCast]
  omega

/-- **Proposition 19.2.4(c)**, the equivalence: `δ(v) > 0` if and only if `cork(v) > 0`, that is, `rr(v) + s(v) < trdeg_k K`. If the corank is `0`, the case of equality of Abhyankar's inequality (Theorem 4.3.2) gives `Γ_v ≅ ℤ^{rr(v)}` and `κ_v` finitely generated over `k`, so `e'(v) = rr(v)` and `s'(v) = s(v) + pdeg k`. -/
theorem frobeniusDefect_pos_iff (hk : IsFFiniteField k p) (hK : IsFunctionField k K) :
    0 < frobeniusDefect p k V ↔
      Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) + Algebra.trdeg k (ResidueField V) <
        Algebra.trdeg k K := by
  obtain ⟨r, s, n, d, hr, hs, hn, hd, hrs, he, hs'⟩ := frobenius_bounds V hk hK
  have hcork := sub_le_frobeniusDefect V hk hK
  rw [hr, hs, hn] at hcork ⊢
  simp only [Cardinal.toNat_natCast] at hcork
  norm_cast
  refine ⟨fun hpos => lt_of_le_of_ne hrs fun hab => ?_, fun hlt => by omega⟩
  have hab' : IsAbhyankarValuation k V := by
    simp only [IsAbhyankarValuation, hr, hs, hn]
    exact_mod_cast hab
  obtain ⟨b⟩ := hab'.exists_basis_valueGroup hK hr
  have he' : frobeniusValueNumber p V = r := by
    rw [frobeniusValueNumber, finrank_modN_eq_of_basis p b, Fintype.card_fin]
  have hs'e : pDegree (ResidueField V) p = (s + d : ℕ) := by
    rw [pDegree_eq_trdeg_add_of_fg hk (hab'.fg_residueField hK), hs, hd, Cardinal.toNat_natCast,
      Nat.cast_add]
  simp only [frobeniusDefect, hn, hd, he', hs'e, Cardinal.toNat_natCast, ENat.toNat_natCast] at hpos
  push_cast at hpos
  omega

end Valuation

end Singularity
