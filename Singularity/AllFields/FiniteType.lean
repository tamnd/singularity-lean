/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.AllFields.PClosure
import Singularity.AllFields.Witness
import Singularity.Monomialization.PBasis.DegreeCount

/-!
# Finitely generated fields of definition do not suffice

Proposition 23.2.9 of Volume 10 of the handbook, for the field `K = L((s))` of Laurent series over `L = 𝔽_p(t₁, t₂, …)`. If `y ∈ 𝔽_p[[s]]` is transcendental over `𝔽_p(s)`, no subfield of `K` finitely generated over `𝔽_p` that contains `s` and `y` is separably placed in `K`. But `s` and `y` lie in the closure `K_{s}`, which is F-finite and over which `K` is separable.

## Main definitions

* `InfLaurent.ofPowerSeries p`: the embedding `𝔽_p[[s]] → K`.

## Main results

* `InfLaurent.isPIndependent_s`: Worked example 23.2.8(i) with `N = 0`, the set `{s}` is `p`-independent in `K`.
* `InfLaurent.transcendental_s`: `s` is transcendental over `𝔽_p`.
* `trdeg_eq_of_pDegree_eq`: an F-finite subfield `M` of a field finitely generated over `𝔽_p` has `trdeg_{𝔽_p} M = pdeg M`.
* `not_exists_finiteType_separablyPlaced`: Proposition 23.2.9, first claim.
* `InfLaurent.subset_pClosure`: Proposition 23.2.9, second claim, `{s, y} ⊆ K_{s}` for every `y ∈ 𝔽_p[[s]]`.

## The proofs

The variable `s` is not a `p`-th power in `K`, because the order of a `p`-th power is divisible by `p` and the order of `s` is `1`. For `q = p^e` every power series is `f = ∑_{j < q} s^j f_j(s^q)` with `f_j ∈ 𝔽_p[[s]]`, and `f_j(s^q) = f_j^q` because the Frobenius map of `𝔽_p` is the identity. So `f ∈ K^q(s)` for every `e`, without Theorem 3.2.3(c) for `𝔽_p((s))`.

For the first claim the book uses `M₁ = K₁ ∩ 𝔽_p((s))`. The proof here uses `M = K₁ ∩ K_{s}`, which also contains `s` and `y`. The coefficients of the expansion of `z ∈ M` in powers of `s` lie in `K_{s}` (`exists_expansion_of_mem_pClosure`) and in `K₁` (Lemma 23.1.2(c), `mem_of_expansion`), so `{s}` is a `p`-basis of `M` (`exists_isPBasis_of_expansion`) and `pdeg M = 1`. The book shows that `M₁` is finitely generated over `𝔽_p` and applies Theorem 3.2.4(c) to it. Here Theorem 3.2.4(c) is applied to `K₁`, over `𝔽_p` and over the F-finite field `M`, and gives `pdeg K₁ = trdeg_{𝔽_p} K₁ = trdeg_M K₁ + pdeg M`, so `trdeg_{𝔽_p} M = pdeg M = 1` by additivity of the transcendence degree. This contradicts the algebraic independence of `s` and `y`.
-/

open Singularity.Algebra

namespace Singularity

variable (p : ℕ) [hp : Fact p.Prime]

/-- The embedding `𝔽_p[[s]] → K = L((s))`. -/
noncomputable def InfLaurent.ofPowerSeries : PowerSeries (ZMod p) →+* InfLaurent p :=
  (HahnSeries.ofPowerSeries ℤ (InfRatFun p)).comp (PowerSeries.map (algebraMap (ZMod p) _))

theorem InfLaurent.ofPowerSeries_X : InfLaurent.ofPowerSeries p PowerSeries.X = InfLaurent.s p := by
  simp [InfLaurent.ofPowerSeries, InfLaurent.s]

/-- **Worked example 23.2.8(i)** with `N = 0`: the set `{s}` is `p`-independent in `K = L((s))`. -/
theorem InfLaurent.isPIndependent_s :
    IsPIndependent (⊥ : Subfield (InfLaurent p)) p {InfLaurent.s p} := by
  classical
  have hb : InfLaurent.s p ∉ IntermediateField.adjoin
      (pSubring (K := InfLaurent p) (⊥ : Subfield (InfLaurent p)) p)
      ((∅ : Finset (InfLaurent p)) : Set (InfLaurent p)) := by
    rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot]
    rintro ⟨g, hg⟩
    obtain ⟨x, hx⟩ : (g : InfLaurent p) ∈ (frobenius (InfLaurent p) p).range := by
      rw [← pSubring_bot (K := InfLaurent p) p]
      exact g.2
    have hs : x ^ p = HahnSeries.single 1 1 := by
      rw [← frobenius_def]
      exact hx.trans hg
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact HahnSeries.single_ne_zero (a := (1 : ℤ)) (one_ne_zero (α := InfRatFun p))
        (by simpa [hp.out.ne_zero] using hs.symm)
    have h := congrArg HahnSeries.order hs
    rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at h
    exact hp.out.not_dvd_one (by exact_mod_cast (Dvd.intro _ h : (p : ℤ) ∣ 1))
  rw [isPIndependent_iff_finrank, ← insert_empty_eq, finrank_adjoin_insert hb, Finset.coe_empty,
    IntermediateField.adjoin_empty, IntermediateField.finrank_bot]
  simp

/-- Every power series is `f = ∑_{j < q} X^j f_j(X^q)`. -/
private theorem eq_sum_X_pow_mul_expand {R : Type*} [CommRing R] (q : ℕ) (hq : q ≠ 0)
    (f : PowerSeries R) : f = ∑ j ∈ Finset.range q,
      PowerSeries.X ^ j * PowerSeries.expand q hq (PowerSeries.mk fun m => f.coeff (q * m + j)) := by
  ext n
  rw [map_sum, Finset.sum_eq_single (n % q)]
  · simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_expand, Nat.mod_le n q,
      Nat.dvd_sub_mod n, ↓reduceIte, PowerSeries.coeff_mk]
    rw [Nat.mul_div_cancel' (Nat.dvd_sub_mod n), Nat.sub_add_cancel (Nat.mod_le n q)]
  · intro j hj hjn
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hjle
    · rw [PowerSeries.coeff_expand, ite_eq_right_iff]
      rintro ⟨m, hm⟩
      refine absurd ?_ hjn
      rw [show n = j + q * m by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Finset.mem_range.1 hj)]
    · rfl
  · exact fun h => absurd (Finset.mem_range.2 (Nat.mod_lt n (Nat.pos_of_ne_zero hq))) h

/-- Over `𝔽_p`, the expansion `f(X^{p^n})` is `f^{p^n}`. -/
private theorem expand_eq_pow (n : ℕ) (f : PowerSeries (ZMod p)) :
    PowerSeries.expand (p ^ n) (pow_ne_zero n hp.out.ne_zero) f = f ^ p ^ n := by
  rw [← PowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero,
    RingHom.ext_zmod (iterateFrobenius (ZMod p) p n) (RingHom.id _), PowerSeries.map_id, id]

/-- Every element of `𝔽_p[[s]]` lies in the closure `K_{s}`. -/
theorem InfLaurent.ofPowerSeries_mem_pClosure (f : PowerSeries (ZMod p)) :
    InfLaurent.ofPowerSeries p f ∈ pClosure p {InfLaurent.s p} := by
  refine Subfield.mem_iInf.2 fun e => ?_
  rw [eq_sum_X_pow_mul_expand (p ^ (e + 1)) (pow_ne_zero _ hp.out.ne_zero) f, map_sum]
  have hs : InfLaurent.s p ∈ Subfield.closure (Set.range (fun x : InfLaurent p => x ^ p ^ (e + 1)) ∪
      (({InfLaurent.s p} : Finset (InfLaurent p)) : Set (InfLaurent p))) :=
    Subfield.subset_closure (Or.inr (Finset.mem_singleton_self _))
  refine sum_mem fun j _ => ?_
  rw [expand_eq_pow, map_mul, map_pow, map_pow, InfLaurent.ofPowerSeries_X]
  exact mul_mem (pow_mem hs _) (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))

/-- The variable `s` is transcendental over `𝔽_p`. -/
theorem InfLaurent.transcendental_s : Transcendental (ZMod p) (InfLaurent.s p) := by
  have hcomp : (Polynomial.aeval (InfLaurent.s p)).toRingHom =
      (InfLaurent.ofPowerSeries p).comp Polynomial.coeToPowerSeries.ringHom :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_zmod
      ((Polynomial.aeval (InfLaurent.s p)).toRingHom.comp Polynomial.C)
      (((InfLaurent.ofPowerSeries p).comp Polynomial.coeToPowerSeries.ringHom).comp Polynomial.C)) a)
      (by simp [InfLaurent.ofPowerSeries_X])
  have hinj : Function.Injective (InfLaurent.ofPowerSeries p) := by
    rw [InfLaurent.ofPowerSeries, RingHom.coe_comp]
    exact (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := InfRatFun p)).comp
      (PowerSeries.map_injective _ (algebraMap (ZMod p) (InfRatFun p)).injective)
  rw [transcendental_iff_injective]
  have h (q : Polynomial (ZMod p)) : Polynomial.aeval (InfLaurent.s p) q =
      InfLaurent.ofPowerSeries p q := RingHom.congr_fun hcomp q
  intro a b hab
  rw [h, h] at hab
  exact Polynomial.coe_injective (ZMod p) (hinj hab)

/-- Over `𝔽_p`, the transcendence degree of an F-finite subfield `M` of a finitely generated field `K₁` is its `p`-degree (Theorem 3.2.4(c) for `K₁` over `𝔽_p` and over `M`). -/
theorem trdeg_eq_of_pDegree_eq {L : Type} [Field L] [CharP L p] [Algebra (ZMod p) L]
    {M K₁ : IntermediateField (ZMod p) L} (hle : M ≤ K₁) (hK₁ : K₁.FG) {n : ℕ}
    (hM : pDegree M p = n) : Algebra.trdeg (ZMod p) M = n := by
  have : CharP M p := (Algebra.charP_iff M L p).mpr inferInstance
  have : CharP K₁ p := (Algebra.charP_iff K₁ L p).mpr inferInstance
  have : Algebra.EssFiniteType (ZMod p) K₁ := IntermediateField.essFiniteType_iff.2 hK₁
  let : Algebra M K₁ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : @IsScalarTower (ZMod p) M K₁ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' (RingHom.ext_zmod _ _)
  have : Algebra.EssFiniteType M K₁ := .of_comp (ZMod p) M K₁
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis (ZMod p) K₁
  obtain ⟨u, hu⟩ := exists_finset_isTranscendenceBasis M K₁
  have h0 : pDegree (ZMod p) p = 0 := pDegree_eq_zero_iff.2 inferInstance
  have hF : IsFFiniteField (ZMod p) p := pDegree_lt_top_iff.1 (by simp [h0])
  have h1 := pDegree_eq_card_add_of_isTranscendenceBasis hF ht
  rw [pDegree_eq_card_add_of_isTranscendenceBasis
    (pDegree_lt_top_iff.1 (hM ▸ ENat.natCast_lt_top n)) hu, hM, h0, add_zero] at h1
  have : FaithfulSMul M K₁ :=
    (faithfulSMul_iff_algebraMap_injective M K₁).2 (algebraMap M K₁).injective
  have h2 := trdeg_add_eq (ZMod p) M (A := K₁)
  rw [← ht.cardinalMk_eq_trdeg, ← hu.cardinalMk_eq_trdeg, Cardinal.mk_coe_finset,
    Cardinal.mk_coe_finset] at h2
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((le_self_add.trans h2.le).trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at h2 ⊢
  simp only [Fintype.card_coe] at h1
  norm_cast at h1 h2 ⊢
  omega

/-- **Proposition 23.2.9**, first claim. Let `y ∈ 𝔽_p[[s]]` be transcendental over `𝔽_p(s)`. No subfield `K₁` of `K = L((s))` finitely generated over `𝔽_p` with `s, y ∈ K₁` is separably placed in `K`. -/
theorem not_exists_finiteType_separablyPlaced (y : PowerSeries (ZMod p))
    (hy : Transcendental (IntermediateField.adjoin (ZMod p) {InfLaurent.s p})
      (InfLaurent.ofPowerSeries p y)) :
    ¬ ∃ K₁ : IntermediateField (ZMod p) (InfLaurent p), K₁.FG ∧ InfLaurent.s p ∈ K₁ ∧
      InfLaurent.ofPowerSeries p y ∈ K₁ ∧ IsSeparablyPlaced p K₁.toSubfield := by
  classical
  rintro ⟨K₁, hfg, hs, hy₁, hsep⟩
  -- `M = K₁ ∩ K_{s}` has `p`-basis `{s}` by Lemma 23.1.2(c).
  let M : IntermediateField (ZMod p) (InfLaurent p) :=
    (K₁.toSubfield ⊓ pClosure p {InfLaurent.s p}).toIntermediateField fun x => by
      rw [← ZMod.natCast_zmod_val x, map_natCast]
      exact natCast_mem _ _
  have hsM : InfLaurent.s p ∈ M := ⟨hs, subset_pClosure (Finset.mem_singleton_self _)⟩
  have hyM : InfLaurent.ofPowerSeries p y ∈ M := ⟨hy₁, InfLaurent.ofPowerSeries_mem_pClosure p y⟩
  have hB := InfLaurent.isPIndependent_s p
  have hsub : ((({InfLaurent.s p} : Finset _) : Set (InfLaurent p))) ⊆ K₁.toSubfield := by
    simpa using hs
  obtain ⟨B, hBmap, hBb⟩ := exists_isPBasis_of_expansion (F := M.toSubfield)
    (by simpa using hsM) hB fun z hz => by
      obtain ⟨c, hc, hzc⟩ := exists_expansion_of_mem_pClosure hB hz.2
      exact ⟨c, fun α => ⟨mem_of_expansion hsep hsub hB hz.1 hzc α, hc α⟩, hzc⟩
  have hdeg : pDegree M p = (1 : ℕ) := (IsPBasis.pDegree_eq hBb).trans (by
    rw [← Finset.card_map, hBmap, Finset.card_singleton])
  -- `M ⊆ K₁` with `K₁` finitely generated, so `trdeg M = pdeg M = 1`.
  have hle : M ≤ K₁ := fun _ hx => hx.1
  have htr := trdeg_eq_of_pDegree_eq p hle hfg hdeg
  -- But `s` and `y` are algebraically independent over `𝔽_p`.
  have hind : AlgebraicIndependent (ZMod p) fun o : Option Unit =>
      o.elim (InfLaurent.ofPowerSeries p y) fun _ => InfLaurent.s p := by
    refine AlgebraicIndependent.option_iff.2
      ⟨algebraicIndependent_unique_type_iff.2 (InfLaurent.transcendental_s p), ?_⟩
    rwa [Set.range_const, ← IntermediateField.transcendental_adjoin_iff]
  have h2 := (AlgebraicIndependent.of_comp M.val (x := fun o : Option Unit =>
    (⟨o.elim (InfLaurent.ofPowerSeries p y) fun _ => InfLaurent.s p, by
      cases o
      · exact hyM
      · exact hsM⟩ : M)) hind).cardinalMk_le_trdeg
  rw [htr] at h2
  simp at h2

/-- **Proposition 23.2.9**, second claim. For every `y ∈ 𝔽_p[[s]]`, the set `{s, y}` lies in the closure `K_{s}`, which is F-finite with `K / K_{s}` separable (Proposition 23.2.4). -/
theorem InfLaurent.subset_pClosure (y : PowerSeries (ZMod p)) :
    ({InfLaurent.s p, InfLaurent.ofPowerSeries p y} : Set (InfLaurent p)) ⊆
      pClosure p {InfLaurent.s p} :=
  Set.insert_subset_iff.2 ⟨Singularity.subset_pClosure (Finset.mem_singleton_self _),
    Set.singleton_subset_iff.2 (InfLaurent.ofPowerSeries_mem_pClosure p y)⟩

end Singularity
