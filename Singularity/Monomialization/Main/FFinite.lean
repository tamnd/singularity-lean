/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Bridge
import Singularity.Flows.Thick
import Singularity.Monomialization.Main.Monomialization
import Singularity.Monomialization.Thick.ValuedCompletion
import Singularity.Monomialization.Valuation.Abhyankar

/-!
# Statement M over a field finitely generated over a perfect field

Section 17.6 of Volume 10 of the handbook: absolute thickness, Definition 17.6.1 and Proposition 17.6.2(a), Theorem 17.6.3, the shift for Statement M, and Corollary 17.6.4.

Definition 17.6.1 is `Singularity.IsAbsolutelyThick` of `Statements/Flow.lean`: every additive derivation of `K` is bounded. Let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`. Every additive derivation kills `k`, because an element of `k` is a `p`-th power, so absolute thickness is thickness over `k` (`isThick_iff_isAbsolutelyThick`), and `k K^p = K^p`. Then the relative forms of `Singularity.isThick_tfae` are the forms (vi), (v) and (i) of Proposition 17.6.2(a) (`isAbsolutelyThick_tfae`). For a valued field `K` with completion `K̂`, the forms (ii) to (iv) about `K̂` are equivalent to (i) by the steps of `Singularity/Monomialization/Thick/ValuedCompletion.lean`, and `isAbsolutelyThick_tfae_completion` is the full Proposition 17.6.2(a).

Let `F` be a field and `k ⊇ F` a field finitely generated over `F` with `trdeg_F k = e`. Theorem 17.6.3 says that `M_{n+e}(F)` gives `M_n(k)`. The proof follows Steps 1 to 5 of the book. A function field `K` over `k` is a function field over `F`, with `trdeg_F K = trdeg_k K + e`. Let `c` generate `k` over `F` and let `a` generate the affine model `A` over `k`. Then `A₀ = F[c, a]` is an affine model of `K/F` in `V`. Statement `M_{n+e}(F)` gives an affine model `B₀ ⊇ A₀`, and `B = k[B₀]` has the same local ring at the center of `V`. This holds since `k` lies in that local ring: an element of `k` is `f(c) / g(c)` with `g(c)` a nonzero element of `k`, so `g(c)` is a unit of `V`.

Corollary 17.6.4 says that over a field `k` finitely generated over a perfect field `F` of characteristic `p` with `trdeg_F k = r`, Statements O, X and T over `F` give `M_n(k)`. It is Theorem 17.5.1 for `n + r` followed by Theorem 17.6.3.

## Main results

* `isThick_iff_isAbsolutelyThick`: over a perfect subfield, thickness is absolute thickness.
* `isAbsolutelyThick_tfae`: Proposition 17.6.2(a), forms (i), (v) and (vi), for any valuation `v : K → ℝ≥0`.
* `exists_repr_le_iff`: the coordinate shape and the book's shape of form (i) agree.
* `isAbsolutelyThick_tfae_completion`: Proposition 17.6.2(a), the six forms.
* `exists_centerLocalRing_shift`: the proof of Theorem 17.6.3, for any property of the local ring at the center.
* `monomializationRatRank_shift`: Theorem 17.6.3, for Statement M in the form of the book.
* `monomialization_shift`: Theorem 17.6.3, for the weaker form `RankOneMonomializationOver`.
* `monomializationRatRank_of_finiteType_over_perfect`: Corollary 17.6.4, for Statement M in the form of the book.
* `monomialization_of_finiteType_over_perfect`: Corollary 17.6.4, for the weaker form `RankOneMonomializationOver`.
* `monomializationRatRank_of_isFunctionField_of_perfect`: Corollary 17.6.4 with Statements O, X and T in every transcendence degree, as the book states it.
* `rankOneMonomializationFFiniteInDim_of_question`: the field `monomialization` of `PatchedKernelsInDim`, Statement M over every F-finite field, from Statements O, X and T over perfect fields and Question 25.2.4.
* `monomializationRatRank_of_finiteType_over_perfect_of_statementT` and the three after it: item M1, the four results above from Statement T alone, with Statements O and X over perfect fields as hypotheses of the form of `statementO_of_perfect` and `statementX_of_perfect`.

## The choices

The book asks that `F` be perfect. The proof of Theorem 17.6.3 does not use it, so `monomializationRatRank_shift` holds for every field `F`. The shift keeps the valuation ring `V` and the local ring at its center, so it holds for any property of that local ring (`exists_centerLocalRing_shift`), in particular for the book's form of Statement M and for the weaker form `RankOneMonomializationOver`.

In Proposition 17.6.2(a), form (iii) is the linear independence of the `p`-monomials over `K̂^p`. It is the injectivity of `K ⊗_{K^p} K̂^p → K̂`, since the `p`-monomials are a basis of `K` over `K^p`. Form (iv) is `PreservesPIndep p K K̂`, the separability of Definition 3.2.2 in the form of Mac Lane's criterion. Form (ii) uses `Module.finrank`, which is `0` for an infinite degree. That case does not arise, since the `p`-monomials span `K̂` over `K̂^p`.

Statement M over every F-finite field, the field `monomialization` of `PatchedKernelsInDim`, does not follow from Statements O, X and T by this section: an F-finite field such as `𝔽_p((t))` is not finitely generated over a perfect subfield, and the book leaves Statement M over such fields open (Remark 17.6.5, Question 25.2.4, `QuestionMonomializationFFinite`). `rankOneMonomializationFFiniteInDim_of_question` says that Question 25.2.4 is the only missing piece.

Proposition 17.6.2(b), absolute thickness of a valuation of a function field of transcendence degree `1` over an F-finite field, is `Curve.isAbsolutelyThick_of_trdeg_eq_one` in `Singularity/Monomialization/Main/FFiniteCurve.lean`.
-/

universe u

namespace Singularity.Monomialization

/-- The proof of Theorem 17.6.3, for any property `P` of the local ring at the center. Let `F ⊆ k ⊆ K` be fields with `k` finitely generated over `F`, `V` a valuation ring of `K` that contains `k`, and `A ⊆ V` an affine model of `K/k`. Assume that for every affine model `A₀ ⊆ V` of `K/F` there is an affine model `B₀ ⊇ A₀` of `K/F` in `V` whose local ring `R` at the center of `V` has the property `P`. Then there is an affine model `B ⊇ A` of `K/k` in `V` with the same property, if `trdeg_F k = e`, `trdeg_k K ≤ n` and the hypothesis is asked only when `trdeg_F K ≤ n + e`. The book's Steps 1 to 5: `A₀ = F[c, a]` for generators `c` of `k` over `F` and `a` of `A` over `k`, and `B = k[B₀]` has the same local ring at the center of `V` as `B₀`. -/
theorem exists_centerLocalRing_shift (F k K : Type u) [Field F] [Field k] [Field K]
    [Algebra F k] [Algebra k K] [Algebra F K] [IsScalarTower F k K] {e n : ℕ}
    (hk : IsFunctionField F k) (he : Algebra.trdeg F k = e) (hn : Algebra.trdeg k K ≤ n)
    (V : ValuationSubring K) (hkV : ∀ c : k, algebraMap k K c ∈ V) (A : Subalgebra k K)
    (hA : IsAffineModel A) (hAV : ∀ a ∈ A, a ∈ V) (P : Subring K → Prop)
    (hM : IsFunctionField F K → Algebra.trdeg F K ≤ ((n + e : ℕ) : Cardinal) →
      ∀ A₀ : Subalgebra F K, IsAffineModel A₀ → (∀ a ∈ A₀, a ∈ V) →
      ∃ (B₀ : Subalgebra F K) (R : Subring K), A₀ ≤ B₀ ∧ IsAffineModel B₀ ∧
        (∀ b ∈ B₀, b ∈ V) ∧ (R : Set K) = centerLocalRing V B₀ ∧ P R) :
    ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
      (R : Set K) = centerLocalRing V B ∧ P R := by
  classical
  obtain ⟨tc, htc⟩ := hk
  obtain ⟨ta, hta⟩ := hA.1
  let f : k →ₐ[F] K := IsScalarTower.toAlgHom F k K
  let St : Finset K := tc.image f ∪ ta
  let A₀ : Subalgebra F K := Algebra.adjoin F (St : Set K)
  have hta₀ : ∀ x ∈ ta, x ∈ A₀ := fun x hx =>
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
  -- Step 4: an element of `k` is a fraction of `A₀` whose denominator is a unit of `V`.
  have hkA₀ : ∀ c : k, c ≠ 0 →
      ∃ a ∈ A₀, ∃ s ∈ A₀, s ≠ 0 ∧ s⁻¹ ∈ V ∧ algebraMap k K c = a / s := by
    intro c hc
    have hc' : c ∈ IntermediateField.adjoin F (tc : Set k) := htc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc'
    have hs0 : s ≠ 0 := by rintro rfl; simp at hc
    have hle : ∀ x ∈ Algebra.adjoin F (tc : Set k), f x ∈ A₀ := fun x hx => by
      refine Algebra.adjoin_mono (s := f '' (tc : Set k)) ?_ ?_
      · rintro _ ⟨y, hy, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem f hy))
      · rw [Algebra.adjoin_image]
        exact Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
    refine ⟨f a, hle a ha, f s, hle s hs, (map_ne_zero f).2 hs0, ?_, by simp [f]⟩
    rw [← map_inv₀]
    exact hkV _
  -- Steps 1 and 2: every element of `K` is a fraction of `A₀`.
  have hfrac : ∀ x : K, ∃ a ∈ A₀, ∃ s ∈ A₀, x = a / s := by
    let L₀ : IntermediateField F K := IntermediateField.adjoin F (St : Set K)
    have hA₀L : ∀ x ∈ A₀, x ∈ L₀ := fun x hx =>
      IntermediateField.algebra_adjoin_le_adjoin F _ hx
    have hkL : ∀ c : k, algebraMap k K c ∈ L₀ := fun c => by
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      obtain ⟨a, ha, s, hs, -, -, h⟩ := hkA₀ c hc
      rw [h]
      exact div_mem (hA₀L a ha) (hA₀L s hs)
    let Lk : Subalgebra k K := { L₀.toSubalgebra.toSubsemiring with algebraMap_mem' := hkL }
    have hALk : A ≤ Lk := by
      rw [← hta, Algebra.adjoin_le_iff]
      intro x hx
      exact hA₀L x (hta₀ x hx)
    intro x
    have := hA.2
    obtain ⟨y, z, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hy : (y : K) ∈ L₀ := hALk y.2
    have hz : (z : K) ∈ L₀ := hALk z.2
    exact IntermediateField.mem_adjoin_iff_div.1 (div_mem hy hz)
  have hFK : IsFunctionField F K := ⟨St, eq_top_iff.2 fun x _ => by
    obtain ⟨a, ha, s, hs, rfl⟩ := hfrac x
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin F _ ha)
      (IntermediateField.algebra_adjoin_le_adjoin F _ hs)⟩
  have htr : Algebra.trdeg F K ≤ ((n + e : ℕ) : Cardinal) := by
    rw [← trdeg_add_eq (R := F) (S := k) (A := K), he, Nat.cast_add,
      add_comm (n : Cardinal)]
    exact add_le_add_right hn _
  have hFV : ∀ c : F, algebraMap F K c ∈ V := fun c => by
    rw [IsScalarTower.algebraMap_apply F k K]
    exact hkV _
  have hA₀ : IsAffineModel A₀ := by
    refine ⟨⟨St, rfl⟩, ?_⟩
    have : FaithfulSMul A₀ K :=
      (faithfulSMul_iff_algebraMap_injective A₀ K).2 Subtype.val_injective
    refine IsFractionRing.of_field A₀ K fun z => ?_
    obtain ⟨a, ha, s, hs, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨s, hs⟩, rfl⟩
  have hA₀V : ∀ a ∈ A₀, a ∈ V := by
    let W : Subalgebra F K := { V.toSubring with algebraMap_mem' := hFV }
    have hle : A₀ ≤ W := by
      refine Algebra.adjoin_le fun x hx => ?_
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
        exact hkV c
      · exact hAV x (hta ▸ Algebra.subset_adjoin hx)
    exact fun a ha => hle ha
  -- Step 3: the hypothesis, which is Statement `M_{n+e}(F)` in the applications.
  obtain ⟨B₀, R, hAB₀, hB₀, hB₀V, hR, hreg⟩ := hM hFK htr A₀ hA₀ hA₀V
  -- Steps 4 and 5: the affine model `B = k[B₀]` has the same local ring at the center of `V`.
  let B : Subalgebra k K := Algebra.adjoin k (B₀ : Set K)
  have hB₀B : ∀ x ∈ B₀, x ∈ B := fun x hx => Algebra.subset_adjoin hx
  have hmemR : ∀ x, x ∈ centerLocalRing V B₀ → x ∈ R := fun x hx => by
    rw [← SetLike.mem_coe, hR]
    exact hx
  have hkR : ∀ c : k, algebraMap k K c ∈ R := fun c => by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    obtain ⟨a, ha, s, hs, hs0, hsV, h⟩ := hkA₀ c hc
    exact hmemR _ ⟨a, hAB₀ ha, s, hAB₀ hs, hs0, hsV, h⟩
  let Rk : Subalgebra k K := { R with algebraMap_mem' := hkR }
  have hBR : B ≤ Rk := Algebra.adjoin_le fun x hx =>
    hmemR x ⟨x, hx, 1, B₀.one_mem, one_ne_zero, by simp, (div_one x).symm⟩
  have hcenter : centerLocalRing V B = centerLocalRing V B₀ := by
    refine Set.Subset.antisymm ?_ fun z ⟨a, ha, s, hs, hs0, hsV, h⟩ =>
      ⟨a, hB₀B a ha, s, hB₀B s hs, hs0, hsV, h⟩
    rintro z ⟨a, ha, s, hs, hs0, hsV, rfl⟩
    have hsR : s ∈ centerLocalRing V B₀ := by
      rw [← hR]
      exact hBR hs
    have hsR' : s⁻¹ ∈ R := by
      obtain ⟨b, hb, t, ht, ht0, htV, rfl⟩ := hsR
      have hb0 : b ≠ 0 := by rintro rfl; simp at hs0
      refine hmemR _ ⟨t, ht, b, hb, hb0, ?_, by rw [inv_div]⟩
      have hb : b⁻¹ = (b / t)⁻¹ * t⁻¹ := by field_simp
      rw [hb]
      exact mul_mem hsV htV
    rw [← hR, SetLike.mem_coe, div_eq_mul_inv]
    exact R.mul_mem (hBR ha) hsR'
  have hAB : A ≤ B := by
    rw [← hta, Algebra.adjoin_le_iff]
    exact fun x hx => hB₀B x (hAB₀ (hta₀ x hx))
  have hB : IsAffineModel B := by
    obtain ⟨tB, htB⟩ := hB₀.1
    refine ⟨⟨tB, ?_⟩, ?_⟩
    · show Algebra.adjoin k (tB : Set K) = Algebra.adjoin k (B₀ : Set K)
      rw [← htB, Algebra.adjoin_adjoin_of_tower]
    have := hB₀.2
    have : FaithfulSMul B K :=
      (faithfulSMul_iff_algebraMap_injective B K).2 Subtype.val_injective
    refine IsFractionRing.of_field B K fun z => ?_
    obtain ⟨x, y, -, h⟩ := IsFractionRing.div_surjective (A := B₀) z
    exact ⟨⟨x, hB₀B _ x.2⟩, ⟨y, hB₀B _ y.2⟩, h.symm⟩
  have hBV : ∀ b ∈ B, b ∈ V := by
    let W : Subalgebra k K := { V.toSubring with algebraMap_mem' := hkV }
    have hle : B ≤ W := Algebra.adjoin_le fun x hx => hB₀V x hx
    exact fun b hb => hle hb
  exact ⟨B, R, hAB, hB, hBV, hR.trans hcenter.symm, hreg⟩

/-- **Theorem 17.6.3**, the shift for Statement M, in the form of the book. Let `F` be a field, `k ⊇ F` a field finitely generated over `F` with `trdeg_F k = e`, and `n ≥ 0`. If `M_{n+e}(F)` holds, then `M_n(k)` holds; in both, the elements of `Ψ` are units times Laurent monomials in `rr(V)` members of a regular system of parameters. The valuation ring `V` and the local ring at its center do not change, so neither does `rr(V)`. The book asks that `F` be perfect; the proof does not use it. -/
theorem monomializationRatRank_shift (F k : Type u) [Field F] [Field k] [Algebra F k] {e n : ℕ}
    (hk : IsFunctionField F k) (he : Algebra.trdeg F k = e)
    (hM : RankOneMonomializationRatRankOver F (n + e)) : RankOneMonomializationRatRankOver k n := by
  intro K _ _ _ hn V hV hkV A hA hAV Ψ hΨ
  let : Algebra F K := ((algebraMap k K).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact exists_centerLocalRing_shift F k K hk he hn V hkV A hA hAV _ fun hFK htr A₀ hA₀ hA₀V =>
    hM K hFK htr V hV (fun c => hkV (algebraMap F k c)) A₀ hA₀ hA₀V Ψ hΨ

/-- Theorem 17.6.3 for the weaker form `RankOneMonomializationOver` of Statement M, with a monomial in all members of the regular system of parameters. -/
theorem monomialization_shift (F k : Type u) [Field F] [Field k] [Algebra F k] {e n : ℕ}
    (hk : IsFunctionField F k) (he : Algebra.trdeg F k = e)
    (hM : RankOneMonomializationOver F (n + e)) : RankOneMonomializationOver k n := by
  intro K _ _ _ hn V hV hkV A hA hAV Ψ hΨ
  let : Algebra F K := ((algebraMap k K).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact exists_centerLocalRing_shift F k K hk he hn V hkV A hA hAV _ fun hFK htr A₀ hA₀ hA₀V =>
    hM K hFK htr V hV (fun c => hkV (algebraMap F k c)) A₀ hA₀ hA₀V Ψ hΨ

/-- **Corollary 17.6.4**, Statement M over a field finitely generated over a perfect field, in the form of the book. Let `F` be a perfect field of characteristic `p`, let `k ⊇ F` be a field finitely generated over `F` with `trdeg_F k = r`, and let `n ≥ 0`. If Statements O and X hold over `F` in transcendence degree `d` for `1 ≤ d ≤ n + r - 1` and Statement `T_{n+r}` holds over `F`, then `M_n(k)` holds: the elements of `Ψ` are units times Laurent monomials in `rr(V)` members of a regular system of parameters. It is Theorem 17.5.1 for `n + r` (`monomializationRatRank_of_perfect`) followed by Theorem 17.6.3 (`monomializationRatRank_shift`). -/
theorem monomializationRatRank_of_finiteType_over_perfect {p n r : ℕ} [Fact p.Prime]
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r)
    (hOX : ∀ d, 1 ≤ d → d ≤ n + r - 1 → StatementO F p d ∧ StatementX F p d)
    (hT : StatementT F (n + r)) :
    RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_shift F k hk hr (monomializationRatRank_of_perfect F hOX hT)

/-- Corollary 17.6.4 in the weaker form `RankOneMonomializationOver`, with a monomial in all members of the regular system of parameters, which is the form that Theorem 22.1.4 uses. -/
theorem monomialization_of_finiteType_over_perfect {p n r : ℕ} [Fact p.Prime] (F k : Type u)
    [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k] (hk : IsFunctionField F k)
    (hr : Algebra.trdeg F k = r)
    (hOX : ∀ d, 1 ≤ d → d ≤ n + r - 1 → StatementO F p d ∧ StatementX F p d)
    (hT : StatementT F (n + r)) :
    RankOneMonomializationOver k n :=
  (monomializationRatRank_of_finiteType_over_perfect F k hk hr hOX hT).rankOneMonomializationOver

/-- Corollary 17.6.4 for every field finitely generated over a perfect field, with Statements O, X and T in every transcendence degree, as the book states it. Let `F` be a perfect field of characteristic `p` and `k ⊇ F` a field finitely generated over `F`. If Statements O and X hold over `F` in every transcendence degree `d ≥ 1` and Statement T holds over `F` in every transcendence degree, then `M_n(k)` holds in the form of the book for every `n`. The transcendence degree `r` of `k` over `F` is finite, and `monomializationRatRank_of_finiteType_over_perfect` applies. -/
theorem monomializationRatRank_of_isFunctionField_of_perfect {p : ℕ} [Fact p.Prime] (n : ℕ)
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hOX : ∀ d, 1 ≤ d → StatementO F p d ∧ StatementX F p d)
    (hT : ∀ m, StatementT F m) :
    RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_of_finiteType_over_perfect F k hk
    (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0_of_isFunctionField hk)).symm
    (fun d hd _ => hOX d hd) (hT _)

/-- **The field `monomialization` of `PatchedKernelsInDim` from Question 25.2.4.** Assume Statements O and X in every transcendence degree `d ≥ 1` and Statement T in every transcendence degree over every perfect field of characteristic `p`. Then a positive answer to Question 25.2.4 for `n` (`QuestionMonomializationFFinite p n`) gives Statement M over every F-finite field of characteristic `p` (`RankOneMonomializationFFiniteInDim p n`).

An F-finite field `k` is either finitely generated over a perfect subfield `F`, and then Corollary 17.6.4 gives `M_n(k)` (`monomializationRatRank_of_isFunctionField_of_perfect`), or it is not, and then Question 25.2.4 asks for `M_n(k)`. The book leaves Question 25.2.4 open (Remark 17.6.5), so this is all that Part IV gives for the field. -/
theorem rankOneMonomializationFFiniteInDim_of_question {p n : ℕ} [Fact p.Prime]
    (hOX : ∀ (F : Type u) [Field F] [PerfectField F] [CharP F p],
      ∀ d, 1 ≤ d → StatementO F p d ∧ StatementX F p d)
    (hT : ∀ (F : Type u) [Field F] [PerfectField F] [CharP F p], ∀ m, StatementT F m)
    (hQ : QuestionMonomializationFFinite.{u} p n) : RankOneMonomializationFFiniteInDim.{u} p n := by
  intro k _ _ hk
  by_cases hfg : ∃ F : Subfield k, PerfectField F ∧ IsFunctionField F k
  · obtain ⟨F, _, hFk⟩ := hfg
    have : CharP F p := (algebraMap F k).charP (algebraMap F k).injective p
    exact (monomializationRatRank_of_isFunctionField_of_perfect n F k hFk (hOX F)
      (hT F)).rankOneMonomializationOver
  · exact (hQ k hk fun F hF hFk => hfg ⟨F, hF, hFk⟩).rankOneMonomializationOver

/-- **Item M1**, Corollary 17.6.4 from Statement T alone, in the form of the book. Let `F` be a perfect field of characteristic `p` and `k ⊇ F` a field finitely generated over `F` with `trdeg_F k = r`. Statements O and X over perfect fields of characteristic `p` are the hypotheses `hO` and `hX`, of the types of `statementO_of_perfect` and `statementX_of_perfect`. If `T_{n+r}` holds over `F`, then `M_n(k)` holds. -/
theorem monomializationRatRank_of_finiteType_over_perfect_of_statementT {p n r : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r) (hT : StatementT F (n + r)) :
    RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_of_finiteType_over_perfect F k hk hr
    (fun d _ _ => ⟨hO F d, hX F d⟩) hT

/-- Item M1, Corollary 17.6.4 from Statement T alone, in the weaker form `RankOneMonomializationOver`, with the hypotheses of `monomializationRatRank_of_finiteType_over_perfect_of_statementT`. -/
theorem monomialization_of_finiteType_over_perfect_of_statementT {p n r : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hr : Algebra.trdeg F k = r) (hT : StatementT F (n + r)) :
    RankOneMonomializationOver k n :=
  (monomializationRatRank_of_finiteType_over_perfect_of_statementT hO hX F k hk hr
    hT).rankOneMonomializationOver

/-- Item M1, Corollary 17.6.4 from Statement T alone, with the transcendence degree of `k` over `F` left free: Statement T over the perfect field `F` in every dimension gives `M_n(k)` in the form of the book for every field `k` finitely generated over `F`, with Statements O and X over perfect fields as the hypotheses `hO` and `hX`. -/
theorem monomializationRatRank_of_isFunctionField_of_perfect_of_statementT {p : ℕ}
    [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (n : ℕ) (F k : Type u) [Field F] [PerfectField F] [CharP F p] [Field k] [Algebra F k]
    (hk : IsFunctionField F k) (hT : ∀ m, StatementT F m) :
    RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_of_isFunctionField_of_perfect n F k hk
    (fun d _ => ⟨hO F d, hX F d⟩) hT

/-- Item M1 for the field `monomialization` of `PatchedKernelsInDim`: Statement T over every perfect field of characteristic `p` and a positive answer to Question 25.2.4 give Statement M over every F-finite field of characteristic `p`, with Statements O and X over perfect fields as the hypotheses `hO` and `hX`. -/
theorem rankOneMonomializationFFiniteInDim_of_question_of_statementT {p n : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (hT : ∀ (F : Type u) [Field F] [PerfectField F] [CharP F p], ∀ m, StatementT F m)
    (hQ : QuestionMonomializationFFinite.{u} p n) : RankOneMonomializationFFiniteInDim.{u} p n :=
  rankOneMonomializationFFiniteInDim_of_question (fun F _ _ _ d _ => ⟨hO F d, hX F d⟩) hT hQ

section AbsolutelyThick

open NNReal Singularity.Algebra

variable {K : Type*} [Field K]

/-- Over a perfect subfield `k` of `K`, a valuation of `K` is thick over `k` if and only if it is absolutely thick (Definition 17.6.1). Every additive derivation `D` of `K` kills the image of `k`: an element of `k` is `c = d^p`, and `D(d^p) = p d^{p-1} D d = 0`. -/
theorem isThick_iff_isAbsolutelyThick (k : Type*) [Field k] [Algebra k K] (p : ℕ) [ExpChar k p]
    [PerfectRing k p] [CharP K p] (v : Valuation K ℝ≥0) :
    IsThick k v ↔ IsAbsolutelyThick v := by
  refine ⟨fun h D => ?_, IsAbsolutelyThick.isThick k⟩
  let D' : Derivation k K K := Derivation.mk'
    { toFun := D, map_add' := D.map_add
      map_smul' := fun c g => by
        obtain ⟨d, rfl⟩ := surjective_frobenius k p c
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, frobenius_def, map_pow,
          D.leibniz, D.leibniz_pow]
        simp [nsmul_eq_mul] }
    fun a b => D.leibniz a b
  exact h D'

variable {k : Type*} [Field k] [Algebra k K] {p : ℕ} [ExpChar k p] [PerfectRing k p] [CharP K p]
  [NeZero p] {B : Finset K} (hB : IsPBasis k p B)

/-- **Proposition 17.6.2(a)**, the forms (i), (v) and (vi). Let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`, so that `B` is a `p`-basis of `K`, and write `g = ∑_α c_α B^α` with `c_α ∈ k K^p = K^p`. The following are equivalent: (vi) `v` is absolutely thick; (v) the partial derivatives `∂_b`, `b ∈ B`, are bounded; (i) there is a constant `C` with `|c_α B^α| ≤ C |g|` for all `g` and `α`, which is the book's `|∑_α c_α B^α| ≥ C⁻¹ max_α |c_α B^α|`. It is `Singularity.isThick_tfae` with `isThick_iff_isAbsolutelyThick`. -/
theorem isAbsolutelyThick_tfae (v : Valuation K ℝ≥0) :
    List.TFAE [IsAbsolutelyThick v,
      ∀ b : B, ∃ C : ℝ≥0, ∀ g, v (pBasisPartial hB b g) ≤ C * v g,
      ∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
        v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * v g] := by
  have h := isThick_tfae hB v
  rwa [isThick_iff_isAbsolutelyThick k p v] at h

omit [ExpChar k p] in
open Classical in
/-- Proposition 17.6.2(a), the two shapes of form (i). For a valuation `v` of `K` and a finite `p`-basis `B` of `K` over a perfect subfield `k`, write `g = ∑_α c_α B^α` with `c_α ∈ k K^p = K^p`. There is a constant `C` with `|c_α B^α| ≤ C |g|` for all `g` and `α` exactly when there is `C > 0` with `|∑_α c_α^p B^α| ≥ C max_α |c_α^p B^α|` for all families `(c_α)` in `K`, which is the book's form (i). -/
theorem exists_repr_le_iff (v : Valuation K ℝ≥0) :
    (∃ C : ℝ≥0, ∀ (g : K) (α : B → Fin p),
        v (((Module.Basis.mk hB.1 hB.2).repr g α : K) * pMonomial B α) ≤ C * v g) ↔
      ∃ C : ℝ≥0, 0 < C ∧ ∀ c : (B → Fin p) → K,
        C * Finset.univ.sup (fun α => v (c α ^ p * pMonomial B α)) ≤
          v (∑ α, c α ^ p * pMonomial B α) := by
  have : Fact p.Prime := CharP.char_is_prime_of_pos K p
  have : CharP k p := (algebraMap k K).charP (algebraMap k K).injective p
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(C + 1)⁻¹, by positivity, fun c => ?_⟩
    rw [inv_mul_le_iff₀ (by positivity)]
    refine Finset.sup_le fun α _ => ?_
    have := hC (∑ β, c β ^ p * pMonomial B β) α
    rw [pBasis_repr_sum_pow hB] at this
    exact this.trans (mul_le_mul_of_nonneg_right le_self_add zero_le)
  · rintro ⟨C, hC0, hC⟩
    refine ⟨C⁻¹, fun g α => ?_⟩
    have hpow : ∀ β, ∃ d : K, d ^ p = ((Module.Basis.mk hB.1 hB.2).repr g β : K) := fun β => by
      obtain ⟨d, hd⟩ := RingHom.mem_range.1
        ((pSubring_eq_frobenius_range (k := k)).le ((Module.Basis.mk hB.1 hB.2).repr g β).2)
      exact ⟨d, by rwa [frobenius_def] at hd⟩
    choose d hd using hpow
    have hg : ∑ β, d β ^ p * pMonomial B β = g := by
      simp only [hd]
      convert sum_pBasis_repr hB g
    have h1 := hC d
    rw [hg] at h1
    rw [le_inv_mul_iff₀ hC0, ← hd]
    refine le_trans ?_ h1
    gcongr
    exact Finset.le_sup (f := fun β => v (d β ^ p * pMonomial B β)) (Finset.mem_univ α)

open Classical in
/-- **Proposition 17.6.2(a).** Let `K` be a field of characteristic `p` with a nontrivial valuation `v : K → ℝ≥0` and completion `K̂`, and let `B` be a finite `p`-basis of `K` over a perfect subfield `k`, for instance `𝔽_p`, so that `B` is a `p`-basis of `K`. The following are equivalent:
(i) there is `C > 0` with `|∑_α c_α^p B^α| ≥ C max_α |c_α^p B^α|` for all families `(c_α)` in `K`;
(ii) `[K̂ : K̂^p] = [K : K^p]`;
(iii) the `p`-monomials `B^α` are linearly independent over `K̂^p`, that is, `K ⊗_{K^p} K̂^p → K̂` is injective;
(iv) `K̂/K` is separable in the sense of Definition 3.2.2;
(v) the partial derivatives `∂_b`, `b ∈ B`, are bounded;
(vi) `v` is absolutely thick. -/
theorem isAbsolutelyThick_tfae_completion [Valued K ℝ≥0]
    [(Valued.v : Valuation K ℝ≥0).IsNontrivial] :
    List.TFAE [
      ∃ C : ℝ≥0, 0 < C ∧ ∀ c : (B → Fin p) → K,
        C * Finset.univ.sup (fun α => Valued.v (c α ^ p * pMonomial B α)) ≤
          Valued.v (∑ α, c α ^ p * pMonomial B α),
      Module.finrank (pthPowers (UniformSpace.Completion K) p) (UniformSpace.Completion K) =
        Module.finrank (pthPowers K p) K,
      LinearIndependent (pthPowers (UniformSpace.Completion K) p)
        fun α : B → Fin p => ((pMonomial B α : K) : UniformSpace.Completion K),
      MacLaneCriterion.PreservesPIndep p K (UniformSpace.Completion K),
      ∀ b : B, ∃ C : ℝ≥0, ∀ g, Valued.v (pBasisPartial hB b g) ≤ C * Valued.v g,
      IsAbsolutelyThick (Valued.v : Valuation K ℝ≥0)] := by
  have : Fact p.Prime := CharP.char_is_prime_of_pos K p
  have h := isAbsolutelyThick_tfae hB (Valued.v : Valuation K ℝ≥0)
  tfae_have 1 → 3 := fun ⟨_, hC0, hC⟩ =>
    ValuedCompletion.linearIndependent_of_le (fun α => hB.1.ne_zero α) hC0 hC
  tfae_have 3 → 1 := ValuedCompletion.exists_le_of_linearIndependent
  tfae_have 2 ↔ 3 := ValuedCompletion.finrank_eq_iff hB
  tfae_have 3 ↔ 4 := ValuedCompletion.linearIndependent_iff_preservesPIndep hB
  tfae_have 6 ↔ 5 := h.out 1 2
  tfae_have 6 ↔ 1 := (h.out 1 3).trans (exists_repr_le_iff hB _)
  tfae_finish

end AbsolutelyThick

end Singularity.Monomialization
