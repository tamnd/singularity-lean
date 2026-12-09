/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.Main
import Singularity.Monomialization.PBasis.MacLane

/-!
# A field of corank `0` with separable residue field is separable

Let `k` be a field and `K ⊆ Ω` a function field of corank `0` whose residue field is separably generated over `k`. Then `K` is separably generated over `k`. In characteristic `0` this is automatic, since `k` is perfect, so the work is in characteristic `p`. This is the step of the proof of Theorem 4.3.3 of Volume 10 of the handbook (Knaf and Kuhlmann) that passes from rank one to higher rank: there the field `K` of a rank one valuation is the residue field of a coarser valuation.

## The proof

In characteristic `p`, separability is Definition 3.2.2 of Volume 10, `PreservesPIndep p k K`. Let `κ₀` and `x₁, …, x_r` be a normal form of `K` (Proposition 13.4.2). The field `κ₀` is isomorphic to the residue field of `K`, so it is separably generated, hence separable. Each `x_{i+1}` is a Gauss element over `F_i = κ₀(x₁, …, x_i)`, so it is transcendental over `F_i`, and `F_{i+1} / F_i` is purely transcendental, hence separable. So `K_0 = F_r` is separable over `k`. The henselization `K_0^h` is separable algebraic over `K_0`, so it is separable over `k`. By Corollary 13.4.4, `K ⊆ K^h = K_0^h`, and a subfield of a separable extension is separable. Last, `K` is finitely generated, so the criterion of Mac Lane gives a separating transcendence basis of `K`.

## Main results

* `Singularity.Monomialization.preservesPIndep_of_algHom`: a subfield of a separable extension is separable.
* `Singularity.Monomialization.isSeparablyGenerated_of_preservesPIndep`: a finitely generated separable extension is separably generated, by the criterion of Mac Lane.
* `Singularity.Monomialization.isSeparablyGenerated_of_algHom`: a finitely generated subfield of a separably generated extension is separably generated, in every characteristic.
* `Singularity.Monomialization.preservesPIndep_adjoinOne`: adjoining a transcendental element keeps separability.
* `Singularity.Monomialization.preservesPIndep_henselizationIn`: the henselization of a separable field is separable.
* `Singularity.Monomialization.isSeparablyGenerated_of_corank_eq_zero`: a function field in `Ω` of corank `0` whose residue field is separably generated over `k` is separably generated over `k`, in every characteristic.
-/

open Singularity.Algebra.MacLaneCriterion

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}

/-- **A subfield of a separable extension is separable.** If `L' / K` keeps the linear independence over the `p`-th powers and `L` embeds into `L'` over `K`, then so does `L / K`. -/
theorem preservesPIndep_of_algHom {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L]
    [Algebra K L'] (f : L →ₐ[K] L') (h : PreservesPIndep p K L') : PreservesPIndep p K L :=
  fun B hB y hy b hb => f.toRingHom.injective <| by
    rw [map_zero]
    refine h B hB (fun c => f (y c)) ?_ b hb
    simpa only [map_sum, map_mul, map_pow, AlgHom.commutes, map_zero] using congrArg f hy

/-- **The criterion of Mac Lane for a finitely generated extension.** If `L / K` is finitely generated and separable in the sense of Definition 3.2.2, then it has a separating transcendence basis. -/
theorem isSeparablyGenerated_of_preservesPIndep [hp : Fact p.Prime] {K L : Type*} [Field K]
    [Field L] [Algebra K L] [CharP K p] [Algebra.EssFiniteType K L] (h : PreservesPIndep p K L) :
    Algebra.IsSeparablyGenerated K L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType
      p hp.out fun s hs => linearIndependent_pow_of_preservesPIndep h hs
  exact ⟨⟨s, hs, hsep⟩⟩

/-- **A finitely generated subfield of a separably generated extension is separably generated.** Let `L / K` be separably generated and let `F / K` be finitely generated with a `K`-embedding into `L`. Then `F / K` is separably generated. In characteristic `p` this is the criterion of Mac Lane; in characteristic `0` the field `K` is perfect. -/
theorem isSeparablyGenerated_of_algHom {K L F : Type*} [Field K] [Field L] [Field F]
    [Algebra K L] [Algebra K F] [Algebra.EssFiniteType K F] [Algebra.IsSeparablyGenerated K L]
    (f : F →ₐ[K] L) : Algebra.IsSeparablyGenerated K F := by
  obtain ⟨q, _⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K q with hq | rfl
  · have : Fact q.Prime := ⟨hq⟩
    exact isSeparablyGenerated_of_preservesPIndep <| preservesPIndep_of_algHom f <|
      Singularity.preservesPIndep_iff_isTranscendentalSeparable.2
        (Singularity.isTranscendentalSeparable_of_isSeparablyGenerated (p := q))
  · have := CharP.charP_to_charZero K
    infer_instance

/-- A subfield `F ⊆ F'` of `Ω` is separable over `k` if `F'` is. -/
theorem preservesPIndep_of_le {F F' : IntermediateField k (HahnSeries ℝ κ)} (h : F ≤ F')
    (hF' : PreservesPIndep p k F') : PreservesPIndep p k F :=
  preservesPIndep_of_algHom (IntermediateField.inclusion h) hF'

/-- Let `F ⊆ Ω` be separable over `k` and `E ⊇ F` a subfield of `Ω` separable over `F`. Then `E` is separable over `k`. -/
theorem preservesPIndep_restrictScalars {F : IntermediateField k (HahnSeries ℝ κ)}
    {E : IntermediateField F (HahnSeries ℝ κ)} (hF : PreservesPIndep p k F)
    (hE : PreservesPIndep p F E) : PreservesPIndep p k (E.restrictScalars k) :=
  preservesPIndep_of_algHom
    { toFun := fun x => ⟨x.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl } (hF.trans hE)

/-- **A purely transcendental step is separable.** If `F ⊆ Ω` is separable over `k` and `a` is transcendental over `F`, then `F(a)` is separable over `k`. -/
theorem preservesPIndep_adjoinOne [hp : Fact p.Prime] [CharP k p] {F : IntermediateField k (HahnSeries ℝ κ)}
    {a : HahnSeries ℝ κ} (hF : PreservesPIndep p k F) (ha : Transcendental F a) :
    PreservesPIndep p k (adjoinOne F a) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hS : AlgebraicIndependent F ((↑) : ({a} : Set (HahnSeries ℝ κ)) → HahnSeries ℝ κ) :=
    (algebraicIndependent_singleton_iff ⟨a, rfl⟩).2 ha
  refine preservesPIndep_of_le ?_ (preservesPIndep_restrictScalars hF (preservesPIndep_adjoin hS))
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro _ (hc | ⟨_, rfl⟩)
  · exact (IntermediateField.adjoin F {a}).algebraMap_mem ⟨_, hc⟩
  · exact IntermediateField.subset_adjoin F {a} rfl

/-- **The henselization of a separable field is separable.** If `F ⊆ Ω` is separable over `k`, then so is `F^h`, since `F^h` is separable algebraic over `F`. -/
theorem preservesPIndep_henselizationIn [hp : Fact p.Prime] [CharP k p] {F : IntermediateField k (HahnSeries ℝ κ)}
    (hF : PreservesPIndep p k F) : PreservesPIndep p k (henselizationIn F) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP (separableClosure F (HahnSeries ℝ κ)) p :=
    charP_of_injective_algebraMap (algebraMap F (separableClosure F (HahnSeries ℝ κ))).injective p
  have hE : PreservesPIndep p F (separableClosure F (HahnSeries ℝ κ)) :=
    preservesPIndep_of_linearIndependent_pow fun s hs => by
      simpa only [pow_one] using hs.map_pow_expChar_pow_of_isSeparable p 1
  refine preservesPIndep_of_le (fun x hx => ?_) (preservesPIndep_restrictScalars hF hE)
  rw [henselizationIn_eq, Singularity.henselization, IntermediateField.mem_restrictScalars] at hx
  exact henselizationOver_le_separableClosure _ hx

/-- **A function field of corank `0` with separable residue field is separable.** Let `Ω` be algebraically closed, and let `K ⊆ Ω` be a function field of corank `0` whose residue field is separably generated over `k`. Then `K` is separably generated over `k`. The normal form `κ₀(x₁, …, x_r)` of `K` is separable over `k`: `κ₀` is isomorphic to the residue field of `K`, and each `x_{i+1}` is transcendental over `κ₀(x₁, …, x_i)`. So in characteristic `p` its henselization, which contains `K` by Corollary 13.4.4, is separable over `k`, and the criterion of Mac Lane gives a separating transcendence basis of `K`. In characteristic `0` the field `k` is perfect and `K` is finitely generated. -/
theorem isSeparablyGenerated_of_corank_eq_zero [IsAlgClosed (HahnSeries ℝ κ)]
    {K : IntermediateField k (HahnSeries ℝ κ)} [Algebra.IsSeparablyGenerated k (residueField K)]
    (hK : K.FG) (h0 : corank K = 0) : Algebra.IsSeparablyGenerated k K := by
  have := IntermediateField.essFiniteType_iff.2 hK
  obtain ⟨p, _⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  swap
  · have := CharP.charP_to_charZero k
    infer_instance
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨κ₀, x, h⟩ := exists_isNormalForm_of_isSeparablyGenerated hK h0
  have heq := h.henselizationIn_gaussTower_eq hK h0
  -- `κ₀` is isomorphic to its residue field `κ_K`, so it is separable over `k`.
  have : Algebra.IsSeparablyGenerated k (residueField κ₀) := by
    rw [h.residueField_eq]
    infer_instance
  have := isSeparablyGenerated_of_trivial h.absVal_eq_one
  have hκ₀ : PreservesPIndep p k κ₀ := Singularity.preservesPIndep_iff_isTranscendentalSeparable.2
    (Singularity.isTranscendentalSeparable_of_isSeparablyGenerated (p := p))
  -- Each step `F_{n+1} = F_n(x_n)` of the tower is purely transcendental.
  have htower : ∀ n ≤ (ratRank K).toNat, PreservesPIndep p k (gaussTower κ₀ x n) := by
    intro n hn
    induction n with
    | zero => exact hκ₀
    | succ n ih =>
      rw [gaussTower_succ]
      exact preservesPIndep_adjoinOne (ih (by omega)) (transcendental_of_isGaussTuple
        (isGaussTuple_gaussTower h.absVal_eq_one h.linearIndependent (by omega))
        (ne_zero_of_linearIndependent_order h.linearIndependent (by omega)))
  have hKs : PreservesPIndep p k K := preservesPIndep_of_le (le_henselizationIn K)
    (heq ▸ preservesPIndep_henselizationIn (htower _ le_rfl))
  -- The criterion of Mac Lane.
  exact isSeparablyGenerated_of_preservesPIndep hKs

end Singularity.Monomialization
