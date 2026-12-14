/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.StratumBlowupWeights
import Singularity.Scheme.BlowupStratumGowardTransfer
import Singularity.Surface.Blowup.UniversalGlue

/-!
# Proposition 6.3.7(4): the Goward step and the induction

This file proves the core of Goward's theorem, Proposition 6.3.7(4) of Volume 10 of the handbook, for two snc pairs `π_a` and `π_b` on a quasi-compact scheme with the same support `D`: after finitely many blowups of strata of `D` and of its preimages, the two ideals are comparable at every point.

Let `η` be a Goward centre of largest weight, with components `D_k` and `D_l`, `c_k > 0 > c_l`, and let `ρ : W ⟶ X` be the blowup of the closure of `η`, with exceptional divisor `E`. A Goward centre of `W` off `E` is the image of a Goward centre of `X` other than `η`, with the same weight, since `ρ` is an isomorphism off `E`. A Goward centre `ζ` of `W` on `E` has the components `E` and the strict transform `D_j'` of some `D_j` through `ρ ζ`, with `c_E = c_k + c_l` and `c_{D_j'} = c_j`. The stratum of `D_k ∩ D_j` or of `D_j ∩ D_l` near `ρ ζ` is a Goward centre of `X`, so its weight is at most that of `η`, and the weight of `ζ` is smaller. So the multiset of the weights drops in the Dershowitz-Manna order, which is well founded.

## Main definitions

* `Singularity.IsStratumBlowupSeq`: a finite sequence of blowups of strata of the preimages of `D`.

## Main results

* `Singularity.IsBlowup.gowardMeasure_comap_lt`: the multiset of the weights drops.
* `Singularity.IsSncPair.exists_isStratumBlowupSeq_le_or_le`: after finitely many blowups of strata, `π_a` and `π_b` are comparable at every point.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

/-- The multiset form of the decrease. Let `ψ` send the members `b` of `B` with `p b` injectively into `A \ {a₀}`, preserving the weights, and let every other member of `B` weigh less than `a₀`. Then the weights of `B` are below the weights of `A` in the Dershowitz-Manna order. -/
theorem isDershowitzMannaLT_map_of_injOn {α β γ : Type*} [Preorder γ] {A : Finset α}
    {B : Finset β} {w : α → γ} {w' : β → γ} {a₀ : α} {p : β → Prop} {ψ : β → α}
    (ha₀ : a₀ ∈ A) (hoff : ∀ b ∈ B, p b → ψ b ∈ A ∧ ψ b ≠ a₀ ∧ w (ψ b) = w' b)
    (hinj : ∀ b ∈ B, ∀ b' ∈ B, p b → p b' → ψ b = ψ b' → b = b')
    (hon : ∀ b ∈ B, ¬ p b → w' b < w a₀) :
    Multiset.IsDershowitzMannaLT (B.val.map w') (A.val.map w) := by
  classical
  have hinj' : Set.InjOn ψ (B.filter p : Set β) := fun b hb b' hb' h => by
    rw [Finset.mem_coe, Finset.mem_filter] at hb hb'
    exact hinj b hb.1 b' hb'.1 hb.2 hb'.2 h
  have hsub : (B.filter p).image ψ ⊆ A.erase a₀ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hbB, hbp⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_erase.mpr ⟨(hoff b hbB hbp).2.1, (hoff b hbB hbp).1⟩
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp
    (Multiset.map_le_map (f := w) (Finset.val_le_iff.mpr hsub))
  have e : (B.filter p).val.map w' = ((B.filter p).image ψ).val.map w := by
    rw [Finset.image_val_of_injOn hinj', Multiset.map_map]
    exact Multiset.map_congr rfl fun b hb =>
      (hoff b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).2.2.symm
  refine ⟨(B.filter p).val.map w', (B.filter (fun b => ¬ p b)).val.map w', w a₀ ::ₘ u,
    Multiset.cons_ne_zero, ?_, ?_, ?_⟩
  · rw [← Multiset.map_add, Finset.filter_val, Finset.filter_val, Multiset.filter_add_not]
  · rw [e, Multiset.add_cons, ← hu, Finset.erase_val, ← Multiset.map_cons,
      Multiset.cons_erase (Finset.mem_val.mpr ha₀)]
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hy
    rw [Finset.mem_val, Finset.mem_filter] at hb
    exact ⟨w a₀, Multiset.mem_cons.mpr (Or.inl rfl), hon b hb.1 hb.2⟩

variable {X : Scheme.{u}}

/-- The support of the ideal of the closure of `Z` is the closure of `Z`. -/
theorem coe_support_componentIdeal (Z : Set X) :
    ((componentIdeal Z).support : Set X) = closure Z := by
  rw [componentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

/-! ### Sequences of blowups of strata -/

/-- `f : Y ⟶ X` is the composite of a sequence `Y = X_m ⟶ ⋯ ⟶ X_0 = X` of blowups of strata (Proposition 6.3.7(4) of Volume 10). With `D_0 = V(π)` and `D_l` the preimage of `D` on `X_l`, the scheme `X_{l+1}` is the blowup of `X_l` along the closure of the generic point `η` of a stratum of `D_l`. We ask for at least two components of `D_l` through `η`.

* `refl`: the empty sequence.
* `blowup`: one more blowup `q : Z ⟶ Y` of a stratum of the preimage `V(π 𝒪_Y)` of `D`. -/
inductive IsStratumBlowupSeq (π : X.IdealSheafData) : {Y : Scheme.{u}} → (Y ⟶ X) → Prop
  | refl : IsStratumBlowupSeq π (𝟙 X)
  | blowup {Y Z : Scheme.{u}} {f : Y ⟶ X} (h : IsStratumBlowupSeq π f) {η : Y}
      (hη : IsStratumPoint (π.comap f) η) (hη2 : 2 ≤ (componentsThrough (π.comap f) η).ncard)
      (q : Z ⟶ Y) (hq : IsBlowup q (componentIdeal {η})) : IsStratumBlowupSeq π (q ≫ f)

namespace IsStratumBlowupSeq

variable {π π' : X.IdealSheafData}

/-- A sequence of blowups of strata followed by a sequence of blowups of strata of the preimage of the boundary is a sequence of blowups of strata. -/
theorem trans {Y Z : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ Y} (hf : IsStratumBlowupSeq π f)
    (hg : IsStratumBlowupSeq (π.comap f) g) : IsStratumBlowupSeq π (g ≫ f) := by
  induction hg with
  | refl => rwa [Category.id_comp]
  | blowup _ hη hη2 q hq ih =>
    rw [← Scheme.IdealSheafData.comap_comp] at hη hη2
    rw [Category.assoc]
    exact ih.blowup hη hη2 q hq

/-- The blowup of a stratum with at least two components through its generic point is a sequence of blowups of strata. -/
theorem single {η : X} (hη : IsStratumPoint π η) (hη2 : 2 ≤ (componentsThrough π η).ncard)
    {W : Scheme.{u}} {ρ : W ⟶ X} (hρ : IsBlowup ρ (componentIdeal {η})) :
    IsStratumBlowupSeq π ρ := by
  have h := (IsStratumBlowupSeq.refl (π := π)).blowup (η := η)
    (by rwa [Scheme.IdealSheafData.comap_id]) (by rwa [Scheme.IdealSheafData.comap_id]) ρ hρ
  rwa [Category.comp_id] at h

/-- Only the support of `π` matters. -/
theorem of_support_eq {Y : Scheme.{u}} {f : Y ⟶ X} (h : IsStratumBlowupSeq π f)
    (hs : π.support = π'.support) : IsStratumBlowupSeq π' f := by
  induction h with
  | refl => exact .refl
  | @blowup Y Z f _ η hη hη2 q hq ih =>
    have hs' : (π.comap f).support = (π'.comap f).support := by
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap, hs]
    exact ih.blowup ((isStratumPoint_congr hs').1 hη) (by rwa [← componentsThrough_congr hs'])
      q hq

/-- The source of a sequence of blowups of strata of a locally Noetherian scheme is locally Noetherian. -/
theorem isLocallyNoetherian [IsLocallyNoetherian X] {Y : Scheme.{u}} {f : Y ⟶ X}
    (h : IsStratumBlowupSeq π f) : IsLocallyNoetherian Y := by
  induction h with
  | refl => infer_instance
  | blowup _ _ _ _ hq _ => exact hq.locallyNoetherian

/-- The source of a sequence of blowups of strata of a quasi-compact scheme is quasi-compact, since blowups are proper. -/
theorem compactSpace [CompactSpace X] {Y : Scheme.{u}} {f : Y ⟶ X}
    (h : IsStratumBlowupSeq π f) : CompactSpace Y := by
  induction h with
  | refl => infer_instance
  | blowup _ _ _ q hq ih =>
    have := ih
    have := hq.isProper
    exact QuasiCompact.compactSpace_of_compactSpace q

/-- After a sequence of blowups of strata, an snc pair is still an snc pair (Proposition 7.6.5(1) of Volume 10 at each step). -/
theorem isSncPair [IsLocallyNoetherian X] {Y : Scheme.{u}} {f : Y ⟶ X} (hπ : IsSncPair π)
    (h : IsStratumBlowupSeq π f) : IsSncPair (π.comap f) := by
  induction h with
  | refl => rwa [Scheme.IdealSheafData.comap_id]
  | blowup h hη hη2 q hq ih =>
    have := h.isLocallyNoetherian
    rw [Scheme.IdealSheafData.comap_comp]
    exact (hq.stratumBlowup_part_one ih hη hη2).1

end IsStratumBlowupSeq

/-! ### The Goward step -/

section Goward

variable [IsLocallyNoetherian X] {πa πb : X.IdealSheafData}

/-- The difference `c_D` of two snc pairs with the same support is constant along `D`. -/
theorem multDiff_eq_of_specializes (ha : IsSncPair πa) (hb : IsSncPair πb)
    (hs : πa.support = πb.support) {x' x : X} (h : x' ⤳ x) {D : Set X}
    (hD : D ∈ componentsThrough πa x') : multDiff πa πb x' D = multDiff πa πb x D := by
  have hDb : D ∈ componentsThrough πb x' := by rwa [← componentsThrough_congr hs]
  unfold multDiff
  rw [boundaryMultiplicity_eq_of_specializes ha h hD,
    boundaryMultiplicity_eq_of_specializes hb h hDb]

/-- **The weight of a new centre on the exceptional divisor.** Let `η` be a Goward centre of largest weight, with components `D_k` and `D_l`, `x` a point of the closure of `η` and `D_j` a component through `x` with `c_j(x)` of the sign opposite to `c_k + c_l`. Then the weight of `(c_k + c_l, c_j)` is less than the weight of `η`.

If `c_k + c_l > 0 > c_j`, the stratum of `D_k ∩ D_j` near `x` is a Goward centre of weight `(c_k, c_j)`, at most that of `η`, and `(c_k + c_l, c_j) < (c_k, c_j)` since `c_l < 0`. If `c_k + c_l < 0 < c_j`, use the stratum of `D_j ∩ D_l`. -/
theorem gowardValue_lt_of_mem_closure [NoetherianSpace X] (ha : IsSncPair πa)
    (hb : IsSncPair πb) (hs : πa.support = πb.support) {η : X} {k l : Set X}
    (ht : IsGowardTriple πa πb (η, k, l))
    (hmax : ∀ t, IsGowardTriple πa πb t → gowardWeight πa πb t ≤ gowardWeight πa πb (η, k, l))
    {x : X} (hx : x ∈ closure {η}) {j : Set X} (hj : j ∈ componentsThrough πa x)
    (hsign : 0 < multDiff πa πb η k + multDiff πa πb η l ∧ multDiff πa πb x j < 0 ∨
      multDiff πa πb η k + multDiff πa πb η l < 0 ∧ 0 < multDiff πa πb x j) :
    gowardValue (multDiff πa πb η k + multDiff πa πb η l) (multDiff πa πb x j) <
      gowardWeight πa πb (η, k, l) := by
  classical
  obtain ⟨-, hηc, hk, hl⟩ := ht
  dsimp only at hηc hk hl
  have hηx : η ⤳ x := specializes_iff_mem_closure.mpr hx
  have hmx : ∀ D ∈ componentsThrough πa η, D ∈ componentsThrough πa x := fun D hD =>
    ⟨hD.1, (isClosed_of_mem_boundaryComponents hD.1).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hD.2) hx⟩
  have hkη : k ∈ componentsThrough πa η := by
    rw [hηc]
    exact Or.inl rfl
  have hlη : l ∈ componentsThrough πa η := by
    rw [hηc]
    exact Or.inr rfl
  obtain ⟨T, z, hz⟩ := ha.exists_isLocalEquations x
  have hT : ∀ D ∈ componentsThrough πa x, D ∈ T := fun D hD => by
    rw [← Finset.mem_coe, hz.1]
    exact hD
  -- the stratum near `x` with two given components through `x`
  have key : ∀ D D', D ∈ componentsThrough πa x → D' ∈ componentsThrough πa x →
      ∃ θ, θ ⤳ x ∧ IsStratumPoint πa θ ∧ componentsThrough πa θ = {D, D'} :=
    fun D D' hD hD' => by
      obtain ⟨θ, hθx, hθ, hθc⟩ := hz.exists_isStratumPoint_of_subset ha (S := {D, D'})
        (by
          intro E hE
          rcases Finset.mem_insert.mp hE with rfl | hE
          · exact hT _ hD
          · rw [Finset.mem_singleton.mp hE]
            exact hT _ hD')
        (Finset.insert_nonempty _ _)
      exact ⟨θ, hθx, hθ, by rw [hθc, Finset.coe_insert, Finset.coe_singleton]⟩
  rcases hsign with ⟨hsum, hjneg⟩ | ⟨hsum, hjpos⟩
  · obtain ⟨θ, hθx, hθ, hθc⟩ := key k j (hmx k hkη) hj
    have e1 : multDiff πa πb θ k = multDiff πa πb η k :=
      (multDiff_eq_of_specializes ha hb hs hθx (by rw [hθc]; exact Or.inl rfl)).trans
        (multDiff_eq_of_specializes ha hb hs hηx hkη).symm
    have e2 : multDiff πa πb θ j = multDiff πa πb x j :=
      multDiff_eq_of_specializes ha hb hs hθx (by rw [hθc]; exact Or.inr rfl)
    have h := hmax (θ, k, j) ⟨hθ, hθc, by
      show 0 < multDiff πa πb θ k
      rw [e1]
      exact hk, by
      show multDiff πa πb θ j < 0
      rw [e2]
      exact hjneg⟩
    have h' : gowardWeight πa πb (θ, k, j) =
        gowardValue (multDiff πa πb η k) (multDiff πa πb x j) := by
      show gowardValue (multDiff πa πb θ k) (multDiff πa πb θ j) = _
      rw [e1, e2]
    rw [h'] at h
    exact (gowardValue_add_lt_of_pos _ hl hsum).trans_le h
  · obtain ⟨θ, hθx, hθ, hθc⟩ := key j l hj (hmx l hlη)
    have e1 : multDiff πa πb θ j = multDiff πa πb x j :=
      multDiff_eq_of_specializes ha hb hs hθx (by rw [hθc]; exact Or.inl rfl)
    have e2 : multDiff πa πb θ l = multDiff πa πb η l :=
      (multDiff_eq_of_specializes ha hb hs hθx (by rw [hθc]; exact Or.inr rfl)).trans
        (multDiff_eq_of_specializes ha hb hs hηx hlη).symm
    have h := hmax (θ, j, l) ⟨hθ, hθc, by
      show 0 < multDiff πa πb θ j
      rw [e1]
      exact hjpos, by
      show multDiff πa πb θ l < 0
      rw [e2]
      exact hl⟩
    have h' : gowardWeight πa πb (θ, j, l) =
        gowardValue (multDiff πa πb x j) (multDiff πa πb η l) := by
      show gowardValue (multDiff πa πb θ j) (multDiff πa πb θ l) = _
      rw [e1, e2]
    rw [h', gowardValue_comm] at h
    exact (gowardValue_add_lt_of_neg _ hk hsum).trans_le h

variable {W : Scheme.{u}} {ρ : W ⟶ X}

/-- **A new Goward centre on the exceptional divisor weighs less.** Let `η` be a Goward centre of largest weight and `ρ : W ⟶ X` the blowup of its closure, with exceptional divisor `E`. Every Goward centre `ζ` of `W` on `E` weighs less than `η`. Its components are `E`, with `c_E = c_k + c_l`, and a strict transform `D_j'`, with `c_{D_j'}(ζ) = c_j(ρ ζ)`. -/
theorem IsBlowup.gowardWeight_comap_lt [NoetherianSpace X] (ha : IsSncPair πa)
    (hb : IsSncPair πb) (hs : πa.support = πb.support) {η : X} {k l : Set X}
    (ht : IsGowardTriple πa πb (η, k, l))
    (hmax : ∀ t, IsGowardTriple πa πb t → gowardWeight πa πb t ≤ gowardWeight πa πb (η, k, l))
    (hρ : IsBlowup ρ (componentIdeal {η})) {ζ : W} {P N : Set W}
    (ht' : IsGowardTriple (πa.comap ρ) (πb.comap ρ) (ζ, P, N)) (hζ : ρ.base ζ ∈ closure {η}) :
    gowardWeight (πa.comap ρ) (πb.comap ρ) (ζ, P, N) < gowardWeight πa πb (η, k, l) := by
  obtain ⟨hη, hηc, hk, hl⟩ := ht
  dsimp only at hηc hk hl
  obtain ⟨-, hc', hP, hN⟩ := ht'
  dsimp only at hc' hP hN
  have hkl : k ≠ l := by
    rintro rfl
    exact lt_asymm hl hk
  have hη2 : 2 ≤ (componentsThrough πa η).ncard := by rw [hηc, Set.ncard_pair hkl]
  have hηb : IsStratumPoint πb η := (isStratumPoint_congr hs).1 hη
  have hη2b : 2 ≤ (componentsThrough πb η).ncard := by rwa [← componentsThrough_congr hs]
  obtain ⟨-, hE, hbc, -, -⟩ := hρ.stratumBlowup_part_one ha hη hη2
  have hηx : η ⤳ ρ.base ζ := specializes_iff_mem_closure.mpr hζ
  have hkη : k ∈ componentsThrough πa η := by
    rw [hηc]
    exact Or.inl rfl
  have hlη : l ∈ componentsThrough πa η := by
    rw [hηc]
    exact Or.inr rfl
  have hmE : multDiff (πa.comap ρ) (πb.comap ρ) ζ (ρ.base ⁻¹' closure {η}) =
      multDiff πa πb η k + multDiff πa πb η l := by
    rw [multDiff_eq_of_specializes ha hb hs hηx hkη, multDiff_eq_of_specializes ha hb hs hηx hlη]
    unfold multDiff
    rw [hρ.boundaryMultiplicity_exceptional ha hη hζ,
      hρ.boundaryMultiplicity_exceptional hb hηb hζ, ← componentsThrough_congr hs,
      hηc, finsum_mem_pair hkl, finsum_mem_pair hkl]
    push_cast
    ring
  -- a component through `ζ` other than `E` is a strict transform
  have key : ∀ D ∈ componentsThrough (πa.comap ρ) ζ, D ≠ ρ.base ⁻¹' closure {η} →
      ∃ j ∈ componentsThrough πa (ρ.base ζ),
        multDiff (πa.comap ρ) (πb.comap ρ) ζ D = multDiff πa πb (ρ.base ζ) j := by
    rintro D ⟨hD, hζD⟩ hne
    rw [hbc] at hD
    obtain ⟨j, hj, rfl⟩ := (Set.mem_insert_iff.mp hD).resolve_left hne
    beta_reduce at hζD ⊢
    have hjb : j ∈ boundaryComponents πb := by rwa [← boundaryComponents_congr hs]
    refine ⟨j, ⟨hj, closure_minimal Set.sdiff_subset ((isClosed_of_mem_boundaryComponents
      hj).preimage ρ.base.hom.continuous) hζD⟩, ?_⟩
    unfold multDiff
    rw [hρ.boundaryMultiplicity_strictTransform ha hη hη2 hj hζD,
      hρ.boundaryMultiplicity_strictTransform hb hηb hη2b hjb hζD]
  have hPN : P ≠ N := by
    rintro rfl
    exact lt_asymm hN hP
  have hEζ : ρ.base ⁻¹' closure {η} ∈ componentsThrough (πa.comap ρ) ζ := ⟨hE, hζ⟩
  have hPζ : P ∈ componentsThrough (πa.comap ρ) ζ := by
    rw [hc']
    exact Or.inl rfl
  have hNζ : N ∈ componentsThrough (πa.comap ρ) ζ := by
    rw [hc']
    exact Or.inr rfl
  rw [hc'] at hEζ
  show gowardValue (multDiff (πa.comap ρ) (πb.comap ρ) ζ P)
    (multDiff (πa.comap ρ) (πb.comap ρ) ζ N) < _
  rcases hEζ with hEP | hEN
  · obtain ⟨j, hj, hjN⟩ := key N hNζ fun h => hPN (hEP.symm.trans h.symm)
    rw [← hEP, hmE] at hP ⊢
    rw [hjN] at hN ⊢
    exact gowardValue_lt_of_mem_closure ha hb hs ⟨hη, hηc, hk, hl⟩ hmax hζ hj
      (Or.inl ⟨hP, hN⟩)
  · have hEN : ρ.base ⁻¹' closure {η} = N := hEN
    obtain ⟨j, hj, hjP⟩ := key P hPζ fun h => hPN (h.trans hEN)
    rw [← hEN, hmE] at hN ⊢
    rw [hjP] at hP ⊢
    rw [gowardValue_comm]
    exact gowardValue_lt_of_mem_closure ha hb hs ⟨hη, hηc, hk, hl⟩ hmax hζ hj
      (Or.inr ⟨hN, hP⟩)

/-- **A new Goward centre off the exceptional divisor comes from an old one.** Let `η` be the generic point of a stratum with at least two components through it and `ρ : W ⟶ X` the blowup of its closure. A Goward centre `(ζ, P, N)` of `W` with `ρ ζ` off the closure of `η` has `P` and `N` the strict transforms of components `D_P` and `D_N`, and `(ρ ζ, D_P, D_N)` is a Goward centre of `X` of the same weight, since `ρ` is an isomorphism near `ζ`. -/
theorem IsBlowup.exists_isGowardTriple_of_notMem [NoetherianSpace X] [NoetherianSpace W]
    (ha : IsSncPair πa) {η : X} (hη : IsStratumPoint πa η)
    (hη2 : 2 ≤ (componentsThrough πa η).ncard)
    (hρ : IsBlowup ρ (componentIdeal {η})) {ζ : W} {P N : Set W}
    (ht' : IsGowardTriple (πa.comap ρ) (πb.comap ρ) (ζ, P, N)) (hζ : ρ.base ζ ∉ closure {η}) :
    ∃ DP ∈ boundaryComponents πa, ∃ DN ∈ boundaryComponents πa,
      P = closure (ρ.base ⁻¹' DP \ ρ.base ⁻¹' closure {η}) ∧
      N = closure (ρ.base ⁻¹' DN \ ρ.base ⁻¹' closure {η}) ∧
      IsGowardTriple πa πb (ρ.base ζ, DP, DN) ∧
      gowardWeight πa πb (ρ.base ζ, DP, DN) = gowardWeight (πa.comap ρ) (πb.comap ρ) (ζ, P, N) := by
  obtain ⟨hζs, hc', hP, hN⟩ := ht'
  dsimp only at hζs hc' hP hN
  obtain ⟨hπ', -, -, -, -⟩ := hρ.stratumBlowup_part_one ha hη hη2
  have := hρ.locallyNoetherian
  have hcomp := hρ.componentsThrough_comap_of_notMem ha hη hη2 hζ
  have hP' : P ∈ componentsThrough (πa.comap ρ) ζ := by
    rw [hc']
    exact Or.inl rfl
  have hN' : N ∈ componentsThrough (πa.comap ρ) ζ := by
    rw [hc']
    exact Or.inr rfl
  rw [hcomp] at hP' hN'
  obtain ⟨DP, hDP, rfl⟩ := hP'
  obtain ⟨DN, hDN, rfl⟩ := hN'
  beta_reduce at hc' hP hN
  have hm : ∀ D ∈ componentsThrough πa (ρ.base ζ),
      multDiff (πa.comap ρ) (πb.comap ρ) ζ (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) =
        multDiff πa πb (ρ.base ζ) D := fun D hD => by
    unfold multDiff
    rw [hρ.boundaryMultiplicity_stratum_of_notMem πa (isClosed_of_mem_boundaryComponents hD.1) hζ,
      hρ.boundaryMultiplicity_stratum_of_notMem πb (isClosed_of_mem_boundaryComponents hD.1) hζ]
  have hcx : componentsThrough πa (ρ.base ζ) = {DP, DN} := by
    have hinj := (hρ.injOn_closure_preimage_diff hη2).mono
      (fun D (hD : D ∈ componentsThrough πa (ρ.base ζ)) => hD.1)
    rw [← hinj.image_eq_image_iff subset_rfl
      (Set.insert_subset_iff.mpr ⟨hDP, Set.singleton_subset_iff.mpr hDN⟩), Set.image_pair,
      ← hcomp]
    exact hc'
  have hxs : IsStratumPoint πa (ρ.base ζ) := by
    rw [isStratumPoint_iff_ringKrullDim ha]
    refine ⟨⟨DP, hDP⟩, ?_⟩
    rw [← hρ.ringKrullDim_stalk_of_notMem (y := ζ) (by rwa [coe_support_componentIdeal]),
      ((isStratumPoint_iff_ringKrullDim hπ').1 hζs).2,
      hρ.ncard_componentsThrough_comap_of_notMem ha hη hη2 hζ]
  refine ⟨DP, hDP.1, DN, hDN.1, rfl, rfl, ⟨hxs, hcx, ?_, ?_⟩, ?_⟩
  · show 0 < multDiff πa πb (ρ.base ζ) DP
    rw [← hm DP hDP]
    exact hP
  · show multDiff πa πb (ρ.base ζ) DN < 0
    rw [← hm DN hDN]
    exact hN
  · show gowardValue (multDiff πa πb (ρ.base ζ) DP) (multDiff πa πb (ρ.base ζ) DN) = _
    rw [← hm DP hDP, ← hm DN hDN]
    rfl

/-- **The Goward step** (Proposition 6.3.7(4) of Volume 10). Let `π_a` and `π_b` be snc pairs with the same support on a quasi-compact locally Noetherian scheme `X`, `η` a Goward centre of largest weight and `ρ : W ⟶ X` the blowup of its closure. Then the multiset of the weights of the Goward centres on `W` is less than on `X` in the Dershowitz-Manna order. -/
theorem IsBlowup.gowardMeasure_comap_lt [CompactSpace X] (ha : IsSncPair πa) (hb : IsSncPair πb)
    (hs : πa.support = πb.support) {η : X} {k l : Set X} (ht : IsGowardTriple πa πb (η, k, l))
    (hmax : ∀ t, IsGowardTriple πa πb t → gowardWeight πa πb t ≤ gowardWeight πa πb (η, k, l))
    (hρ : IsBlowup ρ (componentIdeal {η})) :
    Multiset.IsDershowitzMannaLT (gowardMeasure (πa.comap ρ) (πb.comap ρ))
      (gowardMeasure πa πb) := by
  classical
  have : IsNoetherian X := ⟨⟩
  have := hρ.locallyNoetherian
  have := hρ.isProper
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian W := ⟨⟩
  obtain ⟨hη, hηc, hk, hl⟩ := id ht
  dsimp only at hηc hk hl
  have hkl : k ≠ l := by
    rintro rfl
    exact lt_asymm hl hk
  have hη2 : 2 ≤ (componentsThrough πa η).ncard := by rw [hηc, Set.ncard_pair hkl]
  -- a left inverse of the strict transform on the components
  obtain ⟨g, hg⟩ : ∃ g : Set W → Set X, ∀ D ∈ boundaryComponents πa,
      g (closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η})) = D := by
    refine ⟨fun P => if h : ∃ D ∈ boundaryComponents πa,
      closure (ρ.base ⁻¹' D \ ρ.base ⁻¹' closure {η}) = P then h.choose else ∅, fun D hD => ?_⟩
    dsimp only
    split_ifs with h
    · exact hρ.injOn_closure_preimage_diff hη2 h.choose_spec.1 hD h.choose_spec.2
    · exact absurd ⟨D, hD, rfl⟩ h
  have hmem : ∀ ζ : W, ρ.base ζ ∉ closure {η} →
      ζ ∈ (ρ.base ⁻¹' ((componentIdeal {η}).support : Set X))ᶜ := fun ζ hζ => by
    rw [Set.mem_compl_iff, Set.mem_preimage, coe_support_componentIdeal]
    exact hζ
  rw [gowardMeasure_eq, gowardMeasure_eq]
  refine isDershowitzMannaLT_map_of_injOn
    (p := fun t : W × Set W × Set W => ρ.base t.1 ∉ closure {η})
    (ψ := fun t => (ρ.base t.1, g t.2.1, g t.2.2)) ((Set.Finite.mem_toFinset _).mpr ht) ?_ ?_ ?_
  · rintro ⟨ζ, P, N⟩ ht' hζ
    rw [Set.Finite.mem_toFinset] at ht'
    obtain ⟨DP, hDP, DN, hDN, rfl, rfl, ht0, hw⟩ :=
      hρ.exists_isGowardTriple_of_notMem ha hη hη2 ht' hζ
    dsimp only
    rw [hg DP hDP, hg DN hDN]
    refine ⟨(Set.Finite.mem_toFinset _).mpr ht0, fun h => hζ ?_, hw⟩
    rw [Prod.mk.injEq] at h
    rw [h.1]
    exact subset_closure rfl
  · rintro ⟨ζ₁, P₁, N₁⟩ h₁ ⟨ζ₂, P₂, N₂⟩ h₂ hp₁ hp₂ h
    rw [Set.Finite.mem_toFinset] at h₁ h₂
    obtain ⟨DP₁, hDP₁, DN₁, hDN₁, rfl, rfl, -, -⟩ :=
      hρ.exists_isGowardTriple_of_notMem ha hη hη2 h₁ hp₁
    obtain ⟨DP₂, hDP₂, DN₂, hDN₂, rfl, rfl, -, -⟩ :=
      hρ.exists_isGowardTriple_of_notMem ha hη hη2 h₂ hp₂
    simp only [Prod.mk.injEq] at h
    rw [hg DP₁ hDP₁, hg DN₁ hDN₁, hg DP₂ hDP₂, hg DN₂ hDN₂] at h
    obtain ⟨hζ, rfl, rfl⟩ := h
    obtain rfl : ζ₁ = ζ₂ := hρ.injOn_compl_preimage_support (hmem ζ₁ hp₁) (hmem ζ₂ hp₂) hζ
    rfl
  · rintro ⟨ζ, P, N⟩ ht' hζ
    rw [Set.Finite.mem_toFinset] at ht'
    exact hρ.gowardWeight_comap_lt ha hb hs ht hmax ht' (not_not.mp hζ)

/-- **Goward's theorem for two snc pairs** (Proposition 6.3.7(4) of Volume 10, the core of the proof). Let `X` be a quasi-compact locally Noetherian scheme and `π_a`, `π_b` snc pairs on `X` with the same support. Then there is a finite sequence `f : Y ⟶ X` of blowups of strata after which `π_a 𝒪_Y` and `π_b 𝒪_Y` are comparable at every point. Induction on the multiset of the weights of the Goward centres, in the Dershowitz-Manna order: blow up a Goward centre of largest weight (`IsBlowup.gowardMeasure_comap_lt`), and stop when there is none (`stalkIdeal_le_or_le_of_forall_not_isGowardTriple`). -/
theorem IsSncPair.exists_isStratumBlowupSeq_le_or_le [CompactSpace X] (ha : IsSncPair πa)
    (hb : IsSncPair πb) (hs : πa.support = πb.support) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsStratumBlowupSeq πa f ∧
      ∀ y, stalkIdeal (πa.comap f) y ≤ stalkIdeal (πb.comap f) y ∨
        stalkIdeal (πb.comap f) y ≤ stalkIdeal (πa.comap f) y := by
  suffices h : ∀ (M : Multiset (ℕ ×ₗ ℕ)) (X : Scheme.{u}) [IsLocallyNoetherian X]
      [CompactSpace X] (πa πb : X.IdealSheafData), IsSncPair πa → IsSncPair πb →
      πa.support = πb.support → gowardMeasure πa πb = M →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X), IsStratumBlowupSeq πa f ∧
        ∀ y, stalkIdeal (πa.comap f) y ≤ stalkIdeal (πb.comap f) y ∨
          stalkIdeal (πb.comap f) y ≤ stalkIdeal (πa.comap f) y from
    h _ X πa πb ha hb hs rfl
  intro M
  induction (Multiset.wellFounded_isDershowitzMannaLT (α := ℕ ×ₗ ℕ)).apply M
  rename_i M _ ih
  intro X _ _ πa πb ha hb hs hM
  have : IsNoetherian X := ⟨⟩
  by_cases h : ∃ t, IsGowardTriple πa πb t
  · obtain ⟨⟨η, k, l⟩, ht, hmax⟩ :=
      (finite_setOf_isGowardTriple πa πb).toFinset.exists_max_image (gowardWeight πa πb)
        (by
          obtain ⟨t, ht⟩ := h
          exact ⟨t, (Set.Finite.mem_toFinset _).mpr ht⟩)
    rw [Set.Finite.mem_toFinset] at ht
    have hmax' : ∀ t, IsGowardTriple πa πb t →
        gowardWeight πa πb t ≤ gowardWeight πa πb (η, k, l) := fun t ht' =>
      hmax t ((Set.Finite.mem_toFinset _).mpr ht')
    obtain ⟨hη, hηc, hk, hl⟩ := id ht
    dsimp only at hηc hk hl
    have hkl : k ≠ l := by
      rintro rfl
      exact lt_asymm hl hk
    have hη2 : 2 ≤ (componentsThrough πa η).ncard := by rw [hηc, Set.ncard_pair hkl]
    have hηb : IsStratumPoint πb η := (isStratumPoint_congr hs).1 hη
    have hη2b : 2 ≤ (componentsThrough πb η).ncard := by rwa [← componentsThrough_congr hs]
    obtain ⟨W, ρ, hρ⟩ := exists_isBlowup (componentIdeal {η})
    have := hρ.locallyNoetherian
    have := hρ.isProper
    have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace ρ
    have hs' : (πa.comap ρ).support = (πb.comap ρ).support := by
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap, hs]
    obtain ⟨Y, f, hf, hcmp⟩ := ih (gowardMeasure (πa.comap ρ) (πb.comap ρ))
      (by
        rw [← hM]
        exact hρ.gowardMeasure_comap_lt ha hb hs ht hmax')
      W (πa.comap ρ) (πb.comap ρ) (hρ.stratumBlowup_part_one ha hη hη2).1
      (hρ.stratumBlowup_part_one hb hηb hη2b).1 hs' rfl
    refine ⟨Y, f ≫ ρ, (IsStratumBlowupSeq.single hη hη2 hρ).trans hf, fun y => ?_⟩
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact hcmp y
  · refine ⟨X, 𝟙 X, .refl, fun y => ?_⟩
    rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
    exact stalkIdeal_le_or_le_of_forall_not_isGowardTriple ha hb hs (fun t ht => h ⟨t, ht⟩) y

end Goward

end Singularity
