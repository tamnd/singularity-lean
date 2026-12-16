/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRegionCount
import Singularity.Frames.CubeRegionResidue
import Singularity.Frames.CubeRestrict
import Singularity.Frames.CubeTransport

/-!
# The codimension of the cube region frame

This file is part of item PC.9 of the route for Statement P on issue #1432 (step R3c). If the codimension of `A` is at most `m`, then so is the codimension of the cube region frame. A witness of the codimension of `A` at the image of a point moves to the region frame along the witness map from `A` to the region frame, and each coordinate `t_v` adds one quotient `n⁻¹ Θ♮(n) / 1` with `n = t_v`. This quotient has coefficient `1` at the torus variable of `v`, which no earlier quotient involves, so the quotients stay residue independent. With `|S|` new quotients the count `trdeg_k K(region frame) ≤ trdeg_k K + |S|` keeps the bound `m`.

## Main results

* `Singularity.LinkFrame.CubeFrame.codimLEAtPoint_regionFrame`: the bound at a point.
* `Singularity.LinkFrame.CubeFrame.codimLE_regionFrame`: the bound on the link.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- `extend e 0 0 = 0`. -/
private theorem extend_zero {α β M : Type*} [Zero M] (e : α ↪ β) :
    Function.extend e (0 : α → M) (0 : β → M) = 0 := by
  funext x
  by_cases h : ∃ a, e a = x
  · obtain ⟨a, rfl⟩ := h
    exact e.injective.extend_apply _ _ a
  · exact Function.extend_apply' _ _ _ h

/-- A series whose coefficients are images of germs is the image of a series over the local ring. -/
private theorem exists_map_eq {B : LinkFrame.{u} k} {z : B.X}
    {F : MvPowerSeries (Fin B.rank ⊕ Fin B.chainLength) B.X.functionField}
    (hF : ∀ d, ∃ g : B.X.presheaf.stalk z,
      algebraMap _ B.X.functionField g = MvPowerSeries.coeff d F) :
    ∃ F' : MvPowerSeries (Fin B.rank ⊕ Fin B.chainLength) (B.X.presheaf.stalk z),
      MvPowerSeries.map (algebraMap _ B.X.functionField) F' = F := by
  choose g hg using hF
  exact ⟨g, MvPowerSeries.ext fun d => (MvPowerSeries.coeff_map _ d g).trans (hg d)⟩

/-- **One fresh quotient.** If the quotients `F_i / G_i` are residue independent and have no monomial in the variable `s`, and the unit series `H` has coefficient `1` at `X_s`, then the quotients `H / 1, F_0 / G_0, ...` are residue independent. -/
private theorem residueIndep_cons {B : LinkFrame.{u} k} {z : B.X} {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries (Fin B.rank ⊕ Fin B.chainLength) B.X.functionField}
    (hF : ∀ i, B.IsUnitSeriesAt z (F i) ∧ B.IsUnitSeriesAt z (G i))
    (hind : B.ResidueIndep z F G) {s : Fin B.rank ⊕ Fin B.chainLength}
    (hs : ∀ i d, d s ≠ 0 → MvPowerSeries.coeff d (F i) = 0 ∧ MvPowerSeries.coeff d (G i) = 0)
    {H : MvPowerSeries (Fin B.rank ⊕ Fin B.chainLength) B.X.functionField}
    (hH : B.IsUnitSeriesAt z H) (hHs : MvPowerSeries.coeff (Finsupp.single s 1) H = 1) :
    B.ResidueIndep z (Fin.cons H F : Fin (ρ + 1) → _) (Fin.cons 1 G : Fin (ρ + 1) → _) := by
  have hinj := IsFractionRing.injective (B.X.presheaf.stalk z) B.X.functionField
  have hlift : ∀ {P : MvPowerSeries (Fin B.rank ⊕ Fin B.chainLength) (B.X.presheaf.stalk z)} {Q}
      (_ : MvPowerSeries.map (algebraMap _ B.X.functionField) P = Q) d c,
      MvPowerSeries.coeff d Q = algebraMap _ B.X.functionField c → MvPowerSeries.coeff d P = c :=
    fun hP d c h => hinj (by rw [← MvPowerSeries.coeff_map, hP, h])
  choose F' hF' using fun i => exists_map_eq (hF i).1.1
  choose G' hG' using fun i => exists_map_eq (hF i).2.1
  obtain ⟨H', hH'⟩ := exists_map_eq hH.1
  have hFc : ∀ i, MvPowerSeries.map (algebraMap _ B.X.functionField)
      ((Fin.cons H' F' : Fin (ρ + 1) → _) i) = (Fin.cons H F : Fin (ρ + 1) → _) i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [hH', hF' j]
  have hGc : ∀ i, MvPowerSeries.map (algebraMap _ B.X.functionField)
      ((Fin.cons 1 G' : Fin (ρ + 1) → _) i) = (Fin.cons 1 G : Fin (ρ + 1) → _) i := fun i => by
    refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
    exacts [map_one _, hG' j]
  rw [residueIndep_iff hFc hGc]
  rw [residueIndep_iff hF' hG'] at hind
  refine hind.cons (V := (· = s)) (fun i d ⟨s', hs', hd⟩ => ?_)
    ⟨Finsupp.single s 1, ⟨s, rfl, by simp⟩, ?_⟩
  · obtain rfl : s' = s := hs'
    obtain ⟨h1, h2⟩ := hs i d hd
    rw [hlift (hF' i) d 0 (by rw [h1, map_zero]), hlift (hG' i) d 0 (by rw [h2, map_zero])]
    exact ⟨zero_mem _, zero_mem _⟩
  · rw [hlift hH' _ 1 (by rw [hHs, map_one])]
    exact isUnit_one

variable {A : LinkFrame.{u} k} {S : Finset Patching.Var}

namespace CubeFrame

variable (C : A.CubeFrame S) {Y : Scheme.{u}} {f : Y ⟶ C.frame.X} [IsIntegral Y]
  (hint : ∀ i, ∃ N, C.frame.IsIntegralFlow i N) (hf : IsNormalizedBlowup f C.regionIdeal)

/-- **The codimension of the cube region frame at a point.** If the codimension of `A` at the image of `z` is at most `m`, so is the codimension of the cube region frame at `z`. The hypothesis on `C` is stronger than a plain splitting of the characters: the embedding `eT` builds the witness map `CubeFrame.witnessMap eT heT`, and disjointness keeps the torus variables `eS v` out of the range of the renaming of the variables of `A`. -/
theorem codimLEAtPoint_regionFrame
    (hC : ∃ (eT : Fin A.rank ↪ Fin C.frame.rank) (eS : S ↪ Fin C.frame.rank),
      Disjoint (Set.range eT) (Set.range eS) ∧
        ∀ ℓ a, C.weightEquiv.symm (ℓ, a) = Function.extend eT ℓ 0 + Function.extend eS a 0)
    (z : (C.regionFrame hint hf).X) {m : ℕ}
    (h : A.CodimLEAtPoint (C.proj (f ((C.regionOpen hint hf).U.ι z))) m) :
    (C.regionFrame hint hf).CodimLEAtPoint z m := by
  classical
  obtain ⟨eT, eS, hdisj, hw⟩ := hC
  have heT : ∀ ℓ, C.weightEquiv.symm (ℓ, 0) = Function.extend eT ℓ 0 := fun ℓ => by
    rw [hw, extend_zero, add_zero]
  have hS : ∀ a, C.weightEquiv.symm (0, a) = Function.extend eS a 0 := fun a => by
    rw [hw, extend_zero, zero_add]
  obtain ⟨τA, a, ρ, n, n', u, u', hτA, ha, htr, hn, hu, hind⟩ := h
  obtain ⟨τ, hτ⟩ := C.frame.exists_isTorusExpansion
  obtain ⟨τ', hτ'⟩ := (C.regionFrame hint hf).exists_isTorusExpansion
  set W := C.witnessMap eT heT (f ((C.regionOpen hint hf).U.ι z))
  set M := (C.regionWitnessMap hint hf z).comp W
  obtain ⟨hb, hn', hu', hind'⟩ := M.witness hτA hτ' ha hn hu hind
  have haW : W.φ a ∈ stalkIdeal C.frame.boundary (f ((C.regionOpen hint hf).U.ι z)) := by
    rw [W.boundary_map, ha]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self a)
  have hone : ∀ {d : Fin (C.regionFrame hint hf).rank ⊕ Fin (C.regionFrame hint hf).chainLength →₀ ℕ}
      {s}, d s ≠ 0 → MvPowerSeries.coeff d
        ((C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) 1 1) = 0 := fun {d s} hd => by
    have h0 : d ≠ 0 := fun h => hd (by rw [h, Finsupp.coe_zero, Pi.zero_apply])
    rw [normalizedExpansion_one_one, MvPowerSeries.coeff_one, ite_eq_right h0]
  -- Each coordinate in `T` adds one quotient; the quotients avoid the variables of `S \ T`.
  have key : ∀ T : Finset S, ∃ (r : ℕ) (n n' u u' : Fin r → (C.regionFrame hint hf).X.presheaf.stalk z),
      ρ + T.card ≤ r ∧
      (∀ i, (C.regionFrame hint hf).IsBoundaryMonomialAt z (n i) ∧
        (C.regionFrame hint hf).IsBoundaryMonomialAt z (n' i)) ∧
      (∀ i, (C.regionFrame hint hf).IsUnitSeriesAt z
          ((C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n i) (u i)) ∧
        (C.regionFrame hint hf).IsUnitSeriesAt z
          ((C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n' i) (u' i))) ∧
      (C.regionFrame hint hf).ResidueIndep z
        (fun i => (C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n i) (u i))
        (fun i => (C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n' i) (u' i)) ∧
      ∀ w ∉ T, ∀ i d, d ((C.regionWitnessMap hint hf z).eTC (Sum.inl (eS w))) ≠ 0 →
        MvPowerSeries.coeff d
            ((C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n i) (u i)) = 0 ∧
          MvPowerSeries.coeff d
            ((C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n' i) (u' i)) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨ρ, fun i => M.φ (n i), fun i => M.φ (n' i), fun i => M.φ (u i), fun i => M.φ (u' i),
        by simp, hn', hu', hind', fun w _ i d hd => ?_⟩
      have hs := C.regionVar_notMem_range hint hf heT hdisj z w
      exact ⟨M.coeff_normalizedExpansion_eq_zero hτA hτ' a (n i) (u i) hs hd,
        M.coeff_normalizedExpansion_eq_zero hτA hτ' a (n' i) (u' i) hs hd⟩
    | @insert v T hvT ih =>
      obtain ⟨r, n, n', u, u', hr, hn, hu, hind, hvan⟩ := ih
      have hv1 := C.isUnitSeriesAt_regionFrame hS hτ hint hf hτ' z v haW
      have e1 : (fun i => (C.regionFrame hint hf).normalizedExpansion τ' (M.φ a)
          ((Fin.cons ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
            ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) n : Fin (r + 1) → _) i)
          ((Fin.cons 1 u : Fin (r + 1) → _) i)) =
          Fin.cons ((C.regionFrame hint hf).normalizedExpansion τ' (M.φ a)
            ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
              ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) 1)
            (fun i => (C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n i) (u i)) :=
        funext fun i => by
          refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
      have e2 : (fun i => (C.regionFrame hint hf).normalizedExpansion τ' (M.φ a)
          ((Fin.cons 1 n' : Fin (r + 1) → _) i) ((Fin.cons 1 u' : Fin (r + 1) → _) i)) =
          Fin.cons 1
            (fun i => (C.regionFrame hint hf).normalizedExpansion τ' (M.φ a) (n' i) (u' i)) :=
        funext fun i => by
          refine Fin.cases ?_ (fun j => ?_) i <;>
            simp only [Fin.cons_zero, Fin.cons_succ, normalizedExpansion_one_one]
      refine ⟨r + 1, Fin.cons ((C.regionFrame hint hf).X.presheaf.germ ⊤ z trivial
          ((C.regionOpen hint hf).U.ι.appTop (f.appTop (C.coord v)))) n, Fin.cons 1 n',
        Fin.cons 1 u, Fin.cons 1 u', ?_, fun i => ?_, fun i => ?_, ?_, fun w hw i => ?_⟩
      · rw [Finset.card_insert_of_notMem hvT]
        omega
      · refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
        exacts [⟨C.isBoundaryMonomialAt_coord_regionFrame hint hf z v, isBoundaryMonomialAt_one z⟩,
          hn j]
      · refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ]
        exacts [⟨hv1, by rw [normalizedExpansion_one_one]; exact isUnitSeriesAt_one z⟩, hu j]
      · refine (congrArg₂ ((C.regionFrame hint hf).ResidueIndep z) e1 e2).mpr
          (residueIndep_cons hu hind (fun i d hd => hvan v hvT i d hd) hv1 ?_)
        exact C.coeff_single_normalizedExpansion_coord_regionFrame hS hτ hint hf hτ' z v (W.φ a)
      · have hwv : w ≠ v := fun h => hw (Finset.mem_insert.2 (Or.inl h))
        have hwT : w ∉ T := fun h => hw (Finset.mem_insert_of_mem h)
        refine Fin.cases (fun d hd => ?_) (fun j d hd => ?_) i <;>
          simp only [Fin.cons_zero, Fin.cons_succ]
        · exact ⟨C.coeff_normalizedExpansion_coord_regionFrame_eq_zero hS hτ hint hf hτ' z hwv
            (W.φ a) hd, hone hd⟩
        · exact hvan w hwT j d hd
  obtain ⟨r, n, n', u, u', hr, hn, hu, hind, -⟩ := key Finset.univ
  simp only [Finset.card_univ, Fintype.card_coe] at hr
  refine ⟨τ', M.φ a, r, n, n', u, u', hτ', hb, ?_, hn, hu, hind⟩
  exact (C.trdeg_regionFrame_le hint hf).trans ((Nat.add_le_add_right htr _).trans (by omega))

/-- **The codimension of the cube region frame.** If the codimension of `A` is at most `m`, so is the codimension of the cube region frame: a point `w` of its link restricts to a point of the link of `A` along the map to `X`, with centre the image of the centre of `w`. -/
theorem codimLE_regionFrame
    (hC : ∃ (eT : Fin A.rank ↪ Fin C.frame.rank) (eS : S ↪ Fin C.frame.rank),
      Disjoint (Set.range eT) (Set.range eS) ∧
        ∀ ℓ a, C.weightEquiv.symm (ℓ, a) = Function.extend eT ℓ 0 + Function.extend eS a 0)
    {m : ℕ} (hA : A.CodimLE m) : (C.regionFrame hint hf).CodimLE m := by
  intro w
  have hst : ∀ x, stalkIdeal (C.regionFrame hint hf).boundary x =
      pullbackIdealAt (((C.regionOpen hint hf).U.ι ≫ f) ≫ C.proj) A.boundary x := fun x =>
    (stalkIdeal_comap (C.frame.boundary.comap f) (C.regionOpen hint hf).U.ι x).trans
      ((pullbackIdealAt_comp_eq (stalkIdeal_comap C.frame.boundary f) _ x).symm.trans
        (pullbackIdealAt_comp_eq C.stalkIdeal_boundary _ x).symm)
  let w₀ : A.Link :=
    { toBethPoint := w.toBethPoint.comap (((C.regionOpen hint hf).U.ι ≫ f) ≫ C.proj)
      idealNorm_boundary :=
        ((w.toBethPoint.liesOver_comap _).norm_pullbackIdealAt A.boundary).symm.trans
        ((congrArg w.toBethPoint.norm (hst w.centre).symm).trans w.idealNorm_boundary) }
  have hc : w₀.centre = C.proj (f ((C.regionOpen hint hf).U.ι w.centre)) :=
    (Scheme.Hom.comp_apply _ _ _).trans (congrArg C.proj (Scheme.Hom.comp_apply _ _ _))
  exact C.codimLEAtPoint_regionFrame hint hf hC w.centre (hc ▸ hA w₀)

end CubeFrame

end LinkFrame

end Singularity
