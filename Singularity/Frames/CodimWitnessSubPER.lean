/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitness
import Singularity.Frames.CodimWitnessMapSubExpansion
import Singularity.Frames.TorusExpansion

/-!
# Witnesses of the codimension along witness maps defined on a subring

This file is part of item P8, step L7c, of the route for Statement P on issue #1432. A witness map `M` from the frame `A` at `z` to the frame `A'` at `z'` whose map `ι` is defined only on a subring `S` of the function field (`Singularity.LinkFrame.SubWitnessMap`) carries the parts of a witness of the codimension of `A` at `z` that lie in `S` to parts of a witness at `z'`. It mirrors `Singularity.Frames.CodimWitnessPER`.

* Boundary monomials `n` with `n⁻¹ ∈ S` go to boundary monomials (`Singularity.LinkFrame.SubWitnessMap.isBoundaryMonomialAt`). A prime `p'` of `𝒪_{X',z'}` off the boundary pulls back to a prime `p` off the boundary, and `ι` maps an element `x` of `S` with `x s = b` for germs `s ∉ p` and `b` to `φ(b) / φ(s)`, with `φ(s) ∉ p'`.
* Unit series with coefficients in `S` go to unit series (`Singularity.LinkFrame.SubWitnessMap.isUnitSeriesAt`): `ι` of a germ is the germ of its image under `φ`.
* Residue independence persists (`Singularity.LinkFrame.SubWitnessMap.residueIndep`), by the bridge to residue independence over the local ring (`Singularity.LinkFrame.residueIndep_iff`) and its persistence under a local map and a renaming (`Singularity.MvPowerSeries.HomResidueIndep.map_rename`).
* **PER on a subring** (`Singularity.LinkFrame.SubWitnessMap.witness`): a witness of the codimension of `A` at `z` whose boundary monomials have inverses in `S` goes to a witness at `z'` with the same `ρ`, by the three facts above and the normalized expansion of images of germs (`Singularity.LinkFrame.SubWitnessMap.normalizedExpansion_map`).
* The codimension along the map (`Singularity.LinkFrame.SubWitnessMap.codimLEAtPoint`): if the codimension of `A` at `z` is at most `m`, the inverse of every boundary monomial at `z` lies in `S`, and the transcendence degree grows by at most `c`, then the codimension of `A'` at `z'` is at most `m + c`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

namespace SubWitnessMap

variable {A A' : LinkFrame.{u} k} {z : A.X} {z' : A'.X} (M : A.SubWitnessMap A' z z')

/-- A unit of a field lies in the image of the units of a subalgebra exactly when it and its inverse lie in the subalgebra. -/
private theorem mem_range_units_map {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (S : Subalgebra R K) (u : Kˣ) :
    u ∈ (Units.map S.val.toMonoidHom).range ↔ (u : K) ∈ S ∧ ((u⁻¹ : Kˣ) : K) ∈ S := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨(v : S).2, ((v⁻¹ : Sˣ) : S).2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨⟨u, h1⟩, ⟨_, h2⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩, Units.ext rfl⟩

/-- `ι` maps the elements of `S` in the localization of `𝒪_{X,z}` at the pullback of a prime `p'` of `𝒪_{X',z'}` into the localization of `𝒪_{X',z'}` at `p'`. -/
private theorem ι_mem_subalgebra (p' : PrimeSpectrum (A'.X.presheaf.stalk z'))
    {x : A.X.functionField} (hxS : x ∈ M.S)
    (hx : x ∈ Localization.subalgebra A.X.functionField (p'.asIdeal.comap M.φ).primeCompl
      (p'.asIdeal.comap M.φ).primeCompl_le_nonZeroDivisors) :
    M.ι ⟨x, hxS⟩ ∈ Localization.subalgebra A'.X.functionField p'.asIdeal.primeCompl
      p'.asIdeal.primeCompl_le_nonZeroDivisors := by
  obtain ⟨a, s, hs, hxe⟩ := hx
  have hs0 : algebraMap _ A.X.functionField s ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      ((p'.asIdeal.comap M.φ).primeCompl_le_nonZeroDivisors hs)
  have hs0' : algebraMap _ A'.X.functionField (M.φ s) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (p'.asIdeal.primeCompl_le_nonZeroDivisors hs)
  refine ⟨M.φ a, M.φ s, hs, ?_⟩
  rw [IsFractionRing.mk'_eq_div]
  refine (eq_div_iff hs0').2 ?_
  rw [← M.ι_algebraMap, ← M.ι_algebraMap, ← map_mul]
  refine congrArg M.ι (Subtype.ext ?_)
  show x * algebraMap _ A.X.functionField s = algebraMap _ A.X.functionField a
  rw [hxe, IsFractionRing.mk'_eq_div]
  exact div_mul_cancel₀ _ hs0

/-- **Boundary monomials** `n` at `z` with `n⁻¹ ∈ S` go to boundary monomials at `z'`. -/
theorem isBoundaryMonomialAt {n : A.X.presheaf.stalk z} (h : A.IsBoundaryMonomialAt z n)
    (hn : (algebraMap _ A.X.functionField n)⁻¹ ∈ M.S) :
    A'.IsBoundaryMonomialAt z' (M.φ n) := by
  obtain ⟨u, hu, hun⟩ := h
  have h1 : (u : A.X.functionField) ∈ M.S := by
    rw [hun]
    exact M.germ_mem n
  have h2 : ((u⁻¹ : A.X.functionFieldˣ) : A.X.functionField) ∈ M.S := by
    rw [Units.val_inv_eq_inv_val, hun]
    exact hn
  let v : M.Sˣ := ⟨⟨u, h1⟩, ⟨_, h2⟩, Subtype.ext u.mul_inv, Subtype.ext u.inv_mul⟩
  refine ⟨Units.map M.ι.toMonoidHom v, ?_, ?_⟩
  · simp only [boundaryUnits, Subgroup.mem_iInf]
    intro p' hp'
    let p : PrimeSpectrum (A.X.presheaf.stalk z) := ⟨p'.asIdeal.comap M.φ, inferInstance⟩
    have hp : ¬stalkIdeal A.boundary z ≤ p.asIdeal := fun h =>
      hp' (M.boundary_map ▸ Ideal.map_le_iff_le_comap.2 h)
    have hu' := (mem_range_units_map _ u).1
      (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hu p) hp)
    exact (mem_range_units_map _ _).2
      ⟨M.ι_mem_subalgebra p' h1 hu'.1, M.ι_mem_subalgebra p' h2 hu'.2⟩
  · show M.ι ⟨u, h1⟩ = _
    rw [← M.ι_algebraMap]
    exact congrArg M.ι (Subtype.ext hun)

/-- **Unit series** at `z` with coefficients in `S` go to unit series at `z'`, after mapping by `ι` and renaming along `eT` and `eC`. -/
theorem isUnitSeriesAt {F : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField}
    (h : A.IsUnitSeriesAt z F) (hF : ∀ d, MvPowerSeries.coeff d F ∈ M.S) :
    A'.IsUnitSeriesAt z'
      (MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι (toSubringSeries M.S F hF))) := by
  obtain ⟨hg, d, g, hgu, hd⟩ := h
  have key : ∀ d g, algebraMap _ A.X.functionField g = MvPowerSeries.coeff d F →
      M.ι (MvPowerSeries.coeff d (toSubringSeries M.S F hF)) =
        algebraMap _ A'.X.functionField (M.φ g) := by
    intro d g hg
    rw [coeff_toSubringSeries, ← M.ι_algebraMap]
    exact congrArg M.ι (Subtype.ext hg.symm)
  refine ⟨fun d' => ?_, Finsupp.embDomain M.eTC d, M.φ g, hgu.map M.φ, ?_⟩
  · by_cases hd' : ∃ d, Finsupp.embDomain M.eTC d = d'
    · obtain ⟨d, rfl⟩ := hd'
      obtain ⟨g, hg⟩ := hg d
      exact ⟨M.φ g, by
        rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_map, key d g hg]⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨d, hd⟩ =>
        hd' ⟨d, (Finsupp.embDomain_eq_mapDomain _ _).trans hd⟩]
  · rw [MvPowerSeries.coeff_embDomain_rename, MvPowerSeries.coeff_map, key d g hd]

/-- A family of series whose coefficients are images under `f` is the image of a family. -/
private theorem exists_lift {σ R K : Type*} [CommRing R] [CommRing K] (f : R →+* K) {ρ : ℕ}
    {F : Fin ρ → MvPowerSeries σ K} (h : ∀ i d, ∃ g, f g = MvPowerSeries.coeff d (F i)) :
    ∃ F₀ : Fin ρ → MvPowerSeries σ R, ∀ i, MvPowerSeries.map f (F₀ i) = F i := by
  let F₀ : Fin ρ → MvPowerSeries σ R := fun i d => (h i d).choose
  refine ⟨F₀, fun i => MvPowerSeries.ext fun d => ?_⟩
  rw [MvPowerSeries.coeff_map]
  exact (h i d).choose_spec

/-- If the series `F` with coefficients in `S` is the image of a series `H` of germs at `z`, mapping `F` along `M` is mapping `H` along `φ`, renaming, and mapping to `K'`. -/
private theorem rename_map_toSubringSeries
    {F : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField}
    (hF : ∀ d, MvPowerSeries.coeff d F ∈ M.S)
    {H : MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) (A.X.presheaf.stalk z)}
    (hH : MvPowerSeries.map (algebraMap _ A.X.functionField) H = F) :
    MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι (toSubringSeries M.S F hF)) =
      MvPowerSeries.map (algebraMap _ A'.X.functionField)
        (MvPowerSeries.rename M.eTC (MvPowerSeries.map M.φ H)) := by
  have hc : M.ι.comp ((algebraMap _ A.X.functionField).codRestrict M.S M.germ_mem) =
      (algebraMap _ A'.X.functionField).comp M.φ := RingHom.ext M.ι_algebraMap
  have hl : toSubringSeries M.S F hF =
      MvPowerSeries.map ((algebraMap _ A.X.functionField).codRestrict M.S M.germ_mem) H :=
    MvPowerSeries.ext fun d => Subtype.ext <| by
      rw [MvPowerSeries.coeff_map]
      show MvPowerSeries.coeff d F = algebraMap _ A.X.functionField (MvPowerSeries.coeff d H)
      rw [← hH, MvPowerSeries.coeff_map]
  rw [hl, ← MvPowerSeries.rename_map, ← RingHom.comp_apply (MvPowerSeries.map M.ι),
    ← MvPowerSeries.map_comp, hc, MvPowerSeries.map_comp, RingHom.comp_apply]

/-- **Residue independence** at `z` of unit series with coefficients in `S` persists at `z'`. -/
theorem residueIndep {ρ : ℕ}
    {F G : Fin ρ → MvPowerSeries (Fin A.rank ⊕ Fin A.chainLength) A.X.functionField}
    (hF : ∀ i, A.IsUnitSeriesAt z (F i)) (hG : ∀ i, A.IsUnitSeriesAt z (G i))
    (hFS : ∀ i d, MvPowerSeries.coeff d (F i) ∈ M.S)
    (hGS : ∀ i d, MvPowerSeries.coeff d (G i) ∈ M.S) (h : A.ResidueIndep z F G) :
    A'.ResidueIndep z'
      (fun i => MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι (toSubringSeries M.S (F i) (hFS i))))
      (fun i => MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι (toSubringSeries M.S (G i) (hGS i)))) := by
  obtain ⟨F₀, hF₀⟩ := exists_lift _ fun i => (hF i).1
  obtain ⟨G₀, hG₀⟩ := exists_lift _ fun i => (hG i).1
  rw [residueIndep_iff hF₀ hG₀] at h
  refine (residueIndep_iff (fun i => ?_) (fun i => ?_)).2 (h.map_rename M.φ M.eTC)
  · exact (M.rename_map_toSubringSeries (hFS i) (hF₀ i)).symm
  · exact (M.rename_map_toSubringSeries (hGS i) (hG₀ i)).symm

/-- **PER on a subring.** A witness of the codimension of `A` at `z` whose boundary monomials have inverses in `S` gives a witness of the codimension of `A'` at `z'` with the same `ρ`: the generator `φ(a)` of the boundary, the boundary monomials `φ(n_i)`, `φ(n'_i)` and the germs `φ(u_i)`, `φ(u'_i)`. -/
theorem witness {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    {τ' : A'.X.functionField →+* MvPowerSeries (Fin A'.rank) A'.X.functionField}
    (hτ : A.IsTorusExpansion τ) (hτ' : A'.IsTorusExpansion τ')
    {a : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    {ρ : ℕ} {n n' u u' : Fin ρ → A.X.presheaf.stalk z}
    (hn : ∀ i, A.IsBoundaryMonomialAt z (n i) ∧ A.IsBoundaryMonomialAt z (n' i))
    (hu : ∀ i, A.IsUnitSeriesAt z (A.normalizedExpansion τ a (n i) (u i)) ∧
      A.IsUnitSeriesAt z (A.normalizedExpansion τ a (n' i) (u' i)))
    (hind : A.ResidueIndep z (fun i => A.normalizedExpansion τ a (n i) (u i))
      (fun i => A.normalizedExpansion τ a (n' i) (u' i)))
    (hS : ∀ i, (algebraMap _ A.X.functionField (n i))⁻¹ ∈ M.S ∧
      (algebraMap _ A.X.functionField (n' i))⁻¹ ∈ M.S) :
    stalkIdeal A'.boundary z' = Ideal.span {M.φ a} ∧
    (∀ i, A'.IsBoundaryMonomialAt z' (M.φ (n i)) ∧ A'.IsBoundaryMonomialAt z' (M.φ (n' i))) ∧
    (∀ i, A'.IsUnitSeriesAt z' (A'.normalizedExpansion τ' (M.φ a) (M.φ (n i)) (M.φ (u i))) ∧
      A'.IsUnitSeriesAt z' (A'.normalizedExpansion τ' (M.φ a) (M.φ (n' i)) (M.φ (u' i)))) ∧
    A'.ResidueIndep z' (fun i => A'.normalizedExpansion τ' (M.φ a) (M.φ (n i)) (M.φ (u i)))
      (fun i => A'.normalizedExpansion τ' (M.φ a) (M.φ (n' i)) (M.φ (u' i))) := by
  refine ⟨by rw [M.boundary_map, ha, Ideal.map_span, Set.image_singleton],
    fun i => ⟨M.isBoundaryMonomialAt (hn i).1 (hS i).1, M.isBoundaryMonomialAt (hn i).2 (hS i).2⟩,
    fun i => ?_, ?_⟩
  · rw [M.normalizedExpansion_map hτ hτ' _ _ _ (hS i).1, M.normalizedExpansion_map hτ hτ' _ _ _ (hS i).2]
    exact ⟨M.isUnitSeriesAt (hu i).1 _, M.isUnitSeriesAt (hu i).2 _⟩
  · have h1 : (fun i => A'.normalizedExpansion τ' (M.φ a) (M.φ (n i)) (M.φ (u i))) = fun i =>
        MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι (toSubringSeries M.S
          (A.normalizedExpansion τ a (n i) (u i)) (M.normalizedExpansion_mem hτ a (n i) (u i) (hS i).1))) :=
      funext fun i => M.normalizedExpansion_map hτ hτ' a (n i) (u i) (hS i).1
    have h2 : (fun i => A'.normalizedExpansion τ' (M.φ a) (M.φ (n' i)) (M.φ (u' i))) = fun i =>
        MvPowerSeries.rename M.eTC (MvPowerSeries.map M.ι (toSubringSeries M.S
          (A.normalizedExpansion τ a (n' i) (u' i))
          (M.normalizedExpansion_mem hτ a (n' i) (u' i) (hS i).2))) :=
      funext fun i => M.normalizedExpansion_map hτ hτ' a (n' i) (u' i) (hS i).2
    rw [h1, h2]
    exact M.residueIndep (fun i => (hu i).1) (fun i => (hu i).2)
      (fun i => M.normalizedExpansion_mem hτ a (n i) (u i) (hS i).1)
      (fun i => M.normalizedExpansion_mem hτ a (n' i) (u' i) (hS i).2) hind

/-- **The codimension along a witness map defined on a subring.** If the codimension of `A` at `z` is at most `m`, the inverse of every boundary monomial at `z` lies in `S`, and the transcendence degree grows by at most `c`, then the codimension of `A'` at `z'` is at most `m + c`. Unlike `Singularity.LinkFrame.WitnessMap.codimLEAtPoint`, no chain conditions on `A'` are needed: every link frame has a torus expansion (`Singularity.LinkFrame.exists_isTorusExpansion`). -/
theorem codimLEAtPoint {m c : ℕ} (h : A.CodimLEAtPoint z m)
    (hS : ∀ n : A.X.presheaf.stalk z, A.IsBoundaryMonomialAt z n →
      (algebraMap _ A.X.functionField n)⁻¹ ∈ M.S)
    (htr : (@Algebra.trdeg k A'.X.functionField _ _ A'.algebraFunctionField).toNat ≤
      (@Algebra.trdeg k A.X.functionField _ _ A.algebraFunctionField).toNat + c) :
    A'.CodimLEAtPoint z' (m + c) := by
  obtain ⟨τ, a, ρ, n, n', u, u', hτ, ha, htr0, hn, hu, hind⟩ := h
  obtain ⟨τ', hτ'⟩ := A'.exists_isTorusExpansion
  obtain ⟨hb, hn', hu', hind'⟩ :=
    M.witness hτ hτ' ha hn hu hind fun i => ⟨hS _ (hn i).1, hS _ (hn i).2⟩
  exact ⟨τ', M.φ a, ρ, fun i => M.φ (n i), fun i => M.φ (n' i), fun i => M.φ (u i),
    fun i => M.φ (u' i), hτ', hb, (htr.trans (Nat.add_le_add_right htr0 c)).trans_eq
      (Nat.add_assoc ρ m c), hn', hu', hind'⟩

end SubWitnessMap

end LinkFrame

end Singularity
