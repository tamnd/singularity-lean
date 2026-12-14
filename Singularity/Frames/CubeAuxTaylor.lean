/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogPBasisStalk
import Singularity.Control.TaylorMonomial
import Singularity.Frames.BlowupFrame
import Singularity.Frames.CubeAuxOrigin
import Singularity.Frames.DirectionConclusion
import Singularity.Frames.StableDescent

/-!
# The log Taylor map at the origin over the lift of a Gauss point

Let `q : X_T ⟶ X_S` be a map of cube frames, `Y` the base change along `q` of a normalized blowup `Y₀` of `X_S`, and `y` the centre of the lift of `γ(w, ρ')` to `Y`, over the centre `y₀` of the lift of `γ(w, ρ)` (`Restricts.exists_originChart_gaussExtOf`). The map `g : Y ⟶ Y₀` sends the generic point to the generic point, so it carries the function field of `Y₀` into that of `Y`, compatibly with `K_S ⟶ K_T`. A log Taylor map `τ` of a chart at `y₀` with no parameters gives the log Taylor map `τ'` of the chart at the origin at `y`: by uniqueness of lifts (Theorem 9.1.4, Step 3), `τ'` is `τ` with the variables renamed, and `τ'(t_u) = t_u (1 + X_u)` for `u ∈ T \ S` (item 7d.3 of Statement P).
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Singularity

/-- Reindexing `∏ (1 + X_(f j))^(x_j)` along `Fin r ⊕ U ≃ Fin r'` splits it into two blocks. -/
private theorem monoUnit_reindex {σ R U : Type*} [CommRing R] [Fintype U] {r r' : ℕ}
    (eR : Fin r ⊕ U ≃ Fin r') {f : Fin r' → σ} {x : Fin r' → ℤ} {a : Fin r → ℤ} {c : U → ℤ}
    (h : x ∘ eR = Sum.elim a c) : monoUnit (R := R) f x =
      monoUnit (fun i => f (eR (.inl i))) a * ∏ u, onePlusX (f (eR (.inr u))) ^ c u := by
  rw [monoUnit, monoUnit, ← eR.prod_comp, Fintype.prod_sum_type]
  simp only [show ∀ k, x (eR k) = Sum.elim a c k from congrFun h, Sum.elim_inl, Sum.elim_inr]

/-- A base change of `𝔸(n; Z) ⟶ Z` between irreducible schemes maps the generic point to the generic point, since it is surjective. -/
private theorem apply_genericPoint_of_isPullback {n : Type u} {P X Z : Scheme.{u}}
    [IrreducibleSpace P] [IrreducibleSpace X] {a : P ⟶ 𝔸(n; Z)} {b : P ⟶ X} {c : X ⟶ Z}
    (h : IsPullback a b (𝔸(n; Z) ↘ Z) c) : b (genericPoint P) = genericPoint X := by
  have : Surjective b := MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  have hg := (genericPoint_spec P).image b.continuous
  rw [Set.image_univ_of_surjective b.surjective, closure_univ] at hg
  exact hg.eq (genericPoint_spec X)

/-- Two maps out of `K(X)` that extend the maps of local rings along two factorizations of one morphism `W ⟶ X` agree. -/
private theorem comp_eq_comp_of_comp_algebraMap {W X Y₁ Y₂ : Scheme.{u}} [IsIntegral W]
    [IsIntegral X] [IsIntegral Y₁] [IsIntegral Y₂] {a₁ : W ⟶ Y₁} {b₁ : Y₁ ⟶ X} {a₂ : W ⟶ Y₂}
    {b₂ : Y₂ ⟶ X} (h : a₁ ≫ b₁ = a₂ ≫ b₂) (w : W) {κ₁ : X.functionField →+* Y₁.functionField}
    {ν₁ : Y₁.functionField →+* W.functionField} {κ₂ : X.functionField →+* Y₂.functionField}
    {ν₂ : Y₂.functionField →+* W.functionField}
    (hκ₁ : κ₁.comp (algebraMap _ _) = (algebraMap _ _).comp (b₁.stalkMap (a₁ w)).hom)
    (hν₁ : ν₁.comp (algebraMap _ _) = (algebraMap _ _).comp (a₁.stalkMap w).hom)
    (hκ₂ : κ₂.comp (algebraMap _ _) = (algebraMap _ _).comp (b₂.stalkMap (a₂ w)).hom)
    (hν₂ : ν₂.comp (algebraMap _ _) = (algebraMap _ _).comp (a₂.stalkMap w).hom) :
    ν₁.comp κ₁ = ν₂.comp κ₂ := by
  have e₁ (x : X.presheaf.stalk ((a₁ ≫ b₁) w)) :
      ν₁ (κ₁ (algebraMap _ _ x)) = algebraMap _ _ (((a₁ ≫ b₁).stalkMap w).hom x) := by
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (congrArg ν₁ (DFunLike.congr_fun hκ₁ x)).trans
      (DFunLike.congr_fun hν₁ ((b₁.stalkMap (a₁ w)).hom x))
  have e₂ (x : X.presheaf.stalk ((a₂ ≫ b₂) w)) :
      ν₂ (κ₂ (algebraMap _ _ x)) = algebraMap _ _ (((a₂ ≫ b₂).stalkMap w).hom x) := by
    rw [Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (congrArg ν₂ (DFunLike.congr_fun hκ₂ x)).trans
      (DFunLike.congr_fun hν₂ ((b₂.stalkMap (a₂ w)).hom x))
  rw [h] at e₁
  exact IsLocalization.ringHom_ext (nonZeroDivisors (X.presheaf.stalk ((a₂ ≫ b₂) w)))
    (RingHom.ext fun x => (e₁ x).trans (e₂ x).symm)

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- **The log Taylor map at the origin at the lift of a Gauss point (item 7d.3).** In the setting of `Restricts.exists_originChart_gaussExtOf`, with `k` F-finite: `g : Y ⟶ Y₀` carries `x` with image `ι(f) ∏ t_v^(n_v)` in `K(Y₀)` to an element with image `ι(f) ∏ t_v^(n_v)` in `K(Y)`, the `t_u` of `Y` are the coordinates `t_u` of `X_T`, and a log Taylor map `τ` for a chart `Ch` at `y₀` with no parameters and lifts `b` of a `p`-basis gives the log Taylor map `τ'` of the chart at the origin for `g(b)`, with `τ'(g f) = τ(f)` up to renaming the variables by `ι` and `τ'(t_u) = t_u (1 + X_u)`. -/
theorem Restricts.exists_logTaylorChart_gaussExtOf [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hq : C.Restricts C₀ q) (hS : S ⊆ T)
    {Ξ₀ : C₀.frame.X.IdealSheafData} (hΞ₀ : C₀.frame.IsStable Ξ₀) {Y₀ : Scheme.{u}}
    {f₀ : Y₀ ⟶ C₀.frame.X} (hf₀ : IsNormalizedBlowup f₀ Ξ₀) (w : A.Link)
    {ρ' ρ : Patching.Var → ℝ} (hρ' : ρ' ∈ cubeBox T) (hρ : ρ ∈ cubeBox S)
    (hρρ' : ∀ v ∈ S, ρ' v = ρ v) {y₀ : Y₀}
    (hy₀ : (LinkPoint.lift (C₀.frame.isModel_of_isStable hΞ₀ hf₀)
      (C₀.gaussExtOf w ρ hρ)).centre = y₀) :
    ∃ y : ↥(pullback f₀ q), (LinkPoint.lift (C.frame.isModel_of_isStable
        (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀) (isNormalizedBlowup_pullback_snd hq hf₀))
        (C.gaussExtOf w ρ' hρ')).centre = y ∧ pullback.fst f₀ q y = y₀ ∧
      haveI := isIntegral_of_isNormalizedBlowup hΞ₀ hf₀
      haveI := isIntegral_of_isNormalizedBlowup (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
        (isNormalizedBlowup_pullback_snd hq hf₀)
      (∀ (x : Y₀.presheaf.stalk (pullback.fst f₀ q y)) (g : A.X.functionField) (n : S → ℕ),
        algebraMap _ Y₀.functionField x =
            blowupFieldEquiv hΞ₀ hf₀ (C₀.ι g * ∏ v, C₀.coordFn v ^ n v) →
          algebraMap _ (pullback f₀ q).functionField (((pullback.fst f₀ q).stalkMap y).hom x) =
            blowupFieldEquiv (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
              (isNormalizedBlowup_pullback_snd hq hf₀)
              (C.ι g * ∏ v : S, C.coordFn ⟨v, hS v.2⟩ ^ n v)) ∧
      (∀ u : ULift.{u} ↥(T \ S), algebraMap _ (pullback f₀ q).functionField
          ((pullback f₀ q).presheaf.germ ⊤ y trivial
            ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩))) =
        blowupFieldEquiv (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
          (isNormalizedBlowup_pullback_snd hq hf₀)
          (C.coordFn ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩)) ∧
      ∀ Ch : LogChart (Y₀.presheaf.stalk (pullback.fst f₀ q y))
        (pullbackIdealAt f₀ C₀.cubeBoundary (pullback.fst f₀ q y)),
      ∃ (Ch' : LogChart ((pullback f₀ q).presheaf.stalk y)
          (pullbackIdealAt (pullback.snd f₀ q) C.cubeBoundary y))
        (ψ : Ch'.monoid ≃+ (ULift.{u} ↥(T \ S) →₀ ℕ) × Ch.monoid)
        (eR : Fin Ch.rank ⊕ ULift.{u} ↥(T \ S) ≃ Fin Ch'.rank),
        (∀ c x, ((ψ.symm (c, x) : Fin Ch'.rank → ℤ) ∘ eR) =
          Sum.elim (x : Fin Ch.rank → ℤ) fun v => (c v : ℤ)) ∧
        (∀ x, Ch'.mono x = ((pullback.fst f₀ q).stalkMap y).hom (Ch.mono (ψ x).2) *
          ∏ u : ULift.{u} ↥(T \ S), (pullback f₀ q).presheaf.germ ⊤ y trivial
            ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩)) ^
              (ψ x).1 u) ∧
        (Ch.dim = 0 → Ch'.dim = 0) ∧
        ((∀ i, (Pi.single i 1 : Fin Ch.rank → ℤ) ∈ Ch.monoid) →
          ∀ j, (Pi.single j 1 : Fin Ch'.rank → ℤ) ∈ Ch'.monoid) ∧
        ∀ {s : ℕ} (b : Fin s → Y₀.presheaf.stalk (pullback.fst f₀ q y)),
          (∃ _ : ExpChar (ResidueField (Y₀.presheaf.stalk (pullback.fst f₀ q y))) p,
            IsAbsolutePBasis p fun m => residue _ (b m)) →
          (∃ _ : ExpChar (ResidueField ((pullback f₀ q).presheaf.stalk y)) p,
            IsAbsolutePBasis p fun m => residue _ (((pullback.fst f₀ q).stalkMap y).hom (b m))) ∧
          (Ch.dim = 0 → ∀ τ, IsLogTaylorMap Ch b τ → ∃ τ', IsLogTaylorMap Ch'
            (fun m => ((pullback.fst f₀ q).stalkMap y).hom (b m)) τ' ∧
            ∃ ι : Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s ↪ Fin Ch'.rank ⊕ Fin Ch'.dim ⊕ Fin s,
              (∀ i, ι (.inl i) = .inl (eR (.inl i))) ∧ (∀ m, ι (.inr (.inr m)) = .inr (.inr m)) ∧
              (∀ f, τ' (((pullback.fst f₀ q).stalkMap y).hom f) = MvPowerSeries.rename ι
                (MvPowerSeries.map ((pullback.fst f₀ q).stalkMap y).hom (τ f))) ∧
              ∀ u : ULift.{u} ↥(T \ S), τ' ((pullback f₀ q).presheaf.germ ⊤ y trivial
                ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩))) =
              MvPowerSeries.C ((pullback f₀ q).presheaf.germ ⊤ y trivial
                ((pullback.snd f₀ q).appTop (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩))) *
                (1 + MvPowerSeries.X (.inl (eR (.inr u))))) := by
  have := isIntegral_of_isNormalizedBlowup hΞ₀ hf₀
  have hJ := hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀
  have hf' := isNormalizedBlowup_pullback_snd hq hf₀
  have := isIntegral_of_isNormalizedBlowup hJ hf'
  obtain ⟨y, hyc, hy, H⟩ := hq.exists_originChart_gaussExtOf (p := p) hΞ₀ hf₀ w hρ' hρ hρρ' hy₀
  set g := pullback.fst f₀ q
  set f' := pullback.snd f₀ q
  have hκ := functionFieldMap_comp_algebraMap
    (apply_genericPoint_of_isPullback hq.isPullback_sdiffCoords)
  have hgη := apply_genericPoint_of_isPullback ((IsPullback.of_hasPullback f₀ q).flip.paste_horiz
    hq.isPullback_sdiffCoords)
  refine ⟨y, hyc, hy, fun x g' n hx => ?_, fun u => ?_, fun Ch => ?_⟩
  · have := DFunLike.congr_fun (comp_eq_comp_of_comp_algebraMap (pullback.condition (f := f₀)
      (g := q)) y
      (blowupFieldEquiv_comp_algebraMap hΞ₀ hf₀ _) (functionFieldMap_comp_algebraMap hgη y) (hκ _)
      (blowupFieldEquiv_comp_algebraMap hJ hf' y)) (C₀.ι g' * ∏ v, C₀.coordFn v ^ n v)
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [← functionFieldMap_algebraMap hgη, hx, this]
    congr 1
    rw [map_mul, map_prod, ← hq.comp_ι hκ]
    congr 1
    exact Finset.prod_congr rfl fun v _ => by
      rw [map_pow]; exact congrArg (· ^ n v) (hq.map_coord hκ v (hS v.2))
  · have : Nonempty (⊤ : C.frame.X.Opens) := ⟨⟨f' y, trivial⟩⟩
    have h := blowupFieldEquiv_algebraMap hJ hf' y (C.frame.X.presheaf.germ ⊤ (f' y) trivial
      (C.coord ⟨u.down, (Finset.mem_sdiff.1 u.down.2).1⟩))
    rw [Scheme.algebraMap_germ_eq_germToFunctionField] at h
    exact (h.trans (congrArg (algebraMap _ (pullback f₀ q).functionField)
      (Scheme.Hom.germ_stalkMap_apply f' ⊤ y trivial _))).symm
  obtain ⟨Ch', ψ, eR, hc, hψ, hd', hs, hb'⟩ := H Ch
  refine ⟨Ch', ψ, eR, hc, hψ, hd', hs, fun {s} b hb => ⟨hb' b hb, fun hd τ hτ => ?_⟩⟩
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have := hf₀.isProper
  have := hf'.isProper
  have := (hf₀.isDomain_isIntegrallyClosed (g y)).1
  have := (hf'.isDomain_isIntegrallyClosed y).1
  obtain ⟨τ', hτ', -⟩ :=
    existsUnique_isLogTaylorMap_stalk k hk (f' ≫ C.frame.toBase) y Ch' _ (hb' b hb)
  have hp : (p : MvPowerSeries (Fin Ch'.rank ⊕ Fin Ch'.dim ⊕ Fin s)
      ((pullback f₀ q).presheaf.stalk y)) = 0 := by
    rw [← map_natCast (MvPowerSeries.C (σ := Fin Ch'.rank ⊕ Fin Ch'.dim ⊕ Fin s)
      (R := (pullback f₀ q).presheaf.stalk y)), natCast_eq_zero_stalk k (f' ≫ C.frame.toBase) y,
      map_zero]
  let ι : Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s ↪ Fin Ch'.rank ⊕ Fin Ch'.dim ⊕ Fin s :=
    (Function.Embedding.inl.trans eR.toEmbedding).sumMap
      ((finCongr (hd.trans (hd' hd).symm)).toEmbedding.sumMap (.refl _))
  have hτι := (hasLogLifting_stalk k hk (f₀ ≫ C₀.frame.toBase) (g y) Ch b hb _ (varIdeal _ _)
    isAdicComplete_varIdeal hp
    ((Ideal.Quotient.mk _).comp ((MvPowerSeries.C).comp (g.stalkMap y).hom))
    (fun a => MvPowerSeries.C ((g.stalkMap y).hom (Ch.mono a)) *
      monoUnit (fun i => .inl (eR (.inl i))) (a : Fin Ch.rank → ℤ))
    (fun l => (Fin.cast hd l).elim0)
    (fun m => MvPowerSeries.C ((g.stalkMap y).hom (b m)) + MvPowerSeries.X (.inr (.inr m)))
    (by simp [Ch.mono_zero, monoUnit_zero])
    (fun a a' => by
      simp only [Ch.mono_add, AddSubmonoid.coe_add, monoUnit_add, map_mul, Units.val_mul]; ring)
    (fun a => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr (by simp [constantCoeff_monoUnit])))
    (fun l => (Fin.cast hd l).elim0)
    (fun m => Ideal.Quotient.eq.mpr (sub_mem_varIdeal_iff.mpr (by simp)))).unique
    (y₁ := τ'.comp (g.stalkMap y).hom) (y₂ := (MvPowerSeries.rename ι).toRingHom.comp
      ((MvPowerSeries.map (g.stalkMap y).hom).comp τ))
    ⟨congrArg (RingHom.comp · (g.stalkMap y).hom) (LogChart.isLogTaylorMap_iff.mp hτ').1,
      fun a => by
      rw [RingHom.comp_apply, show (g.stalkMap y).hom (Ch.mono a) = Ch'.mono (ψ.symm (0, a)) by
        simp [hψ], hτ'.map_mono_eq, monoUnit_reindex eR (hc 0 a)]
      simp [hψ], fun l => (Fin.cast hd l).elim0, hτ'.map_pBasis⟩
    ⟨RingHom.ext fun f => Ideal.Quotient.eq.mpr
      (sub_mem_varIdeal_iff.mpr (by simp [hτ.constantCoeff_eq])), fun a => by
      simp only [RingHom.comp_apply, hτ.map_mono_eq, map_mul, MvPowerSeries.map_C]
      congr 1
      · exact MvPowerSeries.rename_C _ _
      · exact map_monoUnit_of_map_X ((MvPowerSeries.rename ι).toRingHom.comp
          (MvPowerSeries.map (g.stalkMap y).hom)) (fun _ => by
            rw [RingHom.comp_apply, MvPowerSeries.map_X]; exact MvPowerSeries.rename_X _ _) _,
      fun l => (Fin.cast hd l).elim0, fun m => by
      simp only [RingHom.comp_apply, hτ.map_pBasis, map_add, MvPowerSeries.map_C,
        MvPowerSeries.map_X]
      exact congrArg₂ (· + ·) (MvPowerSeries.rename_C _ _) (MvPowerSeries.rename_X _ _)⟩
  refine ⟨τ', hτ', ι, fun _ => rfl, fun _ => rfl, fun f => DFunLike.congr_fun hτι f, fun u => ?_⟩
  have ht := hψ (ψ.symm (Finsupp.single u 1, 0))
  simp [Ch.mono_zero, Finsupp.single_apply, pow_ite] at ht
  rw [← ht, hτ'.map_mono_eq, monoUnit_reindex eR (hc _ 0)]
  simp [monoUnit_zero, Finsupp.single_apply, pow_ite]

end LinkFrame.CubeFrame

end Singularity
