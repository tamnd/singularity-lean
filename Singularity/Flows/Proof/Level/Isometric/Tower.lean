/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.Isometric.Embed
import Singularity.Flows.Proof.Level.Isometric.ImmediateCard
import Singularity.Flows.Proof.Level.Isometric.TowerBase
import Singularity.Flows.Proof.Level.Isometric.TowerFibre
import Singularity.Flows.Proof.Level.Isometric.TowerTop

/-!
# Level towers

This file is item F26-1e5b of the plan for Statement F (issue #1434). It proves the step
`Singularity.Model.ExistsLevelTower` (`Singularity.Model.existsLevelTower`): every big extension
`E₁` of the large valued field `(P, w)` lies, isometrically over `P`, in a big extension `E` with a
level tower (`Singularity.Model.LevelTower`). This is the paragraph *The inputs at one level.* of
the subsection "The descent on levels" of Section 19.3.

## The proof

Let `c₀ = (#P ⊔ ℵ₀) ^ ℵ₀`.

* The extension. `E₁` lies in a big extension `E` with more than `c₀` residues
  (`Singularity.Hull.BigIsometricExtension.exists_lt_cardinalMk_residueField`).
* The generic point over the base. An isometric evaluation `ξ₀` of the bounded series over `P` in
  `n` variables, equal to the embedding of `P` on constants
  (`Singularity.LargeField.exists_isIsometricEval`), gives by restriction to the base variables an
  isometric evaluation `ξ₁` in `j` variables (`Singularity.Model.evalExtend`). The field `P` is
  algebraically closed, hence perfect, so `Singularity.Model.exists_levelTowerBase` gives the field
  `K'` with its orthonormal `p`-basis, immediate over a field with at most `c₀` elements, so
  `#K' ≤ c₀` (`Singularity.cardinalMk_le_of_isImmediateSubfield`). These form the first stage `B`
  of the tower (`Singularity.Model.levelBaseOf`).
* The fibre. Since `(#K' ⊔ ℵ₀) ^ ℵ₀ ≤ c₀` is less than the number of residues of `E`,
  `Singularity.Model.LevelBase.nonempty_levelFibre` gives the second stage: the evaluation `ξ'` in
  all variables, the closed field `KKj` with its orthonormal `p`-basis and the evaluation `ζ` of
  the series over `Kj` in the fibre variables. `KKj` is in the closure of the quotients of values of
  `ζ`, so it has at most `c₀` elements (`Singularity.Model.LevelBase.LevelFibre.cardinalMk_KKj_le`).
* The generic embedding `η'` of `K` is the `p^a`-th root of `h ↦ ξ'(Φ(h^(p^a)))`
  (`Singularity.Model.PowerSeriesModel.exists_genericEmbedding`). It sends the base members
  `t_m`, `m < j`, into `K'`, because `Φ(t_m) = β_m(W)` in the base variables
  (`Singularity.Model.eta_mem_K'_of_base`).
* The field `KK = KKj ⊔ η'(K)` is generated over `KKj` by the images of finitely many generators of
  `K` over `k`, whose `p^a`-th powers lie in `KKj`, so it is closed
  (`Singularity.Model.isValuedClosed_sup_closure`), and it has at most `c₀` elements, so it is
  small.

## Main results

* `Singularity.Model.levelBaseOf`: the first stage of a level tower from a base in the base
  variables.
* `Singularity.Model.LevelBase.LevelFibre.cardinalMk_KKj_le`: the size of the closed field of a
  second stage.
* `Singularity.Model.existsLevelTower`: the step `ExistsLevelTower`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Cardinal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Extend

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0} {n j : ℕ}
  (hj : j ≤ n)

/-- The evaluation `g ↦ ξ(g)` of the bounded series in the `j` base variables, for a map `ξ` on the
bounded series in `n` variables. -/
def evalExtend (ξ : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} → Q)
    (g : {g : MvPowerSeries (Fin j) P // IsUnitBounded w g}) : Q :=
  ξ ⟨extendVars hj g.1, (isUnitBounded_extendVars_iff hj).2 g.2⟩

variable {hj} {ξ : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} → Q}

omit [Field Q] in
theorem eq_evalExtend (f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f})
    (g : {g : MvPowerSeries (Fin j) P // IsUnitBounded w g}) (hf : f.1 = extendVars hj g.1) :
    ξ f = evalExtend hj ξ g :=
  congrArg ξ (Subtype.ext hf)

/-- The restriction of an isometric evaluation to the base variables is isometric. -/
theorem isIsometricEval_evalExtend (hξ : IsIsometricEval w v ξ) :
    IsIsometricEval w v (evalExtend hj ξ) :=
  ⟨fun f g h hh => hξ.add _ _ _ (show extendVars hj h.1 = extendVars hj f.1 + extendVars hj g.1 by
      rw [hh, extendVars_eq_rename, extendVars_eq_rename, extendVars_eq_rename, map_add]),
    fun f g h hh => hξ.mul _ _ _ (show extendVars hj h.1 = extendVars hj f.1 * extendVars hj g.1 by
      rw [hh, extendVars_eq_rename, extendVars_eq_rename, extendVars_eq_rename, map_mul]),
    fun f => (hξ.valuation _).trans (unitNorm_extendVars hj f.2).2⟩

omit [Field Q] in
/-- The restriction to the base variables keeps the values on constants. -/
theorem evalExtend_C {i : P → Q} (hξC : ∀ c f, f.1 = C c → ξ f = i c) (c : P)
    (g : {g : MvPowerSeries (Fin j) P // IsUnitBounded w g}) (hg : g.1 = C c) :
    evalExtend hj ξ g = i c :=
  hξC c _ (show extendVars hj g.1 = C c by rw [hg, extendVars_eq_rename, rename_C])

variable (hj) {p : ℕ} [ExpChar Q p] {W : Fin j → MvPowerSeries (Fin j) P}

/-- **The first stage of a level tower** from a base in the `j` base variables: a field `K'` with
an orthonormal `p`-basis `u`, and the properties of `Singularity.Model.exists_levelTowerBase` for
the restriction `evalExtend hj ξ` of an isometric evaluation `ξ` in `n` variables. -/
def levelBaseOf (K' : Subfield Q) (hsc : IsSphericallyComplete (v.comap K'.subtype))
    (u : Fin j → K') (hu : IsOrthonormalPBasis p (v.comap K'.subtype) u)
    (hξ : IsIsometricEval w v ξ)
    (hξK : ∀ f (g : MvPowerSeries (Fin j) P), IsUnitBounded w g → f.1 = subst W g →
      evalExtend hj ξ f ∈ K')
    (hdiv : ∀ x ∈ K', x ≠ 0 → ∃ (a b : {f : MvPowerSeries (Fin j) P // IsUnitBounded w f})
      (g g' : MvPowerSeries (Fin j) P), IsUnitBounded w g ∧ IsUnitBounded w g' ∧
        a.1 = subst W g ∧ b.1 = subst W g' ∧
          v (x - evalExtend hj ξ a / evalExtend hj ξ b) < v x)
    (hueq : ∀ i f, f.1 = W i → (u i : Q) = evalExtend hj ξ f) : LevelBase w v p hj W where
  K' := K'
  isSphericallyComplete := hsc
  u := u
  isOrthonormalPBasis_u := hu
  ξ := ξ
  ξ_add := hξ.add
  ξ_mul := hξ.mul
  valuation_ξ := hξ.valuation
  ξ_mem_K' f g hg hf := by
    have hb : IsUnitBounded w (subst W g) :=
      (isUnitBounded_extendVars_iff hj).1 (by rw [← hf]; exact f.2)
    rw [eq_evalExtend (ξ := ξ) f ⟨_, hb⟩ hf]
    exact hξK _ g hg rfl
  exists_div_K' x hx hx0 := by
    obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := hdiv x hx hx0
    exact ⟨⟨extendVars hj a.1, (isUnitBounded_extendVars_iff hj).2 a.2⟩,
      ⟨extendVars hj b.1, (isUnitBounded_extendVars_iff hj).2 b.2⟩, g, g', hg, hg',
      congrArg (extendVars hj) ha, congrArg (extendVars hj) hb, hlt⟩
  u_eq i f hf := by
    rw [hueq i ⟨W i, (isUnitBounded_extendVars_iff hj).1 (by rw [← hf]; exact f.2)⟩ rfl]
    exact (eq_evalExtend f _ hf).symm

end Extend

section Fibre

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {p : ℕ}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {n j : ℕ} {hj : j ≤ n}
  {W : Fin j → MvPowerSeries (Fin j) P}

/-- **The size of the closed field of a level.** If `ℵ₀ ≤ c`, `#Kj ^ ℵ₀ ≤ c` and `c ^ ℵ₀ ≤ c`, then
`KKj` has at most `c` elements: it lies in the closure of the quotients of the values of `ζ`. -/
theorem LevelBase.LevelFibre.cardinalMk_KKj_le {B : LevelBase w E.val p hj W} (Z : B.LevelFibre)
    {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hKj : #B.Kj ^ ℵ₀ ≤ c) (hc' : c ^ ℵ₀ ≤ c) : #Z.KKj ≤ c := by
  let D := {f : MvPowerSeries (FibreIndex n j) B.Kj //
    IsUnitBounded (E.val.comap B.Kj.subtype) f}
  let T : Set E.Q := Set.range fun fg : D × D => (Z.ζ fg.1 : E.Q) / Z.ζ fg.2
  have hsub : (Z.KKj : Set E.Q) ⊆ valuedClosure E.val T := fun x hx ε hε => by
    obtain ⟨f, g, h⟩ := Z.exists_div_ζ ⟨x, hx⟩ ε hε
    exact ⟨_, ⟨(f, g), rfl⟩, h⟩
  have hD : #D ≤ c :=
    (mk_le_of_injective Subtype.val_injective).trans (cardinalMk_mvPowerSeries_le.trans hKj)
  have hT : #T ≤ c := mk_range_le.trans (by rw [mk_prod, lift_id]; exact mul_le_of_le hc hD hD)
  calc #Z.KKj = #(Z.KKj : Set E.Q) := rfl
    _ ≤ #(valuedClosure E.val T) := mk_le_mk_of_subset hsub
    _ ≤ (#T ⊔ ℵ₀) ^ ℵ₀ := cardinalMk_valuedClosure_le_max T
    _ ≤ c ^ ℵ₀ := power_le_power_right (max_le hT hc)
    _ ≤ c := hc'

end Fibre

section Base

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : QuotientKind} {S : PowerSeriesModel p w η t j} {W β : Fin j → MvPowerSeries (Fin j) P}
  {Q : Type u} [Field Q] [Algebra k Q] {v : Valuation Q ℝ≥0} [ExpChar Q p]

/-- **The base members go into `K'`.** Let `ξ'` agree with the evaluation of a first stage `B` on
the series in the base variables, and let `η'` agree with `ξ' ∘ Φ` on `M`. Then `η'(t_m) ∈ K'`
for `m < j`, because `Φ(t_m)` is the series `β_m(W)` in the base variables. -/
theorem eta_mem_K'_of_base (hQ : S.IsQuotientCoordinates hj κ W β) (B : LevelBase w v p hj W)
    {ξ' : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} → Q}
    (hξ' : ∀ f (g : MvPowerSeries (Fin j) P), f.1 = extendVars hj g → ξ' f = B.ξ f)
    {η' : K →ₐ[k] Q} (hη' : ∀ (h : S.M) f, f.1 = S.Φ h → ξ' f = η' h) (m : Fin j) :
    η' (t (Fin.castLE hj m)) ∈ B.K' := by
  let h : S.M := ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  obtain ⟨hβ, hβeq⟩ := hQ.baseMap_eq m
  have hΦ : S.Φ h = extendVars hj (subst W (β m)) := by
    rw [← hβeq]
    exact eq_extendVars_frameCoeff_of_mem_varsIn hj (S.base ⟨Fin.castLE hj m, m.2⟩)
  have e := hη' h ⟨S.Φ h, S.isUnitBounded_Φ h⟩ rfl
  change η' (h : K) ∈ B.K'
  rw [← e, hξ' _ _ hΦ]
  exact B.ξ_mem_K' _ (β m) hβ hΦ

/-- **The base field goes into `K'`** (field `map_mem_K'` of `Singularity.Model.LevelTower`), when
`K'` contains the image of `k`. -/
theorem map_mem_K'_of_base (hQ : S.IsQuotientCoordinates hj κ W β) (B : LevelBase w v p hj W)
    (hk : ∀ c : k, algebraMap k Q c ∈ B.K')
    {ξ' : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} → Q}
    (hξ' : ∀ f (g : MvPowerSeries (Fin j) P), f.1 = extendVars hj g → ξ' f = B.ξ f)
    {η' : K →ₐ[k] Q} (hη' : ∀ (h : S.M) f, f.1 = S.Φ h → ξ' f = η' h) :
    ∀ h ∈ baseField k t j, η' h ∈ B.K' := by
  intro h hh
  have hle : IntermediateField.adjoin k (η' '' (t '' {m | (m : ℕ) < j})) ≤
      B.K'.toIntermediateField hk := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    have := eta_mem_K'_of_base hQ B hξ' hη' ⟨m, hm⟩
    rwa [show Fin.castLE hj ⟨m, hm⟩ = m from Fin.ext rfl] at this
  have hmem : η' h ∈ (baseField k t j).map η' := Set.mem_image_of_mem η' hh
  rw [baseField, IntermediateField.adjoin_map] at hmem
  exact hle hmem

end Base

variable (k : Type u) [Field k] (p : ℕ)

/-- **Level towers** (step of item F26, item F26-1e5b). Every big extension `E₁` of the large
valued field `(P, w)` of a level model lies, isometrically over `P`, in a big extension `E` with a
level tower. -/
theorem existsLevelTower : ExistsLevelTower k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hS _ E₁
  -- The characteristic.
  have hp : p ≠ 0 := hS.stateFrame.p_ne_zero
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp⟩
  have : CharP k p := ((algebraMap k K).charP_iff_charP p).2 inferInstance
  have : CharP P p := ((algebraMap k P).charP_iff_charP p).1 inferInstance
  have : ExpChar P p := ExpChar.prime Fact.out
  have : IsAlgClosed P := hS.isLarge.isAlgClosed
  have hW : IsQuotientPolydisc w p W := hS.isQuotientCoordinates.isQuotientPolydisc
  -- The big extension.
  set c₀ : Cardinal.{u} := (#P ⊔ ℵ₀) ^ ℵ₀ with hc₀
  have hc₀ℵ : ℵ₀ ≤ c₀ := (le_max_right _ _).trans (self_le_power _ one_le_aleph0)
  have hPc : #P ≤ c₀ := (le_max_left _ _).trans (self_le_power _ one_le_aleph0)
  have hc₀' : c₀ ^ ℵ₀ = c₀ := by rw [hc₀, ← power_mul, aleph0_mul_aleph0]
  obtain ⟨E, e, he, hei, hres⟩ :=
    BigIsometricExtension.exists_lt_cardinalMk_residueField p E₁ c₀
  have : CharP E.Q p := ((algebraMap k E.Q).charP_iff_charP p).1 inferInstance
  have : ExpChar E.Q p := ExpChar.prime Fact.out
  have : IsAlgClosed E.Q := E.isLarge.isAlgClosed
  -- The generic point over the base.
  obtain ⟨ξ₀, hξ₀, hξ₀C⟩ := LargeField.exists_isIsometricEval E.isLarge p w E.i E.val_i (Fin n)
    ((power_le_power_right (le_max_left _ _)).trans_lt hres)
  obtain ⟨K', u, hsc, hu, hiK, hξK, hdiv, hueq, hFK, himm⟩ :=
    exists_levelTowerBase E hW (isIsometricEval_evalExtend (hj := hj) hξ₀) (evalExtend_C hξ₀C)
  let B : LevelBase w E.val p hj W := levelBaseOf hj K' hsc u hu hξ₀ hξK hdiv hueq
  have hF : #(Subfield.closure {x | ∃ (f : {f : MvPowerSeries (Fin j) P // IsUnitBounded w f})
      (g : MvPowerSeries (Fin j) P), IsUnitBounded w g ∧ f.1 = subst W g ∧
        x = evalExtend hj ξ₀ f}) ≤ c₀ := by
    refine (Subfield.cardinalMk_closure_le_max _).trans (max_le ?_ hc₀ℵ)
    have hsub : {x | ∃ (f : {f : MvPowerSeries (Fin j) P // IsUnitBounded w f})
        (g : MvPowerSeries (Fin j) P), IsUnitBounded w g ∧ f.1 = subst W g ∧
          x = evalExtend hj ξ₀ f} ⊆ Set.range (evalExtend hj ξ₀) := by
      rintro _ ⟨f, -, -, -, rfl⟩
      exact ⟨f, rfl⟩
    exact (mk_le_mk_of_subset hsub).trans (mk_range_le.trans
      ((mk_le_of_injective Subtype.val_injective).trans
        (cardinalMk_mvPowerSeries_le.trans (power_le_power_right (le_max_left _ _)))))
  have hK' : #K' ≤ c₀ := (cardinalMk_le_of_isImmediateSubfield hFK himm).trans
    ((power_le_power_right (max_le hF hc₀ℵ)).trans hc₀'.le)
  have hKj : #B.Kj ^ ℵ₀ ≤ c₀ :=
    (power_le_power_right ((B.cardinalMk_Kj_le hW).trans (max_le hK' hc₀ℵ))).trans hc₀'.le
  -- The fibre.
  obtain ⟨Z⟩ := B.nonempty_levelFibre hξ₀C hW
    ((power_le_power_right (max_le hK' hc₀ℵ)).trans hc₀'.le |>.trans_lt hres)
  have hKKj : #Z.KKj ≤ c₀ := Z.cardinalMk_KKj_le hc₀ℵ hKj hc₀'.le
  -- The generic embedding.
  obtain ⟨η', hη'v, hη'Φ, hη'pow⟩ := S.exists_genericEmbedding Z.isIsometricEval E.i Z.ξ'_C
  have hiKKj : ∀ c, E.i c ∈ Z.KKj := fun c => by
    rw [← Z.ξ'_C c ⟨C c, isUnitBounded_C c⟩ rfl]
    exact Z.ξ'_mem_KKj _
  have hk : ∀ c : k, algebraMap k E.Q c ∈ B.K' := fun c => by
    rw [← E.i.commutes c]
    exact hiK _
  -- The field `KK`.
  set KK := Z.KKj ⊔ η'.fieldRange.toSubfield with hKK
  have hclosed : IsValuedClosed E.val (KK : Set E.Q) := by
    obtain ⟨s₀, hs₀⟩ := hS.stateFrame.isFunctionField
    set T := η' '' (s₀ : Set K)
    have hrange : η'.fieldRange.toSubfield =
        Subfield.closure (Set.range (algebraMap k E.Q) ∪ T) := by
      rw [AlgHom.fieldRange_eq_map, ← hs₀, IntermediateField.adjoin_map,
        IntermediateField.adjoin_toSubfield]
    have heq : KK = Z.KKj ⊔ Subfield.closure T := by
      rw [hKK, hrange]
      refine le_antisymm (sup_le le_sup_left (Subfield.closure_le.2
        (Set.union_subset ?_ fun x hx =>
          (le_sup_right : Subfield.closure T ≤ Z.KKj ⊔ Subfield.closure T)
            (Subfield.subset_closure hx))))
        (sup_le_sup_left (Subfield.closure_mono Set.subset_union_right) _)
      rintro _ ⟨c, rfl⟩
      refine le_sup_left (a := Z.KKj) ?_
      rw [← E.i.commutes c]
      exact hiKKj _
    rw [heq]
    obtain ⟨c, hc⟩ := hS.isLarge.surjective 2
    refine isValuedClosed_sup_closure E.isLarge.isSphericallyComplete Z.isValuedClosed_KKj
      ⟨E.i c, hiKKj c, ?_, ?_⟩ (s₀.finite_toSet.image _) (pow_ne_zero S.a hp) ?_
    · rw [E.val_i, hc]
      norm_num
    · rw [E.val_i, hc]
      norm_num
    · rintro _ ⟨h, -, rfl⟩
      rw [hη'pow h ⟨_, S.isUnitBounded_Φ ⟨h ^ p ^ S.a, S.pow_mem h⟩⟩ rfl]
      exact Z.ξ'_mem_KKj _
  have hsmall : IsSmallSet E.val (KK : Set E.Q) := by
    refine ⟨lt_of_le_of_lt ?_ hres, LargeField.aleph0_lt_cardinalMk_residueField E.isLarge⟩
    set U : Set E.Q := (Z.KKj : Set E.Q) ∪ Set.range η'
    have hle : KK ≤ Subfield.closure U :=
      sup_le (fun x hx => Subfield.subset_closure (Or.inl hx)) fun x hx => by
        obtain ⟨h, rfl⟩ := AlgHom.mem_fieldRange.1 hx
        exact Subfield.subset_closure (Or.inr ⟨h, rfl⟩)
    calc #(KK : Set E.Q) ≤ #(Subfield.closure U) := mk_le_mk_of_subset hle
      _ ≤ max #U ℵ₀ := Subfield.cardinalMk_closure_le_max _
      _ ≤ c₀ := max_le ((mk_union_le _ _).trans (add_le_of_le hc₀ℵ hKKj
          (mk_range_le.trans ((mk_le_of_injective η.injective).trans hPc)))) hc₀ℵ
  refine ⟨E, inferInstance, e, he, hei, ⟨{
    η' := η'
    valuation_η' := hη'v
    K' := B.K'
    KK := KK
    i_mem_K' := hiK
    K'_le := fun x hx => le_sup_left (a := Z.KKj) (Z.Kj_le_KKj (B.K'_le_Kj hx))
    map_mem_K' := map_mem_K'_of_base hS.isQuotientCoordinates B hk Z.ξ'_extendVars hη'Φ
    map_mem_KK := fun h => le_sup_right (a := Z.KKj) (AlgHom.mem_fieldRange.2 ⟨h, rfl⟩)
    isSphericallyComplete := hsc
    isValuedClosed := hclosed
    isSmallSet := hsmall
    u := u
    isOrthonormalPBasis_u := hu
    ξ := Z.ξ'
    ξ_add := Z.isIsometricEval.add
    ξ_mul := Z.isIsometricEval.mul
    valuation_ξ := Z.isIsometricEval.valuation
    ξ_C := Z.ξ'_C
    ξ_Φ := hη'Φ
    ξ_mem_K' := fun f g hg hf => by
      rw [Z.ξ'_extendVars f _ hf]
      exact B.ξ_mem_K' f g hg hf
    exists_div_K' := fun x hx hx0 => by
      obtain ⟨a, b, g, g', hg, hg', ha, hb, hlt⟩ := B.exists_div_K' x hx hx0
      refine ⟨a, b, g, g', hg, hg', ha, hb, ?_⟩
      rwa [Z.ξ'_extendVars a _ ha, Z.ξ'_extendVars b _ hb]
    u_eq := fun i f hf => (B.u_eq i f hf).trans (Z.ξ'_extendVars f _ hf).symm
    Kj := B.Kj
    KKj := Z.KKj
    Kj_eq := B.Kj_eq_of_extendVars Z.ξ'_extendVars
    isSphericallyComplete_Kj := B.isSphericallyComplete_Kj hW
    uj := B.uj
    uj_eq := fun i f hf => (B.uj_eq i f hf).trans (Z.ξ'_extendVars f (X i)
      (by rw [hf, extendVars_eq_rename, rename_X]; rfl)).symm
    isOrthonormalPBasis_uj := B.isOrthonormalPBasis_uj hW
    isValuedClosed_KKj := Z.isValuedClosed_KKj
    Kj_le_KKj := Z.Kj_le_KKj
    ξ_mem_KKj := Z.ξ'_mem_KKj
    KK_eq := rfl
    εj := Z.εj
    εj_eq := Z.εj_eq
    isOrthonormalPBasis_εj := Z.isOrthonormalPBasis_εj
    ζ := Z.ζ
    ζ_add := Z.ζ_add
    ζ_mul := Z.ζ_mul
    valuation_ζ := Z.valuation_ζ
    ζ_C := Z.ζ_C
    ζ_eq_ξ := Z.ζ_eq_ξ
    exists_div_ζ := Z.exists_div_ζ
    exists_basis := B.exists_basis hW }⟩⟩

end Model

end Singularity
