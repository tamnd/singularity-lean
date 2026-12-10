/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeFailure

/-!
# The exchange field lies in cell four, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes parts of Section 9.79 of the handbook (Volume 9), "The exchange field lies in cell four". It continues `Singularity.T5ExchangeFailure`, which proves Theorem 9.79.2 (`not_isHenselianGoodPair`), Corollary 9.79.3 (`isCellFour`) and Corollary 9.79.5, part 1 (`not_algebraicTypeTermination`).

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value. We write `σ = ι t₁`, `s = ι t₂`, `K₀ = k(ι x)` and `E = K₀(σ)`, and `cl(u)` is the closure of `K₀(u)`.

## Main results

* `memClosure_of_isAlgebraic_base` and `memClosure_of_transcendental`: Theorem 9.79.1, the dichotomy of closures. If `u` is algebraic over `E`, then `cl(u) ⊆ cl(σ)`. If `u ∈ N₂` is transcendental over `E`, then `N₂ ⊆ cl(u)`. The second part uses Theorem 9.8.4 (`Singularity.T5HenselDescent.TwoAgainstOne`).
* `memClosure_baseIn_of_transcendental`: Proposition 9.79.12, part 2, for `u ∈ F` with `ι u ∉ E^ac`. Each `v ∈ N₂` has an infinite distance from `K₀(u)^ac`.
* `not_isExchangePair`: Corollary 9.79.6. The field `F_ex` has no exchange pair.
* `hasPropertyM_iff_isDescentDatum`: Corollary 9.71.11, part 2, in the form used in Section 9.79. At `F_ex`, M(`F`) holds if and only if a datum of Theorem 9.4.6 exists.
* `terminationInstance_iff_hasPropertyM` and `hasPropertyM_of_terminationClassOTauOne`: Corollary 9.79.5, part 3. The instance of (TERM)`_{(O),τ=1}` at `F_ex` is equivalent to M(`F_ex`).
* `transcendental_of_le_sup`, `hasFiniteAlgebraicDistance_of_le_sup`, `isDescentDatum_of_hasPropertyM_sup` and `hasPropertyM_of_hasPropertyM_sup`: Theorem 9.79.14. Let `η ∈ N₂` with `F ⊆ E(η)`. Then `η` is transcendental over `E`, its distance from `E^ac` is finite, and M(`E(η)`) gives M(`F`).
* `isAlgebraic_of_isDescentDatum`: Proposition 9.79.16, the first step. If `(B, η)` is a datum of Theorem 9.4.6 and `x` is algebraic over `B`, then `B` is algebraic over `E`.

## What is not proved

* Theorem 9.79.1, part 2, for `u` algebraic over `F` and outside `N₂`. The Lean form takes `u ∈ N₂`, which covers each use in the section.
* Proposition 9.79.12, part 1: `u ∈ F \ E` is not algebraic over `E`. This needs that `E` is relatively algebraically closed in `E(t₂)`, which is not in Lean. The results here take the transcendence of `ι u` over `E` as a hypothesis.
* Proposition 9.79.16, the step `B ⊆ E^ac ∩ F = E` and the step from `B` to `E` with Lemma 3.45.8.
* The Frobenius ladder of Proposition 9.79.11, the oblique bases of Propositions 9.79.17 to 9.79.24, and the remarks. The discrete step of Proposition 9.79.23, part 1, is `Singularity.T5MAscent.not_strictMono_mem_zmultiples`.
* Theorem 9.4.10, part A4 (`HenselizationRelAlgClosed`), the construction of `F_ex` (`ExchangeFailureFieldExists`) and Theorem 9.8.4 (`TwoAgainstOne`). They are proved in `Singularity.T5HenselRelAlg`, `Singularity.T5ExchangeFailureHahn` and `Singularity.T5TwoAgainstOne`, and `Singularity.T5Unconditional` states the results of this file without them.

## References

* The handbook, Volume 9, Section 9.79 (Theorem 9.79.1, Corollaries 9.79.5 and 9.79.6, Propositions 9.79.12 and 9.79.16, Theorem 9.79.14), Section 9.71 (Corollary 9.71.11) and Section 9.8 (Theorem 9.8.4).
-/

open IntermediateField Polynomial

namespace Singularity

namespace T5ExchangeCellFour

open T5Bridge T5Assembly T5Exchange T5Termination T1DescentAssembly T5CellThree T5ClassO
  T5ClosureAbsorption T5ExchangeTauOne T5KindsTwoToFour T5ExchangeForms T5ExchangeFailure

universe u

section Field

variable {p : ℕ} {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-! ### Theorem 9.79.1: the dichotomy of closures -/

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **The dichotomy of closures, part 1** (Volume 9, Theorem 9.79.1, part 1, of the handbook). If `u` is algebraic over `E = K₀(σ)`, then `cl(u) ⊆ cl(σ)`. -/
theorem memClosure_of_isAlgebraic_base {u z : Ω} (hu : IsAlgebraic (baseIn k Ω x t₁) u)
    (hz : MemClosure W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) z) :
    MemClosure W (baseIn k Ω x t₁) z := by
  refine memClosure_of_memClosure_adjoin (fun c hc => ?_) hz
  rcases hc with rfl | ⟨i, rfl⟩
  · exact memClosure_of_isAlgebraic' hu
  · rw [T5SettingS.baseIn_eq]
    exact memClosure_of_mem (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

/-- **The dichotomy of closures, part 2** (Volume 9, Theorem 9.79.1, part 2, of the handbook). Let the data be data of T5-R with `F ⊆ cl(s)` and `s ∉ cl(σ)`. Let `u ∈ N₂` be transcendental over `E = K₀(σ)`. Then `N₂ ⊆ cl(u)`.

The element `s` is algebraic over `K₀(σ, u)`, and `σ, u ∈ cl(s)`. Theorem 9.8.4 gives `σ ∈ cl(u)` or `u ∈ cl(σ)`. In the second case `s ∈ cl(σ)`, which is false. In the first case `s ∈ cl(u)`, so `N₂ ⊆ cl(s) ⊆ cl(u)`. -/
theorem memClosure_of_transcendental (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hp : p.Prime)
    (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂))
    (hF2 : IsInClosure k F W (baseIn k Ω x t₂)) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hut : Transcendental (baseIn k Ω x t₁) u) {z : Ω}
    (hz : z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (adjoin k (insert u (Set.range (algebraMap F Ω ∘ x)))) z := by
  have hFR := fieldRange_eq_baseIn_sup (k := k) (Ω := Ω) hd.2.2.2.2.2.2
  rw [T5SettingS.baseIn_eq] at hF1 hF2 hFR hut
  rw [← T5Exchange.adjoin_insert_eq_sup] at hFR
  set X := Set.range (algebraMap F Ω ∘ x) with hX
  set σ := algebraMap F Ω t₁ with hσ
  set s := algebraMap F Ω t₂ with hs
  have hN : ∀ z ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange,
      MemClosure W (adjoin k (insert s X)) z := fun z hz => memClosure_of_isInClosure hW hV hF2 hz
  have hu' : IsAlgebraic (adjoin k (insert s (insert σ X))) u := by
    have h := T5ExchangeBase.isAlgebraic_of_mem_henselization W hu
    rwa [hFR] at h
  have hsu : IsAlgebraic (adjoin k (insert u (insert σ X))) s :=
    isAlgebraic_insert_of_isAlgebraic_insert hu' hut
  rcases hTA hp k F Ω V W hW hk hV m x σ u s (hN σ (algebraMap_mem_henselization' t₁))
      (hN u hu) with h | h
  · have hsu' : MemClosure W (adjoin k (insert u X)) s :=
      memClosure_of_memClosure_insert h le_rfl
        (memClosure_of_isAlgebraic' (by rw [Set.insert_comm σ u X]; exact hsu))
    exact memClosure_of_memClosure_insert hsu' (adjoin_le_adjoin_insert u X) (hN z hz)
  · exact absurd (memClosure_of_memClosure_insert h le_rfl (memClosure_of_isAlgebraic' hsu)) hF1

/-- **The candidates for cell 3** (Volume 9, Proposition 9.79.12, part 2, of the handbook). Let `u ∈ F` with `ι u` transcendental over `E`. Then each `v ∈ N₂` has an infinite distance from `K₀(u)^ac`. So `(K₀(u), v)` is never a datum of Theorem 9.4.6. -/
theorem memClosure_baseIn_of_transcendental (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂))
    (hF2 : IsInClosure k F W (baseIn k Ω x t₂)) {u : F}
    (hut : Transcendental (baseIn k Ω x t₁) (algebraMap F Ω u)) {v : Ω}
    (hv : v ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange) :
    MemClosure W (baseIn k Ω x u) v := by
  rw [T5SettingS.baseIn_eq]
  exact memClosure_of_transcendental hTA hp hW hk hV hd hF1 hF2 (algebraMap_mem_henselization' u)
    hut hv

/-! ### Corollaries 9.79.5 and 9.79.6 -/

/-- **The field has no exchange pair** (Volume 9, Corollary 9.79.6, of the handbook). An exchange pair `(u, v)` gives the henselian good pair `(u, v)` in case (a) and `(v, u - v)` in case (b) (`Singularity.T5Termination.exists_termination_of_isExchangePair`), and the field has none (Theorem 9.79.2). -/
theorem not_isExchangePair (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) (u : F) (v : Ω) : ¬ IsExchangePair k W x u v :=
  fun hpair => by
    obtain ⟨a, ha, b, hb, hN, hg⟩ := exists_termination_of_isExchangePair hW hV hpair
    exact not_isHenselianGoodPair hTA hA4 hp hW hk hV hE ⟨⟨ha, hb, hN⟩, hg⟩

/-- **M and the data of Theorem 9.4.6** (Volume 9, Corollary 9.71.11, part 2, of the handbook). Let the data be data of T5-R with `s ∉ cl(σ)`. Then M(`F`) holds if and only if `F` has a datum of Theorem 9.4.6. If M(`F`) holds, then `(E, s)` is a datum. -/
theorem hasPropertyM_iff_isDescentDatum (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)) :
    HasPropertyM k V ↔ IsDescentDatum k F W :=
  ⟨fun hM => isDescentDatum_of_hasPropertyM hW hM hd.2.2.2.2.2.2 (not_not.1 hF1),
    fun hD => hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hd (Or.inr hD)⟩

/-- **The instance of (TERM)`_{(O),τ=1}` at `F_ex` is M(`F_ex`)** (Volume 9, Corollary 9.79.5, part 3, of the handbook). The instance says: if `F` lies in (O), then `N₂` has a henselian good pair. There is no henselian good pair, so the instance says that `F` is not in (O). This is the same as a datum of Theorem 9.4.6, and so the same as M(`F`). -/
theorem terminationInstance_iff_hasPropertyM (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hA4 : HenselizationRelAlgClosed.{u} p) (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hE : IsExchangeFailureField k V W x t₁ t₂) :
    (IsClassO k V W x t₁ t₂ → HasTauOne k W x t₁ t₂ → ∃ a b : Ω, IsHenselianGoodPair k W x a b) ↔
      HasPropertyM k V := by
  rw [hasPropertyM_iff_isDescentDatum hp hW hk hV hE.1 hE.2.2.1]
  constructor
  · intro h
    by_contra hD
    exact not_exists_isHenselianGoodPair hTA hA4 hp hW hk hV hE
      (h ((isClassO_iff_not_isDescentDatum hTA hA4 hp hW hk hV hE).2 hD) (hasTauOne hE))
  · intro hD hO
    exact absurd hD hO.2.2.2.2.2

/-- **(TERM)`_{(O),τ=1}` gives M(`F_ex`)** (Volume 9, Corollary 9.79.5, part 3, of the handbook). The statement `Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne` is not refuted by `F_ex`. Its instance at `F_ex` is M(`F_ex`). -/
theorem hasPropertyM_of_terminationClassOTauOne
    (hT : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hTA : T5HenselDescent.TwoAgainstOne.{u} p) (hA4 : HenselizationRelAlgClosed.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hE : IsExchangeFailureField k V W x t₁ t₂) : HasPropertyM k V :=
  (terminationInstance_iff_hasPropertyM hTA hA4 hp hW hk hV hE).1 fun hO _ => by
    obtain ⟨a, ha, b, hb, hN, hg⟩ := hT hp k F Ω V W hW hk hV m x t₁ t₂ hO (hasTauOne hE)
    exact ⟨a, b, ⟨ha, hb, hN⟩, hg⟩

/-! ### Theorem 9.79.14: descent from a field `E(η)` -/

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- **`η` is transcendental over `E`** (Volume 9, Theorem 9.79.14, of the handbook). If `F ⊆ E(η)`, then `η` is transcendental over `E`, since `s` is transcendental over `E`. -/
theorem transcendental_of_le_sup (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hd : IsRationalSecondLevel k V x t₁ t₂) {η : Ω}
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ baseIn k Ω x t₁ ⊔ adjoin k {η}) :
    Transcendental (baseIn k Ω x t₁) η := by
  intro hη
  have hstr := T5Termination.transcendental_baseIn (Ω := Ω) hk hd
  have hs : algebraMap F Ω t₂ ∈ baseIn k Ω x t₁ ⊔ adjoin k {η} :=
    hle (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩)
  rw [T5SettingS.baseIn_eq] at hs hη hstr
  rw [← T5Exchange.adjoin_insert_eq_sup] at hs
  refine hstr (T5ExchangeFailure.isAlgebraic_of_forall (fun y hy => ?_)
    (isAlgebraic_algebraMap (⟨_, hs⟩ : adjoin k _)))
  rcases hy with rfl | hy
  · exact hη
  · exact T5ExchangeFailure.isAlgebraic_of_mem hy

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **The distance of `η` from `E^ac` is finite** (Volume 9, Theorem 9.79.14, of the handbook). If `F ⊆ E(η)` and `η ∈ cl(σ)`, then `s ∈ cl(σ)`, which is false. -/
theorem hasFiniteAlgebraicDistance_of_le_sup
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)) {η : Ω}
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ baseIn k Ω x t₁ ⊔ adjoin k {η}) :
    HasFiniteAlgebraicDistance W (baseIn k Ω x t₁) η := by
  by_contra hη
  have hs : algebraMap F Ω t₂ ∈ baseIn k Ω x t₁ ⊔ adjoin k {η} :=
    hle (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩)
  rw [T5SettingS.baseIn_eq, ← T5Exchange.adjoin_insert_eq_sup] at hs
  rw [T5SettingS.baseIn_eq] at hF1 hη
  exact hF1 (memClosure_of_memClosure_insert hη le_rfl (memClosure_of_mem hs))

omit [IsAlgClosed k] [Algebra.IsAlgebraic F Ω] in
/-- **M(`E(η)`) gives a datum** (Volume 9, Theorem 9.79.14, of the handbook). Let `η ∈ N₂` with `F ⊆ E(η)`, and let M(`E(η)`) hold. Then `(E, η)` is a datum of Theorem 9.4.6. -/
theorem isDescentDatum_of_hasPropertyM_sup
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)) {η : Ω}
    (hηN : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ baseIn k Ω x t₁ ⊔ adjoin k {η})
    (hM : HasPropertyM k (W.comap (algebraMap ↥(baseIn k Ω x t₁ ⊔ adjoin k {η}) Ω))) :
    IsDescentDatum k F W :=
  ⟨adjoin k (insert t₁ (Set.range x)), η, hηN, hle.trans (T5SettingS.le_henselization W _),
    hasFiniteAlgebraicDistance_of_le_sup hF1 hle, hM⟩

/-- **M(`E(η)`) gives M(`F`)** (Volume 9, Theorem 9.79.14, of the handbook). Let the data be data of T5-R with `s ∉ cl(σ)`. Let `η ∈ N₂` with `F ⊆ E(η)`. Then M(`E(η)`) gives M(`F`). -/
theorem hasPropertyM_of_hasPropertyM_sup (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂)) {η : Ω}
    (hηN : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ baseIn k Ω x t₁ ⊔ adjoin k {η})
    (hM : HasPropertyM k (W.comap (algebraMap ↥(baseIn k Ω x t₁ ⊔ adjoin k {η}) Ω))) :
    HasPropertyM k V :=
  hasPropertyM_of_closure_or_isDescentDatum hp hW hk hV hd
    (Or.inr (isDescentDatum_of_hasPropertyM_sup hF1 hηN hle hM))

/-! ### Proposition 9.79.16: data with `x` algebraic over the base -/

/-- **A base over which `x` is algebraic is algebraic over `E`** (Volume 9, Proposition 9.79.16, the first step of the proof, of the handbook). Let `(B, η)` be a datum of Theorem 9.4.6, with `η ∈ N₂` and a finite distance of `η` from `B^ac`, and let `x` be algebraic over `B`. Then each element of `B` is algebraic over `E`. If `b ∈ B` is not, then `η ∈ cl(b)` by Theorem 9.79.1, part 2, and `K₀(b)` is algebraic over `B`, so `η` has an infinite distance from `B^ac`. -/
theorem isAlgebraic_of_isDescentDatum (hTA : T5HenselDescent.TwoAgainstOne.{u} p)
    (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V) (hk : ∀ a : k, algebraMap k F a ∈ V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hF1 : ¬ MemClosure W (baseIn k Ω x t₁) (algebraMap F Ω t₂))
    (hF2 : IsInClosure k F W (baseIn k Ω x t₂)) {B : IntermediateField k F} {η : Ω}
    (hηN : η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (hfin : HasFiniteAlgebraicDistance W (B.map (IsScalarTower.toAlgHom k F Ω)) η)
    (hx : ∀ i, IsAlgebraic (B.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω (x i)))
    {b : F} (hb : b ∈ B) : IsAlgebraic (baseIn k Ω x t₁) (algebraMap F Ω b) := by
  by_contra hbt
  have h := memClosure_of_transcendental hTA hp hW hk hV hd hF1 hF2
    (algebraMap_mem_henselization' b) hbt hηN
  refine absurd hfin (memClosure_of_memClosure_adjoin
    (B := B.map (IsScalarTower.toAlgHom k F Ω)) (fun c hc => ?_) h)
  rcases hc with rfl | ⟨i, rfl⟩
  · exact memClosure_of_mem ((IntermediateField.mem_map B).2 ⟨b, hb, rfl⟩)
  · exact memClosure_of_isAlgebraic' (hx i)

end Field

end T5ExchangeCellFour

end Singularity
