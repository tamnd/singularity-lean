/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ClosureFormLeaves
import Singularity.Valuation.SeparablyClosedDisjoint

/-!
# The algebraic part `A(U)` is separable and linearly disjoint from `L`, for Target T5

This file is part of the Lean plan of Target T5 (milestone S13, issue #678), Volume 9, Sections 9.16 and 9.71 of the handbook. It proves two of the leaves of the proof that the field `F_ex` exists.

Put `U = k(x, t₂)`, let `N(U)` be the henselization of `U` in `Ω`, and let `L = L_{t₂}` be the closure of `U` in `𝕄 = HahnSeries ℝ k`. The field `A(U)` is the set of elements of the henselization `F^h` of `F` in `Ω` that are algebraic over `U`.

## Main results

* `FexSetting.transcendental_u₁_baseIn`: `t₁` is transcendental over `U = k(x, t₂)`.
* `algebraicPartSeparable_holds`: Theorem 9.16.2, part 1. `A(U)` is separable over `N(U)`. So the named statement `AlgebraicPartSeparable` holds.
* `FexSetting.henselization_le_OmClosure`: `N(U)` lies in `L`.
* `FexSetting.mem_of_isSeparable_of_mem_Lu`: Fact A of Section 9.16 for `N(U)`. `N(U)` is separably closed in `L`.
* `algebraicPartLinearDisjoint_holds`: Theorem 9.16.2, part 3, first claim. `A(U)` and `L` are linearly disjoint over `N(U)`. So the named statement `AlgebraicPartLinearDisjoint` holds.
* `separablePartDegree_holds`: the named statement `SeparablePartDegree` (Theorem 9.16.2, part 3) holds.
-/

universe u

open IntermediateField Polynomial HahnSeries

namespace Singularity

namespace T5ExchangeFailureHahn

open T5Assembly T5Exchange T5ExchangeFailure T5CoefficientCriterion T5HenselInClosure
  T5TestTwoHahn SeparablyClosedDisjoint

/-! ### Exchange of the two transcendental elements -/

section Swap

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}

/-- **Exchange in a transcendence basis.** If `x` is algebraically independent over `k`, `t₁` is transcendental over `k(x)` and `t₂` is transcendental over `k(x, t₁)`, then `t₁` is transcendental over `k(x, t₂)`. -/
theorem transcendental_swap_of (hx : AlgebraicIndependent k x)
    (h₁ : Transcendental (adjoin k (Set.range x)) t₁)
    (h₂ : Transcendental (adjoin k (insert t₁ (Set.range x))) t₂) :
    Transcendental (adjoin k (insert t₂ (Set.range x))) t₁ := by
  have hA : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x := by
    have h1 : AlgebraicIndependent k fun o : Option (Fin m) => o.elim t₁ x :=
      AlgebraicIndependent.option_iff.2 ⟨hx, Transcendental.of_tower_top_of_subalgebra_le
        (IntermediateField.algebra_adjoin_le_adjoin k _) h₁⟩
    refine AlgebraicIndependent.option_iff.2 ⟨h1, ?_⟩
    rw [Option.range_elim t₁ x]
    exact Transcendental.of_tower_top_of_subalgebra_le
      (IntermediateField.algebra_adjoin_le_adjoin k _) h₂
  have heq : (fun o : Option (Option (Fin m)) => o.elim t₁ fun o' => o'.elim t₂ x) =
      (fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) ∘
        Equiv.swap none (some none) := by
    funext o
    rcases o with _ | (_ | i)
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
  have hB : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim t₁ fun o' => o'.elim t₂ x := by
    rw [heq]
    exact hA.comp _ (Equiv.injective _)
  rw [IntermediateField.transcendental_adjoin_iff, ← Option.range_elim t₂ x]
  exact (AlgebraicIndependent.option_iff.1 hB).2

end Swap

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-! ### The field `U = k(x, t₂)` in `𝕄` -/

/-- The elements of `k(x, t₂) ⊆ F` are the elements of `k(x, t₂) ⊆ 𝕄`. -/
theorem coe_mem_adjoin_t₂ {c : S.F} (hc : c ∈ adjoin k (insert S.u₂ (Set.range S.x))) :
    (c : HahnSeries ℝ k) ∈ adjoin k (insert S.t₂ (Set.range (xM k))) := by
  have h1 : (c : HahnSeries ℝ k) ∈ (adjoin k (insert S.u₂ (Set.range S.x))).map S.F.val :=
    (mem_map _).2 ⟨c, hc, rfl⟩
  rw [adjoin_map, Set.image_insert_eq, ← Set.range_comp] at h1
  exact h1

/-- Each element of `k(x, t₂) ⊆ 𝕄` comes from an element of `k(x, t₂) ⊆ F`. -/
theorem exists_of_mem_adjoin_t₂ {b : HahnSeries ℝ k}
    (hb : b ∈ adjoin k (insert S.t₂ (Set.range (xM k)))) :
    ∃ c ∈ adjoin k (insert S.u₂ (Set.range S.x)), (c : HahnSeries ℝ k) = b := by
  have h1 : b ∈ (adjoin k (insert S.u₂ (Set.range S.x))).map S.F.val := by
    rw [adjoin_map, Set.image_insert_eq, ← Set.range_comp]
    exact hb
  obtain ⟨c, hc, rfl⟩ := (mem_map _).1 h1
  exact ⟨c, hc, rfl⟩

/-- The elements of `U = k(x, t₂) ⊆ Ω` lie in `L_{t₂}`. -/
theorem coe_mem_Lu_of_mem_baseIn {y : S.Om} (hy : y ∈ baseIn k S.Om S.x S.u₂) :
    (y : HahnSeries ℝ k) ∈ Lu S.t₂ := by
  obtain ⟨c, hc, rfl⟩ := (mem_map _).1 hy
  exact S.mem_Lu_of_mem (S.coe_mem_adjoin_t₂ hc)

/-! ### Theorem 9.16.2, part 1 -/

variable [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)]

/-- **`t₁` is transcendental over `k(x, t₂)`** in `F`. The family `(x, t₁, t₂)` is a transcendence basis of `F` over `k`: `t₁` is transcendental over `k(x)` (Lemma 9.5.47, part 2), and `t₂` is transcendental over `k(x, t₁)` (Theorem 9.71.8, part 3). -/
theorem transcendental_u₁_swap : Transcendental (adjoin k (insert S.u₂ (Set.range S.x))) S.u₁ :=
  transcendental_swap_of
    (T5Bridge.IsValueIndependent.algebraicIndependent S.algebraMap_mem_V S.isValueIndependent)
    (firstLevelImmediate_holds p k S).1 (S.transcendental_u₂ (noAlgebraicPointNear_holds p k S))

/-- **`t₁` is transcendental over `U = k(x, t₂)`** in `Ω`. -/
theorem transcendental_u₁_baseIn :
    Transcendental (baseIn k S.Om S.x S.u₂) (algebraMap S.F S.Om S.u₁) :=
  T5CellThree.transcendental_map S.transcendental_u₁_swap

omit [IsAlgClosed k] [CharP k p] [IsAlgClosed (HahnSeries ℝ k)] in
/-- **`F ⊆ U(t₁)`** in `Ω`. -/
theorem mem_adjoin_t₁_of_mem_fieldRange {e : S.Om}
    (he : e ∈ (IsScalarTower.toAlgHom k S.F S.Om).fieldRange) :
    e ∈ adjoin (baseIn k S.Om S.x S.u₂) {algebraMap S.F S.Om S.u₁} := by
  set U := baseIn k S.Om S.x S.u₂
  have hle : (adjoin k (insert S.u₂ (insert S.u₁ (Set.range S.x)))).map
      (IsScalarTower.toAlgHom k S.F S.Om) ≤
        (adjoin U {algebraMap S.F S.Om S.u₁}).restrictScalars k := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    rcases ha with rfl | rfl | ⟨i, rfl⟩
    · exact (adjoin U {algebraMap S.F S.Om S.u₁}).algebraMap_mem
        ⟨_, S.mem_baseIn S.u₂ (subset_adjoin _ _ (Set.mem_insert _ _))⟩
    · exact mem_adjoin_simple_self U _
    · exact (adjoin U {algebraMap S.F S.Om S.u₁}).algebraMap_mem
        ⟨_, S.mem_baseIn S.u₂ (subset_adjoin _ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩
  obtain ⟨a, rfl⟩ := he
  rw [S.adjoin_eq_top] at hle
  exact hle ((mem_map _).2 ⟨a, mem_top, rfl⟩)

/-- **Theorem 9.16.2, part 1, for the Lean form of Setting 9.71.6.** Each element `z ∈ F^h` that is algebraic over `U = k(x, t₂)` is separable over `N(U)`. The element `z` is separable over `F`, and `F ⊆ U(t₁)` with `t₁` transcendental over `U`. So `z` is separable over `U` (`isSeparable_of_isSeparable_adjoin_transcendental`), hence over `N(U)`. -/
theorem isSeparable_of_mem_henselization {z : S.Om}
    (hz : z ∈ henselization S.W.valuation (IsScalarTower.toAlgHom k S.F S.Om).fieldRange)
    (halg : IsAlgebraic (baseIn k S.Om S.x S.u₂) z) :
    IsSeparable (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) z := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  have hF : IsSeparable (IsScalarTower.toAlgHom k S.F S.Om).fieldRange z :=
    mem_separableClosure_iff.1 (henselizationOver_le_separableClosure
      (F := (IsScalarTower.toAlgHom k S.F S.Om).fieldRange) _ hz)
  have h1 : IsSeparable (adjoin (baseIn k S.Om S.x S.u₂) {algebraMap S.F S.Om S.u₁}) z :=
    isSeparable_of_forall_mem (fun _ he => S.mem_adjoin_t₁_of_mem_fieldRange he) hF
  have h2 : IsSeparable (baseIn k S.Om S.x S.u₂) z :=
    isSeparable_of_isSeparable_adjoin_transcendental S.transcendental_u₁_baseIn halg.isIntegral h1
  exact isSeparable_of_forall_mem
    (fun _ he => (isHenselizationIn_henselization S.W.valuation _).le he) h2

end FexSetting

/-- **Theorem 9.16.2, part 1.** The named statement `AlgebraicPartSeparable` holds. -/
theorem algebraicPartSeparable_holds (p : ℕ) : AlgebraicPartSeparable.{u} p := by
  intro k _ _ _ _ S z hz halg
  exact S.isSeparable_of_mem_henselization hz halg

/-! ### `N(U)` lies in `L` and is separably closed in `L` -/

namespace FexSetting

variable {p : ℕ} {k : Type u} [Field k] (S : FexSetting p k)

/-- The field `cl(B) ∩ Ω` of `Ω`, for a subfield `B` of `𝕄` whose closure contains `k`. -/
noncomputable def OmClosure (B : Subfield (HahnSeries ℝ k))
    (hB : ∀ c : k, algebraMap k (HahnSeries ℝ k) c ∈ closureField B) : IntermediateField k S.Om :=
  ((closureField B).comap (algebraMap S.Om (HahnSeries ℝ k))).toIntermediateField hB

set_option maxHeartbeats 800000 in
/-- **`cl(B) ∩ Ω` is henselian.** The closure `cl(B)` is henselian (Lemma 3.57.1, part 1), and a root in `𝕄` of a monic polynomial over `Ω` lies in `Ω`. The proof is that of `isHenselianIn_FhatOm`. -/
theorem isHenselianIn_OmClosure (B : Subfield (HahnSeries ℝ k))
    (hB : ∀ c : k, algebraMap k (HahnSeries ℝ k) c ∈ closureField B) :
    IsHenselianIn S.W.valuation (S.OmClosure B hB) := by
  classical
  unfold IsHenselianIn
  rw [ValuationSubring.valuationSubring_valuation]
  set E := S.OmClosure B hB with hE
  set R := S.W.comap (algebraMap E S.Om) with hR
  let φ : R →+* HahnSeries ℝ k :=
    (algebraMap S.Om (HahnSeries ℝ k)).comp ((algebraMap E S.Om).comp (algebraMap R E))
  have hφinj : Function.Injective φ := fun a b h => Subtype.ext (Subtype.ext (Subtype.ext h))
  have hφL : ∀ a, φ a ∈ closureField B := fun a => (a : E).2
  have hnonneg : ∀ a : R, 0 ≤ (φ a).orderTop := fun a => by
    have h := a.2
    rw [ValuationSubring.mem_comap, W, mem_vsAlong] at h
    exact h
  have hlt : ∀ a : R, a ∈ IsLocalRing.maximalIdeal R ↔ 0 < (φ a).orderTop := fun a => by
    rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff, W_lt_one_iff]
    exact Iff.rfl
  have hunit : ∀ a : R, IsUnit a ↔ (φ a).orderTop = 0 := fun a => by
    rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff, W_eq_one_iff]
    exact Iff.rfl
  refine { (inferInstance : IsLocalRing R) with is_henselian := ?_ }
  intro g hg a₀ h₁ h₂
  have hev : ∀ (P : R[X]) (a : R), (P.map φ).eval (φ a) = φ (P.eval a) := fun P a => by
    rw [eval_map, eval₂_at_apply]
  obtain ⟨b, hbL, hb0, hba⟩ := isHenselian_closureField B (g.map φ) (hg.map φ)
    (fun i => ⟨by rw [coeff_map]; exact hφL _, by rw [coeff_map]; exact hnonneg _⟩) (φ a₀)
    (hφL a₀) (hnonneg a₀) (by rw [hev]; exact (hlt _).1 h₁)
    (by rw [derivative_map, hev]; exact (hunit _).1 h₂)
  have hbnn : 0 ≤ b.orderTop := by
    have h := HahnSeries.min_orderTop_le_orderTop_add (x := b - φ a₀) (y := φ a₀)
    rw [sub_add_cancel] at h
    exact le_trans (le_min hba.le (hnonneg a₀)) h
  have hbO : IsAlgebraic S.Om b := by
    refine ⟨g.map ((algebraMap E S.Om).comp (algebraMap R E)),
      (hg.map ((algebraMap E S.Om).comp (algebraMap R E))).ne_zero, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    exact hb0
  have hbOm : b ∈ S.Om := mem_algebraicClosure_iff.2 (hbO.restrictScalars S.F)
  let bE : E := ⟨⟨b, hbOm⟩, hbL⟩
  have hbW : algebraMap E S.Om bE ∈ S.W := by
    rw [W, mem_vsAlong]
    exact hbnn
  let b' : R := ⟨bE, hbW⟩
  have hφb : φ b' = b := rfl
  refine ⟨b', ?_, ?_⟩
  · show g.eval b' = 0
    refine hφinj ?_
    rw [map_zero, ← hev, hφb]
    exact hb0
  · rw [hlt, RingHom.map_sub, hφb]
    exact hba

/-- The field `k(x, t₂)` of `𝕄`, as a subfield. -/
noncomputable abbrev Bu : Subfield (HahnSeries ℝ k) :=
  (adjoin k (insert S.t₂ (Set.range (xM k)))).toSubfield

theorem algebraMap_mem_Lu (c : k) : algebraMap k (HahnSeries ℝ k) c ∈ Lu S.t₂ :=
  S.mem_Lu_of_mem (IntermediateField.algebraMap_mem _ c)

/-- **`N(U) ⊆ L`.** The henselization `N(U)` of `U = k(x, t₂)` in `Ω` lies in `L = L_{t₂}`, because `L ∩ Ω` is henselian and contains `U`. -/
theorem henselization_le_OmClosure [IsAlgClosed (HahnSeries ℝ k)] :
    henselization S.W.valuation (baseIn k S.Om S.x S.u₂) ≤
      S.OmClosure S.Bu S.algebraMap_mem_Lu := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  exact (isHenselizationIn_henselization S.W.valuation _).le_of_isHenselianIn _
    (S.isHenselianIn_OmClosure S.Bu S.algebraMap_mem_Lu)
    fun _ hy => S.coe_mem_Lu_of_mem_baseIn hy

/-- **Fact A of Section 9.16 for `N(U)`: `N(U)` is separably closed in `L`.** Let `e ∈ Ω` lie in `L = L_{t₂}` and be separable over `N(U)`. Then `e ∈ N(U)`. The field `U` is dense in `L`, so `e` is a limit of elements of `N(U)`, and the Krasner lemma (Section 3.45, fact (c)) puts `e` in the henselization of `N(U)`, which is `N(U)`. -/
theorem mem_of_isSeparable_of_mem_Lu [IsAlgClosed (HahnSeries ℝ k)] {e : S.Om}
    (he : (e : HahnSeries ℝ k) ∈ Lu S.t₂)
    (hsep : IsSeparable (henselization S.W.valuation (baseIn k S.Om S.x S.u₂)) e) :
    e ∈ henselization S.W.valuation (baseIn k S.Om S.x S.u₂) := by
  have : IsAlgClosed S.Om := IsAlgClosure.isAlgClosed S.F
  set U := baseIn k S.Om S.x S.u₂
  set N := henselization S.W.valuation U
  have hNN : henselization S.W.valuation N ≤ N :=
    (isHenselizationIn_henselization S.W.valuation N).le_of_isHenselianIn N
      (isHenselizationIn_henselization S.W.valuation U).isHenselianIn le_rfl
  refine hNN (mem_henselization_of_isSeparable S.W N hsep fun c _ hc0 => ?_)
  have hcM : (c : HahnSeries ℝ k) ≠ 0 := fun h => hc0 (Subtype.ext h)
  obtain ⟨R, hR⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hcM)
  obtain ⟨b, hb, hlt⟩ := he R
  obtain ⟨c', hc', rfl⟩ := S.exists_of_mem_adjoin_t₂ hb
  refine ⟨algebraMap S.F S.Om c',
    (isHenselizationIn_henselization S.W.valuation U).le (S.mem_baseIn S.u₂ hc'), ?_⟩
  rw [S.W_lt_iff, ← hR]
  exact hlt

end FexSetting

/-! ### Theorem 9.16.2, part 3 -/

/-- **Theorem 9.16.2, part 3, first claim.** The named statement `AlgebraicPartLinearDisjoint` holds: `A(U)` and `L = L_{t₂}` are linearly disjoint over `N(U)`. The proof follows the handbook: `A(U)` is separable over `N(U)` (part 1), `N(U)` is separably closed in `L` (Fact A), and Lemma 9.16.1, part 2, gives the linear disjointness. -/
theorem algebraicPartLinearDisjoint_holds (p : ℕ) : AlgebraicPartLinearDisjoint.{u} p := by
  intro k _ _ _ _ S ι f hf hli
  set U := baseIn k S.Om S.x S.u₂
  set N := henselization S.W.valuation U
  have hNL : ∀ y : N, ((y : S.Om) : HahnSeries ℝ k) ∈ Lu S.t₂ := fun y =>
    S.henselization_le_OmClosure y.2
  let inst : Algebra N (HahnSeries ℝ k) :=
    ((algebraMap S.Om (HahnSeries ℝ k)).comp (algebraMap N S.Om)).toAlgebra
  have hT : IsScalarTower N S.Om (HahnSeries ℝ k) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E : IntermediateField N (HahnSeries ℝ k) := (Lu S.t₂).toIntermediateField hNL
  let ψ : S.Om →ₐ[N] HahnSeries ℝ k :=
    @IsScalarTower.toAlgHom N S.Om (HahnSeries ℝ k) _ _ _ _ _ inst hT
  have hψ : Function.Injective ψ := (algebraMap S.Om (HahnSeries ℝ k)).injective
  have hsep : ∀ i, IsSeparable N (ψ (f i)) := fun i =>
    (S.isSeparable_of_mem_henselization (hf i).1 (hf i).2).map ψ hψ
  have hli' : LinearIndependent N (ψ ∘ f) := hli.map' ψ.toLinearMap (LinearMap.ker_eq_bot.2 hψ)
  have hE : ∀ e ∈ E, IsSeparable N e → e ∈ (⊥ : IntermediateField N (HahnSeries ℝ k)) := by
    intro e he hes
    have hint : IsIntegral S.Om e :=
      @IsIntegral.tower_top N S.Om _ _ _ _ _ _ _ hT _ hes.isIntegral
    have heO : e ∈ S.Om := mem_algebraicClosure_iff.2 (hint.isAlgebraic.restrictScalars S.F)
    set e' : S.Om := ⟨e, heO⟩
    have hes' : IsSeparable N e' := by
      unfold IsSeparable at hes ⊢
      rw [← minpoly.algHom_eq ψ hψ e']
      exact hes
    exact mem_bot.2 ⟨⟨e', S.mem_of_isSeparable_of_mem_Lu he hes'⟩, rfl⟩
  have h := linearIndependent_of_separablyClosed E hE (ψ ∘ f) hsep hli'
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  have h0 := h s (fun j => (⟨g j, (g j).2⟩ : E)) (by rw [← hg]; rfl) i hi
  exact Subtype.ext (congrArg (fun y : E => (y : HahnSeries ℝ k)) h0)

/-- **Theorem 9.16.2, part 3.** The named statement `SeparablePartDegree` holds. -/
theorem separablePartDegree_holds (p : ℕ) : SeparablePartDegree.{u} p :=
  separablePartDegree_of (algebraicPartSeparable_holds p) (algebraicPartLinearDisjoint_holds p)

end T5ExchangeFailureHahn

end Singularity
