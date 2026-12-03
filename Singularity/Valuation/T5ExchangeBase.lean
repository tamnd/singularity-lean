/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Transcendental
import Singularity.Valuation.T9Assembly

/-!
# The property M of an exchange pair for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It proves Corollaries P' and P'' of the plan of Target T5, the named statement `Singularity.T5Assembly.ExchangeBasePropertyM p`, for each `p`. The proof uses Target T4 (`Singularity.T4Final.propertyMCompleteFirstLevel_holds`), Target T9 (`Singularity.T9Assembly.propertyMPseudoLimitStep_holds`) and Theorem 3.47.2 (`Singularity.T4Final.rationalFieldM_holds`).

## The proof

Let `(x, t₁, t₂)` be the data of Part T5-R for `V`, and let `(u, v)` be an exchange pair. Let `K = k(x, u, v)` in `Ω`, with the valuation ring `W ∩ K`. All the work is done inside the field `K`.

1. **The field `K`.** The element `v` is in the henselization of `F`, so it is a limit of elements of `F` (Volume 9, Lemma 4.5.1 of the handbook). So `K` is in the closure of `F`. The field `F` is immediate over `k(x)`, so `K` is immediate over `k(x)` (`isImmediateOver_of_forall_approx`). The value group of `W ∩ K` is archimedean and not trivial, so `W ∩ K` has dimension 1.
2. **The transcendence basis.** The elements `t₁` and `t₂` are algebraic over `K`, because `F ⊆ K^h`. If `u` is algebraic over `k(x)`, then the exchange of `u` against `t₁` and `t₂` in a transcendence basis gives that `t₂` is algebraic over `k(x, t₁)` (`transcendental_of_isAlgebraic`). This is false. So `(v, u, x)` is algebraically independent over `k`, and it is a transcendence basis of `K` with `trdeg_k K = m + 2`.
3. **The good element.** The element `v` is good over `k(x, u)`, or `u - v` is good over `k(x, v)`. The conditions pass from `Ω` to `K` (`isGoodOver_of_map`). If the element is dense, then the data of Target T4 hold in `K`, and Target T4 gives the property M of `K`. If the approximation type is transcendental, then Theorem 3.47.2 gives the property M of `k(x, u)` or of `k(x, v)`, and Target T9 gives the property M of `K`.
4. **The form in `F`.** If `v = ι v₀` with `v₀ ∈ F`, then `ι` is a valued isomorphism from `k(x, u, v₀)` onto `K` (box E6 of the plan). The property M is invariant under it (`Singularity.T5Perturb.hasPropertyM_of_algEquiv`).

## Main results

* `Singularity.T5ExchangeBase.hasPropertyM_of_isGoodOver`: the property M of `K` from one good element (Target T4 or Target T9).
* `Singularity.T5ExchangeBase.hasPropertyM_baseIn_sup`: Corollary P', the property M of `k(x, u, v)` in `Ω`.
* `Singularity.T5ExchangeBase.exchangeBasePropertyM_holds`: Corollaries P' and P'', the statement `Singularity.T5Assembly.ExchangeBasePropertyM p` holds for each `p`.

## What is not proved

* The second level exchange (`Singularity.T5Assembly.SecondLevelExchange`) is not proved here. So the case of algebraic type and Target T5 are not proved here. The exchange of the levels is proved in `Singularity.T5ExchangeOfLevels.exchangeOfLevels_holds`, and `Singularity.T5Descent` puts the two results together.
* Part T5-HR of Target T5 is not proved here.

## References

* Volume 9, Section 3.47 of the handbook (Theorem 3.47.2).
* Volume 9, Section 3.58 of the handbook (Theorem 3.58.7).
* Volume 9, Section 3.59 of the handbook (Theorem 3.59.14).
* Volume 9, Section 4.5 of the handbook (Lemma 4.5.1).
-/

universe u

namespace Singularity

namespace T5ExchangeBase

open IntermediateField T1DescentAssembly T5Bridge T5Assembly

/-! ### Immediate extensions -/

section Immediate

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- **An immediate extension of an immediate extension is immediate.** If `L/E` and `C/L` are immediate, then `C/E` is immediate. -/
theorem isImmediateOver_trans {E L C : IntermediateField k F} (hEL : IsImmediateOver V E L)
    (hLC : IsImmediateOver V L C) : IsImmediateOver V E C := by
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨c₁, hc₁, h₁⟩ := hLC.1 z hz
    obtain ⟨c, hc, h⟩ := hEL.1 c₁ hc₁
    exact ⟨c, hc, h₁.trans h⟩
  · obtain ⟨c₁, hc₁, h₁⟩ := hLC.2 z hz hz1
    have hv1 : V.valuation c₁ = 1 := by
      rw [← hz1]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap, hz1]
    obtain ⟨c, hc, h⟩ := hEL.2 c₁ hc₁ hv1
    refine ⟨c, hc, ?_⟩
    have hrw : z - c = (z - c₁) + (c₁ - c) := by ring
    rw [hrw]
    exact Valuation.map_add_lt _ h₁ h

/-- **The limits of an immediate extension are immediate.** Let `L/E` be immediate, and let each element of `C` be a limit of elements of `L`. Then `C/E` is immediate. -/
theorem isImmediateOver_of_forall_approx {E L C : IntermediateField k F}
    (hEL : IsImmediateOver V E L)
    (hC : ∀ z ∈ C, ∀ y : F, y ≠ 0 → ∃ a ∈ L, V.valuation (z - a) < V.valuation y) :
    IsImmediateOver V E C := by
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · by_cases hz0 : z = 0
    · exact ⟨0, zero_mem _, by rw [hz0]⟩
    obtain ⟨a, ha, hlt⟩ := hC z hz z hz0
    have hva : V.valuation a = V.valuation z := by
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap]
    obtain ⟨c, hc, h⟩ := hEL.1 a ha
    exact ⟨c, hc, hva.symm.trans h⟩
  · obtain ⟨a, ha, hlt⟩ := hC z hz 1 one_ne_zero
    rw [map_one] at hlt
    have hva : V.valuation a = 1 := by
      rw [← hz1]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rwa [Valuation.map_sub_swap, hz1]
    obtain ⟨c, hc, h⟩ := hEL.2 a ha hva
    refine ⟨c, hc, ?_⟩
    have hrw : z - c = (z - a) + (a - c) := by ring
    rw [hrw]
    exact Valuation.map_add_lt _ hlt h

/-- **An independent value is not 1.** If the values of `x` are independent, then `v (x i) ≠ 1`. -/
theorem valuation_ne_one {m : ℕ} {x : Fin m → F} (hx : IsValueIndependent V x) (i : Fin m) :
    V.valuation (x i) ≠ 1 := by
  intro h1
  have h := hx.2 (Pi.single i 1) (by
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, zpow_one]
    exact h1)
  have h' := congrFun h i
  simp at h'

end Immediate

/-! ### Maps of valued fields -/

section Map

variable {k A B : Type*} [Field k] [Field A] [Algebra k A] [Field B] [Algebra k B]
  {VA : ValuationSubring A} {VB : ValuationSubring B} {f : A →ₐ[k] B}

/-- **Independent values come back under a map of valued fields.** Let `VB ∩ A = VA`. If the values of `f(x)` are independent for `VB`, then the values of `x` are independent for `VA`. -/
theorem isValueIndependent_of_comp (hf : VB.comap (f : A →+* B) = VA) {m : ℕ} {x : Fin m → A}
    (hx : IsValueIndependent VB (f ∘ x)) : IsValueIndependent VA x := by
  refine ⟨fun i h0 => hx.1 i (by rw [Function.comp_apply, h0, map_zero]), fun n hn => hx.2 n ?_⟩
  have h : ∏ i, (f ∘ x) i ^ n i = f (∏ i, x i ^ n i) := by
    simp only [Function.comp_apply, map_prod, map_zpow₀]
  rw [h]
  exact (valuation_eq_one_iff_of_comap_eq hf _).1 hn

/-- **A dense element comes back under a map of valued fields.** Let `VB ∩ A = VA`. If the distance of `f(h)` from `f(E)` is infinite, then the distance of `h` from `E` is infinite. -/
theorem not_hasFiniteDistance_of_map (hf : VB.comap (f : A →+* B) = VA)
    {E : IntermediateField k A} {h : A} (hE : ¬ HasFiniteDistance VB (E.map f) (f h)) :
    ¬ HasFiniteDistance VA E h := by
  rintro ⟨y, hy0, hy⟩
  refine hE ⟨f y, (map_ne_zero f).2 hy0, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have h' := (valuation_le_iff_of_comap_eq hf y (h - c)).1 (hy c hc)
  rw [map_sub] at h'
  exact h'

/-- **A transcendental approximation type comes back under a map of valued fields.** Let `VB ∩ A = VA`. If the approximation type of `f(h)` over `f(E)` is transcendental, then the approximation type of `h` over `E` is transcendental. The map `E → f(E)` is an isomorphism that keeps the values. -/
theorem hasTranscendentalApproximationType_of_map (hf : VB.comap (f : A →+* B) = VA)
    {E : IntermediateField k A} {h : A}
    (hE : HasTranscendentalApproximationType VB (E.map f) (f h)) :
    HasTranscendentalApproximationType VA E h := by
  obtain ⟨hbest, hnot⟩ := hE
  set e := IntermediateField.equivMap E f
  set φ : E →+* E.map f := e.toAlgHom.toRingHom
  have hφ : ∀ c : E, ((φ c : E.map f) : B) = f c := fun _ => rfl
  have hlt : ∀ c c₀ : E, VB.valuation (f h - (φ c : B)) < VB.valuation (f h - (φ c₀ : B)) ↔
      VA.valuation (h - c) < VA.valuation (h - c₀) := by
    intro c c₀
    rw [hφ, hφ, ← map_sub f h c, ← map_sub f h c₀]
    exact (valuation_lt_iff_of_comap_eq hf _ _).symm
  have hle : ∀ c c₀ : E, VB.valuation (f h - (φ c : B)) ≤ VB.valuation (f h - (φ c₀ : B)) ↔
      VA.valuation (h - c) ≤ VA.valuation (h - c₀) := by
    intro c c₀
    rw [hφ, hφ, ← map_sub f h c, ← map_sub f h c₀]
    exact (valuation_le_iff_of_comap_eq hf _ _).symm
  refine ⟨fun c₀ => ?_, fun hA => hnot ?_⟩
  · obtain ⟨c', hc'⟩ := hbest (φ c₀)
    obtain ⟨c, rfl⟩ : ∃ c, φ c = c' := e.surjective c'
    exact ⟨c, (hlt c c₀).1 hc'⟩
  · obtain ⟨hA1, P, hP⟩ := hA
    have hev : ∀ c : E, (P.map φ).eval (φ c) = φ (P.eval c) := fun c => by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom]
    refine ⟨fun c₀' => ?_, P.map φ, fun c₀' => ?_⟩
    · obtain ⟨c₀, rfl⟩ : ∃ c₀, φ c₀ = c₀' := e.surjective c₀'
      obtain ⟨c, hc⟩ := hA1 c₀
      exact ⟨φ c, (hlt c c₀).2 hc⟩
    · obtain ⟨c₀, rfl⟩ : ∃ c₀, φ c₀ = c₀' := e.surjective c₀'
      obtain ⟨c, c', h1, h2, h3⟩ := hP c₀
      refine ⟨φ c, φ c', (hle c c₀).2 h1, (hle c' c₀).2 h2, ?_⟩
      rw [hev, hev, hφ, hφ]
      exact fun heq => h3 ((valuation_eq_iff_of_comap_eq hf _ _).2 heq)

/-- **A good element comes back under a map of valued fields.** Let `VB ∩ A = VA`. If `f(h)` is good over `f(E)`, then `h` is good over `E`. -/
theorem isGoodOver_of_map (hf : VB.comap (f : A →+* B) = VA) {E : IntermediateField k A}
    {h : A} (hE : IsGoodOver VB (E.map f) (f h)) : IsGoodOver VA E h :=
  hE.imp (not_hasFiniteDistance_of_map hf) (hasTranscendentalApproximationType_of_map hf)

end Map

/-! ### The exchange in a transcendence basis -/

section Exchange

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {m : ℕ} {X : Fin m → Ω}

/-- **The first two elements of a family can be exchanged.** If `(a, b, X)` is algebraically independent, then `(b, a, X)` is algebraically independent. -/
theorem algebraicIndependent_swap' {a b : Ω}
    (h : AlgebraicIndependent k fun o : Option (Option (Fin m)) => o.elim a fun o' => o'.elim b X) :
    AlgebraicIndependent k fun o : Option (Option (Fin m)) => o.elim b fun o' => o'.elim a X := by
  have heq : (fun o : Option (Option (Fin m)) => o.elim b fun o' => o'.elim a X) =
      (fun o : Option (Option (Fin m)) => o.elim a fun o' => o'.elim b X) ∘
        Equiv.swap none (some none) := by
    funext o
    rcases o with _ | (_ | i)
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
  rw [heq]
  exact h.comp _ (Equiv.injective _)

/-- **The exchange.** Let `(t₂, t₁, X)` be algebraically independent, and let `t₁` and `t₂` be algebraic over `k[v, U, X]`. Then `U` is transcendental over `k[X]`. If `U` is algebraic over `k[X]`, then `t₁` is algebraic over `k[v, X]`. So `v` is algebraic over `k[t₁, X]`, and then `t₂` is algebraic over `k[t₁, X]`. This is false. -/
theorem transcendental_of_isAlgebraic {T₁ T₂ U v : Ω}
    (hT : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim T₂ fun o' => o'.elim T₁ X)
    (h₁ : IsAlgebraic (Algebra.adjoin k (insert v (insert U (Set.range X)))) T₁)
    (h₂ : IsAlgebraic (Algebra.adjoin k (insert v (insert U (Set.range X)))) T₂) :
    Transcendental (Algebra.adjoin k (Set.range X)) U := by
  intro hU
  have hT1X := (AlgebraicIndependent.option_iff.1 hT).1
  have hT2 : Transcendental (Algebra.adjoin k (insert T₁ (Set.range X))) T₂ := by
    have h := (AlgebraicIndependent.option_iff.1 hT).2
    rwa [Option.range_elim] at h
  have hU' : ∀ t : Set Ω, Set.range X ⊆ t → IsAlgebraic (Algebra.adjoin k t) U := fun t ht =>
    hU.tower_top_of_subalgebra_le (Algebra.adjoin_mono ht)
  have s1 : IsAlgebraic (Algebra.adjoin k (insert v (Set.range X))) T₁ := by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (fun z hz => ?_) h₁
    obtain ⟨hz, hzt⟩ := hz
    rcases hz with rfl | rfl | hz
    · exact absurd (Set.mem_insert _ _) hzt
    · exact hU' _ (Set.subset_insert _ _)
    · exact absurd (Set.mem_insert_of_mem _ hz) hzt
  have s2 : IsAlgebraic (Algebra.adjoin k (insert T₁ (Set.range X))) v := by
    by_contra hv
    have hA : AlgebraicIndependent k
        fun o : Option (Option (Fin m)) => o.elim v fun o' => o'.elim T₁ X :=
      AlgebraicIndependent.option_iff.2 ⟨hT1X, by rwa [Option.range_elim]⟩
    have h := (AlgebraicIndependent.option_iff.1 (algebraicIndependent_swap' hA)).2
    rw [Option.range_elim] at h
    exact h s1
  refine hT2 (IsAlgebraic.adjoin_of_forall_isAlgebraic (fun z hz => ?_) h₂)
  obtain ⟨hz, hzt⟩ := hz
  rcases hz with rfl | rfl | hz
  · exact s2
  · exact hU' _ (Set.subset_insert _ _)
  · exact absurd (Set.mem_insert_of_mem _ hz) hzt

/-- **The new transcendence basis.** Let `(t₂, t₁, X)` be algebraically independent, let `t₁` and `t₂` be algebraic over `k[v, U, X]`, and let `v` be transcendental over `k[U, X]`. Then `(v, U, X)` is algebraically independent. -/
theorem algebraicIndependent_exchange {T₁ T₂ U v : Ω}
    (hT : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim T₂ fun o' => o'.elim T₁ X)
    (h₁ : IsAlgebraic (Algebra.adjoin k (insert v (insert U (Set.range X)))) T₁)
    (h₂ : IsAlgebraic (Algebra.adjoin k (insert v (insert U (Set.range X)))) T₂)
    (hv : Transcendental (Algebra.adjoin k (insert U (Set.range X))) v) :
    AlgebraicIndependent k fun o : Option (Option (Fin m)) => o.elim v fun o' => o'.elim U X := by
  have hX := (AlgebraicIndependent.option_iff.1 (AlgebraicIndependent.option_iff.1 hT).1).1
  refine AlgebraicIndependent.option_iff.2
    ⟨AlgebraicIndependent.option_iff.2 ⟨hX, transcendental_of_isAlgebraic hT h₁ h₂⟩, ?_⟩
  rwa [Option.range_elim]

/-- An element of the henselization of `E` is algebraic over `E`. -/
theorem isAlgebraic_of_mem_henselization (W : ValuationSubring Ω) {E : IntermediateField k Ω}
    {z : Ω} (hz : z ∈ henselization W.valuation E) : IsAlgebraic E z := by
  have hz' : z ∈ henselizationOver (F := E) W := by
    have h := hz
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at h
  exact (mem_separableClosure_iff.1
    (henselizationOver_le_separableClosure W hz')).isIntegral.isAlgebraic

end Exchange

/-! ### Rank one -/

/-- **A subfield keeps the rank one.** Let the value group of `W` be archimedean, and let `K` contain an element `q ≠ 0` with `w(q) < 1`. Then `W ∩ K` has dimension 1. -/
theorem ringKrullDim_comap_eq_one {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (W : ValuationSubring Ω) (K : IntermediateField k Ω)
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y)
    {q : Ω} (hqK : q ∈ K) (hq0 : q ≠ 0) (hq1 : W.valuation q < 1) :
    ringKrullDim (W.comap (algebraMap K Ω)) = 1 := by
  refine T4ClosureForm.ringKrullDim_eq_one_of_forall_pow_lt _ (fun e y he hy => ?_)
    (q := ⟨q, hqK⟩) (fun h => hq0 (congrArg Subtype.val h)) ?_
  · have he' : W.valuation (algebraMap K Ω e) < 1 := by
      have h := (valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap K Ω) rfl e 1).1
        (by rwa [map_one])
      rwa [map_one, map_one] at h
    obtain ⟨n, hn⟩ := harch _ _ he' (fun h => hy (Subtype.ext h))
    refine ⟨n, ?_⟩
    rw [← map_pow]
    refine (valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap K Ω) rfl _ _).2 ?_
    rw [map_pow, map_pow]
    exact hn
  · have h := (valuation_lt_iff_of_comap_eq (A := W) (f := algebraMap K Ω) rfl ⟨q, hqK⟩ 1).2
      (by rw [map_one, map_one]; exact hq1)
    rwa [map_one] at h

/-! ### The property M of `K` -/

section Field

variable {p : ℕ} {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  {VK : ValuationSubring K} {m : ℕ} {xK : Fin m → K}

/-- **The property M from one good element** (Target T4 or Target T9). Let `K` be a function field of transcendence degree `m + 2` with a valuation `VK` of rank one, let the values of `x` be independent, let `g` be transcendental over `k(x)`, and let `K` be immediate over `k(x)`. Let `K = E(h)` with `E = k(x, g)`, and let `h` be good over `E`. Then `K` has the property M.

If `h` is dense over `E`, then `E` is dense in `K`, and Target T4 applies to `(x, g)`. If the approximation type of `h` over `E` is transcendental, then Theorem 3.47.2 gives the property M of `E`, and Target T9 gives the property M of `K`. -/
theorem hasPropertyM_of_isGoodOver (hp : p.Prime) (hFF : IsFunctionField k K)
    (hk : ∀ a : k, algebraMap k K a ∈ VK) (hV : ringKrullDim VK = 1) (hm : 0 < m)
    (hx : IsValueIndependent VK xK) (htr : Algebra.trdeg k K = (m + 2 : ℕ)) {g h : K}
    (hg : Transcendental (adjoin k (Set.range xK)) g)
    (himm : IsImmediateOver VK (adjoin k (Set.range xK)) ⊤)
    (hadj : adjoin (adjoin k (insert g (Set.range xK))) {h} = ⊤)
    (hgood : IsGoodOver VK (adjoin k (insert g (Set.range xK))) h) : HasPropertyM k VK := by
  have himmE : IsImmediateOver VK (adjoin k (Set.range xK)) (adjoin k (insert g (Set.range xK))) :=
    ⟨fun z _ => himm.1 z mem_top, fun z _ hz => himm.2 z mem_top hz⟩
  rcases hgood with hnd | htt
  · have hlim : ∀ y : K, y ≠ 0 → ∃ c ∈ adjoin k (insert g (Set.range xK)),
        VK.valuation (h - c) < VK.valuation y := by
      intro y hy
      by_contra hcon
      exact hnd ⟨y, hy, fun c hc => not_lt.1 fun hlt => hcon ⟨c, hc, hlt⟩⟩
    have hadj' := hadj
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left] at hadj'
    have htop : ∀ z : K, z ∈ T1CompleteCase.limits VK.valuation
        (adjoin k (insert g (Set.range xK))) := by
      intro z
      have hz : z ∈ adjoin k ((insert g (Set.range xK)) ∪ {h}) := hadj' ▸ mem_top
      refine (adjoin_le_iff.2 ?_) hz
      rintro w (hw | hw)
      · exact T1CompleteCase.le_limits _ _ (subset_adjoin k _ hw)
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact T4PBasis.mem_limits_of_forall hlim
    have hT : IsCompleteOverFirstLevel k VK xK g := by
      refine ⟨hx, himmE, fun z y hy => ?_⟩
      obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 (htop z) (VK.valuation y)
        ((Valuation.ne_zero_iff _).2 hy)
      exact ⟨c, hc, hlt⟩
    exact T4Final.propertyMCompleteFirstLevel_holds p hp k K hFF VK hk hV m 2 xK g hm
      (by norm_num) htr hT
  · have := mulArchimedean_valueGroup hV
    obtain ⟨c, h1, h2, -, -, h5⟩ := exists_isTranscendentalType htt
    have hME := T4Final.rationalFieldM_holds p hp k K VK hk hV m xK g hm hx hg himmE
    exact T9Assembly.propertyMPseudoLimitStep_holds k (adjoin k (insert g (Set.range xK))) K hFF
      VK hk hV h c hadj h1 h2 h5 hME

/-- **The property M of `k(x, u, v)` inside the field.** Let `K = k(x, u, v)` with a valuation `VK` of rank one, let the values of `x` be independent, let `(v, u, x)` be algebraically independent, and let `K` be immediate over `k(x)`. Let `v` be good over `k(x, u)`, or let `u - v` be good over `k(x, v)`. Then `K` has the property M. -/
theorem hasPropertyM_of_exchange (hp : p.Prime) (hk : ∀ a : k, algebraMap k K a ∈ VK)
    (hV : ringKrullDim VK = 1) (hm : 0 < m) {uK vK : K} (hx : IsValueIndependent VK xK)
    (htop : adjoin k (insert vK (insert uK (Set.range xK))) = ⊤)
    (hAI : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim vK fun o' => o'.elim uK xK)
    (himm : IsImmediateOver VK (adjoin k (Set.range xK)) ⊤)
    (hgood : IsGoodOver VK (adjoin k (insert uK (Set.range xK))) vK ∨
      IsGoodOver VK (adjoin k (insert vK (Set.range xK))) (uK - vK)) : HasPropertyM k VK := by
  classical
  have hFF : IsFunctionField k K := by
    refine ⟨insert vK (insert uK (Finset.univ.image xK)), ?_⟩
    rw [← htop]
    congr 1
    simp [Set.image_univ]
  have htr : Algebra.trdeg k K = (m + 2 : ℕ) := by
    have hr : Set.range (fun o : Option (Option (Fin m)) => o.elim vK fun o' => o'.elim uK xK) =
        insert vK (insert uK (Set.range xK)) := by
      rw [Option.range_elim, Option.range_elim]
    have hb : IsTranscendenceBasis k
        (fun o : Option (Option (Fin m)) => o.elim vK fun o' => o'.elim uK xK) := by
      rw [hAI.isTranscendenceBasis_iff_isAlgebraic, hr,
        ← IntermediateField.isAlgebraic_adjoin_iff_top]
      refine ⟨fun z => ?_⟩
      have hz : z ∈ adjoin k (insert vK (insert uK (Set.range xK))) :=
        htop ▸ IntermediateField.mem_top
      exact isAlgebraic_algebraMap (⟨z, hz⟩ : adjoin k (insert vK (insert uK (Set.range xK))))
    have hc := hb.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_uzero, Cardinal.mk_option, Cardinal.mk_fin] at hc
    rw [← hc]
    simp only [Cardinal.lift_add, Cardinal.lift_natCast, Cardinal.lift_one]
    push_cast
    ring
  have hswap := algebraicIndependent_swap' hAI
  have huTr : Transcendental (adjoin k (Set.range xK)) uK := by
    rw [IntermediateField.transcendental_adjoin_iff]
    exact (AlgebraicIndependent.option_iff.1 (AlgebraicIndependent.option_iff.1 hAI).1).2
  have hvTr : Transcendental (adjoin k (Set.range xK)) vK := by
    rw [IntermediateField.transcendental_adjoin_iff]
    exact (AlgebraicIndependent.option_iff.1 (AlgebraicIndependent.option_iff.1 hswap).1).2
  rcases hgood with hA | hB
  · refine hasPropertyM_of_isGoodOver hp hFF hk hV hm hx htr huTr himm ?_ hA
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.union_singleton]
    exact htop
  · refine hasPropertyM_of_isGoodOver hp hFF hk hV hm hx htr hvTr himm ?_ hB
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := k),
      IntermediateField.adjoin_adjoin_left, Set.union_singleton, eq_top_iff, ← htop,
      adjoin_le_iff]
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · have h1 := subset_adjoin k (insert (z - vK) (insert vK (Set.range xK))) (Set.mem_insert _ _)
      have h2 := subset_adjoin k (insert (z - vK) (insert vK (Set.range xK)))
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      have h3 := add_mem h1 h2
      rwa [sub_add_cancel] at h3
    · exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

end Field

/-! ### Corollaries P' and P'' -/

section Main

variable {p : ℕ}

/-- **Corollary P'** (Volume 9, Theorem 3.58.7 and Theorem 3.59.14 of the handbook). In the data of Part T5-R, let `(u, v)` be an exchange pair. Then `k(x, u, v)` has the property M as a subfield of `Ω`. -/
theorem hasPropertyM_baseIn_sup (hp : p.Prime) {k F Ω : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {u : F} {v : Ω}
    (hpair : IsExchangePair k W x u v) :
    HasPropertyM k (W.comap (algebraMap ↥(baseIn k Ω x u ⊔ adjoin k {v}) Ω)) := by
  classical
  obtain ⟨hvN, hvtr, hle, hgood, -⟩ := hpair
  have hm := pos_of_isRationalSecondLevel hk hV hd
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ n : ℕ, W.valuation e ^ n < W.valuation y := fun _ _ he hy =>
    exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hbase : baseIn k Ω x u =
      adjoin k (insert (algebraMap F Ω u) (Set.range (algebraMap F Ω ∘ x))) :=
    T4ClosureForm.map_adjoin_insert _ u x
  have hKeq : baseIn k Ω x u ⊔ adjoin k {v} =
      adjoin k (insert v (insert (algebraMap F Ω u) (Set.range (algebraMap F Ω ∘ x)))) := by
    rw [hbase, ← adjoin_union, Set.union_singleton]
  rw [hbase] at hvtr hgood
  generalize baseIn k Ω x u ⊔ adjoin k {v} = K at hle hKeq ⊢
  -- The values of `x` in `Ω`.
  have hXW : IsValueIndependent W (algebraMap F Ω ∘ x) :=
    T4ClosureForm.isValueIndependent_comp (f := IsScalarTower.toAlgHom k F Ω) hW hd.1
  -- The elements of `K`.
  have hXK : ∀ i, algebraMap F Ω (x i) ∈ K := fun i => by
    rw [hKeq]
    exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hUK : algebraMap F Ω u ∈ K := by
    rw [hKeq]
    exact subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hvK : v ∈ K := by
    rw [hKeq]
    exact subset_adjoin k _ (Set.mem_insert _ _)
  let xK : Fin m → K := fun i => ⟨algebraMap F Ω (x i), hXK i⟩
  let uK : K := ⟨algebraMap F Ω u, hUK⟩
  let vK : K := ⟨v, hvK⟩
  -- The field `k` is in `W ∩ K`.
  have hkK : ∀ a : k, algebraMap k K a ∈ W.comap (algebraMap K Ω) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k F Ω]
    have h := hk a
    rw [← hW] at h
    exact h
  -- The rank one.
  have hVK : ringKrullDim (W.comap (algebraMap K Ω)) = 1 := by
    have hne := valuation_ne_one hXW ⟨0, hm⟩
    have h0 : algebraMap F Ω (x ⟨0, hm⟩) ≠ 0 := hXW.1 ⟨0, hm⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ringKrullDim_comap_eq_one W K harch (hXK _) h0 hlt
    · refine ringKrullDim_comap_eq_one W K harch (inv_mem (hXK ⟨0, hm⟩)) (inv_ne_zero h0) ?_
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
  -- The field `K` is generated by `(v, u, x)`.
  have htopK : adjoin k (insert vK (insert uK (Set.range xK))) = ⊤ := by
    apply IntermediateField.lift_injective K
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_insert_eq, ← Set.range_comp]
    exact hKeq.symm
  -- The algebraic independence of `(v, u, x)`.
  have hT : AlgebraicIndependent k fun o : Option (Option (Fin m)) =>
      o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
    have h := (algebraicIndependent hk hd).map' (f := IsScalarTower.toAlgHom k F Ω)
      (fun a b hab => (algebraMap F Ω).injective hab)
    have heq : ((IsScalarTower.toAlgHom k F Ω) ∘
        fun o : Option (Option (Fin m)) => o.elim t₂ fun o' => o'.elim t₁ x) =
        fun o : Option (Option (Fin m)) =>
          o.elim (algebraMap F Ω t₂) fun o' => o'.elim (algebraMap F Ω t₁) (algebraMap F Ω ∘ x) := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq] at h
    exact h
  rw [hKeq] at hle
  have hS : ∀ z ∈ (IsScalarTower.toAlgHom k F Ω).fieldRange, IsAlgebraic
      (Algebra.adjoin k (insert v (insert (algebraMap F Ω u) (Set.range (algebraMap F Ω ∘ x)))))
      z := fun z hz =>
    IntermediateField.isAlgebraic_adjoin_iff.1 (isAlgebraic_of_mem_henselization W (hle hz))
  have hAI := algebraicIndependent_exchange hT
    (hS (algebraMap F Ω t₁) (AlgHom.mem_fieldRange.2 ⟨t₁, rfl⟩))
    (hS (algebraMap F Ω t₂) (AlgHom.mem_fieldRange.2 ⟨t₂, rfl⟩))
    (Transcendental.of_tower_top_of_subalgebra_le
      (IntermediateField.algebra_adjoin_le_adjoin k _) hvtr)
  have hAIK : AlgebraicIndependent k
      fun o : Option (Option (Fin m)) => o.elim vK fun o' => o'.elim uK xK := by
    refine AlgebraicIndependent.of_comp K.val ?_
    have heq : (K.val ∘ fun o : Option (Option (Fin m)) => o.elim vK fun o' => o'.elim uK xK) =
        fun o : Option (Option (Fin m)) =>
          o.elim v fun o' => o'.elim (algebraMap F Ω u) (algebraMap F Ω ∘ x) := by
      funext o
      rcases o with _ | (_ | i) <;> rfl
    rw [heq]
    exact hAI
  -- The immediacy of `K` over `k(x)`.
  have hFimm : IsImmediateOver V (adjoin k (Set.range x)) ⊤ :=
    isImmediateOver_trans hd.2.1 hd.2.2.2.1
  have hΩimm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x)))
      (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    have h := (T4ClosureForm.isImmediateOver_map_iff (VB := W)
      (f := IsScalarTower.toAlgHom k F Ω) hW _ _).2 hFimm
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map] at h
    exact h
  have hvcl : v ∈ T4ClosureForm.closureField k F W := by
    refine (T4ClosureForm.mem_closureField_iff W).2 fun y hy => ?_
    obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ hvN hy
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    exact ⟨a, hlt⟩
  have hKcl : K ≤ T4ClosureForm.closureField k F W := by
    rw [hKeq, adjoin_le_iff]
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · exact hvcl
    · exact T4ClosureForm.algebraMap_mem_closureField W u
    · exact T4ClosureForm.algebraMap_mem_closureField W (x i)
  have himm : IsImmediateOver W (adjoin k (Set.range (algebraMap F Ω ∘ x))) K :=
    isImmediateOver_of_forall_approx hΩimm fun z hz y hy => by
      obtain ⟨a, ha⟩ := (T4ClosureForm.mem_closureField_iff W).1 (hKcl hz) y hy
      exact ⟨algebraMap F Ω a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩, ha⟩
  have himmK : IsImmediateOver (W.comap (algebraMap K Ω)) (adjoin k (Set.range xK)) ⊤ := by
    refine (T4ClosureForm.isImmediateOver_map_iff (VB := W) (f := K.val) rfl _ _).1 ?_
    rw [T4ClosureForm.map_adjoin_range, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact himm
  -- The good element in `K`.
  have hgoodK : IsGoodOver (W.comap (algebraMap K Ω)) (adjoin k (insert uK (Set.range xK))) vK ∨
      IsGoodOver (W.comap (algebraMap K Ω)) (adjoin k (insert vK (Set.range xK))) (uK - vK) := by
    rcases hgood with hA | hB
    · left
      refine isGoodOver_of_map (f := K.val) rfl ?_
      rw [T4ClosureForm.map_adjoin_insert]
      exact hA
    · right
      refine isGoodOver_of_map (f := K.val) rfl ?_
      rw [T4ClosureForm.map_adjoin_insert, map_sub]
      exact hB
  exact hasPropertyM_of_exchange hp hkK hVK hm
    (isValueIndependent_of_comp (f := K.val) (x := xK) rfl hXW) htopK hAIK himmK hgoodK

/-- **Corollaries P' and P''** (Volume 9, Theorem 3.47.2, Theorem 3.58.7 and Theorem 3.59.14 of the handbook). The statement `Singularity.T5Assembly.ExchangeBasePropertyM p` holds for each `p`. The first part is `hasPropertyM_baseIn_sup`. For the second part, `ι` is a valued isomorphism from `k(x, u, v₀)` onto `k(x, u, v)` (`Singularity.T5Assembly.baseIn_sup_eq_map`), and the property M is invariant under it. -/
theorem exchangeBasePropertyM_holds (p : ℕ) : ExchangeBasePropertyM.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd _ u v hpair
  have hM := hasPropertyM_baseIn_sup hp hW hk hV hd hpair
  refine ⟨hM, fun v₀ hv₀ => ?_⟩
  subst hv₀
  have hK : baseIn k Ω x u ⊔ adjoin k {algebraMap F Ω v₀} =
      (adjoin k (insert v₀ (insert u (Set.range x)))).map (IsScalarTower.toAlgHom k F Ω) :=
    baseIn_sup_eq_map x u v₀
  let e : ↥(adjoin k (insert v₀ (insert u (Set.range x)))) ≃ₐ[k]
      ↥(baseIn k Ω x u ⊔ adjoin k {algebraMap F Ω v₀}) :=
    (IntermediateField.equivMap _ (IsScalarTower.toAlgHom k F Ω)).trans (equivOfEq hK.symm)
  refine T5Perturb.hasPropertyM_of_algEquiv e.symm (fun z => ?_) hM
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [AlgEquiv.symm_apply_apply]
  have hw : ((e w : ↥(baseIn k Ω x u ⊔ adjoin k {algebraMap F Ω v₀})) : Ω) =
      algebraMap F Ω (w : F) := rfl
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, IntermediateField.algebraMap_apply,
    IntermediateField.algebraMap_apply, hw, ← hW, ValuationSubring.mem_comap]

end Main

end T5ExchangeBase

end Singularity
