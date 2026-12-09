/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ChartPBasis
import Singularity.Charts.GaussFlow
import Singularity.Charts.RadiusPos
import Singularity.Charts.Examples.CorankOneLevelOne

/-!
# The corank one point as a solution of Statement C

Example 21.2.3 of Volume 10 of the handbook: the charts of levels `0` and `1` of Worked example 20.4.6 give a solution of the tuple of Statement C made by the corank one point. Let `x = t`, let `y ∈ Ω` have positive order, rational exponents and coefficients in `k`, and be transcendental over `k[x]`, and let `K = k(x, y)`. The tuple (`datum`) has `K₀ = K`, `j = 0`, `N = 1` with `a` a Gauss element of radius `1` over `K`, `q = 0`, `m = 1` with the translation `α` of `K` along `y` for the chart `(k[x, y]_{(x, y)}; x; y; )`, a cap and a constant `γ`, `A = k[x, y]` and `Ψ = {x}`.

Let `u` be a Gauss element over `K(a)` of radius `c`, with `ord u` positive and irrational, and suppose that `c` satisfies clause (3a): `c ≤ cap(α)` and `c < γ s` whenever `α` is not norm-nonincreasing at `s > 0`. The solution has `d = 1`, `ℓ(1) = 1`, the new variable `u`, the toric refinement chart `C` of the level of `c`, the torus flow `θ₁` of `u` over `K`, and the extension `α'` of `α` to `K(u)` that fixes `u`.

## The proof

The proof follows the book.

* `α'` is the coordinate translation of `K(u)` along `y` for the chart of `K(u)` of Proposition 13.2.4 (Lemma 20.1.8(b)). It agrees with `α` on `K`, since both are `k`-algebra maps that fix `x` and send `y` to `y + X`, and it fixes `u`, a monomial coordinate of that chart.
* `θ₁` is a generic flow over `(K(u), a)` and a torus flow for `u` over `K` by Lemma 21.1.7(c), and it is stable at `C` by Steps 3 and 7 of Worked example 20.4.6.
* The chart, its monomial denominators over `A[u] = k[x, y, u]`, the adapted monomials `x` and `u`, and clauses (3b) and (3c) are Steps 4 to 7 of Worked example 20.4.6, in `Singularity.Charts.CorankOneLevelZero` and `Singularity.Charts.CorankOneLevelOne`. For (3c) the element is `w`, the non-monomial coordinate of `C`, with `e = 1`.

Hypotheses (H1) and (H2) of the tuple, that `K` has LM at all embeddings and is full, are not decided in the book, so this is a solution of one tuple and not a case of Statement C.

## Main definitions

* `CorankOneSolution.datum`: the tuple of Example 21.2.3.

## Main results

* `CorankOneSolution.exists_isSolution_of_chart`: a chart `C` of `K(u)` with the properties of Steps 4 to 7 gives a solution with new variable `u` and chart `C`.
* `CorankOneSolution.exists_isSolution_levelZero`: Example 21.2.3 at level `0`, for `|y| < c`.
* `CorankOneSolution.exists_isSolution_levelOne`: Example 21.2.3 at level `1`, for `c < |y|` and `ord y = (ℓ - 1) / ℓ`.
-/

open HahnSeries
open scoped NNReal

universe u

namespace Singularity.Charts.CorankOneSolution

open Monomialization
open AbhyankarPoint (x)

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/- The `k`-algebra structure on `Ω` coming from `k → κ`, the one of `Chart`, rather than the one through power series. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable (k) in
/-- The tuple of Example 21.2.3: `K₀ = K = k(x, y)`, `j = 0`, `N = 1` with the tuple `(a)`, `q = 0`, `m = 1` with the translation `α` of `K` along `y` for the chart `(k[x, y]_{(x, y)}; x; y; )`, its cap, the constant `γ`, `A = k[x, y]` and `Ψ = {x}`. -/
noncomputable def datum (y a : HahnSeries ℝ κ)
    (α : adjoinTuple (IntermediateField.adjoin k {x κ, y}) (Fin.elim0 : Fin 0 → HahnSeries ℝ κ) →ₐ[k]
      PowerSeries (adjoinTuple (IntermediateField.adjoin k {x κ, y})
        (Fin.elim0 : Fin 0 → HahnSeries ℝ κ)))
    (cap γ : ℝ≥0) : Datum k κ where
  K₀ := IntermediateField.adjoin k {x κ, y}
  j := 0
  T := Fin.elim0
  N := 1
  a := ![a]
  q := 0
  g := Fin.elim0
  m := 1
  σ := fun _ => CorankOnePoint.chart k y
  dir := fun _ => Sum.inr (Sum.inl (0 : Fin 1))
  α := fun _ => α
  cap := fun _ => cap
  γ := γ
  A := Algebra.adjoin k {x κ, y}
  Ψ := {x κ}

/-- A Gauss element `u` of radius `c` over `F(a)` is a Gauss element of radius `|u|` over `F`, in the form that the charts of Worked example 20.4.6 use. -/
theorem isGaussTuple_unit {F : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : IsGaussTuple (adjoinTuple F a) ![u] fun _ => c) :
    IsGaussTuple F (fun _ : Unit => u) fun _ => absVal u := by
  have h := (hu.mono (le_adjoinTuple F a)).comp (f := fun _ : Unit => (0 : Fin 1)) fun _ _ _ => rfl
  rw [show absVal u = c by simpa using hu.absVal_eq 0]
  exact h

/-- If `β : M → M⟦X⟧` extends `α : L → L⟦X⟧` along `L ≤ M`, then the coefficients of `β` and `α` agree on `L`. -/
theorem seriesCoeff_eq_of_comp {L M : IntermediateField k (HahnSeries ℝ κ)} (hLM : L ≤ M)
    {α : L →ₐ[k] PowerSeries L} {β : M →ₐ[k] PowerSeries M}
    (h : β.comp (IntermediateField.inclusion hLM) =
      (PowerSeries.mapAlgHom (IntermediateField.inclusion hLM)).comp α)
    {f : HahnSeries ℝ κ} (hf : f ∈ L) (e : ℕ) : seriesCoeff M β e f = seriesCoeff L α e f := by
  have h1 := congrArg (fun φ => ((PowerSeries.coeff e φ : M) : HahnSeries ℝ κ))
    (AlgHom.congr_fun h ⟨f, hf⟩)
  simp only [seriesCoeff, ofAmbient_of_mem hf, ofAmbient_of_mem (hLM hf)]
  exact h1

variable {p : ℕ} [Fact p.Prime] [CharP k p] {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
  {y a u : HahnSeries ℝ κ} {c cap γ : ℝ≥0}
  {α : adjoinTuple (IntermediateField.adjoin k {x κ, y}) (Fin.elim0 : Fin 0 → HahnSeries ℝ κ) →ₐ[k]
    PowerSeries (adjoinTuple (IntermediateField.adjoin k {x κ, y})
      (Fin.elim0 : Fin 0 → HahnSeries ℝ κ))}

/-- **Example 21.2.3**, the general step. Let `k` be F-finite, `Ω` large over `k`, and `G` a class of isometric automorphisms of `Ω` that contains the identity and is closed under composition on the right with isometric automorphisms that fix `k`. Let `y`, `a` and `u` be as in Example 21.2.3, with `c` satisfying clause (3a), and let `C` be a monomial chart of `K(u)` with monomial denominators over `k[x, y, u]`, in which `x` and `u` are adapted monomials and every torus flow of `u` over `K` is stable, and on which the translation of `K(u)` along `y` rescaled by `u` satisfies clauses (3b) and (3c). Then the tuple has a solution with new variable `u` and chart `C`. -/
theorem exists_isSolution_of_chart (hk : IsFFiniteField k p) (hκ : IsLarge k κ)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hyS : y ∈ CorankOnePoint.ratSeries k κ)
    (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
    (hy : 0 < y.order) (ha : IsGaussTuple (IntermediateField.adjoin k {x κ, y}) ![a] fun _ => 1)
    (hu : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![u] fun _ => c)
    (hu0 : 0 < u.order) (hθ : Irrational u.order) (hcap : c ≤ cap)
    (hrad : ∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt (datum k y a α cap γ).field α s →
      c < γ * s)
    (hα : IsCoordinateTranslation (datum k y a α cap γ).field (CorankOnePoint.chart k y)
      (Sum.inr (Sum.inl (0 : Fin 1))) α)
    {C : Chart k κ} (hC : IsMonomialChart (adjoinOne (IntermediateField.adjoin k {x κ, y}) u) C)
    (hden : HasMonomialDenominators C (Algebra.adjoin k {x κ, y, u}))
    (hx : IsAdapted C (x κ)) (hu' : IsAdapted C u)
    (hst : ∀ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g → FixesGround k g →
      (∀ l, g (![a] l) = ![a] l) → (∀ l, absVal (1 + ![a] l) = 1) →
      IsTorusFlow (IntermediateField.adjoin k {x κ, y}) ![u] 0 ![a] g → IsStableAt C ![a] g)
    (hres : ∀ β : adjoinOne (IntermediateField.adjoin k {x κ, y}) u →ₐ[k]
        PowerSeries (adjoinOne (IntermediateField.adjoin k {x κ, y}) u),
      IsCoordinateTranslation _ (gaussChart (CorankOnePoint.chart k y) u)
        (Sum.inr (Sum.inl (0 : Fin 1))) β →
      (∀ f ∈ C.ring, ∀ e, u ^ e * seriesCoeff _ β e f ∈ C.ring) ∧
      (∀ i e, u ^ e * seriesCoeff _ β e (C.z i) / C.z i ∈ C.ring) ∧
      ∃ f ∈ C.ring, absVal (u * seriesCoeff _ β 1 f) = 1) :
    ∃ S : (datum k y a α cap γ).Solution, S.IsSolution G ∧ (∀ b, S.u b = u) ∧ S.C = C := by
  have hK : (datum k y a α cap γ).field = IntermediateField.adjoin k {x κ, y} :=
    adjoinTuple_of_isEmpty (ι := Fin 0) _ Fin.elim0
  have hLL : adjoinTuple (datum k y a α cap γ).field ![u] =
      adjoinOne (IntermediateField.adjoin k {x κ, y}) u := by
    rw [hK, adjoinOne, adjoinTuple, adjoinTuple, Set.range_const]
    congr 2
    ext v
    simp [eq_comm]
  have hc' : absVal u = c := by simpa using hu.absVal_eq 0
  have hc0 : 0 < c := by
    rw [← hc']
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2
      (CorankOneLevelZero.ne_zero_of_order_pos hu0))
  have hc1 : c < 1 := hc' ▸ absVal_lt_one_of_order_pos hu0
  -- The translation `α'` of `K(u)` along `y`.
  have hgc := CorankOneLevelZero.isMonomialChart_gaussChart_chart hyS hxy (isGaussTuple_unit hu)
    hy hu0 hθ
  rw [← hLL] at hgc
  obtain ⟨α', hα', -⟩ := hgc.toIsRegularLocalChart.existsUnique_isCoordinateTranslation hk
    (Sum.inr (Sum.inl (0 : Fin 1)))
  -- The torus flow `θ₁` of `u` over `K`.
  have hF : Algebra.trdeg k (IntermediateField.adjoin k {x κ, y}) ≤ Cardinal.aleph0 := by
    rw [CorankOnePoint.trdeg_adjoin_pair (x := x κ) CorankOnePoint.transcendental_x hxy]
    exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 2)).le
  obtain ⟨θ, hθG, hθT, -⟩ := exists_isTorusFlow hκ hF hGiso hG hG1 ha
    (c := fun _ : Fin 1 => c) (fun _ => hc0) hu 0 0
  have hθk : FixesGround k θ := fun c => hθT.1 _ (IntermediateField.algebraMap_mem _ c)
  have ha1 : ∀ l, absVal (1 + ![a] l) = 1 := fun l => by
    have h := (ha.mul_add (ε := 1) (e := 1) (fun _ => by simp) fun _ => by simp).absVal_eq l
    simpa [add_comm] using h
  -- `α'` extends `α`.
  set ι := IntermediateField.inclusion (le_adjoinTuple (datum k y a α cap γ).field ![u])
  have hι : ∀ f (hf : f ∈ (datum k y a α cap γ).field),
      ι (ofAmbient _ f) = ofAmbient (adjoinTuple (datum k y a α cap γ).field ![u]) f :=
    fun f hf => by
      rw [ofAmbient_of_mem hf, ofAmbient_of_mem (le_adjoinTuple _ _ hf)]
      rfl
  have hxD : x κ ∈ (datum k y a α cap γ).field :=
    le_adjoinTuple _ _ (IntermediateField.subset_adjoin k _ (Set.mem_insert _ _))
  have hyD : y ∈ (datum k y a α cap γ).field :=
    le_adjoinTuple _ _ (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl))
  have hext : α'.comp ι = (PowerSeries.mapAlgHom ι).comp α := by
    refine IntermediateField.algHom_ext_of_eq_adjoin (F := k) (hS := hK) (h := fun v hv => ?_)
    rcases hv with hv | hv <;> subst v
    · change α' (ι ⟨x κ, hxD⟩) = PowerSeries.map (R := (datum k y a α cap γ).field) ι.toRingHom
        (α (⟨x κ, hxD⟩ : (datum k y a α cap γ).field))
      rw [← ofAmbient_of_mem hxD, hι _ hxD]
      have h1 : α (ofAmbient (datum k y a α cap γ).field (x κ)) =
          PowerSeries.C (ofAmbient (datum k y a α cap γ).field (x κ)) :=
        hα.map_other (Sum.inl ⟨0, Nat.one_pos⟩) Sum.inl_ne_inr
      have h2 := hα'.map_other (Sum.inl (Fin.castSucc ⟨0, Nat.one_pos⟩)) Sum.inl_ne_inr
      have hcx : (gaussChart (CorankOnePoint.chart k y) u).coord
          (Sum.inl (Fin.castSucc ⟨0, Nat.one_pos⟩)) = x κ :=
        snocChart_z_castSucc (S := CorankOnePoint.chart k y) (a := u) ⟨0, Nat.one_pos⟩
      rw [hcx] at h2
      rw [h1, h2, PowerSeries.map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι _ hxD]
    · change α' (ι ⟨y, hyD⟩) = PowerSeries.map (R := (datum k y a α cap γ).field) ι.toRingHom
        (α (⟨y, hyD⟩ : (datum k y a α cap γ).field))
      rw [← ofAmbient_of_mem hyD, hι _ hyD]
      have h1 : α (ofAmbient (datum k y a α cap γ).field y) =
          (PowerSeries.C (ofAmbient (datum k y a α cap γ).field y) +
            PowerSeries.C (ofAmbient (datum k y a α cap γ).field 1) * PowerSeries.X :
              PowerSeries (datum k y a α cap γ).field) :=
        hα.map_self
      have h2 : α' (ofAmbient (adjoinTuple (datum k y a α cap γ).field ![u]) y) =
          PowerSeries.C (ofAmbient _ y) + PowerSeries.C (ofAmbient _ 1) * PowerSeries.X :=
        hα'.map_self
      rw [h1, h2, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι _ hyD, hι _ (one_mem _)]
  -- Clauses (3b) and (3c), from the chart.
  have key : ∀ (M : IntermediateField k (HahnSeries ℝ κ))
      (_ : M = adjoinOne (IntermediateField.adjoin k {x κ, y}) u) (β : M →ₐ[k] PowerSeries M),
      IsCoordinateTranslation M (gaussChart (CorankOnePoint.chart k y) u)
        (Sum.inr (Sum.inl (0 : Fin 1))) β →
      (∀ f ∈ C.ring, ∀ e, u ^ e * seriesCoeff M β e f ∈ C.ring) ∧
      (∀ i e, u ^ e * seriesCoeff M β e (C.z i) / C.z i ∈ C.ring) ∧
      ∃ f ∈ C.ring, absVal (u * seriesCoeff M β 1 f) = 1 := by
    rintro M rfl β hβ
    exact hres β hβ
  obtain ⟨hR, hRz, f, hf, hf1⟩ := key _ hLL α' hα'
  have hA : Algebra.adjoin k ((Algebra.adjoin k {x κ, y} : Set (HahnSeries ℝ κ)) ∪
      Set.range ![u]) = Algebra.adjoin k {x κ, y, u} := by
    refine le_antisymm (Algebra.adjoin_le (Set.union_subset ?_ ?_)) (Algebra.adjoin_le ?_)
    · exact SetLike.coe_subset_coe.2 (Algebra.adjoin_mono
        (Set.insert_subset_insert (Set.singleton_subset_iff.2 (Set.mem_insert _ _))))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exact Algebra.subset_adjoin (by simp)
    · intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Set.mem_insert _ _)))
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))
      · exact Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)
  refine ⟨{ d := 1, u := ![u], c := fun _ => c, ℓ := fun _ => 0, C := C, g' := Fin.elim0,
              θ := fun _ => θ, α' := fun _ => α'.toRingHom }, ?_, Fin.forall_fin_one.2 rfl, rfl⟩
  exact
    { radius_pos := fun _ => hc0
      radius_lt_one := fun _ => hc1
      gauss := by
        show IsGaussTuple (adjoinTuple (datum k y a α cap γ).field ![a]) ![u] fun _ => c
        rw [hK]
        exact hu
      chart := by
        show IsMonomialChart (adjoinTuple (datum k y a α cap γ).field ![u]) C
        rw [hLL]
        exact hC
      denominators := by
        show HasMonomialDenominators C (Algebra.adjoin k
          ((Algebra.adjoin k {x κ, y} : Set (HahnSeries ℝ κ)) ∪ Set.range ![u]))
        rw [hA]
        exact hden
      adapted_Ψ := fun ψ hψ => by
        rw [Finset.mem_singleton.1 hψ]
        exact hx
      adapted_u := Fin.forall_fin_one.2 hu'
      flow := fun t => t.elim0
      flow_eq := fun t => t.elim0
      flow_fix := fun t => t.elim0
      flow_stable := fun t => t.elim0
      torus := fun _ => by
        show IsGenericFlow G (adjoinTuple (datum k y a α cap γ).field ![u]) ![a] θ
        rw [hK]
        exact hθG
      torus_isTorusFlow := Fin.forall_fin_one.2 (by
        show IsTorusFlow (datum k y a α cap γ).field ![u] 0 ![a] θ
        rw [hK]
        exact hθT)
      torus_stable := fun _ => hst θ (hGiso θ hθG.1) hθk hθG.2.1 ha1 hθT
      extension := fun _ _ hf e => seriesCoeff_eq_of_comp _ hext hf e
      extension_fix := fun _ => Fin.forall_fin_one.2 (by
        have h := hα'.map_other (Sum.inl (Fin.last 1)) Sum.inl_ne_inr
        have hcu : (gaussChart (CorankOnePoint.chart k y) u).coord (Sum.inl (Fin.last 1)) = u :=
          snocChart_z_last (S := CorankOnePoint.chart k y) (a := u)
        rw [hcu] at h
        exact h)
      cap := fun _ => hcap
      radius := fun _ => hrad
      integral := fun _ => hR
      integral_z := fun _ => hRz
      visible := fun _ _ => ⟨1, le_rfl, Or.inl ⟨f, hf, by rw [pow_one]; exact hf1⟩⟩ }

/-- **Example 21.2.3**, level `0`. Let `k` be F-finite, `Ω` large over `k`, and `G` as in `exists_isSolution_of_chart`. Let `y` have rational exponents and coefficients in `k` and be transcendental over `k[x]`, let `a` be a Gauss element of radius `1` over `K = k(x, y)`, and let `u` be a Gauss element over `K(a)` of radius `c`, with `θ = ord u` irrational and `0 < θ < ord y`, so that `|y| < c < 1`: `c` selects level `0`. Suppose that `c` satisfies clause (3a). Then for `n ≥ 1` with `n θ < 1 < (n + 1) θ` the tuple of Example 21.2.3 has a solution with new variable `u` and the chart `C` of Step 4 of Worked example 20.4.6. -/
theorem exists_isSolution_levelZero (hk : IsFFiniteField k p) (hκ : IsLarge k κ)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hyS : y ∈ CorankOnePoint.ratSeries k κ)
    (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
    (ha : IsGaussTuple (IntermediateField.adjoin k {x κ, y}) ![a] fun _ => 1)
    (hu : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![u] fun _ => c)
    (hu0 : 0 < u.order) (hyu : u.order < y.order) (hθ : Irrational u.order) {n : ℕ} (hn : 0 < n)
    (h1 : 1 < (n + 1 : ℝ) * u.order) (h2 : (n : ℝ) * u.order < 1) (hcap : c ≤ cap)
    (hrad : ∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt (datum k y a α cap γ).field α s →
      c < γ * s)
    (hα : IsCoordinateTranslation (datum k y a α cap γ).field (CorankOnePoint.chart k y)
      (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    ∃ S : (datum k y a α cap γ).Solution, S.IsSolution G ∧ (∀ b, S.u b = u) ∧
      S.C = CorankOneLevelZero.chart k y u n := by
  have hGu := isGaussTuple_unit hu
  have hC := CorankOneLevelZero.isMonomialChart_chart hyS hxy hGu hu0 hyu hθ h1 h2
  exact exists_isSolution_of_chart hk hκ hGiso hG hG1 hyS hxy (hu0.trans hyu) ha hu hu0 hθ hcap
    hrad hα hC (CorankOneLevelZero.hasMonomialDenominators_chart hyS hxy hGu hu0 hyu hθ h1 h2)
    (CorankOneLevelZero.isAdapted_x hu0 h1 h2 hn) (CorankOneLevelZero.isAdapted_u hu0)
    (fun _ hg hgk hga hga1 hT =>
      CorankOneLevelZero.isStableAt_chart hyS hxy hGu hu0 hyu hθ h1 h2 hg hgk hga hga1 hT)
    fun _ hβ => by
      obtain ⟨hR, hRz, h3⟩ :=
        CorankOneLevelZero.rescaled_mem_ring_chart hyS hxy hGu hu0 hyu hθ h1 h2 hβ
      exact ⟨hR, hRz, CorankOneLevelZero.w y u, hC.y_mem (0 : Fin 1), by rw [h3, map_one]⟩

/-- **Example 21.2.3**, level `1`. Let `k`, `Ω`, `G`, `y`, `a` and `u` be as in `exists_isSolution_levelZero`, but with `ord y = q₁ = (ℓ - 1) / ℓ` for `ℓ = n + 1 ≥ 2` with `ℓ ≠ 0` in `k`, and `ord y < θ` with `θ - q₁ < ord (ε - 1)`, so that `c < |y|`: `c` selects level `1`. Suppose that `c` satisfies clause (3a). Then for `m ≥ 1` with `m (θ - q₁) < 1 / ℓ < (m + 1)(θ - q₁)` the tuple of Example 21.2.3 has a solution with new variable `u` and the chart `C` of level `1` of Worked example 20.4.6. -/
theorem exists_isSolution_levelOne (hk : IsFFiniteField k p) (hκ : IsLarge k κ)
    (hGiso : ∀ g, G g → IsIsometric g)
    (hG : ∀ g τ, G g → IsIsometric τ → FixesGround k τ → G (τ.trans g))
    (hG1 : G (RingEquiv.refl _)) (hyS : y ∈ CorankOnePoint.ratSeries k κ)
    (hxy : Transcendental (Algebra.adjoin k (Set.range fun _ : Unit => x κ)) y)
    (ha : IsGaussTuple (IntermediateField.adjoin k {x κ, y}) ![a] fun _ => 1)
    (hu : IsGaussTuple (adjoinTuple (IntermediateField.adjoin k {x κ, y}) ![a]) ![u] fun _ => c)
    (hθ : Irrational u.order) {n m : ℕ} (hn0 : 0 < n) (hn : (n + 1 : ℝ) * y.order = n)
    (hℓ : (n + 1 : k) ≠ 0) (hyu : y.order < u.order)
    (hε : u.order - y.order < (CorankOneLevelOne.ε y n - 1).order)
    (hm1 : (m : ℝ) * (u.order - y.order) < 1 - y.order)
    (hm2 : 1 - y.order < (m + 1 : ℝ) * (u.order - y.order)) (hm : 0 < m) (hcap : c ≤ cap)
    (hrad : ∀ s : ℝ≥0, 0 < s → ¬ IsNormNonincreasingAt (datum k y a α cap γ).field α s →
      c < γ * s)
    (hα : IsCoordinateTranslation (datum k y a α cap γ).field (CorankOnePoint.chart k y)
      (Sum.inr (Sum.inl (0 : Fin 1))) α) :
    ∃ S : (datum k y a α cap γ).Solution, S.IsSolution G ∧ (∀ b, S.u b = u) ∧
      S.C = CorankOneLevelOne.chart k y u n m := by
  have hGu := isGaussTuple_unit hu
  have hy := CorankOneLevelOne.order_y_pos hn0 hn
  have hC := CorankOneLevelOne.isMonomialChart_chart hyS hxy hGu hθ hn0 hn hℓ hyu hε hm1 hm2
  exact exists_isSolution_of_chart hk hκ hGiso hG hG1 hyS hxy hy ha hu (hy.trans hyu) hθ hcap
    hrad hα hC
    (CorankOneLevelOne.hasMonomialDenominators_chart hyS hxy hGu hθ hn0 hn hℓ hyu hε hm1 hm2)
    (CorankOneLevelOne.isAdapted_x hn0 hn hℓ hyu hm) (CorankOneLevelOne.isAdapted_u hn0 hn hyu)
    (fun _ hg hgk hga hga1 hT => CorankOneLevelOne.isStableAt_chart hyS hxy hGu hθ hn0 hn hℓ
      hyu hε hm1 hm2 hg hgk hga hga1 hT)
    fun _ hβ => by
      obtain ⟨hR, hRz, -, habs⟩ := CorankOneLevelOne.rescaled_mem_ring_chart hyS hxy hGu hθ hn0
        hn hℓ hyu hε hm1 hm2 hβ
      exact ⟨hR, hRz, CorankOneLevelOne.w y u n, hC.y_mem (0 : Fin 1), habs⟩

end Singularity.Charts.CorankOneSolution
