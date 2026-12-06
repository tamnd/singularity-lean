/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5PolynomialChart
import Singularity.Algebra.ChartZariskiMain
import Singularity.Valuation.T5RationalKrasnerTower

/-!
# The parts of the Krasner chart states, for Target T5

This file is a step to Target T5 (milestone S13, issue #678). It splits the named statement `T5RationalKrasnerTower.KrasnerChartStates` (Step 1 of the proof of Theorem 7.1 of the note "tstar", with the choices of Section 4) into its parts. It proves the parts that do not depend on the choices, and it keeps the choices as smaller named statements.

The parts of `KrasnerChartStates` are these.

* The choices 1 to 12 of Section 4 and Proposition 4.2, parts 1 to 3: the chart state `(R_V, D_V)` of `V`, the regular system of parameters `(y, ξ)` of `R_V`, the ring `C₁` and the system of parameters `(y, η)` in `C₁`. They are the named statement `KrasnerChoices`.
* Proposition 4.2, part 4 (the property (QF)), with Zariski's Main Theorem in the form of the repair R1. It is proved in `ChartZariskiMain.exists_isIntegral_mul_eq`. So Zariski's Main Theorem is not a named statement.
* Proposition 5.1, part 2: the numbers `π/(b - γ)`, `Φ'(β)/ϖ'` and `ϖ'/Φ'(β)` are integral over `C₁`, as roots of the monic polynomials `Ψ`, `χ_v` and `χ_{1/v}` with coefficients in `C₁`. It is proved here.
* Lemma 9.85.12 of the handbook: `T = R_V[ω]_{(m, ω)}` is a state of `G`. It is proved in `T5PolynomialChart.exists_polynomialChart`.
* Steps 1 to 4 of the proof of Theorem 9.85.14 of the handbook: the chart `T` solves the problem. They are the named statement `ChartSolves`, which is a part of `KrasnerChoices`.

## Main definitions

* `psiPoly`, `chiPoly`, `chiInvPoly`: the polynomials `Ψ`, `χ_v` and `χ_{1/v}` of Section 4, step 5, of the note.
* The named statements, which are not axioms:
  * `ChartSolves`: **Steps 1 to 4 of the proof of Theorem 9.85.14 of the handbook** for the chart of `R_V` and `ω`.
  * `KrasnerChoices k F W`: **the choices of Section 4 of the note "tstar" with Proposition 4.2, parts 1 to 3.**

## Main results

* `isIntegral_of_mem_lifts`: a root of a monic polynomial with coefficients in `C` is integral over `C`.
* `isIntegral_shift_of_mem_lifts`, `isIntegral_diff_of_mem_lifts`, `isIntegral_diff_inv_of_mem_lifts`: **Proposition 5.1, part 2, of the note.**
* `krasnerChartStates_of_krasnerChoices`: the choices give `KrasnerChartStates`. The proof uses Lemma 9.85.12, Proposition 4.2, part 4, and Proposition 5.1, part 2.
* `hasPropertyM_of_krasnerChoices`: **Theorem 7.1 of the note (Target T*)** from the isolation criterion and the choices.

## What is open

The statements `KrasnerChoices` and `T5RationalKrasnerTower.IsolationCriterion` are not proved in Lean. `T5IsolationCriterion.isolationCriterion_of_completionFlatness` proves `IsolationCriterion` from the smaller named statement `T5IsolationCriterion.CompletionFlatness`, the completion step of the proof of Theorem 9.87.5. The research note "cp2m3" of Target T5 (Lemma QF and Theorem A) gives a different construction of the chart state `R_V`, with parameters in `K_0`, and it removes the conditions (R0) and (R1). It could replace the chart part of `KrasnerChoices`.

## References

* The note "tstar" of the Target T5 research: Section 4, Proposition 4.2, Proposition 5.1 and Theorem 7.1, with the repairs R1 to R7 of its referee report.
* The handbook, Volume 9, Lemma 9.85.12 and Theorem 9.85.14.
-/

open Polynomial IsLocalRing Classical

namespace Singularity

namespace T5KrasnerChartParts

open T5DescentStates T5RationalKrasnerTower T5PolynomialChart Singularity.Algebra

/-! ### Proposition 5.1, part 2 -/

section Integral

variable {B K : Type*} [CommRing B] [Field K] [Algebra B K]

/-- A root of a monic polynomial with coefficients in `B` is integral over `B`. -/
theorem isIntegral_of_mem_lifts {p : K[X]} (hp : p.Monic) (hlift : p ∈ lifts (algebraMap B K))
    {x : K} (hx : p.eval x = 0) : IsIntegral B x := by
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift hp
  exact ⟨q, hqm, by rw [← eval_map, hq, hx]⟩

/-- A root of a product `∏ (X - f i)` with coefficients in `B` is integral over `B`. -/
theorem isIntegral_of_prod_mem_lifts {ι : Type*} (s : Finset ι) (f : ι → K)
    (hlift : (∏ i ∈ s, (X - C (f i))) ∈ lifts (algebraMap B K)) {i : ι} (hi : i ∈ s) :
    IsIntegral B (f i) :=
  isIntegral_of_mem_lifts (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (f j)) hlift
    (by rw [eval_prod]; exact Finset.prod_eq_zero hi (by rw [eval_sub, eval_X, eval_C, sub_self]))

/-- **The polynomial `Ψ`** of Section 4, step 5, of the note "tstar": the product of `X - π/(β - β')` over the ordered pairs `(β, β')` of distinct roots. -/
noncomputable def psiPoly (roots : Finset K) (π : K) : K[X] :=
  ∏ β ∈ roots, ∏ β' ∈ roots.erase β, (X - C (π / (β - β')))

/-- **The polynomial `χ_v`** of Section 4, step 5, of the note "tstar": the product of `X - Φ'(β)/ϖ'` over the roots `β`. -/
noncomputable def chiPoly (roots : Finset K) (ϖ : K) : K[X] :=
  ∏ β ∈ roots, (X - C (nodalDiff roots β / ϖ))

/-- **The polynomial `χ_{1/v}`** of Section 4, step 5, of the note "tstar": the product of `X - ϖ'/Φ'(β)` over the roots `β`. -/
noncomputable def chiInvPoly (roots : Finset K) (ϖ : K) : K[X] :=
  ∏ β ∈ roots, (X - C (ϖ / nodalDiff roots β))

/-- **Proposition 5.1, part 2, of the note "tstar" (the shifts).** If the coefficients of `Ψ` lie in `B`, then `π/(b - γ)` is integral over `B` for all distinct roots `b` and `γ`. -/
theorem isIntegral_shift_of_mem_lifts {roots : Finset K} {π : K}
    (hlift : psiPoly roots π ∈ lifts (algebraMap B K)) {b : K} (hb : b ∈ roots) {γ : K}
    (hγ : γ ∈ roots.erase b) : IsIntegral B (π / (b - γ)) := by
  refine isIntegral_of_mem_lifts (p := psiPoly roots π) ?_ hlift ?_
  · exact monic_prod_of_monic _ _ fun β _ => monic_prod_of_monic _ _ fun β' _ => monic_X_sub_C _
  rw [psiPoly, eval_prod]
  refine Finset.prod_eq_zero hb ?_
  rw [eval_prod]
  exact Finset.prod_eq_zero hγ (by rw [eval_sub, eval_X, eval_C, sub_self])

/-- **Proposition 5.1, part 2, of the note "tstar" (the unit `v`).** If the coefficients of `χ_v` lie in `B`, then `Φ'(β)/ϖ'` is integral over `B` for each root `β`. -/
theorem isIntegral_diff_of_mem_lifts {roots : Finset K} {ϖ : K}
    (hlift : chiPoly roots ϖ ∈ lifts (algebraMap B K)) {β : K} (hβ : β ∈ roots) :
    IsIntegral B (nodalDiff roots β / ϖ) :=
  isIntegral_of_prod_mem_lifts roots (fun β => nodalDiff roots β / ϖ) hlift hβ

/-- **Proposition 5.1, part 2, of the note "tstar" (the inverse of `v`).** If the coefficients of `χ_{1/v}` lie in `B`, then `ϖ'/Φ'(β)` is integral over `B` for each root `β`. -/
theorem isIntegral_diff_inv_of_mem_lifts {roots : Finset K} {ϖ : K}
    (hlift : chiInvPoly roots ϖ ∈ lifts (algebraMap B K)) {β : K} (hβ : β ∈ roots) :
    IsIntegral B (ϖ / nodalDiff roots β) :=
  isIntegral_of_prod_mem_lifts roots (fun β => ϖ / nodalDiff roots β) hlift hβ

end Integral

/-! ### The named statements -/

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

section Choices

variable (W : ValuationSubring Ω) {G : IntermediateField F Ω}

/-- **Steps 1 to 4 of the proof of Theorem 9.85.14 of the handbook, for the chart of `R_V` and `ω`.** Let `V ⊆ G` be a field with a state `(R_V, D_V)`. For each polynomial chart `T` of `R_V` and `ω` in `G` such that `(T, D_V)` is a state of `G`, the pair `(T, D_V)` solves the problem `(A₀, D₀, P)` of `F`. This is a named statement, not an axiom. -/
def ChartSolves {A₀ : Subalgebra k F} (D₀ : Finset A₀) (P : Finset F) (V : IntermediateField k G)
    (RV : Subalgebra k V) (DV : Finset RV) (ω : G) : Prop :=
  ∀ (T : Subalgebra k G) (ι : RV →+* T), (∀ a : RV, (ι a : G) = ((a : V) : G)) →
    IsPolynomialChart RV ω T → IsState (W.comap (algebraMap G Ω)) T (DV.image ι) →
      SolvesIn W G D₀ P T (DV.image ι)

variable (k F) in
/-- **The choices of Section 4 of the note "tstar", with Proposition 4.2, parts 1 to 3.** For each problem `(A₀, D₀, P)` of `F` there are these data.

* A field `G ∈ Ext(F)` and a subfield `V` of `G` (the field `V = U(b)` of the note).
* The monic irreducible polynomial `Φ` over `F` with distinct roots `roots` in `Ω`, and a root `b ∈ G`. Each element of `V` is a polynomial in `b` over `F`.
* Elements `t₁`, `π ≠ 0` and `ϖ ≠ 0` of `F` and `ω ∈ G` with `t₁ = b + π ω`. The element `ω` is transcendental over `V`, `G = V(ω)`, and `w(ω) < 1` (Section 4, steps 2 and 3).
* A state `(R_V, D_V)` of `V` with residue field `k` (Section 4, step 12, and Proposition 4.2, part 1). A regular system of parameters `(ξ, Y)` of `R_V` with `D_V ⊆ Y` and `Y ⊆ F` (Proposition 4.2, part 1).
* A finitely generated `k`-subalgebra `C₁` of `F` that maps into `R_V`, such that `m_{R_V}` lies in the radical of `(m_{R_V} ∩ C₁) R_V` (Proposition 4.2, parts 3 and 4: `(y, η)` is a system of parameters in `C₁`).
* The coefficients of `Ψ`, `χ_v` and `χ_{1/v}` lie in `C₁` (Section 4, step 5).
* `ChartSolves`: the chart of `R_V` and `ω` solves the problem.

This is a named statement, not an axiom. -/
def KrasnerChoices : Prop :=
  ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
    ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) →
      ∃ G ∈ henselExt F W, ∃ (V : IntermediateField k G) (RV : Subalgebra k V)
        (_ : IsLocalRing RV) (DV : Finset RV) (ξV : RV) (YV : Finset RV) (C₁ : Subalgebra k F)
        (_ : Algebra.FiniteType k C₁) (κ : C₁ →+* RV) (Φ : F[X]) (roots : Finset Ω) (b : G)
        (t₁ π ϖ : F) (ω : G),
        Φ.Monic ∧ Irreducible Φ ∧ Φ.map (algebraMap F Ω) = ∏ β ∈ roots, (X - C β) ∧
        (b : Ω) ∈ roots ∧ π ≠ 0 ∧ ϖ ≠ 0 ∧
        algebraMap F G t₁ = b + algebraMap F G π * ω ∧
        Transcendental V ω ∧ (∀ z : G, ∃ p q : V[X], z = aeval ω p / aeval ω q) ∧
        (W.comap (algebraMap G Ω)).valuation ω < 1 ∧
        (∀ y : V, ∃ H : F[X], (y : G) = aeval b H) ∧
        IsState ((W.comap (algebraMap G Ω)).comap (algebraMap V G)) RV DV ∧
        (∀ x : RV, ∃ c : k, x - algebraMap k RV c ∈ maximalIdeal RV) ∧
        IsRegularSystemOfParameters (insert ξV YV) ∧ ξV ∉ YV ∧ DV ⊆ YV ∧
        (∀ y ∈ YV, ∃ f : F, algebraMap F G f = ((y : V) : G)) ∧
        (∀ c : C₁, (((κ c : RV) : V) : G) = algebraMap F G c) ∧
        maximalIdeal RV ≤ (((maximalIdeal RV).comap κ).map κ).radical ∧
        psiPoly roots (algebraMap F Ω π) ∈ lifts (algebraMap C₁ Ω) ∧
        chiPoly roots (algebraMap F Ω ϖ) ∈ lifts (algebraMap C₁ Ω) ∧
        chiInvPoly roots (algebraMap F Ω ϖ) ∈ lifts (algebraMap C₁ Ω) ∧
        ChartSolves W D₀ P V RV DV ω

end Choices

/-! ### The assembly -/

variable {W : ValuationSubring Ω}

/-- **The Krasner chart states from the choices.** The choices of Section 4 of the note "tstar" (`KrasnerChoices`) give the Krasner chart states (`KrasnerChartStates`). The chart `T` comes from Lemma 9.85.12 (`exists_polynomialChart`), the coordinate `ξ = a/s` from Proposition 4.2, part 4 (`ChartZariskiMain.exists_isIntegral_mul_eq`), and the integrality of the shifts from Proposition 5.1, part 2. -/
theorem krasnerChartStates_of_krasnerChoices (h : KrasnerChoices k F W) :
    KrasnerChartStates k F W := by
  intro A₀ D₀ hA₀ P hP
  obtain ⟨G, hG, V, RV, hlocV, DV, ξV, YV, C₁, hC₁, κ, Φ, roots, b, t₁, π, ϖ, ω, hmonic, hirr,
    hmap, hb, hπ, hϖ, ht₁, htr, hgen, hωv, hbV, hstate, hresV, hrsop, hξY, hDY, hYF, hκ, hrad,
    hΨ, hχ, hχi, hsolve⟩ := h A₀ D₀ hA₀ P hP
  obtain ⟨T, hlocT, ι, hωT, hι, hchart, hstT, hrsT, hresT⟩ :=
    exists_polynomialChart htr hgen hωv hstate
  have hι' : ∀ a : RV, (ι a : G) = ((a : V) : G) := hι
  have hDT : IsState (W.comap (algebraMap G Ω)) T (DV.image ι) :=
    hstT.mono (Finset.subset_insert _ _)
  refine ⟨G, hG, T, DV.image ι, hlocT, hsolve T ι hι hchart hDT, hresT hresV, ?_⟩
  -- Proposition 4.2, part 4: `ξ = a/s` with `a` and `s` integral over `C₁`.
  have hfinV : Algebra.EssFiniteType k RV := by
    obtain ⟨_, h, -⟩ := hstate
    exact h
  let _ : Algebra C₁ RV := κ.toAlgebra
  have hkC : ∀ c : k, κ (algebraMap k C₁ c) = algebraMap k RV c := fun c => by
    apply Subtype.val_injective
    apply Subtype.val_injective
    rw [hκ]
    exact (IsScalarTower.algebraMap_apply k F G c).symm
  have : IsScalarTower k C₁ RV := IsScalarTower.of_algebraMap_eq fun c => (hkC c).symm
  have : Algebra.EssFiniteType C₁ RV := Algebra.EssFiniteType.of_comp k C₁ RV
  have : IsNoetherianRing C₁ := Algebra.FiniteType.isNoetherianRing k C₁
  have hresC : ∀ x : RV, ∃ c : C₁, x - algebraMap C₁ RV c ∈ maximalIdeal RV := fun x => by
    obtain ⟨c, hc⟩ := hresV x
    exact ⟨algebraMap k C₁ c, by rw [show algebraMap C₁ RV (algebraMap k C₁ c) =
      algebraMap k RV c from hkC c]; exact hc⟩
  obtain ⟨a, s, ha, hs, hsu, hξas⟩ := ChartZariskiMain.exists_isIntegral_mul_eq hresC hrad ξV
  obtain ⟨Hnum, hHnum⟩ := hbV (a : V)
  obtain ⟨Hden, hHden⟩ := hbV (s : V)
  -- The map `R_V → Ω` over `C₁`.
  let ψ : RV →+* Ω := (algebraMap G Ω).comp ((algebraMap V G).comp (algebraMap RV V))
  have hψ : (algebraMap C₁ Ω).comp (RingHom.id C₁) = ψ.comp (algebraMap C₁ RV) := by
    ext c
    change algebraMap F Ω c = (((κ c : V) : G) : Ω)
    rw [hκ]
    rfl
  have hint : ∀ (x : RV) (H : F[X]), IsIntegral C₁ x → ((x : V) : G) = aeval b H →
      IsIntegral C₁ (aeval (b : Ω) H) := fun x H hx hxH => by
    have h1 := IsIntegral.map_of_comp_eq (RingHom.id C₁) ψ hψ hx
    have h2 : ψ x = aeval (b : Ω) H := by
      change (((x : V) : G) : Ω) = _
      rw [hxH]
      exact (aeval_algebraMap_apply (B := Ω) b H).symm
    rwa [h2] at h1
  -- The unit `s` and its inverse.
  obtain ⟨u, hu⟩ := hsu.exists_right_inv
  have hsu' : ((s : V) : G) * ((u : V) : G) = 1 := by
    have := congrArg (fun x : RV => ((x : V) : G)) hu
    exact this
  have hs0 : aeval b Hden ≠ 0 := by
    rw [← hHden]
    intro h0
    apply hsu.ne_zero
    apply Subtype.val_injective
    apply Subtype.val_injective
    exact h0
  have hinv : (aeval b Hden)⁻¹ = ι u := by
    rw [← hHden, hι']
    exact (eq_inv_of_mul_eq_one_right hsu').symm
  -- The chart parameters `Y` in `T ∩ F`.
  choose g hg using hYF
  have hgT : ∀ y (hy : y ∈ YV), g y hy ∈ interRing T := fun y hy => by
    rw [mem_interRing, hg, ← hι']
    exact (ι y).2
  let Y : Finset (interRing T) := YV.attach.image fun y => ⟨g y.1 y.2, hgT y.1 y.2⟩
  have hinter : ∀ y (hy : y ∈ YV), interHom T ⟨g y hy, hgT y hy⟩ = ι y := fun y hy => by
    apply Subtype.val_injective
    change algebraMap F G (g y hy) = _
    rw [hg, hι']
  have hYimg : (interHom T : interRing T → T) '' (Y : Set (interRing T)) = ι '' (YV : Set RV) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      exact ⟨y, hy, (hinter y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩),
        hinter y hy⟩
  have hYc : Y.card ≤ YV.card := Finset.card_image_le.trans Finset.card_attach.le
  obtain ⟨⟨hspan, -⟩, hdim⟩ := hrsT _ hrsop
  rw [Finset.coe_insert, Finset.coe_image, Finset.coe_insert, Set.image_insert_eq,
    Set.insert_comm, ← hYimg] at hspan
  have hcard : Y.card + 2 ≤ (insert ξV YV).card + 1 := by
    rw [Finset.card_insert_of_notMem hξY]
    omega
  exact ⟨{
    Φ := Φ
    monic := hmonic
    irreducible := hirr
    roots := roots
    map_eq := hmap
    b := b
    b_mem := hb
    t₁ := t₁
    π := π
    ϖ := ϖ
    π_ne := hπ
    ϖ_ne := hϖ
    ω := ⟨ω, hωT⟩
    t₁_eq := ht₁
    C₁ := C₁
    C_le := fun c hc => by
      have h1 : algebraMap F G c = ((ι (κ ⟨c, hc⟩) : T) : G) := by rw [hι', hκ]
      rw [h1]
      exact (ι _).2
    isIntegral_shift := fun γ hγ => isIntegral_shift_of_mem_lifts hΨ hb hγ
    isIntegral_diff := fun β hβ => isIntegral_diff_of_mem_lifts hχ hβ
    isIntegral_diff_inv := fun β hβ => isIntegral_diff_inv_of_mem_lifts hχi hβ
    Y := Y
    ξ := ι ξV
    maximalIdeal_eq := hspan
    card_le := (by exact_mod_cast hcard :
      ((Y.card + 2 : ℕ) : WithBot ℕ∞) ≤ (((insert ξV YV).card + 1 : ℕ) : WithBot ℕ∞)).trans
        hdim.le
    num := Hnum
    den := Hden
    isIntegral_num := hint a Hnum ha hHnum
    isIntegral_den := hint s Hden hs hHden
    den_ne := hs0
    den_inv_mem := by
      rw [hinv]
      exact (ι u).2
    ξ_eq := by
      rw [hι', ← hHden, ← hHnum]
      exact congrArg (fun x : RV => ((x : V) : G)) hξas
    params := fun d hd => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨_, Finset.mem_image.mpr ⟨⟨y, hDY hy⟩, Finset.mem_attach _ _, rfl⟩,
        hinter y (hDY hy)⟩ }⟩

/-- **Theorem 7.1 of the note "tstar" (Target T*), from the split statements.** Let `F` have a state. If the isolation criterion (Theorem 9.87.5) holds and the choices of Section 4 can be made (`KrasnerChoices`), then M(`F`) holds. -/
theorem hasPropertyM_of_krasnerChoices
    (hstate : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D)
    (hiso : IsolationCriterion k F W) (hK : KrasnerChoices k F W) :
    HasPropertyM k (W.comap (algebraMap F Ω)) :=
  hasPropertyM_of_krasnerChartStates hstate hiso (krasnerChartStates_of_krasnerChoices hK)

end T5KrasnerChartParts

end Singularity
