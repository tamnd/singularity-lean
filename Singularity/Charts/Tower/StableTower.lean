/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ExistsPush
import Singularity.Charts.Tower.TowerData
import Singularity.Charts.Tower.ValueBetween

/-!
# The stable tower

The top statement of the tower part of the proof of Statement C. A tower record over a monomial
chart exists for the data of the equivariant flow letter together with extra letters, an affine
model, finite sets to be made adapted, a radius cap and a floor. Its pushed action fixes every
element that every family multiplies by a parameter and the distinguished family fixes.

## Main definitions

* `Tower.TowerData.IsGroupLawCompatible`: a tower record is compatible with the group laws of the
  families.
* `Tower.ExistsTowerOverChart`: for a pushed-action record there is a bottom chart, then a radius
  ceiling, and then for every admissible radius a tower record with the record's action.
* `Tower.ExistsStableTower`: the tower statement for the data of the equivariant flow letter.

## Main results

* `Tower.TowerData.IsGroupLawCompatible.exists_law_data`: a compatible record gives, for each
  family, the data that `Charts.HasGroupLaw` reads.
* `Tower.fixes_of_heq`: the fixing clause passes along an equality of parameter counts.
* `Tower.inv_of_heq`: the inverse law passes along an equality of parameter counts.
* `Tower.existsStableTower_of`: the assembly of `Tower.ExistsStableTower` from the pushed-action
  record, dense values and the tower over a chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The tower record `X` is compatible with the group laws of the families. For every family `t`
there are `c` with entries in the ring of `C₁`, a Gauss pair `(a', a'')` of radius `1` over `K`, a
monomial chart `C` between `C₁` and `C₂`, embeddings `Q₁`, `Q₂`, `Q₃` of `K` and a monomial `ϖ` of
`C₂` with `|ϖ| ≤ θ`, such that:
* `FF t` moves the inclusion of `K` by `a'` to `Q₁`, then `Q₁` by `a''` to `Q₂`, and the inclusion
  by the group-law tuple `a' + a'' + c a' a''` to `Q₃`;
* `g = (FF t).g` maps the ring of `C₁` into `H(C, a)` and the ring of `C` into `H(C₂, a)`, and
  `g(z_i) / z_i ∈ H(C₂, a)` for the monomial coordinates `z_i` of `C`;
* `|Q₂ f - Q₃ f| < 1` for `f` in the ring of `C₁`, and for each coordinate `ξ_l` of `C₁` with
  normalizer `n_l` the quotient `(Q₂ ξ_l - Q₃ ξ_l) / (ϖ n_l)` lies in `H(C₂, (a', a''))`. -/
def TowerData.IsGroupLawCompatible {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
    {ℓA : Fin nA → HenselianPointAction K 1} (X : TowerData p K a FF ℓA) : Prop :=
  ∀ t, ∃ (c a' a'' : Fin N → HahnSeries ℝ κ) (C : Chart k κ) (Q₁ Q₂ Q₃ : K →ₐ[k] HahnSeries ℝ κ)
    (ϖ : HahnSeries ℝ κ),
    (∀ i, c i ∈ X.C₁.ring) ∧ IsGaussTuple K (Fin.append a' a'') 1 ∧
    IsMonomialChart K C ∧ C.Dominates X.C₁ ∧ X.C₂.Dominates C ∧
    (FF t).Moves true a' K.val Q₁ ∧ (FF t).Moves true a'' Q₁ Q₂ ∧
    (FF t).Moves true (fun i => a' i + a'' i + c i * a' i * a'' i) K.val Q₃ ∧
    (∀ f ∈ X.C₁.ring, (FF t).g f ∈ chartHensel C a) ∧
    (∀ f ∈ C.ring, (FF t).g f ∈ chartHensel X.C₂ a) ∧
    (∀ i, (FF t).g (C.z i) / C.z i ∈ chartHensel X.C₂ a) ∧
    IsMonomial X.C₂ ϖ ∧ absVal ϖ ≤ X.θ ∧
    (∀ f : K, (f : HahnSeries ℝ κ) ∈ X.C₁.ring → absVal (Q₂ f - Q₃ f) < 1) ∧
    ∀ l, (Q₂ (ofAmbient K (X.C₁.coord l)) - Q₃ (ofAmbient K (X.C₁.coord l))) /
      (ϖ * X.C₁.normalizer l) ∈ chartHensel X.C₂ (Fin.append a' a'')

/-- A move that starts at the inclusion of `K`, read through `ofAmbient`, starts at the identity:
`Charts.Moves` reads its start only on `K`. -/
theorem moves_id_of_val {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    {a' : Fin N → HahnSeries ℝ κ} {Q' : HahnSeries ℝ κ → HahnSeries ℝ κ}
    (h : Moves K a g (fun x => K.val (ofAmbient K x)) a' Q') : Moves K a g id a' Q' := by
  obtain ⟨j, hj, hjQ, hja, hQ'⟩ := h
  refine ⟨j, hj, fun f hf => ?_, hja, hQ'⟩
  rw [hjQ f hf]
  show K.val (ofAmbient K f) = f
  rw [ofAmbient_of_mem hf]
  rfl

/-- **The group-law data of a compatible record.** If the tower record `X` is compatible with the
group laws of the families, then for every family `t` there are `c ∈ K^N` with `|c_i| ≤ 1`, a Gauss
pair `(a', a'')` of radius `1` over `K` and three moves of `g = (FF t).g` from the inclusion of `K`,
by `a'`, then by `a''`, and by `a' + a'' + c a' a''`, in the form that `Charts.HasGroupLaw` reads.
The second and the third move differ by less than `1` on the ring of `C₁`. -/
theorem TowerData.IsGroupLawCompatible.exists_law_data {p : ℕ}
    {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
    {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
    {X : TowerData p K a FF ℓA} (hX : X.IsGroupLawCompatible) (t : Fin n) :
    ∃ (c a' a'' : Fin N → HahnSeries ℝ κ) (Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ),
      (∀ i, c i ∈ K) ∧ (∀ i, absVal (c i) ≤ 1) ∧
      IsGaussTuple K (Sum.elim a' a'') (fun _ => 1) ∧
      Moves K a (FF t).g id a' Q₁ ∧ Moves K a (FF t).g Q₁ a'' Q₂ ∧
      Moves K a (FF t).g id (fun i => a' i + a'' i + c i * a' i * a'' i) Q₃ ∧
      ∀ f ∈ X.C₁.ring, absVal (Q₂ f - Q₃ f) < 1 := by
  obtain ⟨c, a', a'', _C, Q₁, Q₂, Q₃, _ϖ, hc, hG, -, -, -, h₁, h₂, h₃, -, -, -, -, -, hlt, -⟩ :=
    hX t
  have hC₁ := X.mono.1
  refine ⟨c, a', a'', fun x => Q₁ (ofAmbient K x), fun x => Q₂ (ofAmbient K x),
    fun x => Q₃ (ofAmbient K x), fun i => hC₁.model.localRing_subset (hc i),
    fun i => hC₁.model.absVal_le_one (hc i), ?_, moves_id_of_val (g := (FF t).g) h₁, h₂,
    moves_id_of_val (g := (FF t).g) h₃, fun f hf => ?_⟩
  · have h' := hG.comp (finSumFinEquiv (m := N) (n := N)).injective
    have he : Fin.append a' a'' ∘ finSumFinEquiv = Sum.elim a' a'' := by
      funext i
      cases i <;> simp only [Function.comp_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
    rw [he] at h'
    exact h'
  · have hfK : f ∈ K := hC₁.model.localRing_subset hf
    show absVal (Q₂ (ofAmbient K f) - Q₃ (ofAmbient K f)) < 1
    rw [ofAmbient_of_mem hfK]
    exact hlt ⟨f, hfK⟩ hf

/-- The tower over a monomial chart. For a pushed-action record `P` of group-law families, letters
`ℓA` of the families, an affine model `A`, a finite `S₁ ⊆ K` and a floor `θ₀ < 1`, there is a
monomial chart `C₁` with monomial denominators over `A` in which `S₁` is adapted, and a ceiling
`ρ₁ > 1`. For every radius `ρA ∈ (1, ρ₁]` whose inverse is a value of `K`, every finite `Dn` with
`|d| ρA < 1` and every finite `S₂`, there is a tower record over `C₁` with the action of `P`, with
`ρA |νA| = 1`, with each `d / νA` and each element of `S₂` adapted in `C₂`, with `θ₀ < θ`, and
compatible with the group laws of the families (`TowerData.IsGroupLawCompatible`). -/
def ExistsTowerOverChart : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K → 0 < Monomialization.corank K → ¬ IsAddCyclic (orderGroup K) →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
  ∀ (P : PushAxioms p K a FF) (nA : ℕ) (ℓA : Fin nA → HenselianPointAction K 1),
    (∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) →
  ∀ (A : Subalgebra k (HahnSeries ℝ κ)), IsAffineModelIn K A →
  ∀ S₁ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₁, x ∈ K ∧ x ≠ 0) →
  ∀ θ₀ : ℝ≥0, θ₀ < 1 →
    ∃ C₁ : Chart k κ, IsMonomialChart K C₁ ∧ HasMonomialDenominators C₁ A ∧
      (∀ x ∈ S₁, IsAdapted C₁ x) ∧
      ∃ ρ₁ : ℝ≥0, 1 < ρ₁ ∧ ∀ ρA : ℝ≥0, 1 < ρA → ρA ≤ ρ₁ → (∃ r ∈ K, ρA * absVal r = 1) →
      ∀ Dn : Finset (HahnSeries ℝ κ), (∀ d ∈ Dn, d ∈ K ∧ d ≠ 0 ∧ absVal d * ρA < 1) →
      ∀ S₂ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₂, x ∈ K ∧ x ≠ 0) →
        ∃ X : TowerData p K a FF ℓA, X.C₁ = C₁ ∧ X.e = P.e ∧ HEq X.Θ P.Θ ∧ HEq X.Θi P.Θi ∧
          X.ρA = ρA ∧ ρA * absVal ((X.νA : K) : HahnSeries ℝ κ) = 1 ∧
          (∀ d ∈ Dn, IsAdapted X.C₂ (d / ((X.νA : K) : HahnSeries ℝ κ))) ∧ θ₀ < X.θ ∧
          (∀ x ∈ S₂, IsAdapted X.C₂ x) ∧ X.IsGroupLawCompatible

/-- The fixing clause passes from one pair of actions to another pair with an equal number of
parameters that agrees with it up to that equality. -/
theorem fixes_of_heq {K : IntermediateField k (HahnSeries ℝ κ)} {e e₁ : ℕ}
    {Θ Θi : HenselianPointAction K e} {Θ₁ Θi₁ : HenselianPointAction K e₁} (he : e = e₁)
    (h : HEq Θ Θ₁) (hi : HEq Θi Θi₁) {f : K}
    (H : ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → Θ₁.act Q s f = Q f ∧ Θi₁.act Q s f = Q f) :
    ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → Θ.act Q s f = Q f ∧ Θi.act Q s f = Q f := by
  subst he
  cases h
  cases hi
  exact H

/-- The inverse law passes from one pair of actions to another pair with an equal number of
parameters that agrees with it up to that equality. -/
theorem inv_of_heq {K : IntermediateField k (HahnSeries ℝ κ)} {e e₁ : ℕ}
    {Θ Θi : HenselianPointAction K e} {Θ₁ Θi₁ : HenselianPointAction K e₁} (he : e = e₁)
    (h : HEq Θ Θ₁) (hi : HEq Θi Θi₁) (H : IsInverseAction Θ₁ Θi₁) : IsInverseAction Θ Θi := by
  subst he
  cases h
  cases hi
  exact H

/-- The stable tower. For a function field `K` with LM, full, of positive corank, with a non-cyclic
order group, a Gauss tuple `a` of radius `1`, group-law families `FF` with additive action data at
`(t₀, j₀)`, an element `ω ∈ K` as in the equivariant flow letter, letters `ℓA` of the families, an
affine model `A`, a finite `S₁ ⊆ K`, a cap `ρ₀ > 1`, a finite `Dn ⊆ K` with `|d| ρ₀ < 1` and a floor
`θ₀ < 1`: there are a monomial chart `C₁` over `A` in which `S₁` is adapted and a radius
`ρA ∈ (1, ρ₀]`, and for every finite `S₂` a tower record over `C₁` of radius `ρA` with
`ρA |νA| = 1`, each `d / νA` and each element of `S₂` adapted in `C₂`, at least one parameter,
`θ₀ < θ` and compatible with the group laws of the families, whose action and inverse are inverse
to each other and fix every `f ∈ K` that every family multiplies by a parameter and `FF t₀`
fixes. -/
def ExistsStableTower : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K → HasLM K →
    IsFull K → 0 < Monomialization.corank K → ¬ IsAddCyclic (orderGroup K) →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
  ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveActionData (FF t₀) j₀) (ω : K),
    (∀ g : Polynomial k, g ≠ 0 → absVal ((Polynomial.aeval ω g : K) : HahnSeries ℝ κ) = 1) →
    (∀ t, (FF t).MulByParameterField ω) → (FF t₀).g ω = ω →
  ∀ (nA : ℕ) (ℓA : Fin nA → HenselianPointAction K 1),
    (∀ i, ∃ t j, IsLetterOfFamily (FF t) j (ℓA i)) →
  ∀ (A : Subalgebra k (HahnSeries ℝ κ)), IsAffineModelIn K A →
  ∀ S₁ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₁, x ∈ K ∧ x ≠ 0) →
  ∀ ρ₀ : ℝ≥0, 1 < ρ₀ → ∀ Dn : Finset (HahnSeries ℝ κ),
    (∀ d ∈ Dn, d ∈ K ∧ d ≠ 0 ∧ absVal d * ρ₀ < 1) →
  ∀ θ₀ : ℝ≥0, θ₀ < 1 →
    ∃ (C₁ : Chart k κ) (ρA : ℝ≥0), IsMonomialChart K C₁ ∧ HasMonomialDenominators C₁ A ∧
      (∀ x ∈ S₁, IsAdapted C₁ x) ∧ 1 < ρA ∧ ρA ≤ ρ₀ ∧
      ∀ S₂ : Finset (HahnSeries ℝ κ), (∀ x ∈ S₂, x ∈ K ∧ x ≠ 0) →
        ∃ X : TowerData p K a FF ℓA, X.C₁ = C₁ ∧ X.ρA = ρA ∧
          ρA * absVal ((X.νA : K) : HahnSeries ℝ κ) = 1 ∧
          (∀ d ∈ Dn, IsAdapted X.C₂ (d / ((X.νA : K) : HahnSeries ℝ κ))) ∧ 1 ≤ X.e ∧
          (∀ x ∈ S₂, IsAdapted X.C₂ x) ∧ θ₀ < X.θ ∧ X.IsGroupLawCompatible ∧
          IsInverseAction X.Θ X.Θi ∧
          ∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f →
            ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → X.Θ.act Q s f = Q f ∧ X.Θi.act Q s f = Q f

/-- The stable tower from the pushed-action record, dense values and the tower over a chart: the
tower over a chart gives `C₁` and a ceiling `ρ₁`, dense values give `ρA ∈ (1, min ρ₀ ρ₁)` with
`1 / ρA` a value of `K`, and the record's inverse law and fixing clause pass to the tower
record. The group-law compatibility passes through. -/
theorem existsStableTower_of (_h35b : Letter.ExistsEquivariantFlowLetter.{u})
    (h1 : ExistsPushAxioms.{u}) (h2 : ExistsValueBetween.{u}) (h8 : ExistsTowerOverChart.{u}) :
    ExistsStableTower.{u} := by
  intro k κ p _ _ _ _ _ _ _ h₀ h₁ K hK hLM hF hc hr N a ha n FF hFF t₀ j₀ hA ω hω hmul hfix
    nA ℓA hℓA A hAm S₁ hS₁ ρ₀ hρ₀ Dn hDn θ₀ hθ₀
  obtain ⟨P, hP⟩ := h1 k κ p h₀ h₁ K hK N a ha n FF hFF t₀ j₀ hA ω hω hmul hfix
  obtain ⟨C₁, hC₁, hden, hS₁a, ρ₁, hρ₁, H⟩ :=
    h8 k κ p h₀ h₁ K hK hLM hF hc hr N a ha n FF hFF P nA ℓA hℓA A hAm S₁ hS₁ θ₀ hθ₀
  have hm : 1 < min ρ₀ ρ₁ := lt_min hρ₀ hρ₁
  have hm0 : 0 < min ρ₀ ρ₁ := zero_lt_one.trans hm
  obtain ⟨r, hrK, hlo, hhi⟩ :=
    h2 k κ p h₀ K hK hr (min ρ₀ ρ₁)⁻¹ 1 ((inv_lt_one₀ hm0).2 hm) le_rfl
  have hr0 : 0 < absVal r := lt_of_le_of_lt (by positivity) hlo
  have hlt : (absVal r)⁻¹ < min ρ₀ ρ₁ := inv_lt_of_inv_lt₀ hm0 hlo
  have h0 : (absVal r)⁻¹ ≤ ρ₀ := hlt.le.trans (min_le_left _ _)
  refine ⟨C₁, (absVal r)⁻¹, hC₁, hden, hS₁a, (one_lt_inv₀ hr0).2 hhi, h0, fun S₂ hS₂ => ?_⟩
  obtain ⟨X, hX₁, he, hΘ, hΘi, hρA, hν, hDnX, hθ, hS₂X, hG⟩ :=
    H _ ((one_lt_inv₀ hr0).2 hhi) (hlt.le.trans (min_le_right _ _))
      ⟨r, hrK, inv_mul_cancel₀ hr0.ne'⟩ Dn
      (fun d hd => ⟨(hDn d hd).1, (hDn d hd).2.1,
        (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_lt (hDn d hd).2.2⟩) S₂ hS₂
  refine ⟨X, hX₁, hρA, hν, hDnX, he ▸ P.e_pos, hS₂X, hθ, hG, inv_of_heq he hΘ hΘi P.inv,
    fun f hf hf₀ => ?_⟩
  exact fixes_of_heq he hΘ hΘi (hP f hf hf₀)

end Singularity.Charts.Tower
