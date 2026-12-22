import Singularity.Charts.Proof.DescentTorusDisc
import Singularity.Charts.Proof.DescentGaussQb
import Singularity.Charts.Proof.DescentNormTransfer
import Singularity.Charts.Proof.PatchCompose
import Singularity.Charts.Proof.BallStable

/-!
# Family moves keep unit balls of the later chart

These lemmas prepare the proof that the level move `mφ t b` of the tower keeps two descent
points in the same unit ball of `R₁`.

* `Charts.Descent.PushView.symm_QK_eq_extendToHensel`: the backward pull for an inverse flow.
* `Charts.Descent.LaterGauss.absVal_extendToHensel_append_sub_lt`: near points stay near.
* `Charts.Descent.LaterGauss.isNear_of_isStableAt`: points read through a stable flow are near.
* `Charts.Descent.LaterGauss.liesOver_mφ_of_isStableAt`: and lie over the moved descent point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Descent

open Monomialization Tower Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA} {P : PushView R} {G : LaterGauss P}

local notation "Ω" => HahnSeries ℝ κ

/-- **The backward pull identity.** If `g` is isometric and agrees with the isometric `g₁ t` on
`P.field(a, c)`, then `g⁻¹ ∘ QK` is `ext Q₂` after `flow false`: both flows agree on the Hensel
closure of the unit ball of `P.field(a, c)`, which holds the values of `ext Q₂`. -/
theorem PushView.symm_QK_eq_extendToHensel {Q₂ : ChartPt R.C₂ a}
    (hQ₂e : ∃ π' : chartHenselSubring R.C₂ a →+* Ω, IsLocalContraction π' ∧
      ∀ f, π' (inclHens R.C₂ a f) = Q₂ f)
    (hQ₂ : P.IsPushPt Q₂) {t : Fin n}
    (hQ₂b : ∀ (f : chartSub K R.C₁) (f' : chartHenselSubring R.C₂ a),
      (f' : Ω) = (FF t).flow false ((f : K) : Ω) →
        (P.g₁ t).symm (P.QK (f : K)) = extendToHensel Q₂ f')
    {g : Ω ≃+* Ω} (hg : IsIsometric g) (hg₁ : IsIsometric (P.g₁ t))
    (hgJ : ∀ f ∈ adjoinTuple P.field (Fin.append a P.c), g f = P.g₁ t f)
    (f : chartSub K R.C₁) (f' : chartHenselSubring R.C₂ a)
    (hf' : (f' : Ω) = (FF t).flow false ((f : K) : Ω)) :
    g.symm (P.QK (f : K)) = extendToHensel Q₂ f' := by
  obtain ⟨hQe, hQi⟩ := extendToHensel_spec hQ₂e
  let D : Subring Ω :=
    (adjoinTuple P.field (Fin.append a P.c)).toSubring ⊓ (absVal (κ := κ)).integer
  have hs : IsLocalContraction (hensClosure D).subtype :=
    .of_isometric (hensClosure_le_integer inf_le_right) fun _ => rfl
  have heq := ringHom_ext_hensClosure (hs.isometric_comp hg) (hs.isometric_comp hg₁)
    fun x hx => hgJ x (Subring.mem_inf.1 hx).1
  have hD : ∀ y, extendToHensel Q₂ y ∈ adjoinTuple P.field (Fin.append a P.c) →
      extendToHensel Q₂ y ∈ hensClosure D := fun y hy =>
    le_hensClosure D (Subring.mem_inf.2 ⟨hy, hQe.1 y⟩)
  have hle : Subring.closure ((R.C₂.ring : Set Ω) ∪ Set.range a) ≤
      ((hensClosure D).comap (extendToHensel Q₂)).map (chartHenselSubring R.C₂ a).subtype := by
    refine Subring.closure_le.2 ?_
    rintro x (hx | ⟨j, rfl⟩)
    · let c : chartSub K R.C₂ := ⟨⟨x, R.mono.2.1.model.localRing_subset hx⟩, hx⟩
      refine Subring.mem_map.2
        ⟨inclHens R.C₂ a (chartPtIncl K R.C₂ a c), Subring.mem_comap.2 (hD _ ?_), rfl⟩
      rw [hQi, hQ₂.1 c]
      exact le_adjoinTuple _ _ (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · refine Subring.mem_map.2
        ⟨inclHens R.C₂ a (aPt R.C₂ a j), Subring.mem_comap.2 (hD _ ?_), rfl⟩
      rw [hQi, hQ₂.2.1 j (aPt R.C₂ a j) rfl, ← Fin.append_left a P.c j]
      exact mem_adjoinTuple _ _ _
  have hx := map_hensClosure_mem hQe (isHenselClosed_hensClosure D) (fun x hx => by
    obtain ⟨y, hy, hyx⟩ := Subring.mem_map.1 (hle hx)
    obtain rfl : y = ⟨x, le_hensClosure _ hx⟩ := Subtype.ext hyx
    exact hy) f'
  rw [RingEquiv.symm_apply_eq, (RingEquiv.symm_apply_eq _).1 (hQ₂b f f' hf')]
  exact (RingHom.congr_fun heq ⟨_, hx⟩).symm

namespace LaterGauss

/-- The ring of the product chart of `R₁` at `a` lies in `H(R₁, (a, c))`. -/
private theorem mem_chartHenselSubring_append (f : (productChart G.R₁ a).ring) :
    (f : Ω) ∈ chartHenselSubring G.R₁ (Fin.append a P.c) :=
  hensClosure_mono (Subring.closure_mono (Set.union_subset_union_right _
    (Set.range_subset_iff.2 fun i => ⟨Fin.castAdd _ i, Fin.append_left a P.c i⟩ :
      Set.range a ⊆ Set.range (Fin.append a P.c))))
    (productChart_ring_le_chartHenselSubring le_rfl f.2)

/-- The chosen extension of a point near the inclusion moves each element of `H(R₁, (a, c))` by
less than `1`. -/
theorem absVal_extendToHensel_append_sub_lt (hP : P.IsDescentPush) (hG : G.IsLater)
    {σ : ChartPt G.R₁ (Fin.append a P.c)} (hσ : ∀ x, absVal (σ x - (x : Ω)) < 1)
    (hσe : ∃ σ' : chartHenselSubring G.R₁ (Fin.append a P.c) →+* Ω, IsLocalContraction σ' ∧
      ∀ f, σ' (inclHens G.R₁ (Fin.append a P.c) f) = σ f) (f : chartHenselSubring G.R₁ _) :
    absVal (extendToHensel σ f - (f : Ω)) < 1 := by
  have hac : ∀ i, absVal (Fin.append a P.c i) ≤ 1 := fun i =>
    ((isGaussTuple_Qb hP hG).absVal_eq i).le
  have hC := hG.chart.toIsRegularLocalChart
  have h := absVal_extendToHensel_sub_lt_one hC hac
    (π := (productChart G.R₁ (Fin.append a P.c)).ring.val)
    ⟨_, hC.isLocalContraction_subtype hac, fun _ => rfl⟩ hσe hσ f
  rwa [extendToHensel_val hC] at h

/-- **The moved pair is near.** If `ρ` and `ρ'` read `j₁` and a local contraction `φ` near `j₁`
through an isometric `g` stable at `R₁` at `(a, c)`, they are near. At `z i` write
`g (z i) = z i w` with `w = g (z i) / z i` in `H(R₁, (a, c))`. -/
theorem isNear_of_isStableAt (hG : G.IsLater) {g : Ω ≃+* Ω} (hg : IsIsometric g)
    (hgs : IsStableAt G.R₁ (Fin.append a P.c) g) {j₁ : Ω ≃ₐ[k] Ω}
    (hj₁ : IsIsometric j₁.toRingEquiv)
    {φ : chartHenselSubring G.R₁ (Fin.append a P.c) →+* Ω} (hφ : IsLocalContraction φ)
    (hφn : ∀ h, absVal (φ h - j₁ (h : Ω)) < 1)
    (hφz : ∀ i (h : chartHenselSubring G.R₁ (Fin.append a P.c)), (h : Ω) = G.R₁.z i →
      absVal (φ h - j₁ (h : Ω)) < absVal (G.R₁.z i))
    {ρ ρ' : ChartPt G.R₁ a}
    (hρ : ∀ (f : (productChart G.R₁ a).ring) (h : chartHenselSubring G.R₁ (Fin.append a P.c)),
      (h : Ω) = g f → ρ f = j₁ (h : Ω) ∧ ρ' f = φ h) :
    G.IsNear ρ ρ' := by
  have hj : ∀ x, absVal (j₁ x) = absVal x := hj₁
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · obtain ⟨h1, h2⟩ := hρ f ⟨_, hgs.map_mem_chartHensel (mem_chartHenselSubring_append f)⟩ rfl
    rw [h1, h2]
    exact hφn _
  have hz0 := hG.chart.toIsRegularLocalChart.z_ne_zero i
  let zH : chartHenselSubring G.R₁ (Fin.append a P.c) :=
    ⟨_, ring_le_chartHenselSubring G.R₁ _ (hG.chart.toIsRegularLocalChart.z_mem i)⟩
  let wH : chartHenselSubring G.R₁ (Fin.append a P.c) := ⟨_, hgs.2 i⟩
  have hgf : ((zH * wH : chartHenselSubring G.R₁ (Fin.append a P.c)) : Ω) = g f :=
    (mul_div_cancel₀ _ hz0).trans (congrArg g hf.symm)
  obtain ⟨h1, h2⟩ := hρ f (zH * wH) hgf
  have hρf : absVal (ρ f) = absVal (G.R₁.z i) := by rw [h1, hj, hgf, hg, hf]
  have hd : ρ' f - ρ f = (φ zH - j₁ zH) * φ wH + j₁ zH * (φ wH - j₁ wH) := by
    rw [h1, h2]
    simp only [map_mul, MulMemClass.coe_mul]
    ring
  rw [hρf, hd]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hφ.1 wH)).trans_lt (hφz i zH rfl)
  · rw [map_mul, hj]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz0)) (hφn wH)

/-- **Lying over the moved descent point.** If `g` is stable at `R₁` at `(a, c)` and fixes `a`
and `(u, b)`, then the point `ρ` that reads `φ` through `g` lies over `(mφ t b D.1, D.2)`. -/
theorem liesOver_mφ_of_isStableAt {g : Ω ≃+* Ω} (hgs : IsStableAt G.R₁ (Fin.append a P.c) g)
    (hga : ∀ i, g (a i) = a i) (hgu : ∀ i, g (G.ub i) = G.ub i)
    {φ : chartHenselSubring G.R₁ (Fin.append a P.c) →+* Ω} {π : ChartPt G.R₁ a} {D : G.DPt}
    (hπ : G.LiesOver π D)
    (hφπ : ∀ (f : (productChart G.R₁ a).ring) (h : chartHenselSubring G.R₁ (Fin.append a P.c)),
      (h : Ω) = f → φ h = π f)
    (hD : D.1 ∈ R.Lev 1) (t : Fin n) (b : Bool)
    (hC₁ : ∀ (y : adjoinTuple K G.ub) (f₀ : (productChart R.C₁ a).ring)
      (h : chartHenselSubring G.R₁ (Fin.append a P.c)), (y : Ω) ∈ R.C₁.ring → (y : Ω) = f₀ →
        (h : Ω) = g (G.Qb y) → R.mφ t b D.1 f₀ = φ h)
    {ρ : ChartPt G.R₁ a}
    (hρ : ∀ (f : (productChart G.R₁ a).ring) (h : chartHenselSubring G.R₁ (Fin.append a P.c)),
      (h : Ω) = g f → ρ f = φ h) :
    G.LiesOver ρ (R.mφ t b D.1, D.2) := by
  refine ⟨⟨fun y f₀ f₁ hy h₀ h₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => ?_⟩
  · have hm := hgs.map_mem_chartHensel (mem_chartHenselSubring_append f₁)
    rw [hρ f₁ ⟨_, hm⟩ rfl]
    exact hC₁ y f₀ ⟨_, hm⟩ hy h₀ (congrArg g h₁)
  · obtain rfl : f₀ = aPt R.C₁ a i := Subtype.ext h₀
    have hm := mem_chartHenselSubring_append f₁
    rw [hρ f₁ ⟨_, hm⟩ ((congrArg g h₁).trans ((hga i).trans h₁.symm)).symm,
      hφπ f₁ ⟨_, hm⟩ rfl]
    exact ((R.coord_eq D.1 hD i).2.2 t b).trans (hπ.1.2 i (aPt R.C₁ a i) f₁ rfl h₁)
  · have hm := mem_chartHenselSubring_append f
    rw [hρ f ⟨_, hm⟩ ((congrArg g hf).trans ((hgu i).trans hf.symm)).symm, hφπ f ⟨_, hm⟩ rfl]
    exact hπ.2 i f hf

end LaterGauss

end Singularity.Charts.Descent
