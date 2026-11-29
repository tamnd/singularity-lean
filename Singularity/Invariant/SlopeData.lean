/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.OneRise
import Mathlib.Algebra.CharP.Lemmas

/-!
# Slope data and a second rise

This file proves parts of Volume 9, Section 3.42 of the handbook (research note 112 and its
referee check, note 112a). The target of that section is Conjecture 3.34.12: along each branch of
Rule 61.9', the residual slope `ω` goes up at most once. Research note 113, checked in note 113a,
gives a germ for `p = 3` with two rises on one branch, so the conjecture is false. This file does not
state it. The results hold at rational points only.

## The model

A coefficient `a_i` of `f` in the coordinate `z` is replaced by the set of its exponents, so the
data of a coordinate is a finite set of points `(i, α)` (`Pt`). The slope of a point for a weight
`w` is `w(α) / i` (`slope`), the slope of a support is the least slope of a point (`phi`), and
`δ(w)` is the supremum over the coordinates (`delta`). A coordinate is prepared if it gives the
supremum (`IsPrepared`). The slope data `(δ, μ, E)` of a point are a `Data`, with
`ω = δ - ∑_(k ∈ E) μ_k`. Power series are replaced by polynomials.

## Main results

* Lemma 3.42.1: `iff_one_le_delta` (the multiplicity is `2p` if and only if `δ ≥ 1`) and
  `orderGe_strictPoly_iff` (no cancellation between the terms `b_i c^(2p-i)`).
* Lemma 3.42.2: `cone` (if the affine piece of a form `Φ` of degree `d` has order at least `d`,
  then it is a form of degree `d` and `Φ` is a cone over it).
* Lemma 3.42.3: `isPrepared_divisorial` and `dataOf_divisorial` (the chart of `x_k` maps the
  supports by `(i, β) ↦ (i, β + i e_k)`, it keeps the prepared coordinate, and it gives
  `δ' = δ - 1`, `μ'_k = μ_k - 1`), `Data.ω_divStep_of_notMem` (`ω' = ω - μ_k` at a free `k`, the
  correction of the referee to Lemma 112.3), `Data.ω_divStep_of_mem` (`ω' = ω` at `k ∈ E`) and
  `Data.ω_divStep_le` (a divisorial step does not raise `ω`). For the case `ν ≠ 0`:
  `sub_pow_two_mul` and `not_isPrepared_of_mem`.
* Theorem 3.42.4 (1), the point case: `not_orderGe_of_point_step`, with `eq_pow_of_cone`.
* Theorem 3.42.4 (2) and (3): `IsBranch.δ_eq_one`, `IsBranch.ω_eq_zero` and
  `IsBranch.not_isRise_of_δ_eq_one`, on a branch model `IsBranch` whose fields are the cited
  results.
* Lemma 3.42.5: `IsBranch.not_isRise_of_floor`.
* Corollary 3.42.7: `IsBranch.not_isRise_of_le` and `IsBranch.not_isRise_of_two`.
* Corollary 3.42.8: `IsBranch.shape_of_two_rises` and `IsBranch.shape_of_two_rises_two`.

## Not proved

Proposition 3.42.6 (1) (`θ > 0`) is not proved, and it is a hypothesis where it is used. The curve
case of Theorem 3.42.4 (1) is not proved; in `IsBranch` the statement of Theorem 3.42.4 (1) is a
field. Proposition 3.42.6 (2) is `Singularity.OneRise.le_two_mul_sub_two_of_rise`, and it is not
proved again. Example 3.42.9 and Proposition 3.42.11 are not formalized.
-/

open MvPolynomial

namespace Singularity.SlopeData

/-! ### Slopes of a finite support -/

section Slopes

variable {σ : Type*}

/-- A point `(i, α)` of a support: the monomial `x^α` of the coefficient `a_i` of
`f = z^(2p) + a_1 z^(2p-1) + ... + a_(2p)`. Its normalized exponent is `u = α / i`. -/
abbrev Pt (σ : Type*) := ℕ × (σ →₀ ℕ)

/-- The weight `w(α) = ∑_l w_l α_l` of an exponent. -/
noncomputable def wt (w : σ → ℝ) (α : σ →₀ ℕ) : ℝ :=
  α.sum fun l n => w l * n

theorem wt_add (w : σ → ℝ) (α β : σ →₀ ℕ) : wt w (α + β) = wt w α + wt w β := by
  unfold wt
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

theorem wt_single (w : σ → ℝ) (l : σ) (n : ℕ) : wt w (Finsupp.single l n) = w l * n := by
  unfold wt
  exact Finsupp.sum_single_index (by simp)

theorem wt_one (α : σ →₀ ℕ) : wt 1 α = α.degree := by
  unfold wt Finsupp.sum
  rw [Finsupp.degree_apply]
  push_cast
  simp

theorem wt_single_one [DecidableEq σ] (k : σ) (α : σ →₀ ℕ) : wt (Pi.single k 1) α = α k := by
  unfold wt Finsupp.sum
  by_cases hk : k ∈ α.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl
      simp [hl]
    · intro h
      exact absurd hk h
  · rw [Finsupp.notMem_support_iff.mp hk, Nat.cast_zero]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' : l ≠ k := fun h => hk (h ▸ hl)
    simp [hl']

/-- The slope `w(α) / i` of a point `(i, α)` for the weight `w`. -/
noncomputable def slope (w : σ → ℝ) (u : Pt σ) : ℝ :=
  wt w u.2 / u.1

/-- The number `φ(w) = min_{(i, α) ∈ S} w(α) / i` of a finite support `S`. For the support of `f`
in a coordinate `c` this is `φ_c(w)` of Section 3.38 of the handbook. For the empty support the
value is `0`. It is not used. -/
noncomputable def phi (S : Finset (Pt σ)) (w : σ → ℝ) : ℝ :=
  if h : S.Nonempty then S.inf' h (slope w) else 0

theorem phi_le {S : Finset (Pt σ)} {u : Pt σ} (hu : u ∈ S) (w : σ → ℝ) :
    phi S w ≤ slope w u := by
  rw [phi, dite_eq_left ⟨u, hu⟩]
  exact Finset.inf'_le _ hu

theorem le_phi_iff {S : Finset (Pt σ)} (hS : S.Nonempty) (w : σ → ℝ) (c : ℝ) :
    c ≤ phi S w ↔ ∀ u ∈ S, c ≤ slope w u := by
  rw [phi, dite_eq_left hS]
  exact Finset.le_inf'_iff hS _

theorem exists_slope_eq_phi {S : Finset (Pt σ)} (hS : S.Nonempty) (w : σ → ℝ) :
    ∃ u ∈ S, slope w u = phi S w := by
  rw [phi, dite_eq_left hS]
  obtain ⟨u, hu, h⟩ := Finset.exists_mem_eq_inf' hS (slope w)
  exact ⟨u, hu, h.symm⟩

/-- Two supports with the same slopes up to a constant `t` have the same `φ` up to `t`. -/
theorem phi_image_of_slope [DecidableEq σ] {S : Finset (Pt σ)} (hS : S.Nonempty) {g : Pt σ → Pt σ}
    {w : σ → ℝ} {t : ℝ} (hg : ∀ u ∈ S, slope w (g u) = slope w u + t) :
    phi (S.image g) w = phi S w + t := by
  apply le_antisymm
  · obtain ⟨u, hu, h⟩ := exists_slope_eq_phi hS w
    rw [← h, ← hg u hu]
    exact phi_le (Finset.mem_image_of_mem g hu) w
  · rw [le_phi_iff (hS.image g)]
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    rw [hg u hu]
    linarith [phi_le hu w]

end Slopes

/-! ### The divisorial chart on exponents -/

section Divisorial

variable {σ : Type*} [DecidableEq σ]

/-- The exponent map of the divisorial chart `z = x_k z'` of the handbook. In this chart
`a_i = x_k^i a_i'`, so the point `(i, β)` of the support of `f'` gives the point
`(i, β + i e_k)` of the support of `f`. -/
noncomputable def divLift (k : σ) (u : Pt σ) : Pt σ :=
  (u.1, u.2 + Finsupp.single k u.1)

/-- The inverse map `(i, α) ↦ (i, α - i e_k)`, that is `a_i' = a_i / x_k^i`. -/
noncomputable def divDown (k : σ) (u : Pt σ) : Pt σ :=
  (u.1, u.2 - Finsupp.single k u.1)

omit [DecidableEq σ] in
theorem slope_divLift (w : σ → ℝ) (k : σ) {u : Pt σ} (hu : u.1 ≠ 0) :
    slope w (divLift k u) = slope w u + w k := by
  have hu' : (u.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu
  simp only [slope, divLift, wt_add, wt_single]
  field_simp

/-- The slopes of the divisorial chart (the computation in the proof of Lemma 3.42.3 of the
handbook): `φ_c(w) = φ_(z' + h')(w) + w_k` when `a_i^(c) = x_k^i a_i'^(h')`. -/
theorem phi_image_divLift {S : Finset (Pt σ)} (hS : S.Nonempty) (hpos : ∀ u ∈ S, u.1 ≠ 0)
    (w : σ → ℝ) (k : σ) : phi (S.image (divLift k)) w = phi S w + w k :=
  phi_image_of_slope hS fun u hu => slope_divLift w k (hpos u hu)

/-- The first step of the proof of Lemma 3.42.3 of the handbook: if `μ_k ≥ 1`, then `x_k^i`
divides `a_i` for each `i`. On the support this says `α_k ≥ i` for each point `(i, α)`, and so
the support is the image under `divLift k` of the support `S.image (divDown k)` of the
coefficients `a_i' = a_i / x_k^i`. -/
theorem image_divDown_divLift {S : Finset (Pt σ)} (hpos : ∀ u ∈ S, 0 < u.1) {k : σ}
    (hμ : 1 ≤ phi S (Pi.single k 1)) : (S.image (divDown k)).image (divLift k) = S := by
  have hS : ∀ u ∈ S, u.1 ≤ u.2 k := by
    intro u hu
    have h := (phi_le hu (Pi.single k 1)).trans' hμ
    rw [slope, wt_single_one, le_div_iff₀ (by exact_mod_cast hpos u hu), one_mul] at h
    exact_mod_cast h
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := S)]
  refine Finset.image_congr fun u hu => ?_
  have hle : Finsupp.single k u.1 ≤ u.2 := by
    intro l
    by_cases hl : l = k
    · subst hl
      simpa using hS u hu
    · simp [Ne.symm hl]
  simp only [Function.comp, divLift, divDown, id]
  rw [tsub_add_cancel_of_le hle]

end Divisorial

/-! ### Coordinates and the slopes of a point -/

section Coordinates

variable {σ : Type*} {Γ : Type*}

/-- The slope `δ(w) = sup_c φ_c(w)` of a point, where `c` runs over the coordinates `Γ` at the
point and `supp c` is the support of `f` in the coordinate `c`. So `δ = δ(1)` and
`μ_k = δ(e_k)`. -/
noncomputable def delta (supp : Γ → Finset (Pt σ)) (w : σ → ℝ) : ℝ :=
  ⨆ c, phi (supp c) w

/-- The coordinate `z` is prepared for each weight in `W`: it reaches the supremum `δ(w)`. For the
seven weights of Section 3.38 of the handbook this is a simultaneously prepared coordinate. -/
def IsPrepared (supp : Γ → Finset (Pt σ)) (W : Set (σ → ℝ)) (z : Γ) : Prop :=
  ∀ w ∈ W, ∀ c, phi (supp c) w ≤ phi (supp z) w

theorem delta_eq_of_isPrepared {supp : Γ → Finset (Pt σ)} {W : Set (σ → ℝ)} {z : Γ}
    (h : IsPrepared supp W z) {w : σ → ℝ} (hw : w ∈ W) : delta supp w = phi (supp z) w := by
  have : Nonempty Γ := ⟨z⟩
  exact le_antisymm (ciSup_le (h w hw)) (le_ciSup ⟨_, Set.forall_mem_range.2 (h w hw)⟩ z)

/-- The residual slope `ω = δ - ∑_(k ∈ E) μ_k` of a point with the boundary `E`. -/
noncomputable def omega [DecidableEq σ] (supp : Γ → Finset (Pt σ)) (E : Finset σ) : ℝ :=
  delta supp 1 - ∑ l ∈ E, delta supp (Pi.single l 1)

end Coordinates

/-! ### Lemma 3.42.3: the divisorial step -/

section DivisorialStep

variable {σ : Type*} [DecidableEq σ] {Γ Γ' : Type*}

/-- Lemma 3.42.3 (1) of the handbook, the slopes. Let `Γ` be the coordinates at `ξ`, with the
supports `supp c`, and let `Γ'` be the coordinates at the origin of the chart `z = x_k z'`, with
the supports `supp' c'`. Each coordinate `z' + h'` at the new point comes from the coordinate
`ι (z' + h') = z + x_k h'` at `ξ`, and then `a_i^(z + x_k h') = x_k^i a_i'^(h')`, which is the
hypothesis `hsupp`. Let `z` be prepared for the weights `W`, and let `ι z' = z`. Then `z'` is
prepared for `W`, and `δ'(w) = δ(w) - w_k` for each `w ∈ W`. The hypotheses `hne` and `hpos`
say that the supports are not empty and have `i ≥ 1`. -/
theorem isPrepared_divisorial {supp : Γ → Finset (Pt σ)} {supp' : Γ' → Finset (Pt σ)}
    {W : Set (σ → ℝ)} (ι : Γ' → Γ) (k : σ)
    (hsupp : ∀ c', supp (ι c') = (supp' c').image (divLift k))
    (hne : ∀ c', (supp' c').Nonempty) (hpos : ∀ c', ∀ u ∈ supp' c', u.1 ≠ 0)
    {z : Γ} {z' : Γ'} (hz : ι z' = z) (hprep : IsPrepared supp W z) :
    IsPrepared supp' W z' ∧ ∀ w ∈ W, delta supp' w = delta supp w - w k := by
  have key : ∀ c' w, phi (supp' c') w = phi (supp (ι c')) w - w k := fun c' w => by
    rw [hsupp, phi_image_divLift (hne c') (hpos c')]
    ring
  have hprep' : IsPrepared supp' W z' := by
    intro w hw c'
    rw [key, key, hz]
    exact sub_le_sub_right (hprep w hw (ι c')) _
  refine ⟨hprep', fun w hw => ?_⟩
  rw [delta_eq_of_isPrepared hprep' hw, delta_eq_of_isPrepared hprep hw, key, hz]

/-- The slope data `(δ, μ, E)` of a point. The residual slope is `ω = δ - ∑_(k ∈ E) μ_k`
(`Data.ω`). -/
structure Data (σ : Type*) where
  /-- The slope `δ = δ(1, 1, 1)`. -/
  δ : ℝ
  /-- The slopes `μ_k = δ(e_k)`. -/
  μ : σ → ℝ
  /-- The boundary. -/
  E : Finset σ

/-- The residual slope `ω = δ - ∑_(k ∈ E) μ_k`. -/
noncomputable def Data.ω (D : Data σ) : ℝ :=
  D.δ - ∑ l ∈ D.E, D.μ l

/-- The slope data after the divisorial step at the index `k`, as Lemma 3.42.3 of the handbook
gives them: `δ' = δ - 1`, `μ'_k = μ_k - 1`, `μ'_l = μ_l` for `l ≠ k`, and `E' = E ∪ {k}`. -/
def Data.divStep (D : Data σ) (k : σ) : Data σ :=
  ⟨D.δ - 1, Function.update D.μ k (D.μ k - 1), insert k D.E⟩

/-- The slope data of a point, from the supports in its coordinates and its boundary. -/
noncomputable def dataOf (supp : Γ → Finset (Pt σ)) (E : Finset σ) : Data σ :=
  ⟨delta supp 1, fun l => delta supp (Pi.single l 1), E⟩

theorem omega_dataOf (supp : Γ → Finset (Pt σ)) (E : Finset σ) :
    (dataOf supp E).ω = omega supp E :=
  rfl

/-- Lemma 3.42.3 (3) of the handbook, as corrected by the referee check 112a: `ω' = ω` if
`k ∈ E`, and `ω' = ω - μ_k` if `k ∉ E`. -/
theorem Data.ω_divStep (D : Data σ) (k : σ) :
    (D.divStep k).ω = if k ∈ D.E then D.ω else D.ω - D.μ k := by
  simp only [Data.ω, Data.divStep]
  split_ifs with hk
  · rw [Finset.insert_eq_of_mem hk, Finset.sum_update_of_mem hk,
      ← Finset.add_sum_erase _ _ hk, Finset.sdiff_singleton_eq_erase]
    ring
  · rw [Finset.sum_insert hk, Function.update_self, Finset.sum_update_of_notMem hk]
    ring

/-- At a free index the divisorial step lowers `ω` by `μ_k`. -/
theorem Data.ω_divStep_of_notMem (D : Data σ) {k : σ} (hk : k ∉ D.E) :
    (D.divStep k).ω = D.ω - D.μ k := by
  rw [D.ω_divStep, ite_eq_right hk]

/-- At an index of the boundary the divisorial step keeps `ω`. -/
theorem Data.ω_divStep_of_mem (D : Data σ) {k : σ} (hk : k ∈ D.E) :
    (D.divStep k).ω = D.ω := by
  rw [D.ω_divStep, ite_eq_left hk]

/-- Lemma 3.42.3 of the handbook: a divisorial step never raises `ω`. The hypothesis is
`μ_k ≥ 0`, which holds since the rule takes the step only when `μ_k ≥ 1`. -/
theorem Data.ω_divStep_le (D : Data σ) {k : σ} (hk : 0 ≤ D.μ k) : (D.divStep k).ω ≤ D.ω := by
  rw [D.ω_divStep]
  split_ifs
  · exact le_rfl
  · linarith

theorem Data.divStep_δ (D : Data σ) (k : σ) : (D.divStep k).δ = D.δ - 1 :=
  rfl

theorem Data.divStep_μ_self (D : Data σ) (k : σ) : (D.divStep k).μ k = D.μ k - 1 := by
  simp [Data.divStep]

theorem Data.divStep_μ_of_ne (D : Data σ) {k l : σ} (h : l ≠ k) : (D.divStep k).μ l = D.μ l := by
  simp [Data.divStep, h]

/-- Lemma 3.42.3 of the handbook, the divisorial step. Let `z` be prepared for the weight
`(1, 1, 1)` and for the weights `e_l`. Under the hypotheses of `isPrepared_divisorial`, the slope
data of the origin of the chart `z = x_k z'`, with the boundary `E ∪ {k}`, are the data of
`Data.divStep`: `δ' = δ - 1`, `μ'_k = μ_k - 1`, `μ'_l = μ_l` for `l ≠ k`. So `ω' = ω` if
`k ∈ E` and `ω' = ω - μ_k` if `k ∉ E` (`Data.ω_divStep`). The coordinate `z'` is prepared for the
same weights. -/
theorem dataOf_divisorial {supp : Γ → Finset (Pt σ)} {supp' : Γ' → Finset (Pt σ)}
    (ι : Γ' → Γ) (k : σ) (hsupp : ∀ c', supp (ι c') = (supp' c').image (divLift k))
    (hne : ∀ c', (supp' c').Nonempty) (hpos : ∀ c', ∀ u ∈ supp' c', u.1 ≠ 0)
    {z : Γ} {z' : Γ'} (hz : ι z' = z)
    (hprep : IsPrepared supp (insert 1 (Set.range fun l => Pi.single l 1)) z) (E : Finset σ) :
    IsPrepared supp' (insert 1 (Set.range fun l => Pi.single l 1)) z' ∧
      dataOf supp' (insert k E) = (dataOf supp E).divStep k := by
  obtain ⟨hp', hd⟩ := isPrepared_divisorial ι k hsupp hne hpos hz hprep
  refine ⟨hp', ?_⟩
  simp only [dataOf, Data.divStep, Data.mk.injEq, and_true]
  refine ⟨by rw [hd 1 (Set.mem_insert _ _)]; simp, ?_⟩
  funext l
  rw [hd _ (Set.mem_insert_of_mem _ ⟨l, rfl⟩)]
  by_cases hl : l = k
  · subst hl
    simp
  · simp [hl]

end DivisorialStep

/-! ### Lemma 3.42.1: the multiplicity read from `δ` -/

section Multiplicity

variable {σ : Type*}

/-- One coordinate in Lemma 3.42.1 of the handbook, on the support. For a support with `i ≥ 1`
at each point, `φ_c(1, 1, 1) ≥ 1` if and only if `|α| ≥ i` for each point `(i, α)`, that is
`ord b_i ≥ i` for all `i`. -/
theorem one_le_phi_one_iff {S : Finset (Pt σ)} (hS : S.Nonempty) (hpos : ∀ u ∈ S, 0 < u.1) :
    1 ≤ phi S 1 ↔ ∀ u ∈ S, u.1 ≤ u.2.degree := by
  rw [le_phi_iff hS]
  refine forall₂_congr fun u hu => ?_
  rw [slope, wt_one, le_div_iff₀ (by exact_mod_cast hpos u hu), one_mul]
  exact_mod_cast Iff.rfl

/-- The gap in the proof of Lemma 3.42.1 of the handbook. If `1 ≤ i ≤ N` at each point and
`φ(1, 1, 1) < 1`, then `φ(1, 1, 1) ≤ 1 - 1/N`. (The handbook uses the finer bound with
`lcm(1, ..., 2p)`; the bound with `N = 2p` is enough for the lemma.) -/
theorem phi_one_le_of_lt_one {S : Finset (Pt σ)} (hS : S.Nonempty) {N : ℕ}
    (hN : ∀ u ∈ S, 0 < u.1 ∧ u.1 ≤ N) (h : phi S 1 < 1) : phi S 1 ≤ 1 - 1 / N := by
  obtain ⟨u, hu, hEq⟩ := exists_slope_eq_phi hS 1
  obtain ⟨h0, hN'⟩ := hN u hu
  have hi : (0 : ℝ) < u.1 := by exact_mod_cast h0
  rw [← hEq] at h ⊢
  rw [slope, wt_one, div_lt_one hi] at h
  have hlt : u.2.degree + 1 ≤ u.1 := by exact_mod_cast h
  have hlt' : (u.2.degree : ℝ) ≤ u.1 - 1 := by
    have : ((u.2.degree + 1 : ℕ) : ℝ) ≤ u.1 := by exact_mod_cast hlt
    push_cast at this
    linarith
  have hNi : (u.1 : ℝ) ≤ N := by exact_mod_cast hN'
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hi hNi
  rw [slope, wt_one, div_le_iff₀ hi]
  have : 1 / (N : ℝ) * u.1 ≥ 1 / N * 1 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast h0
  have h1N : 1 / (N : ℝ) * u.1 ≤ 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_one hNpos]
    exact hNi
  nlinarith

/-- Lemma 3.42.1 of the handbook, the slope part. Let `Γ` be the coordinates at a point `η`, with
the supports `supp c` of the coefficients `b_i^(c)`, with `1 ≤ i ≤ N` at each point. Let `M` be the
statement that the multiplicity at `η` is `2p`, and suppose that for each coordinate `c`, `M`
holds if and only if `ord b_i^(c) ≥ i` for all `i` (this is `order_ge_iff` for one coordinate,
and the order of `g` at `η` does not depend on the coordinate). Then `M` holds if and only if
`δ(η) ≥ 1`. The hypothesis `hbdd` says that `δ(η)` is finite. It is not stated in the handbook,
where it holds since `f` is not a unit times `(z - φ)^(2p)`. -/
theorem iff_one_le_delta {Γ : Type*} [Nonempty Γ] (supp : Γ → Finset (Pt σ)) {N : ℕ}
    (hne : ∀ c, (supp c).Nonempty) (hN : ∀ c, ∀ u ∈ supp c, 0 < u.1 ∧ u.1 ≤ N)
    (hbdd : BddAbove (Set.range fun c => phi (supp c) 1)) {M : Prop}
    (hM : ∀ c, M ↔ ∀ u ∈ supp c, u.1 ≤ u.2.degree) : M ↔ 1 ≤ delta supp 1 := by
  constructor
  · intro hm
    obtain ⟨c⟩ := ‹Nonempty Γ›
    have h1 : 1 ≤ phi (supp c) 1 :=
      (one_le_phi_one_iff (hne c) fun u hu => (hN c u hu).1).mpr ((hM c).mp hm)
    exact h1.trans (le_ciSup hbdd c)
  · intro hd
    by_contra hm
    have hlt : ∀ c, phi (supp c) 1 ≤ 1 - 1 / N := fun c =>
      phi_one_le_of_lt_one (hne c) (hN c) (lt_of_not_ge fun h =>
        hm ((hM c).mpr ((one_le_phi_one_iff (hne c) fun u hu => (hN c u hu).1).mp h)))
    have hdle : delta supp 1 ≤ 1 - 1 / N := ciSup_le hlt
    obtain ⟨c⟩ := ‹Nonempty Γ›
    obtain ⟨u, hu⟩ := hne c
    have hNpos : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (hN c u hu).1 (hN c u hu).2
    have : (0 : ℝ) < 1 / N := by positivity
    linarith

variable {F : Type*} [Field F]

/-- The polynomial `g = c^d + ∑_(1 ≤ i ≤ d) b_i c^(d-i)` of Lemma 3.42.1 of the handbook, as a
polynomial in `c` over `F[x]`. -/
noncomputable def strictPoly (d : ℕ) (b : ℕ → MvPolynomial σ F) :
    Polynomial (MvPolynomial σ F) :=
  Polynomial.X ^ d + ∑ i ∈ Finset.Icc 1 d, Polynomial.C (b i) * Polynomial.X ^ (d - i)

/-- Every monomial `x^β c^n` of `G` has total degree `n + |β| ≥ d`. -/
def OrderGe (G : Polynomial (MvPolynomial σ F)) (d : ℕ) : Prop :=
  ∀ n, ∀ β ∈ (G.coeff n).support, d ≤ n + β.degree

theorem coeff_strictPoly (d : ℕ) (b : ℕ → MvPolynomial σ F) (n : ℕ) :
    (strictPoly d b).coeff n = if n = d then 1 else if n < d then b (d - n) else 0 := by
  rw [strictPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hnd : n < d
  · rw [Finset.sum_eq_single (d - n)]
    · simp [hnd.ne, hnd, Nat.sub_sub_self hnd.le]
    · intro i hi hne
      rw [Finset.mem_Icc] at hi
      rw [ite_eq_right]
      omega
    · intro h
      exfalso
      apply h
      rw [Finset.mem_Icc]
      omega
  · rw [Finset.sum_eq_zero]
    · simp [hnd]
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [ite_eq_right]
      omega

/-- Lemma 3.42.1 of the handbook, the order. The terms `b_i c^(d-i)` have distinct degrees in
`c`, so no cancellation happens between them: `g` has order at least `d` if and only if
`ord b_i ≥ i` for `1 ≤ i ≤ d`. Since the monomial `c^d` has the coefficient `1`, the order is then
exactly `d`, so the multiplicity is `d = 2p`. -/
theorem orderGe_strictPoly_iff (d : ℕ) (b : ℕ → MvPolynomial σ F) :
    OrderGe (strictPoly d b) d ↔ ∀ i ∈ Finset.Icc 1 d, ∀ β ∈ (b i).support, i ≤ β.degree := by
  constructor
  · intro h i hi β hβ
    rw [Finset.mem_Icc] at hi
    have h' := h (d - i) β
    rw [coeff_strictPoly, ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.sub_sub_self hi.2] at h'
    have := h' hβ
    omega
  · intro h n β hβ
    rw [coeff_strictPoly] at hβ
    split_ifs at hβ with h1 h2
    · omega
    · have := h (d - n) (by rw [Finset.mem_Icc]; omega) β hβ
      omega
    · simp at hβ

end Multiplicity

/-! ### Lemma 3.42.2: cones -/

section Cone

variable {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]

/-- The affine piece `Ψ(y) = Φ(1, a + y)` of a form `Φ` at the point `a` with `a_j = 1`: the
substitution `x_j ↦ 1` and `x_l ↦ a_l + x_l` for `l ≠ j`. -/
noncomputable def affineChart (j : σ) (a : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun l => if l = j then 1 else C (a l) + X l

/-- The substitution `x_l ↦ x_l - a_l x_j`, the coordinates of the cone over the point `a`. -/
noncomputable def coneSubst (j : σ) (a : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun l => X l - C (a l) * X j

/-- The dehomogenization `x_j ↦ 1`. -/
noncomputable def dehom (j : σ) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun l => if l = j then 1 else X l

/-- The restriction to the hyperplane `x_k = 0`. -/
noncomputable def restrict (k : σ) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun l => if l = k then 0 else X l

omit [DecidableEq σ] in
theorem weight_one_apply (β : σ →₀ ℕ) : Finsupp.weight 1 β = β.degree := by
  rw [Finsupp.degree_eq_weight_one]
  rfl

omit [DecidableEq σ] in
theorem aeval_monomial_eq_self {g : σ → MvPolynomial σ F} {α : σ →₀ ℕ} (c : F)
    (h : ∀ l ∈ α.support, g l = X l) : aeval g (monomial α c) = monomial α c := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  exact Finsupp.prod_congr fun l hl => by rw [h l hl]

theorem dehom_monomial (j : σ) (α : σ →₀ ℕ) (c : F) :
    dehom j (monomial α c) = monomial (α.erase j) c := by
  conv_lhs => rw [← Finsupp.single_add_erase j α]
  rw [← one_mul c, ← monomial_mul_monomial, map_mul, ← X_pow_eq_monomial, map_pow, dehom, aeval_X,
    ite_eq_left rfl, one_pow, one_mul, one_mul]
  apply aeval_monomial_eq_self
  intro l hl
  rw [Finsupp.support_erase, Finset.mem_erase] at hl
  rw [ite_eq_right hl.1]

omit [DecidableEq σ] in
theorem degree_eq_add_erase (j : σ) (α : σ →₀ ℕ) : α.degree = α j + (α.erase j).degree := by
  conv_lhs => rw [← Finsupp.single_add_erase j α]
  rw [map_add, Finsupp.degree_single]

theorem coeff_dehom (j : σ) (P : MvPolynomial σ F) (β : σ →₀ ℕ) :
    (dehom j P).coeff β = ∑ α ∈ P.support, if α.erase j = β then P.coeff α else 0 := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [dehom_monomial, coeff_monomial]

/-- For a form of degree `d`, the coefficient of `x^(α without x_j)` in the dehomogenization is
the coefficient of `x^α`. -/
theorem coeff_dehom_of_isHomogeneous {j : σ} {P : MvPolynomial σ F} {d : ℕ}
    (hP : P.IsHomogeneous d) {α : σ →₀ ℕ} (hα : α ∈ P.support) :
    (dehom j P).coeff (α.erase j) = P.coeff α := by
  rw [coeff_dehom, Finset.sum_eq_single α]
  · rw [ite_eq_left rfl]
  · intro β hβ hne
    rw [ite_eq_right]
    intro heq
    apply hne
    have hdα : α.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hα)
    have hdβ : β.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hβ)
    have hj : β j = α j := by
      have h1 := degree_eq_add_erase j α
      have h2 := degree_eq_add_erase j β
      rw [heq] at h2
      omega
    rw [← Finsupp.single_add_erase j α, ← Finsupp.single_add_erase j β, hj, heq]
  · intro h
    exact absurd hα h

/-- Two forms of the same degree with the same dehomogenization are equal. -/
theorem eq_of_dehom_eq {j : σ} {P Q : MvPolynomial σ F} {d : ℕ} (hP : P.IsHomogeneous d)
    (hQ : Q.IsHomogeneous d) (h : dehom j P = dehom j Q) : P = Q := by
  have hR := hP.sub hQ
  have h0 : dehom j (P - Q) = 0 := by rw [map_sub, h, sub_self]
  rw [← sub_eq_zero]
  ext α
  by_contra hne
  have hα : α ∈ (P - Q).support := mem_support_iff.mpr (by simpa using hne)
  have := coeff_dehom_of_isHomogeneous (j := j) hR hα
  rw [h0] at this
  exact hne (by simpa using this.symm)

/-- The dehomogenization of a form of degree `d` has degree at most `d`. -/
theorem degree_le_of_mem_support_dehom {j : σ} {P : MvPolynomial σ F} {d : ℕ}
    (hP : P.IsHomogeneous d) {β : σ →₀ ℕ} (hβ : β ∈ (dehom j P).support) : β.degree ≤ d := by
  rw [mem_support_iff, coeff_dehom] at hβ
  obtain ⟨α, hα, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  rw [ite_ne_right_iff] at hne
  have hdα : α.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hα)
  rw [← hne.1, ← hdα, degree_eq_add_erase j α]
  omega

omit [DecidableEq σ] in
theorem isHomogeneous_aeval_linear {P : MvPolynomial σ F} {d : ℕ} (hP : P.IsHomogeneous d)
    {g : σ → MvPolynomial σ F} (hg : ∀ l, (g l).IsHomogeneous 1) :
    (aeval g P).IsHomogeneous d := by
  have h := hP.aeval (n := 1) g hg
  simpa using h

/-- Lemma 3.42.2 of the handbook (cones). Let `Φ` be a form of degree `d`, let `a` be a point
(in the handbook `a = (1, λ, ν)`, and the entry `a_j` is not used), and let the affine piece
`Ψ(y) = Φ(1, a + y)` have order at least `d` at the origin. Then `Ψ` is a form of degree `d`,
and `Φ(x) = Ψ(x - a x_j)`. So `Φ` is a cone over the point `a`: in the coordinates
`x_l - a_l x_j` it does not contain `x_j`. -/
theorem cone {Φ : MvPolynomial σ F} {d : ℕ} (hΦ : Φ.IsHomogeneous d) {j : σ} {a : σ → F}
    (hord : ∀ β ∈ (affineChart j a Φ).support, d ≤ β.degree) :
    (affineChart j a Φ).IsHomogeneous d ∧ Φ = coneSubst j a (affineChart j a Φ) := by
  -- the affine piece is the dehomogenization of a form of degree `d`
  set T : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
    aeval fun l => if l = j then X j else X l + C (a l) * X j with hT
  have hTΦ : (T Φ).IsHomogeneous d := by
    refine isHomogeneous_aeval_linear hΦ fun l => ?_
    split_ifs
    · exact isHomogeneous_X F j
    · exact (isHomogeneous_X F l).add ((isHomogeneous_X F j).C_mul (a l))
  have hcomp : (dehom j).comp T = affineChart j a := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, hT, aeval_X, affineChart, dehom]
    split_ifs with hl
    · simp
    · simp [hl, add_comm]
  have hΨ : affineChart j a Φ = dehom j (T Φ) := by rw [← hcomp, AlgHom.comp_apply]
  have hhom : (affineChart j a Φ).IsHomogeneous d := by
    intro β hβ
    have hβ' : β ∈ (affineChart j a Φ).support := mem_support_iff.mpr hβ
    have h1 := hord β hβ'
    rw [hΨ] at hβ'
    have h2 := degree_le_of_mem_support_dehom hTΦ hβ'
    rw [weight_one_apply]
    omega
  refine ⟨hhom, ?_⟩
  have hcone : (coneSubst j a (affineChart j a Φ)).IsHomogeneous d := by
    refine isHomogeneous_aeval_linear hhom fun l => ?_
    exact (isHomogeneous_X F l).sub ((isHomogeneous_X F j).C_mul (a l))
  apply eq_of_dehom_eq (j := j) hΦ hcone
  have hc : ((dehom j).comp ((coneSubst j a).comp (affineChart j a))) = dehom j := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, affineChart, aeval_X]
    by_cases hl : l = j
    · simp [hl, dehom]
    · simp [hl, coneSubst, dehom]
  rw [← AlgHom.comp_apply (coneSubst j a), ← AlgHom.comp_apply, hc]

end Cone

/-! ### Theorem 3.42.4: the point step at `δ = 1` -/

section PointStep

variable {F : Type*} [Field F] {σ : Type*} [DecidableEq σ]

theorem restrict_monomial (k : σ) (α : σ →₀ ℕ) (c : F) :
    restrict k (monomial α c) = if α k = 0 then monomial α c else 0 := by
  split_ifs with hk
  · apply aeval_monomial_eq_self
    intro l hl
    have : l ≠ k := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hl) hk
    rw [ite_eq_right this]
  · rw [restrict, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero (i := k)
      (Finsupp.mem_support_iff.mpr hk), mul_zero]
    rw [ite_eq_left rfl, zero_pow hk]

/-- The restriction to `x_k = 0` keeps the monomials without `x_k`. -/
theorem coeff_restrict (k : σ) (P : MvPolynomial σ F) (β : σ →₀ ℕ) :
    (restrict k P).coeff β = if β k = 0 then P.coeff β else 0 := by
  induction P using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [restrict_monomial, coeff_monomial]
    by_cases hαβ : α = β
    · subst hαβ
      split_ifs <;> simp_all
    · split_ifs with h1 h2 <;> simp [coeff_monomial, hαβ]
  | add P Q hP hQ =>
    have e : ∀ A B : MvPolynomial σ F, (A + B).coeff β = A.coeff β + B.coeff β := fun A B => by
      simp
    rw [map_add, e, e, hP, hQ]
    split_ifs <;> simp

/-- The restriction to `x_k = 0` does not lower the order. -/
theorem restrict_orderGe {k : σ} {P : MvPolynomial σ F} {d : ℕ}
    (hP : ∀ β ∈ P.support, d ≤ β.degree) : ∀ β ∈ (restrict k P).support, d ≤ β.degree := by
  intro β hβ
  rw [mem_support_iff, coeff_restrict] at hβ
  split_ifs at hβ
  · exact hP β (mem_support_iff.mpr hβ)
  · exact absurd rfl hβ

/-- If every monomial of `Φ` other than `z^d` contains `x_k`, and `z^d` has the coefficient `1`,
then `Φ = z^d` on the plane `x_k = 0`. In the handbook this is the consequence of `μ_k > 0`:
each monomial `x^α z^(2p-i)` of `Φ` with `i ≥ 1` has `α_k ≥ i μ_k > 0`. -/
theorem restrict_eq_X_pow {k z : σ} (hkz : k ≠ z) {Φ : MvPolynomial σ F} {d : ℕ}
    (hΦ : ∀ α ∈ Φ.support, α ≠ Finsupp.single z d → α k ≠ 0)
    (h1 : Φ.coeff (Finsupp.single z d) = 1) : restrict k Φ = X z ^ d := by
  ext β
  rw [coeff_restrict, coeff_X_pow]
  by_cases hβ : β = Finsupp.single z d
  · subst hβ
    rw [Finsupp.single_apply, ite_eq_right (Ne.symm hkz), ite_eq_left rfl, ite_eq_left rfl, h1]
  · rw [ite_eq_right (Ne.symm hβ)]
    split_ifs with hk
    · by_contra hne
      exact hΦ β (mem_support_iff.mpr hne) hβ hk
    · rfl

/-- The point chart `x_j ↦ x_j`, `x_l ↦ x_j (a_l + x_l)` for `l ≠ j`, of the blowup of the closed
point, at the point `x_l / x_j = a_l`. The variable `z` is one of the variables, with
`z = x_j (ν + z')` and `a_z = ν`. -/
noncomputable def pointChart (j : σ) (a : σ → F) : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun l => if l = j then X j else X j * (C (a l) + X l)

omit [DecidableEq σ] in
/-- For a form `P` of degree `n`, `P(t g) = t^n P(g)`. -/
theorem aeval_mul_of_isHomogeneous {P : MvPolynomial σ F} {n : ℕ} (hP : P.IsHomogeneous n)
    (t : MvPolynomial σ F) (g : σ → MvPolynomial σ F) :
    aeval (fun l => t * g l) P = t ^ n * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hd : ∑ i ∈ α.support, α i = n := by
    have h : α.degree = n := by
      rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hα)
    rw [← h, Finsupp.degree_apply]
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem pointChart_eq (j : σ) (a : σ → F) :
    pointChart j a = aeval fun l => X j * (if l = j then 1 else C (a l) + X l) := by
  unfold pointChart
  congr 1
  funext l
  split_ifs <;> simp

/-- On a form of degree `n` the point chart is `x_j^n` times the affine piece. -/
theorem pointChart_of_isHomogeneous {P : MvPolynomial σ F} {n : ℕ} (hP : P.IsHomogeneous n)
    (j : σ) (a : σ → F) : pointChart j a P = X j ^ n * affineChart j a P := by
  rw [pointChart_eq, aeval_mul_of_isHomogeneous hP]
  rfl

/-- If every monomial of `R` has degree larger than `d`, then `x_j^(d+1)` divides the point chart
of `R`. -/
theorem dvd_pointChart {R : MvPolynomial σ F} {d : ℕ} (hR : ∀ β ∈ R.support, d < β.degree)
    (j : σ) (a : σ → F) : X j ^ (d + 1) ∣ pointChart j a R := by
  conv_rhs => rw [R.as_sum]
  rw [map_sum]
  refine Finset.dvd_sum fun β hβ => ?_
  rw [pointChart_of_isHomogeneous (isHomogeneous_monomial _ rfl)]
  exact Dvd.dvd.mul_right (pow_dvd_pow _ (hR β hβ)) _

/-- The point case of the proof of Theorem 3.42.4 of the handbook, the strict transform. Let
`f = Φ + R` with `Φ` a form of degree `d` and with every monomial of `R` of degree larger than `d`.
Let `x_j^d f'` be the point chart of `f`, so `f'` is the strict transform in the coordinates
`y_j = x_j`, `y_l = x_l / x_j - a_l`. If `f'` has order at least `d` at the origin, then the
affine piece `Ψ = Φ(1, a + y)` has order at least `d`. This is `f' ≡ Ψ (mod x_j)`. -/
theorem orderGe_affineChart {Φ R f' : MvPolynomial σ F} {d : ℕ} (hΦ : Φ.IsHomogeneous d)
    (hR : ∀ β ∈ R.support, d < β.degree) {j : σ} {a : σ → F}
    (hf' : pointChart j a (Φ + R) = X j ^ d * f') (hord : ∀ β ∈ f'.support, d ≤ β.degree) :
    ∀ β ∈ (affineChart j a Φ).support, d ≤ β.degree := by
  obtain ⟨Q, hQ⟩ := dvd_pointChart hR j a
  have hf : f' = affineChart j a Φ + X j * Q := by
    apply mul_left_cancel₀ (pow_ne_zero d (X_ne_zero (R := F) j))
    rw [← hf', map_add, pointChart_of_isHomogeneous hΦ, hQ]
    ring
  have hres : restrict j (affineChart j a Φ) = affineChart j a Φ := by
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, affineChart, aeval_X]
    by_cases hl : l = j
    · simp [hl]
    · simp [hl, restrict]
  have hrf : restrict j f' = affineChart j a Φ := by
    rw [hf, map_add, map_mul, hres]
    simp [restrict]
  rw [← hrf]
  exact restrict_orderGe hord

/-- The cone argument of the point case of Theorem 3.42.4 of the handbook. Let `j`, `k`, `z` be
distinct variables, let `a` be a point with `a_k ≠ 0` (the handbook has `k ∈ K ∩ E`, so
`λ_k ≠ 0`), and let `ν = a_z`. Let `Φ` be a form of degree `d` whose affine piece
`Φ(1, a + y)` has order at least `d`, and with `Φ = z^d` on the plane `x_k = 0`. Then
`Φ = (z - (ν / λ_k) x_k)^d`. -/
theorem eq_pow_of_cone {Φ : MvPolynomial σ F} {d : ℕ} (hΦ : Φ.IsHomogeneous d) {j k z : σ}
    (hjk : j ≠ k) (hjz : j ≠ z) (hkz : k ≠ z) {a : σ → F} (hak : a k ≠ 0)
    (hord : ∀ β ∈ (affineChart j a Φ).support, d ≤ β.degree) (hres : restrict k Φ = X z ^ d) :
    Φ = (X z - C (a z / a k) * X k) ^ d := by
  obtain ⟨-, hcone⟩ := cone hΦ hord
  set Ψ := affineChart j a Φ with hΨdef
  have hinv : C (a k)⁻¹ * C (a k) = (1 : MvPolynomial σ F) := by
    rw [← C_mul, inv_mul_cancel₀ hak, C_1]
  -- the restriction to `x_k = 0` in the coordinates of the cone
  set N := (restrict (F := F) k).comp (coneSubst j a) with hN
  set M : MvPolynomial σ F →ₐ[F] MvPolynomial σ F := aeval fun l =>
    if l = j then -(C (a k)⁻¹ * X k) else if l = k then X k
    else X l - C (a l) * (C (a k)⁻¹ * X k) with hM
  have hNΨ : N Ψ = X z ^ d := by
    rw [hN, AlgHom.comp_apply, ← hcone, hres]
  have hMN : (M.comp N).comp (affineChart j a) = affineChart j a := by
    apply MvPolynomial.algHom_ext
    intro l
    simp only [AlgHom.comp_apply, hN, affineChart, aeval_X]
    by_cases hl : l = j
    · simp [hl]
    · by_cases hlk : l = k
      · subst hlk
        simp [hl, hjk, coneSubst, restrict, hM]
        linear_combination X l * hinv
      · simp [hl, hlk, hjk, coneSubst, restrict, hM]
  have hΨ : Ψ = (X z - C (a z) * (C (a k)⁻¹ * X k)) ^ d := by
    have h := congrArg (fun φ => φ Φ) hMN
    simp only [AlgHom.comp_apply] at h
    rw [← hΨdef] at h
    rw [← h, hNΨ, map_pow, hM, aeval_X, ite_eq_right (Ne.symm hjz), ite_eq_right (Ne.symm hkz)]
  rw [hcone, hΨ, map_pow, map_sub, map_mul, map_mul, coneSubst, aeval_X, aeval_X, algHom_C,
    algHom_C, algebraMap_eq, div_eq_mul_inv, C_mul]
  congr 1
  linear_combination (C (a z) * X j) * hinv

/-- The point case of Theorem 3.42.4 (1) of the handbook. Let `δ = 1`, so that `Φ` is the part
of `f` of degree `d = 2p` and every other monomial of `f` has a larger degree. Let `j`, `k`, `z`
be distinct, with `λ_k = a_k ≠ 0`, and let `Φ = z^d` on the plane `x_k = 0` (this is
`restrict_eq_X_pow`, from `μ_k > 0`). In the handbook, Theorem 3.38.4 gives such a `k ∈ K ∩ E`
at a rise. Suppose that the vertex of `z` for `(1, 1, 1)` is not solvable: `Φ ≠ (z + C)^d` for
every linear form `C` without the variable `z`. Then the point of the chart of `x_j` at
`x_l / x_j = a_l` (and `z / x_j = a_z = ν`) is not a point of multiplicity `d`: the strict
transform `f'` has a monomial of degree less than `d`. The argument does not use `ν = 0`. -/
theorem not_orderGe_of_point_step {Φ R f' : MvPolynomial σ F} {d : ℕ} (hΦ : Φ.IsHomogeneous d)
    (hR : ∀ β ∈ R.support, d < β.degree) {j k z : σ} (hjk : j ≠ k) (hjz : j ≠ z) (hkz : k ≠ z)
    {a : σ → F} (hak : a k ≠ 0) (hres : restrict k Φ = X z ^ d)
    (hprep : ∀ L : MvPolynomial σ F, L.IsHomogeneous 1 → L.coeff (Finsupp.single z 1) = 0 →
      Φ ≠ (X z + L) ^ d)
    (hf' : pointChart j a (Φ + R) = X j ^ d * f') : ¬ ∀ β ∈ f'.support, d ≤ β.degree := by
  intro hord
  have h := eq_pow_of_cone hΦ hjk hjz hkz hak (orderGe_affineChart hΦ hR hf' hord) hres
  have hne : Finsupp.single k 1 ≠ Finsupp.single z 1 := fun h' =>
    hkz (Finsupp.single_left_injective one_ne_zero h')
  refine hprep (C (-(a z / a k)) * X k) ((isHomogeneous_X F k).C_mul _) (by simp [coeff_X, hne]) ?_
  rw [h, map_neg, neg_mul, ← sub_eq_add_neg]

end PointStep

/-! ### The divisorial step at `ν ≠ 0` -/

section Translate

/-- The identity `(z - ν x_k)^(2p) = (z^p - ν^p x_k^p)^2` of the proof of Lemma 3.42.3 of the
handbook, in each commutative ring of characteristic `p`. -/
theorem sub_pow_two_mul {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (a b : R) :
    (a - b) ^ (2 * p) = a ^ (2 * p) - 2 * a ^ p * b ^ p + b ^ (2 * p) := by
  rw [mul_comm 2 p, pow_mul, sub_pow_char, pow_mul, pow_mul]
  ring

/-- The end of the case `ν ≠ 0` in the proof of Lemma 3.42.3 of the handbook, on the supports.
If the support of `f` in `z` has the point `(p, p e_k)` (the term `-2ν^p x_k^p z^p`), then
`φ_z(1, 1, 1) ≤ 1`. If also `φ_(z_1)(1, 1, 1) ≥ 2` for the coordinate `z_1 = z - ν x_k`, then `z`
is not prepared for `(1, 1, 1)`. -/
theorem not_isPrepared_of_mem {σ Γ : Type*} {supp : Γ → Finset (Pt σ)} {z z₁ : Γ} {p : ℕ}
    (hp : p ≠ 0) {k : σ} (hmem : (p, Finsupp.single k p) ∈ supp z) (h2 : 2 ≤ phi (supp z₁) 1) :
    ¬ IsPrepared supp {1} z := by
  intro h
  have hz := h 1 rfl z₁
  have hle := phi_le hmem 1
  rw [slope, wt_single] at hle
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  rw [Pi.one_apply, one_mul, div_self hp'] at hle
  linarith

end Translate

/-! ### Branches: Theorem 3.42.4 (2), (3), Lemma 3.42.5 and the corollaries -/

section Branch

variable {σ : Type*} [DecidableEq σ]

/-- The facts on a branch `ξ_0, ..., ξ_N` of `k`-rational points of multiplicity `2p` that the
proofs of Theorem 3.42.4, Lemma 3.42.5 and Corollaries 3.42.7 and 3.42.8 of the handbook use.
Each field is a result of the handbook, and it is a hypothesis here.

* `one_le_δ`: `δ ≥ 1` at each point (Lemma 3.42.1, `iff_one_le_delta`).
* `ω_nonneg`: `ω ≥ 0` at each point. The proofs of Theorem 3.42.4 (3) and Lemma 3.42.5 use it
  when they split into the cases `ω = 0` and `ω > 0`, but the handbook does not state it. It is
  an explicit hypothesis here.
* `divisorial`: if some `μ_l ≥ 1`, then the rule takes the divisorial step at an index with
  `μ_l ≥ 1` (Definition 4.4.5 (1) of Volume 7), and the new slope data are those of
  `Data.divStep` (Lemma 3.42.3, `dataOf_divisorial`).
* `main`: if all `μ_l < 1` and `ω > 0`, then the step is a point or curve step, and
  `δ' ≤ 2δ - 1` (Proposition 3.38.3).
* `ω_zero`: `ω = 0` stays `0` (Theorem 4.4.13 of Volume 7).
* `trap`: at a point with `δ = 1` and `ω > 0`, the step does not raise `ω` (Theorem 3.42.4 (1);
  its point case is `not_orderGe_of_point_step`, and its divisorial case follows from
  `one_le_δ` and `divisorial`). -/
structure IsBranch (ξ : ℕ → Data σ) (N : ℕ) : Prop where
  one_le_δ : ∀ n ≤ N, 1 ≤ (ξ n).δ
  ω_nonneg : ∀ n ≤ N, 0 ≤ (ξ n).ω
  divisorial : ∀ n < N, (∃ l, 1 ≤ (ξ n).μ l) →
    ∃ l, 1 ≤ (ξ n).μ l ∧ ξ (n + 1) = (ξ n).divStep l
  main : ∀ n < N, (∀ l, (ξ n).μ l < 1) → 0 < (ξ n).ω → (ξ (n + 1)).δ ≤ 2 * (ξ n).δ - 1
  ω_zero : ∀ n < N, (ξ n).ω = 0 → (ξ (n + 1)).ω = 0
  trap : ∀ n < N, (ξ n).δ = 1 → 0 < (ξ n).ω → (ξ (n + 1)).ω ≤ (ξ n).ω

/-- The step `ξ_n → ξ_(n+1)` is a rise: `ω(ξ_(n+1)) > ω(ξ_n)`. -/
def IsRise (ξ : ℕ → Data σ) (n : ℕ) : Prop :=
  (ξ n).ω < (ξ (n + 1)).ω

variable {ξ : ℕ → Data σ} {N : ℕ}

/-- The part of a branch from `ξ_m` on is a branch. -/
theorem IsBranch.shift (h : IsBranch ξ N) {m : ℕ} (hm : m ≤ N) :
    IsBranch (fun n => ξ (m + n)) (N - m) where
  one_le_δ n hn := h.one_le_δ (m + n) (by omega)
  ω_nonneg n hn := h.ω_nonneg (m + n) (by omega)
  divisorial n hn := h.divisorial (m + n) (by omega)
  main n hn := h.main (m + n) (by omega)
  ω_zero n hn := h.ω_zero (m + n) (by omega)
  trap n hn := h.trap (m + n) (by omega)

/-- A divisorial step from an index with `μ_l ≥ 1` is not a rise (Lemma 3.42.3). -/
theorem not_isRise_of_divStep {n : ℕ} {l : σ} (hl : 1 ≤ (ξ n).μ l)
    (h : ξ (n + 1) = (ξ n).divStep l) : ¬ IsRise ξ n := by
  unfold IsRise
  rw [h, not_lt]
  exact (ξ n).ω_divStep_le (by linarith)

/-- One step of Theorem 3.42.4 (2) of the handbook: from a point with `δ = 1` and `ω > 0`, the
next point has `δ = 1`. A divisorial step would give `δ = 0 < 1`, and a main step gives
`1 ≤ δ' ≤ 2δ - 1 = 1`. -/
theorem IsBranch.δ_succ_eq_one (h : IsBranch ξ N) {n : ℕ} (hn : n < N) (hδ : (ξ n).δ = 1)
    (hω : 0 < (ξ n).ω) : (ξ (n + 1)).δ = 1 := by
  have h1 := h.one_le_δ (n + 1) hn
  by_cases hμ : ∃ l, 1 ≤ (ξ n).μ l
  · obtain ⟨l, -, hl⟩ := h.divisorial n hn hμ
    rw [hl, Data.divStep_δ, hδ] at h1
    norm_num at h1
  · push Not at hμ
    have := h.main n hn hμ hω
    linarith

/-- Theorem 3.42.4 (2) of the handbook. On a branch with `δ(ξ_0) = 1`, if `ω(ξ_m) > 0` for all
`m < n`, then `δ(ξ_n) = 1`. -/
theorem IsBranch.δ_eq_one (h : IsBranch ξ N) (h0 : (ξ 0).δ = 1) :
    ∀ n ≤ N, (∀ m < n, 0 < (ξ m).ω) → (ξ n).δ = 1 := by
  intro n
  induction n with
  | zero => intro _ _; exact h0
  | succ n ih =>
    intro hn hω
    exact h.δ_succ_eq_one (by omega) (ih (by omega) fun m hm => hω m (by omega))
      (hω n (by omega))

/-- Theorem 3.42.4 (2) of the handbook, the last claim: once `ω = 0`, it stays `0`. -/
theorem IsBranch.ω_eq_zero (h : IsBranch ξ N) {m : ℕ} (hm : (ξ m).ω = 0) :
    ∀ n, m ≤ n → n ≤ N → (ξ n).ω = 0 := by
  intro n hmn hn
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n hmn ih => exact h.ω_zero n (by omega) (ih (by omega))

/-- Theorem 3.42.4 (3) of the handbook (`δ = 1` is a trap). On a branch with `δ(ξ_0) = 1`, no
step is a rise. -/
theorem IsBranch.not_isRise_of_δ_eq_one (h : IsBranch ξ N) (h0 : (ξ 0).δ = 1) :
    ∀ n < N, ¬ IsRise ξ n := by
  have inv : ∀ n ≤ N, (ξ n).ω = 0 ∨ ((ξ n).δ = 1 ∧ 0 < (ξ n).ω) := by
    intro n
    induction n with
    | zero =>
      intro hN
      rcases (h.ω_nonneg 0 hN).eq_or_lt with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr ⟨h0, h'⟩
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h' | ⟨hδ, hω⟩
      · exact Or.inl (h.ω_zero n (by omega) h')
      · rcases (h.ω_nonneg (n + 1) hn).eq_or_lt with h'' | h''
        · exact Or.inl h''.symm
        · exact Or.inr ⟨h.δ_succ_eq_one (by omega) hδ hω, h''⟩
  intro n hn hrise
  unfold IsRise at hrise
  rcases inv n hn.le with h' | ⟨hδ, hω⟩
  · rw [h', h.ω_zero n hn h'] at hrise
    exact lt_irrefl _ hrise
  · exact absurd (h.trap n hn hδ hω) (not_le.mpr hrise)

/-- Lemma 3.42.5 of the handbook (a trap criterion). On a branch with
`δ(ξ_0) - ⌊μ_k(ξ_0)⌋ ≤ 1` for some index `k`, no step is a rise. The first `⌊μ_k⌋` steps are
divisorial, and then `δ = 1`. -/
theorem IsBranch.not_isRise_of_floor (h : IsBranch ξ N) {k : σ}
    (hk : (ξ 0).δ - ⌊(ξ 0).μ k⌋ ≤ 1) : ∀ n < N, ¬ IsRise ξ n := by
  set m : ℕ := (⌊(ξ 0).μ k⌋).toNat with hm
  have h1 := h.one_le_δ 0 (Nat.zero_le _)
  have hfl0 : (0 : ℤ) ≤ ⌊(ξ 0).μ k⌋ := by
    have : (0 : ℝ) ≤ ⌊(ξ 0).μ k⌋ := by linarith
    exact_mod_cast this
  have hmc : (m : ℝ) = ⌊(ξ 0).μ k⌋ := by
    rw [hm]
    exact_mod_cast Int.toNat_of_nonneg hfl0
  have hfl : (⌊(ξ 0).μ k⌋ : ℝ) ≤ (ξ 0).μ k := Int.floor_le _
  -- the first `m` steps are divisorial
  have claim : ∀ t, t ≤ m → t ≤ N → (ξ t).δ = (ξ 0).δ - t ∧ (ξ 0).μ k - t ≤ (ξ t).μ k ∧
      ∀ s < t, ¬ IsRise ξ s := by
    intro t
    induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro htm htN
      obtain ⟨hδ, hμ, hr⟩ := ih (by omega) (by omega)
      have htm' : (t : ℝ) + 1 ≤ m := by exact_mod_cast htm
      have hμ1 : 1 ≤ (ξ t).μ k := by linarith
      obtain ⟨l, hl, hstep⟩ := h.divisorial t (by omega) ⟨k, hμ1⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, Data.divStep_δ, hδ]
        push_cast
        ring
      · rw [hstep]
        by_cases hlk : k = l
        · subst hlk
          rw [Data.divStep_μ_self]
          push_cast
          linarith
        · rw [Data.divStep_μ_of_ne _ hlk]
          push_cast
          linarith
      · intro s hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs | rfl
        · exact hr s hs
        · exact not_isRise_of_divStep hl hstep
  intro n hn
  by_cases hnm : n < m
  · exact (claim (min m N) (min_le_left _ _) (min_le_right _ _)).2.2 n (lt_min hnm hn)
  · push Not at hnm
    obtain ⟨hδm, -, -⟩ := claim m le_rfl (by omega)
    have hδ1 : (ξ m).δ = 1 := by
      have := h.one_le_δ m (by omega)
      rw [hδm, hmc] at this ⊢
      linarith
    obtain ⟨r, rfl⟩ : ∃ r, n = m + r := ⟨n - m, by omega⟩
    exact (h.shift (m := m) (by omega)).not_isRise_of_δ_eq_one hδ1 r (by omega)

/-- Corollary 3.42.7 of the handbook (a rise that does not raise `δ` is the last one). Let
`ξ → ξ_0` be a point rise, with `δ = δ(ξ)` an integer (Theorem 3.40.6) and
`μ_j(ξ_0) ≥ δ - 1` (the proof of Proposition 3.40.2). If `δ(ξ_0) ≤ δ`, then no step of a branch
from `ξ_0` is a rise. -/
theorem IsBranch.not_isRise_of_le (h : IsBranch ξ N) {δ : ℝ} {d : ℤ} (hd : δ = d) {j : σ}
    (hμ : δ - 1 ≤ (ξ 0).μ j) (hle : (ξ 0).δ ≤ δ) : ∀ n < N, ¬ IsRise ξ n := by
  apply h.not_isRise_of_floor (k := j)
  have : ((d - 1 : ℤ) : ℝ) ≤ ⌊(ξ 0).μ j⌋ := by
    exact_mod_cast Int.le_floor.mpr (by push_cast; linarith)
  push_cast at this
  linarith

/-- Corollary 3.42.7 of the handbook, the case `δ = 2`. The inputs of the window of
Lemma 3.40.8 and `θ_j(c) > 0` (Proposition 3.42.6 (1)) are hypotheses, as in
`Singularity.OneRise.le_two_mul_sub_two_of_rise`. If `δ = 2` and `δ' = δ(ξ_0)` is an integer,
then `δ' ≤ 2`, and no step of a branch from `ξ_0` is a rise. -/
theorem IsBranch.not_isRise_of_two (h : IsBranch ξ N) {δ M θ S₀ ω : ℝ} (hδ : δ = 2) {e : ℤ}
    (he : (ξ 0).δ = e) {j : σ} (hμ : δ - 1 ≤ (ξ 0).μ j) (hω : ω = δ - M - S₀)
    (hω' : (ξ 0).ω ≤ (ξ 0).δ - (δ - 1) - S₀) (hup : (ξ 0).δ ≤ 2 * δ - 1 - θ)
    (hrise : ω < (ξ 0).ω) (hθ : 0 < θ) : ∀ n < N, ¬ IsRise ξ n := by
  obtain ⟨-, hle, -⟩ := Singularity.OneRise.le_two_mul_sub_two_of_rise (d := 2)
    (by rw [hδ]; norm_num) he hω hω' hup hrise hθ
  exact h.not_isRise_of_le (d := 2) (by rw [hδ]; norm_num) hμ (by linarith)

/-- Corollary 3.42.8 (1) of the handbook (the shape of a branch with two rises). Let a branch
have a rise at the step `n₀` and a later rise at the step `n₁`. Let the first rise be a point
rise with the inputs of Lemma 3.40.8: `δ = δ(ξ_(n₀))` is an integer `d`, `ω = δ - M - S_0`,
`ω' ≤ δ' - (δ - 1) - S_0`, `δ' ≤ 2δ - 1 - θ`, with `θ > 0` (Proposition 3.42.6 (1)) and
`μ_j(ξ_(n₀+1)) ≥ δ - 1`. Then `d ≥ 2`, `δ < δ' < 2δ - 1`, and if `δ'` is an integer, then
`d ≥ 3` and `δ' ≤ 2δ - 2`. -/
theorem IsBranch.shape_of_two_rises (h : IsBranch ξ N) {n₀ n₁ : ℕ} (h01 : n₀ < n₁)
    (h1N : n₁ < N) (hr₀ : IsRise ξ n₀) (hr₁ : IsRise ξ n₁) {d : ℤ} (hd : (ξ n₀).δ = d)
    {M θ S₀ : ℝ} (hω : (ξ n₀).ω = (ξ n₀).δ - M - S₀)
    (hω' : (ξ (n₀ + 1)).ω ≤ (ξ (n₀ + 1)).δ - ((ξ n₀).δ - 1) - S₀)
    (hup : (ξ (n₀ + 1)).δ ≤ 2 * (ξ n₀).δ - 1 - θ) (hθ : 0 < θ) {j : σ}
    (hμ : (ξ n₀).δ - 1 ≤ (ξ (n₀ + 1)).μ j) :
    2 ≤ d ∧ (ξ n₀).δ < (ξ (n₀ + 1)).δ ∧ (ξ (n₀ + 1)).δ < 2 * (ξ n₀).δ - 1 ∧
      ∀ e : ℤ, (ξ (n₀ + 1)).δ = e → 3 ≤ d ∧ (ξ (n₀ + 1)).δ ≤ 2 * (ξ n₀).δ - 2 := by
  have hd1 : (1 : ℝ) ≤ d := hd ▸ h.one_le_δ n₀ (by omega)
  have hd1' : (1 : ℤ) ≤ d := by exact_mod_cast hd1
  -- `δ ≠ 1`, by the trap
  have hne1 : d ≠ 1 := by
    rintro rfl
    have := (h.shift (m := n₀) (by omega)).not_isRise_of_δ_eq_one (by simpa using hd) 0
      (by omega)
    exact this hr₀
  -- `δ' > δ`, by Corollary 3.42.7
  have hgt : (ξ n₀).δ < (ξ (n₀ + 1)).δ := by
    by_contra hle
    push Not at hle
    obtain ⟨r, hr⟩ : ∃ r, n₁ = n₀ + 1 + r := ⟨n₁ - (n₀ + 1), by omega⟩
    have := (h.shift (m := n₀ + 1) (by omega)).not_isRise_of_le hd hμ hle r (by omega)
    apply this
    rw [hr] at hr₁
    exact hr₁
  have h2 : 2 ≤ d := by omega
  refine ⟨h2, hgt, by linarith, fun e he => ?_⟩
  obtain ⟨-, hle, -⟩ := Singularity.OneRise.le_two_mul_sub_two_of_rise hd he hω hω' hup hr₀ hθ
  refine ⟨?_, hle⟩
  have : (d : ℝ) < 2 * d - 2 := by rw [← hd]; linarith
  have : (2 : ℝ) < d := by linarith
  have : (2 : ℤ) < d := by exact_mod_cast this
  omega

/-- Corollary 3.42.8 (2) of the handbook. Under the hypotheses of `shape_of_two_rises`, let
`δ = 2` and let `j ∈ E(ξ_(n₀+1))` (the handbook has `E' = {j} ⊔ E_0`). Then `δ' ∈ (2, 3)` is not
an integer, the step at `ξ_(n₀+1)` is the divisorial step at `j`, and the next point `ξ''` has
`δ'' = δ' - 1 ∈ (1, 2)`, `ω'' = ω'`, `E'' = E'`, and all its `μ_l` are less than `1`. So the rule
takes exactly one divisorial step after the first rise. -/
theorem IsBranch.shape_of_two_rises_two (h : IsBranch ξ N) {n₀ n₁ : ℕ} (h01 : n₀ < n₁)
    (h1N : n₁ < N) (hr₀ : IsRise ξ n₀) (hr₁ : IsRise ξ n₁) (hd : (ξ n₀).δ = 2)
    {M θ S₀ : ℝ} (hω : (ξ n₀).ω = (ξ n₀).δ - M - S₀)
    (hω' : (ξ (n₀ + 1)).ω ≤ (ξ (n₀ + 1)).δ - ((ξ n₀).δ - 1) - S₀)
    (hup : (ξ (n₀ + 1)).δ ≤ 2 * (ξ n₀).δ - 1 - θ) (hθ : 0 < θ) {j : σ}
    (hμ : (ξ n₀).δ - 1 ≤ (ξ (n₀ + 1)).μ j) (hj : j ∈ (ξ (n₀ + 1)).E) :
    (∀ e : ℤ, (ξ (n₀ + 1)).δ ≠ e) ∧ 2 < (ξ (n₀ + 1)).δ ∧ (ξ (n₀ + 1)).δ < 3 ∧
      ξ (n₀ + 2) = (ξ (n₀ + 1)).divStep j ∧ (∀ l, (ξ (n₀ + 2)).μ l < 1) ∧
      (ξ (n₀ + 2)).δ = (ξ (n₀ + 1)).δ - 1 ∧ (ξ (n₀ + 2)).ω = (ξ (n₀ + 1)).ω ∧
      (ξ (n₀ + 2)).E = (ξ (n₀ + 1)).E := by
  obtain ⟨-, hgt, hlt, hint⟩ := h.shape_of_two_rises (d := 2) h01 h1N hr₀ hr₁
    (by rw [hd]; norm_num) hω hω' hup hθ hμ
  rw [hd] at hgt hlt hμ
  norm_num at hlt hμ
  have hnint : ∀ e : ℤ, (ξ (n₀ + 1)).δ ≠ e := fun e he => by
    have := (hint e he).1
    omega
  -- the step at `ξ'` is divisorial, so the second rise is later
  obtain ⟨l, hl, hstep⟩ := h.divisorial (n₀ + 1) (by omega) ⟨j, hμ⟩
  have hn1 : n₀ + 1 < n₁ := by
    rcases (Nat.succ_le_of_lt h01).lt_or_eq with h' | h'
    · exact h'
    · subst h'
      exact absurd hr₁ (not_isRise_of_divStep hl hstep)
  -- no second divisorial step, since it would give `δ < 1`
  have hall : ∀ l', (ξ (n₀ + 2)).μ l' < 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨l', -, hstep'⟩ := h.divisorial (n₀ + 2) (by omega) hc
    have h1 := h.one_le_δ (n₀ + 3) (by omega)
    rw [hstep', Data.divStep_δ, hstep, Data.divStep_δ] at h1
    linarith
  -- the step is at `j`
  have hlj : l = j := by
    by_contra hlj
    have := hall j
    rw [hstep, Data.divStep_μ_of_ne _ (Ne.symm hlj)] at this
    linarith
  subst hlj
  refine ⟨hnint, by linarith, hlt, hstep, hall, by rw [hstep, Data.divStep_δ], ?_, ?_⟩
  · rw [hstep, Data.ω_divStep_of_mem _ hj]
  · rw [hstep]
    exact Finset.insert_eq_of_mem hj

end Branch

end Singularity.SlopeData
