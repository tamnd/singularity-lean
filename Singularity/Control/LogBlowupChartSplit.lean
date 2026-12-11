/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ClassFan
import Singularity.Control.LogBlowupChartCone
import Singularity.Control.LogChartSplit

/-!
# The class zero split of the chart of a log blowup at a prime

This file proves the toric half of part 2 of (DS.3c) of the plan for P2
(`LinkFrame.CubeSliceGluing`, item PC.5c.2 of issue #1432). Let `C` be a log chart with monoid
`Q = S_σ`, let `F` be free coordinates of `σ`, and let `B_j` be a chart of the log blowup along
the class product `𝓘 = ∏_{c ≠ 0} I^{(c)}`, with exponents `q_i = ∑_{c ≠ 0} g_c` as in (DS.1). At a
prime `𝔮` of `B_j`, the monoid of the chart is `Q' = φ(P_j)` (`LogBlowup.chartAtMonoid`), with
`P_j = S_{τ_j}` and `φ` the projection with kernel the lattice `L` of the face of `𝔮`.

The claim is that `Q' ≅ Q'' × ℕ^m`, where the `m` free coordinates have class `0` up to `L`, and
the boundary monomial `a` of `π` (in `Q`, with `a_k = 0` on `F`) gives an interior element of
`Q''`. This is what dropping the free coordinates from the boundary needs.

## The proof

Let `A` be the set of `l ∈ F` with `e_l ∈ τ_j` and `e_l ⊥ F_𝔮`, the free rays of `τ_j` in the
dual face of `𝔮`. Every element of `L` vanishes at `A`, so `ℓ_l(φ(c)) = c_l` is well defined on
`Q'`, and the classes `z'_l` of (DS.1) give `w_l = φ(z'_l)` with `ℓ_k(w_l) = δ_{kl}`. For
`p ∈ S_{τ_j}`, `p - ∑_{l ∈ A} p_l z'_l ∈ S_{τ_j}` by (DS.1)
(`Toric.ClassFan.sub_sum_smul_classCoord_mem`). So `Singularity.exists_freeSplit` applies.

For the interior element, let `c ∈ P_j` with `c_l = 0` on `A`. A generator `g` of `τ_j` in the
dual face with `⟨a, g⟩ = 0` is supported on `F`, since `a` is interior off `F`. At each `k` with
`g_k > 0`, the ray `e_k` lies in `τ_j`, because the monomials `t^c` of class `c` vanish at `g`
(`Toric.ClassFan.single_mem_normalCone`), and then in the dual face. So `k ∈ A` and
`⟨c, g⟩ = 0`. Moving along an element of the face then puts `N a - c` in `P_j + L`.

## Main results

* `Singularity.Toric.ClassFan.sub_sum_smul_classCoord_mem`: removing free coordinates from a
  monomial of `τ_j`.
* `Singularity.Toric.ClassFan.single_mem_normalCone`: a point of `τ_j` supported on `F` only
  meets free rays of `τ_j`.
* `Singularity.LogBlowup.exists_chartAtMonoid_split`: the split `Q' ≅ Q'' × ℕ^m`.
-/

open scoped Matrix

namespace Singularity

namespace Toric

namespace ClassFan

variable {r : ℕ} {σ : PointedCone ℝ (Fin r → ℝ)} {F : Finset (Fin r)} {e : ℕ} [NeZero e]
  {χ : (Fin r → ℤ) →+ ZMod e} {G : ZMod e → Finset (Fin r → ℤ)} {n : ℕ}
  {q : Fin n → Fin r → ℤ} {j : Fin n} {g : ZMod e → Fin r → ℤ}
  (hF : IsFreeFactor σ F) (hG : IsClassGenerators σ χ G)
  (hq : Set.range q = {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
    m = ∑ c ∈ Finset.univ.erase 0, g c})
  (hg : ∀ c, c ≠ 0 → g c ∈ G c) (hqj : q j = ∑ c ∈ Finset.univ.erase 0, g c)
  {t : Fin r → ℤ} (ht : t ∈ monoid σ) (htF : ∀ k ∈ F, t k = 0) (hχt : χ t = 1)

include hF hG hq hg hqj ht htF hχt in
/-- **Removing free coordinates from a monomial of `τ_j`.** For `p ∈ S_{τ_j}` and a set `A` of
free rays of `τ_j`, `p - ∑_{l ∈ A} p_l z'_l ∈ S_{τ_j}`: its value at `u ∈ τ_j` is the value of
`p` at `u - ∑_{l ∈ A} ⟨z'_l, u⟩ e_l ∈ τ_j`. -/
theorem sub_sum_smul_classCoord_mem (A : Finset (Fin r))
    (hA : ∀ l ∈ A, l ∈ F ∧ (Pi.single l 1 : Fin r → ℝ) ∈ normalCone σ q j) {p : Fin r → ℤ}
    (hp : p ∈ monoid (normalCone σ q j)) :
    p - ∑ l ∈ A, p l • classCoord χ g l ∈ monoid (normalCone σ q j) := by
  refine mem_monoid_iff.mpr fun u hu => ?_
  have h := mem_monoid_iff.mp hp _ (sub_sum_smul_single_mem hF hG hq hg hqj ht htF hχt A hA hu)
  have e1 : pair (u - ∑ l ∈ A, pair u (classCoord χ g l) • Pi.single l 1) p =
      pair u p - ∑ l ∈ A, pair u (classCoord χ g l) * p l := by
    rw [pair_apply, pair_apply, dotProduct_sub, dotProduct_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dotProduct_smul, toReal_dotProduct_single, smul_eq_mul, mul_one]
  have e2 : pair u (p - ∑ l ∈ A, p l • classCoord χ g l) =
      pair u p - ∑ l ∈ A, pair u (classCoord χ g l) * p l := by
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  rw [e2]
  rw [e1] at h
  exact h

omit [NeZero e] in
include hF in
/-- The free rays `e_k`, `k ∈ F`, lie in `σ`. -/
theorem single_mem {k : Fin r} (hk : k ∈ F) :
    (Pi.single k 1 : Fin r → ℝ) ∈ σ := by
  simpa using (hF 0 (zero_mem σ) k hk).2 1 (by simp)

include hq hG in
/-- The exponents `q_i` lie in `S_σ`. -/
theorem mem_monoid_of_mem_range (i : Fin n) : q i ∈ monoid σ := by
  obtain ⟨g', hg', hqi⟩ : q i ∈ {m | ∃ g : ZMod e → Fin r → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c} := hq ▸ Set.mem_range_self i
  rw [hqi]
  exact sum_mem fun c hc => ((hG c).1 _ (hg' c (Finset.ne_of_mem_erase hc))).1

include hF hG hq ht htF hχt in
/-- **Free rays met by a point supported on `F`.** If `u ∈ τ_j` vanishes off `F` and `u_k > 0`,
then `e_k ∈ τ_j`. The class `c` monomials `t^c` vanish at `u`, so `⟨q_j, u⟩ ≤ 0`, which forces
`(q_j)_k = 0`. -/
theorem single_mem_normalCone {u : Fin r → ℝ} (hu : u ∈ normalCone σ q j)
    (huF : ∀ k ∉ F, u k = 0) {k : Fin r} (hk : 0 < u k) :
    (Pi.single k 1 : Fin r → ℝ) ∈ normalCone σ q j := by
  have hσu : u ∈ σ := normalCone_le j hu
  have hkF : k ∈ F := by
    by_contra h
    rw [huF k h] at hk
    exact lt_irrefl _ hk
  have ht0 : pair u t = 0 := by
    rw [pair_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ F
    · simp [toReal, htF i hi]
    · simp [huF i hi]
  have hm : ∀ c, c ≠ 0 → c.val • t ∈ monoid σ ∧ χ (c.val • t) = c := fun c _ =>
    ⟨nsmul_mem ht _, by rw [map_nsmul, hχt, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]⟩
  have h1 := pair_le_pair_sum hG hq hu hm
  rw [map_sum] at h1
  simp only [map_nsmul, ht0, smul_zero, Finset.sum_const_zero] at h1
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ (q j i : ℝ) * u i := by
    intro i _
    by_cases hi : i ∈ F
    · have h2 := mem_monoid_iff.mp (mem_monoid_of_mem_range hG hq j) _ (single_mem hF hi)
      rw [pair_single_left] at h2
      exact mul_nonneg h2 (hF u hσu i hi).1
    · rw [huF i hi, mul_zero]
  have hsum : pair u (q j) = ∑ i, (q j i : ℝ) * u i := rfl
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp
    (le_antisymm (hsum ▸ h1) (Finset.sum_nonneg hterm)) k (Finset.mem_univ k)
  have hqk : (q j k : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right hk.ne'
  refine mem_normalCone.mpr ⟨single_mem hF hkF, fun i => ?_⟩
  have h4 := mem_monoid_iff.mp (mem_monoid_of_mem_range hG hq i) _ (single_mem hF hkF)
  rw [pair_single_left] at h4
  rw [toReal_dotProduct_single, toReal_dotProduct_single, hqk]
  linarith

include hF hG hq ht htF hχt in
/-- A point `u ∈ τ_j` supported on `F` and orthogonal to `f ∈ S_{τ_j}` is orthogonal to `e_k` at
every `k` with `u_k > 0`. -/
theorem apply_eq_zero_of_dotProduct_eq_zero {u : Fin r → ℝ} (hu : u ∈ normalCone σ q j)
    (huF : ∀ k ∉ F, u k = 0) {f : Fin r → ℤ} (hf : f ∈ monoid (normalCone σ q j))
    (hfu : toReal f ⬝ᵥ u = 0) {k : Fin r} (hk : 0 < u k) : f k = 0 := by
  have hσu : u ∈ σ := normalCone_le j hu
  have hterm : ∀ i ∈ Finset.univ, 0 ≤ (f i : ℝ) * u i := by
    intro i _
    by_cases hiF : i ∈ F
    · rcases (hF u hσu i hiF).1.lt_or_eq with hi | hi
      · have h2 := mem_monoid_iff.mp hf _
          (single_mem_normalCone hF hG hq ht htF hχt hu huF hi)
        rw [pair_single_left] at h2
        exact mul_nonneg h2 hi.le
      · rw [← hi, mul_zero]
    · rw [huF i hiF, mul_zero]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hfu k (Finset.mem_univ k)
  exact_mod_cast (mul_eq_zero.mp h3).resolve_right hk.ne'

end ClassFan

end Toric

namespace LogBlowup

open LogChart Toric Toric.ClassFan

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P) {n : ℕ}
  (q : Fin n → C.monoid) (j : Fin n) (𝔮 : Ideal (chartAlg C q j)) [𝔮.IsPrime]

open Classical in
/-- **(DS.3c), the class zero split of the chart at a prime.** Let `Q = S_σ` with free coordinates
`F`, let `t ∈ S_σ` of class `1` vanish on `F`, and let the exponents `q_i` be the sums
`∑_{c ≠ 0} g_c` of class generators, as in (DS.1). Let `a ∈ Q` vanish on `F` and be interior off
`F`: every `u ∈ σ` with `⟨a, u⟩ = 0` is supported on `F`. Then the monoid `Q'` of the chart of
`(B_j)_𝔮` is `Q'' × ℕ^m` for a toric `Q''`, embedded by a linear `ι` on the first factor, the free
generators are `φ(z_k)` up to the lattice `L` of the face, with `z_k` of class `0`, and `φ(a)` comes
from an interior element of `Q''`. -/
theorem exists_chartAtMonoid_split {σ : PointedCone ℝ (Fin C.rank → ℝ)} (hσ : IsToricCone σ)
    (hQ : C.monoid = monoid σ) {F : Finset (Fin C.rank)} (hF : IsFreeFactor σ F) {e : ℕ}
    [NeZero e] (χ : (Fin C.rank → ℤ) →+ ZMod e) {t : Fin C.rank → ℤ} (ht : t ∈ monoid σ)
    (htF : ∀ k ∈ F, t k = 0) (hχt : χ t = 1) (G : ZMod e → Finset (Fin C.rank → ℤ))
    (hG : IsClassGenerators σ χ G)
    (hq : Set.range (fun i => (q i : Fin C.rank → ℤ)) =
      {m | ∃ g : ZMod e → Fin C.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
        m = ∑ c ∈ Finset.univ.erase 0, g c})
    {a : Fin C.rank → ℤ} (ha : a ∈ C.monoid) (haF : ∀ k ∈ F, a k = 0)
    (haσ : ∀ u ∈ σ, toReal a ⬝ᵥ u = 0 → ∀ k ∉ F, u k = 0) :
    ∃ (r m : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (E : Q × (Fin m →₀ ℕ) ≃+ chartAtMonoid C q j 𝔮)
      (ι : (Fin r → ℤ) →+ (Fin (chartAtRank C q j 𝔮) → ℤ)) (z : Fin m → Fin C.rank → ℤ),
      IsToricMonoid Q ∧ chartAtRank C q j 𝔮 = r + m ∧ (∀ b, (E (b, 0) : _ → ℤ) = ι b) ∧
      (∀ k, χ (z k) = 0) ∧
      (∀ k, chartAtSect C q j 𝔮 (E (0, Finsupp.single k 1)) - z k ∈ faceLattice C q j 𝔮) ∧
      ∃ (b : Fin r → ℤ) (hb : IsInteriorElement Q b),
        (E (⟨b, hb.1⟩, 0) : Fin (chartAtRank C q j 𝔮) → ℤ) = chartAtProj C q j 𝔮 a := by
  set qr : Fin n → Fin C.rank → ℤ := fun i => (q i : Fin C.rank → ℤ) with hqr
  have hP : chartMonoid C q j = monoid (normalCone σ qr j) :=
    chartMonoid_eq_monoid_normalCone C q j hσ hQ
  obtain ⟨g, hg, hqj⟩ : qr j ∈ {m | ∃ g : ZMod e → Fin C.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
      m = ∑ c ∈ Finset.univ.erase 0, g c} := hq ▸ Set.mem_range_self j
  -- The free rays `e_l` of `τ_j` in the dual face of `𝔮`.
  set A : Finset (Fin C.rank) := F.filter fun l => (Pi.single l 1 : Fin C.rank → ℝ) ∈
    normalCone σ qr j ∧ ∀ f ∈ face C q j 𝔮, f l = 0 with hA
  have hAF : ∀ l ∈ A, l ∈ F ∧ (Pi.single l 1 : Fin C.rank → ℝ) ∈ normalCone σ qr j :=
    fun l hl => ⟨(Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2.1⟩
  have hLA : ∀ x ∈ faceLattice C q j 𝔮, ∀ l ∈ A, x l = 0 := by
    rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ l hl
    rw [Pi.sub_apply, (Finset.mem_filter.mp hl).2.2 f₁ hf₁, (Finset.mem_filter.mp hl).2.2 f₂ hf₂,
      sub_zero]
  obtain ⟨κ, hκA, hκinj, hκl, hsum⟩ : ∃ κ : Fin A.card → Fin C.rank, (∀ k, κ k ∈ A) ∧
      Function.Injective κ ∧ (∀ l ∈ A, ∃ k, κ k = l) ∧
      ∀ f : Fin C.rank → Fin C.rank → ℤ, ∑ k, f (κ k) = ∑ l ∈ A, f l :=
    ⟨fun k => A.equivFin.symm k, fun k => (A.equivFin.symm k).2,
      Subtype.val_injective.comp A.equivFin.symm.injective,
      fun l hl => ⟨A.equivFin ⟨l, hl⟩, by simp⟩,
      fun f => (Equiv.sum_comp A.equivFin.symm (fun x : A => f x)).trans
        (Finset.sum_coe_sort A f)⟩
  have hsφ : ∀ (c : Fin C.rank → ℤ) k,
      chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 c) (κ k) = c (κ k) := fun c k =>
    sub_eq_zero.mp (hLA _ (sect_proj_sub_mem C q j 𝔮 c) _ (hκA k))
  obtain ⟨ℓ, hℓ_apply⟩ : ∃ ℓ : Fin A.card → (Fin (chartAtRank C q j 𝔮) → ℤ) →+ ℤ,
      ∀ k x, ℓ k x = chartAtSect C q j 𝔮 x (κ k) :=
    ⟨fun k => ((LinearMap.proj (κ k) : (Fin C.rank → ℤ) →ₗ[ℤ] ℤ).comp
      (chartAtSect C q j 𝔮)).toAddMonoidHom, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin A.card → Fin (chartAtRank C q j 𝔮) → ℤ,
      ∀ k, w k = chartAtProj C q j 𝔮 (classCoord χ g (κ k)) := ⟨_, fun _ => rfl⟩
  have hQ'φ : ∀ x ∈ chartAtMonoid C q j 𝔮, ∃ c ∈ chartMonoid C q j, chartAtProj C q j 𝔮 c = x :=
    fun x hx => AddSubmonoid.mem_map.1 hx
  have hzP : ∀ k, classCoord χ g (κ k) ∈ chartMonoid C q j := fun k => by
    rw [hP]
    exact mem_monoid_iff.mpr fun u hu =>
      pair_classCoord_nonneg hF hG hq hg hqj (hAF _ (hκA k)).1 hu
  have hℓw : ∀ k l, ℓ k (w l) = if k = l then 1 else 0 := fun k l => by
    rw [hℓ_apply, hw, hsφ, classCoord_apply hG hq hg hqj ht htF hχt _ (hAF _ (hκA k)).1
      (hAF _ (hκA k)).2]
    exact if_congr (hκinj.eq_iff.trans eq_comm) rfl rfl
  have hℓ : ∀ k, ∀ x ∈ chartAtMonoid C q j 𝔮, 0 ≤ ℓ k x := by
    intro k x hx
    obtain ⟨c, hc, rfl⟩ := hQ'φ x hx
    have hc' : c ∈ monoid (normalCone σ qr j) := hP ▸ hc
    have h := mem_monoid_iff.mp hc' _ (hAF _ (hκA k)).2
    rw [pair_single_left] at h
    rw [hℓ_apply, hsφ]
    exact_mod_cast h
  have hsub : ∀ x ∈ chartAtMonoid C q j 𝔮,
      x - ∑ l, ℓ l x • w l ∈ chartAtMonoid C q j 𝔮 := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := hQ'φ x hx
    have e1 : chartAtProj C q j 𝔮 c - ∑ l, ℓ l (chartAtProj C q j 𝔮 c) • w l =
        chartAtProj C q j 𝔮 (c - ∑ k, c (κ k) • classCoord χ g (κ k)) := by
      rw [map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hℓ_apply, hsφ, hw, map_zsmul]
    have hc' : c ∈ monoid (normalCone σ qr j) := hP ▸ hc
    have h := sub_sum_smul_classCoord_mem hF hG hq hg hqj ht htF hχt A hAF hc'
    rw [← hP] at h
    rw [e1, hsum (fun l => c l • classCoord χ g l)]
    exact proj_mem_chartAtMonoid h
  obtain ⟨r', Q'', E, ι, hQ'', hd, hEι, hE1, -, hint⟩ := exists_freeSplit hℓw
    (isToricMonoid_chartAtMonoid C q j 𝔮)
    (fun l => (hw l).symm ▸ proj_mem_chartAtMonoid (hzP l)) hℓ hsub
  refine ⟨r', A.card, Q'', E, ι, fun k => classCoord χ g (κ k), hQ'', hd, hEι,
    fun k => map_classCoord hG hg _, fun k => ?_, ?_⟩
  · rw [hE1, hw]
    exact sect_proj_sub_mem C q j 𝔮 _
  refine hint _ (proj_mem_chartAtMonoid (monoid_le_chartMonoid C q j ha)) (fun k => ?_) ?_
  · rw [hℓ_apply, hsφ]
    exact haF _ (hAF _ (hκA k)).1
  intro x hx hx0
  obtain ⟨c, hc, rfl⟩ := hQ'φ x hx
  have hcA : ∀ l ∈ A, c l = 0 := fun l hl => by
    obtain ⟨k, rfl⟩ := hκl l hl
    have h := hx0 k
    rwa [hℓ_apply, hsφ] at h
  -- Moving `N a - c` into `P_j` along an element of the face.
  obtain ⟨Gτ, hGτ⟩ := hσ.1.normalCone qr j
  have hPG : chartMonoid C q j = monoid (cone Gτ) := hP.trans (by rw [hGτ])
  have hF' : face C q j 𝔮 ≤ monoid (cone Gτ) := hPG ▸ face_le
  obtain ⟨c₀, hc₀, h1⟩ := exists_mem_one_le_dotProduct hF'
  have haτ : a ∈ monoid (cone Gτ) := hPG ▸ monoid_le_chartMonoid C q j ha
  set N : ℕ := ∑ g ∈ Gτ, (c ⬝ᵥ g).natAbs with hN
  have hm : ∀ g' ∈ Gτ, (∀ f ∈ face C q j 𝔮, f ⬝ᵥ g' = 0) → 0 ≤ (N • a - c) ⬝ᵥ g' := by
    intro g' hg' hface
    have hag := mem_monoid_cone_iff.1 haτ g' hg'
    rw [sub_dotProduct, smul_dotProduct, nsmul_eq_mul]
    rcases hag.lt_or_eq with hpos | hzero
    · have hle : ((c ⬝ᵥ g').natAbs : ℤ) ≤ N := by
        exact_mod_cast Finset.single_le_sum (f := fun g => (c ⬝ᵥ g).natAbs)
          (fun _ _ => Nat.zero_le _) hg'
      have habs : c ⬝ᵥ g' ≤ ((c ⬝ᵥ g').natAbs : ℤ) := Int.le_natAbs
      have hN0 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
      nlinarith
    -- `⟨a, g'⟩ = 0`: `g'` is supported on free rays of `τ_j` in the dual face.
    have hu : toReal g' ∈ normalCone σ qr j := by
      rw [hGτ]
      exact toReal_mem_cone hg'
    have huF : ∀ k ∉ F, toReal g' k = 0 :=
      haσ _ (normalCone_le j hu) (by rw [toReal_dotProduct, ← hzero, Int.cast_zero])
    have hcg : c ⬝ᵥ g' = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 0 < toReal g' k
      · have hkF : k ∈ F := by
          by_contra h
          rw [huF k h] at hk
          exact lt_irrefl _ hk
        have hkA : k ∈ A := Finset.mem_filter.mpr ⟨hkF,
          single_mem_normalCone hF hG hq ht htF hχt hu huF hk, fun f hf =>
            apply_eq_zero_of_dotProduct_eq_zero hF hG hq ht htF hχt hu huF (hP ▸ face_le hf)
              (by rw [toReal_dotProduct, hface f hf, Int.cast_zero]) hk⟩
        rw [hcA k hkA, zero_mul]
      · have h0 : toReal g' k = 0 := by
          by_cases hkF : k ∈ F
          · exact le_antisymm (not_lt.mp hk) (hF _ (normalCone_le j hu) k hkF).1
          · exact huF k hkF
        have h0' : g' k = 0 := by
          have h0'' : ((g' k : ℤ) : ℝ) = 0 := h0
          exact_mod_cast h0''
        rw [h0', mul_zero]
    rw [← hzero, hcg, mul_zero, sub_zero]
  obtain ⟨M, hM⟩ := exists_add_nsmul_mem_monoid_of_one_le (G := Gτ) (F := face C q j 𝔮)
    (fun _ _ h => h c₀ hc₀) h1 hm
  refine ⟨N, ?_⟩
  have hmem : N • a - c + M • c₀ ∈ chartMonoid C q j := hPG ▸ hM
  have e2 : chartAtProj C q j 𝔮 (N • a - c + M • c₀) =
      N • chartAtProj C q j 𝔮 a - chartAtProj C q j 𝔮 c := by
    rw [map_add, map_sub, map_nsmul, map_nsmul,
      (chartAtProj_eq_zero_iff C q j 𝔮 c₀).2 (face_le_faceLattice hc₀), smul_zero, add_zero]
  rw [← e2]
  exact proj_mem_chartAtMonoid hmem

end LogBlowup

end Singularity
