/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitness
import Singularity.Frames.FlowDivisibility
import Singularity.Frames.StableIntegralClosure
import Singularity.Frames.TorusStalk

/-!
# Integrality of the scaled flows and of the scaled expansion

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `A` satisfy the chain conditions, and let `a` generate the boundary `π` at a point `z`. The flow `θ_i` as the frame reads it at `z` (`Singularity.LinkFrame.chainAt`), scaled by `a` to the power of its level `N_i`, maps `a` to a series with coefficients in `a 𝒪_{X,z}` (`Singularity.LinkFrame.ChainConditions.coeffsIn_span_scaledFlow`).

For a torus expansion `τ`, the scaled expansion `Θ♮(f)` of a germ `f` at `z` then has germ coefficients (`Singularity.LinkFrame.ChainConditions.coeffsIn_scaledExpansion`). More generally, if `I` is an ideal of `𝒪_{X,z}` whose elements the scaled flows and `τ` map to series with coefficients in `I`, then `Θ♮(f)` has coefficients in `I` for every `f ∈ I` (`Singularity.LinkFrame.ChainConditions.exists_coeff_scaledExpansion_mem`). The proof goes by induction along the word of the chain (`Singularity.LinkFrame.iterCoeff_induction`): if `a^n h ∈ I`, then `a^(n + N_i m) θ_{i,m}(h) ∈ I`, since `θ_i(a)(a^(N_i) T) = a U` with `U` a unit series of germs.

## The proof

Where `θ_i` is not read at `z`, the frame reads it as the constant embedding, and the series is `a`. Otherwise the constant term is `a`. Fix `m ≥ 1`.

* If `z` is off the boundary, `a` is a unit, and `a^(N m) θ_{i,m}(a)` lies in `𝒪_{X,z}` by integrality of level `N` (`LinkFrame.IsIntegralFlow`).
* If `z` is on the boundary and `a ≠ 0`, condition (C3) of the frame gives `|θ_{i,m}(a)|_w ≤ |π|_w / Λ_i^m = e^(N m - 1)` at every point `w` of the link centred at `z`, since `Λ_i = e^(-N)`. With `|a|_w = e^(-1)`, the quotient `θ_{i,m}(a) / a` has `|θ_{i,m}(a) / a|_w ≤ e^(N m)`. Since `𝒪_{X,z}` is normal, `a^(N m) θ_{i,m}(a) / a` lies in `𝒪_{X,z}` (`Singularity.BethPoint.exists_algebraMap_eq_mul_pow_of_normLE`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **The scaled flows preserve the boundary.** Under the chain conditions, for a generator `a` of the boundary `π` at `z`, the series `θ_i(a)(a^(N_i) T)`, where `θ_i` is the flow as the frame reads it at `z` (`LinkFrame.chainAt`) and `N_i` is its level, has coefficients in `a 𝒪_{X,z}`. Where `θ_i` is not read at `z`, the series is `a`. -/
theorem ChainConditions.coeffsIn_span_scaledFlow (hA : A.ChainConditions) {z : A.X}
    {a : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    (i : Fin A.chainLength) :
    CoeffsIn (Ideal.span {a})
      (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
        (A.chainAt z i (algebraMap _ A.X.functionField a))) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  by_cases hzi : InDom A.flowDomain i z
  swap
  · intro m
    rw [chainAt_apply_of_not_inDom hzi, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hm
    · exact ⟨a, Ideal.mem_span_singleton_self a, by rw [hm, pow_zero, one_mul]⟩
    · exact ⟨0, Ideal.zero_mem _, by rw [map_zero, mul_zero]⟩
  rw [chainAt_apply_of_inDom hzi]
  obtain ⟨N, hN⟩ := hA.integral i
  rw [level_eq_of_isIntegralFlow hN]
  intro m
  rw [PowerSeries.coeff_rescale, ← pow_mul]
  by_cases hz : z ∈ A.boundary.support
  swap
  · have hu : Ideal.span {a} = ⊤ := ha ▸ stalkIdeal_eq_top_of_notMem hz
    obtain ⟨r, hr⟩ := hN.chainAt z a ha a m
    rw [chainAt_apply_of_inDom hzi] at hr
    exact ⟨r, hu ▸ Submodule.mem_top, hr⟩
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨0, Ideal.zero_mem _, by simp⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨a, Ideal.mem_span_singleton_self a, ?_⟩
    rw [mul_zero, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      A.constantCoeff_flow]
  have hK : algebraMap _ A.X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  have hbound : ∀ w : LinkPoint A.X A.boundary, w.centre = z →
      w.NormLE (PowerSeries.coeff m (A.flow i (algebraMap _ A.X.functionField a)) *
        (algebraMap _ A.X.functionField a)⁻¹) (Real.exp (N * m)) := by
    intro w hw
    subst hw
    have h1 := A.flow_boundary.apply (i := i) (w := w) hzi a
      (ha ▸ Ideal.mem_span_singleton_self a) m hm
    have hs := w.seminorm_eq_exp_of_stalkIdeal_eq ha
    have h2 : w.NormLE (algebraMap _ A.X.functionField a)⁻¹ (Real.exp 1) :=
      ⟨1, a, by rw [hs]; exact Real.exp_pos _, by rw [map_one, inv_mul_cancel₀ hK],
        by rw [hs, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; exact w.le_one 1⟩
    refine (h1.mul h2).mono (le_of_eq ?_)
    rw [w.idealNorm_boundary, hN.1, ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨y, hy⟩ := BethPoint.exists_algebraMap_eq_mul_pow_of_normLE (A.isIntegrallyClosed z) hz
    ha ha0 (Real.exp_pos _) hbound (a := N * m) (by rw [Real.log_exp]; push_cast; rfl)
  refine ⟨a * y, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a), ?_⟩
  rw [map_mul, hy]
  field_simp

section Series

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- **Clearing a power of `a`.** Let `Φ : K → B` be a ring map and `M : B' → B` a ring map with `Φ(a) = c M(V)` for a unit `V` and `Φ(g) = M(G)`. If `g = a^n h` in `K`, then `c^n Φ(h) = M(G V^(-n))`. -/
theorem mul_pow_eq_map_of_unit {B B' : Type*} [CommRing B] [CommRing B'] (Φ : K →+* B)
    (M : B' →+* B) {a g : R} {c : B} {V G : B'} (hV : IsUnit V)
    (ha : Φ (algebraMap R K a) = c * M V) (hG : Φ (algebraMap R K g) = M G) {h : K} {n : ℕ}
    (hg : algebraMap R K g = algebraMap R K a ^ n * h) :
    c ^ n * Φ h = M (G * (↑hV.unit⁻¹ : B') ^ n) := by
  have hVW : M V * M ↑hV.unit⁻¹ = 1 := by rw [← map_mul, IsUnit.mul_val_inv, map_one]
  rw [map_mul, map_pow, ← hG, hg, map_mul, map_pow, ha]
  calc c ^ n * Φ h = c ^ n * Φ h * (M V * M ↑hV.unit⁻¹) ^ n := by rw [hVW, one_pow, mul_one]
    _ = (c * M V) ^ n * Φ h * M ↑hV.unit⁻¹ ^ n := by ring

/-- A series over `K` with coefficients in `a R` and constant term `a` is `a` times a unit series over `R`. -/
theorem exists_isUnit_eq_C_mul_map_of_coeffsIn (hinj : Function.Injective (algebraMap R K))
    {a : R} {F : PowerSeries K} (hF : CoeffsIn (Ideal.span {a}) F)
    (h0 : PowerSeries.constantCoeff F = algebraMap R K a) :
    ∃ V : PowerSeries R, IsUnit V ∧
      F = PowerSeries.C (algebraMap R K a) * PowerSeries.map (algebraMap R K) V := by
  by_cases ha : algebraMap R K a = 0
  · refine ⟨1, isUnit_one, PowerSeries.ext fun m => ?_⟩
    obtain ⟨y, hy, e⟩ := hF m
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [ha, map_zero, zero_mul, map_zero, ← e, map_mul, ha, mul_zero]
  choose y hy e using hF
  choose u hu using fun m => Ideal.mem_span_singleton'.1 (hy m)
  have hV : F = PowerSeries.C (algebraMap R K a) *
      PowerSeries.map (algebraMap R K) (PowerSeries.mk u) := by
    refine PowerSeries.ext fun m => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk, ← e, ← hu,
      map_mul, mul_comm]
  refine ⟨_, PowerSeries.isUnit_iff_constantCoeff.2 ?_, hV⟩
  have h0' := congrArg PowerSeries.constantCoeff hV
  rw [h0, map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_mk] at h0'
  have h1 : algebraMap R K (u 0) = 1 := mul_left_cancel₀ ha (h0'.symm.trans (mul_one _).symm)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
    hinj (h1.trans (map_one _).symm)]
  exact isUnit_one

end Series

section Word

variable {K : Type*} [CommRing K]

/-- **Induction along a word of flows.** Let `P n h` be a property of `n : ℕ` and `h ∈ K` such that `P n h` implies `P (n + N_i m) θ_{i,m}(h)` for every flow `θ_i` and every `m`. Then `P n h` implies `P (n + ∑ N_i α_i)` of the iterated coefficient of `h` at `α`. -/
theorem iterCoeff_induction {P : ℕ → K → Prop} : ∀ {r : ℕ} (θ : Fin r → (K →+* PowerSeries K))
    (N : Fin r → ℕ),
    (∀ i (h : K) (n : ℕ), P n h → ∀ m, P (n + N i * m) (PowerSeries.coeff m (θ i h))) →
    ∀ (α : Fin r → ℕ) (h : K) (n : ℕ), P n h → P (n + ∑ i, N i * α i) (iterCoeff θ α h)
  | 0, θ, N, _, α, h, n, hh => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hh
  | r + 1, θ, N, hstep, α, h, n, hh => by
    have h1 := iterCoeff_induction (Fin.tail θ) (Fin.tail N) (fun i => hstep i.succ)
      (Fin.tail α) h n hh
    have hs : n + ∑ i, N i * α i = n + ∑ i, Fin.tail N i * Fin.tail α i + N 0 * α 0 := by
      simp only [Fin.sum_univ_succ, Fin.tail]
      ring
    rw [hs]
    exact hstep 0 _ _ h1 (α 0)

end Word

variable {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- **One flow of the chain.** Under the chain conditions, let `a` generate the boundary at `z`, and let `I` be an ideal of `𝒪_{X,z}` such that the scaled flow `S` of `θ_i`, read at `z`, maps every element of `I` to a series with coefficients in `I`. If `a^n h` lies in `I`, then so does `a^(n + N_i m) θ_{i,m}(h)`, where `N_i` is the level of `θ_i`. Indeed `S(a) = a U` with `U` a unit series of germs (`ChainConditions.coeffsIn_span_scaledFlow`), so `a^n S(h) = S(a^n h) U^(-n)`. -/
theorem ChainConditions.exists_scaledFlow_step (hA : A.ChainConditions) {z : A.X}
    {a : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    (i : Fin A.chainLength) {I : Ideal (A.X.presheaf.stalk z)}
    (hI : ∀ g ∈ I, CoeffsIn I (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
      (A.chainAt z i (algebraMap _ _ g))))
    {h : A.X.functionField} {n : ℕ}
    (hh : ∃ g ∈ I, algebraMap _ A.X.functionField g = algebraMap _ _ a ^ n * h) (m : ℕ) :
    ∃ g ∈ I, algebraMap _ A.X.functionField g =
      algebraMap _ _ a ^ (n + A.level i * m) * PowerSeries.coeff m (A.chainAt z i h) := by
  obtain ⟨g, hgI, hg⟩ := hh
  have hinj := IsFractionRing.injective (A.X.presheaf.stalk z) A.X.functionField
  obtain ⟨V, hV, hΦa⟩ := exists_isUnit_eq_C_mul_map_of_coeffsIn hinj
    (hA.coeffsIn_span_scaledFlow ha i) (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
        one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_chainAt])
  choose r hrI hr using hI g hgI
  have hG : ((PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)).comp
      (A.chainAt z i))
      (algebraMap _ _ g) = PowerSeries.map (algebraMap _ _) (PowerSeries.mk r) := by
    refine PowerSeries.ext fun m => ?_
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, hr, RingHom.comp_apply]
  have e := congrArg (PowerSeries.coeff m) (mul_pow_eq_map_of_unit
    ((PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)).comp (A.chainAt z i))
    (PowerSeries.map (algebraMap _ _)) hV hΦa hG hg)
  rw [← map_pow PowerSeries.C, PowerSeries.coeff_C_mul, RingHom.comp_apply,
    PowerSeries.coeff_rescale, PowerSeries.coeff_map] at e
  refine ⟨_, ?_, e.symm.trans (by rw [pow_add, pow_mul, mul_assoc])⟩
  rw [PowerSeries.coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (by rw [PowerSeries.coeff_mk]; exact hrI _)

/-- **The scaled expansion along an ideal.** Under the chain conditions, let `τ` be a torus expansion, `a` a generator of the boundary at `z`, and `I` an ideal of `𝒪_{X,z}` such that the scaled flows read at `z` and `τ` map elements of `I` to series with coefficients in `I`. Then every coefficient of the scaled expansion `Θ♮(f)` along the chain read at `z` of an element `f` of `I` lies in `I`. Along the word `α` of the chain, `a^(∑ N_i α_i)` times the iterated coefficient lies in `I` (`iterCoeff_induction`, `ChainConditions.exists_scaledFlow_step`). Then `τ(a) = a V` with `V` a unit series of germs (`Frames/TorusStalk.lean`), so `a^K τ(h) = τ(g) V^(-K)`. -/
theorem ChainConditions.exists_coeff_scaledExpansion_mem (hA : A.ChainConditions)
    (hτ : A.IsTorusExpansion τ) {z : A.X} {a : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) {I : Ideal (A.X.presheaf.stalk z)}
    (hI : ∀ i, ∀ g ∈ I, CoeffsIn I
      (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
        (A.chainAt z i (algebraMap _ _ g))))
    (hIτ : ∀ g ∈ I, ∀ d, ∃ y ∈ I,
      algebraMap _ A.X.functionField y = MvPowerSeries.coeff d (τ (algebraMap _ _ g)))
    {f : A.X.presheaf.stalk z} (hf : f ∈ I) (d : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ) :
    ∃ g ∈ I, algebraMap _ _ g = MvPowerSeries.coeff d
      (A.scaledExpansion τ (algebraMap _ _ a) (algebraMap _ _ f) (A.chainAt z)) := by
  obtain ⟨g, hgI, hg⟩ := iterCoeff_induction
    (P := fun n h => ∃ g ∈ I, algebraMap _ A.X.functionField g = algebraMap _ _ a ^ n * h)
    (A.chainAt z) A.level (fun i _ _ hh m => hA.exists_scaledFlow_step ha i (hI i) hh m)
    (Finsupp.sumFinsuppEquivProdFinsupp d).2 (algebraMap _ A.X.functionField f) 0
    ⟨f, hf, by rw [pow_zero, one_mul]⟩
  rw [zero_add] at hg
  obtain ⟨V, hV, hτa⟩ := hτ.exists_isUnit_eq_C_mul_map ha
  obtain ⟨G, hGI, hG⟩ : ∃ G : MvPowerSeries (Fin A.rank) (A.X.presheaf.stalk z),
      (∀ d, MvPowerSeries.coeff d G ∈ I) ∧ ∀ d, algebraMap _ A.X.functionField
        (MvPowerSeries.coeff d G) = MvPowerSeries.coeff d (τ (algebraMap _ _ g)) := by
    choose G hGI hG using hIτ g hgI
    exact ⟨G, hGI, hG⟩
  have hG' : τ (algebraMap _ _ g) = MvPowerSeries.map (algebraMap _ _) G :=
    MvPowerSeries.ext fun d => by rw [MvPowerSeries.coeff_map, hG]
  have e := congrArg (MvPowerSeries.coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1)
    (mul_pow_eq_map_of_unit τ (MvPowerSeries.map (algebraMap _ _)) hV hτa hG' hg)
  rw [← map_pow MvPowerSeries.C, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map] at e
  refine ⟨_, ?_, e.symm⟩
  classical
  rw [MvPowerSeries.coeff_mul]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_right _ _ (hGI p.1)

/-- **Integrality of the scaled expansion** (item PC.9, step 3). Under the chain conditions, let `τ` be a torus expansion and `a` a generator of the boundary at `z`. Then every coefficient of the scaled expansion `Θ♮(f)` of a germ `f` at `z`, along the chain as the frame reads it at `z` (`LinkFrame.chainAt`), is a germ at `z`: take `I = 𝒪_{X,z}` in `ChainConditions.exists_coeff_scaledExpansion_mem`, where the scaled flows are integral by the chain conditions and the coefficients of `τ` are germs (`IsTorusExpansion.exists_coeff_stalk`). -/
theorem ChainConditions.coeffsIn_scaledExpansion (hA : A.ChainConditions)
    (hτ : A.IsTorusExpansion τ) {z : A.X} {a : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) (f : A.X.presheaf.stalk z)
    (d : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ) :
    ∃ g : A.X.presheaf.stalk z, algebraMap _ _ g = MvPowerSeries.coeff d
      (A.scaledExpansion τ (algebraMap _ _ a) (algebraMap _ _ f) (A.chainAt z)) := by
  obtain ⟨g, -, hg⟩ := hA.exists_coeff_scaledExpansion_mem hτ ha (I := ⊤) (fun i g _ m => by
      obtain ⟨N, hN⟩ := hA.integral i
      obtain ⟨r, hr⟩ := hN.chainAt z a ha g m
      refine ⟨r, Submodule.mem_top, ?_⟩
      rw [hr, PowerSeries.coeff_rescale, level_eq_of_isIntegralFlow hN, ← pow_mul])
    (fun g _ d => by
      obtain ⟨y, hy⟩ := hτ.exists_coeff_stalk g d
      exact ⟨y, Submodule.mem_top, hy⟩) Submodule.mem_top d
  exact ⟨g, hg⟩

/-- A check of the statement: for a frame with the chain conditions, the scaled flow of a generator of the boundary has its constant term in `a 𝒪_{X,z}`. -/
example (hA : A.ChainConditions) {z : A.X} {a : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) (i : Fin A.chainLength) :
    ∃ y ∈ Ideal.span {a}, algebraMap _ A.X.functionField y =
      PowerSeries.coeff 0 (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
        (A.chainAt z i (algebraMap _ A.X.functionField a))) :=
  hA.coeffsIn_span_scaledFlow ha i 0

/-- A check of `coeffsIn_scaledExpansion`: the constant term of the scaled expansion of a germ is a germ. -/
example (hA : A.ChainConditions) (hτ : A.IsTorusExpansion τ) {z : A.X}
    {a : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    (f : A.X.presheaf.stalk z) :
    ∃ g : A.X.presheaf.stalk z, algebraMap _ _ g = MvPowerSeries.coeff 0
      (A.scaledExpansion τ (algebraMap _ _ a) (algebraMap _ _ f) (A.chainAt z)) :=
  hA.coeffsIn_scaledExpansion hτ ha f 0

end LinkFrame

end Singularity
