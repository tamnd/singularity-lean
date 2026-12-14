/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ValuedFieldPush
import Singularity.Frames.ChartDescentCentre
import Singularity.Frames.DirectionConclusion
import Singularity.Frames.Hartogs.Preserve
import Singularity.Frames.OneBlowupMain

/-!
# Preservation at the centre of the pushed chart

Statement P (issue #1432), item PC.7f, step (D4). Let `z` be a local ring of the normalized blowup of a normal local subring `R1` of `K` along `F0` in the chart of `j`, with `p^N ∈ F0`, and let `C` be a monomial chart whose ring contains `z`, in which `p` is a monomial, with `C.R ∩ z[1/p] ⊆ z`. A flow `β` that carries `C` and whose coefficients on `R1` lie in `R1[1/p]` keeps `z` and maps every boundary section of `z` to a unit multiple over `z`. This is the Hartogs step with `S = z` and `ξ = C.R`, with three inputs.
* In the ring `C.R` of a monomial chart, a factor of a monomial is a monomial. `C.R` is regular, so factorial, and the monomial coordinates `z_i` are pairwise distinct members of a regular system of parameters, so pairwise distinct primes; a divisor of `z^m` is a unit times a product of the `z_i`.
* Over a perfect field `k` of characteristic `p'`, a flow `θ : K → K⟦X⟧` (a ring map with constant term the identity) is `k`-linear: for `c = d^(p'^n)` one has `θ c = (d + X H)^(p'^n) = c + X^(p'^n) H^(p'^n)` for every `n`. So `θ` is a `k`-algebra map into `K⟦Unit⟧`, the shape of the Hartogs step.
* The series over `z[1/p]` form a ring containing `R1`, `j⁻¹`, the normalized chart ring (`j^m s ∈ R1`) and the needed inverses, so it contains `z`. A boundary section divides a power of `p` in `C.R`, so it is a monomial, and `β` maps monomials to unit multiples.

## Main results

* `IsMonomialChart.isMonomial_of_mul_isMonomial`: a factor in `C.R` of a monomial is a monomial.
* `eq_C_algebraMap_of_perfectField`, `toAlgHomOfPerfectField`: a flow over a perfect field fixes `k`, and is a `k`-algebra map into `K⟦Unit⟧`.
* `preservesRing_of_isPushCarried`: (D4) at the centre `z`.

Both inputs allow characteristic `2`: for `k = F₂`, `K = k(x, y)` and `θ(y) = y + x X`, `θ(x) = x`, the map fixes `F₂`, and in the chart `(x; y)` the factor `x` of `x^2 = x · x` is a monomial.
-/

open MvPowerSeries

universe u

namespace Singularity.Charts.ValuedField

variable {k L : Type u} [Field k] [Field L] [Algebra k L] {v : AbsValue k L} {C : Chart k L}

/-- **Divisors of monomials.** Let `C` be a monomial chart. If `f, g` lie in the ring `R` of `C` and `f g` is a monomial of `C`, then `f` is a monomial of `C`. The ring `R` is regular, so factorial, and the monomial coordinates `z_i` are pairwise distinct members of a regular system of parameters, so pairwise distinct primes; a divisor of `z^m` is a unit times a product of the `z_i`. -/
theorem IsMonomialChart.isMonomial_of_mul_isMonomial (hC : IsMonomialChart v C) {f g : L}
    (hf : f ∈ chartRing v C) (hg : g ∈ chartRing v C) (hfg : IsMonomial v C (f * g)) :
    IsMonomial v C f := by
  classical
  have hC' := hC.toIsRegularLocalChart
  have := hC'.model.1.2
  have := hC'.isRegularLocalRing_centerRing
  set B := centerRing v.ring hC'.model.2
  have := Algebra.isDomain_of_isRegularLocalRing B
  have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing B
  have hB : ∀ x, x ∈ B ↔ x ∈ chartRing v C := fun x => hC'.mem_centerRing_iff
  obtain ⟨hzy, hcard⟩ := hC'.span_eq_and_dim
  let z : Fin C.r → B := fun i => ⟨C.z i, (hB _).2 (hC'.z_mem i)⟩
  have hzc : ∀ i, ((z i : B) : L) = C.z i := fun _ => rfl
  have hz0 := hC'.z_ne_zero
  have hprime : ∀ i, Prime (z i) := fun i => by
    have hq := Algebra.isPrime_and_height_span_image _ hzy hcard {Sum.inl i}
    rw [Set.image_singleton, Sum.elim_inl] at hq
    exact (Ideal.span_singleton_prime fun h => hz0 i (congrArg Subtype.val h)).1 hq.1
  have hzinj : Function.Injective z := fun i j h => by
    have h' : C.z i = C.z j := congrArg Subtype.val h
    exact hC.log_linearIndependent.injective (by simp only [h'])
  obtain ⟨e, he, m, hm⟩ := hfg
  let e' : B := ⟨e, (hB _).2 he.1⟩
  have he' : IsUnit e' := isUnit_iff_exists_inv.2
    ⟨⟨e⁻¹, (hB _).2 he.2.2⟩, Subtype.ext (mul_inv_cancel₀ he.2.1)⟩
  let n : Fin C.r → ℕ := fun i => (-m i).toNat
  let q : Fin C.r → ℕ := fun i => (m i).toNat
  have hkey : (⟨f, (hB _).2 hf⟩ : B) * (⟨g, (hB _).2 hg⟩ * ∏ i, z i ^ n i) =
      e' * ∏ i, z i ^ q i := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc]
    rw [← mul_assoc, hm, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hz0 i)]
    congr 1
    simp only [n, q]
    omega
  have hf0 : (⟨f, (hB _).2 hf⟩ : B) ≠ 0 := fun h0 => by
    have h := congrArg Subtype.val hkey
    rw [h0, zero_mul] at h
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc,
      ZeroMemClass.coe_zero] at h
    exact mul_ne_zero he.2.1 (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz0 i)) h.symm
  let t : Finset B := Finset.univ.image z
  have ht : ∀ x ∈ t, Prime x := by
    simp only [t, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩
    exact hprime i
  have hprod : ∀ a : B → ℕ, ∏ x ∈ t, x ^ a x = ∏ i, z i ^ a (z i) := fun a =>
    Finset.prod_image fun i _ j _ h => hzinj h
  have hdvd : (⟨f, (hB _).2 hf⟩ : B) ∣ (∏ x ∈ t, x) ^ (∑ i, q i) := by
    have h1 : (⟨f, (hB _).2 hf⟩ : B) ∣ ∏ i, z i ^ q i :=
      (he'.dvd_mul_left).1 (Dvd.intro _ hkey)
    refine h1.trans ?_
    rw [← Finset.prod_pow, hprod fun _ => ∑ i, q i]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i))
  obtain ⟨a, u, hu⟩ := OneBlowup.associated_prod_pow_of_dvd ht hf0 hdvd
  have hfu : f = ((u⁻¹ : Bˣ) : B) * ∏ i, C.z i ^ a (z i) := by
    have h := (Units.eq_mul_inv_iff_mul_eq u).2 hu
    rw [hprod a, mul_comm _ ((u⁻¹ : Bˣ) : B)] at h
    have h2 := congrArg Subtype.val h
    simpa only [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, hzc]
      using h2
  have hinv : (((u⁻¹ : Bˣ) : B) : L) * ((u : B) : L) = 1 := congrArg Subtype.val u.inv_mul
  refine ⟨((u⁻¹ : Bˣ) : B), ⟨(hB _).1 ((u⁻¹ : Bˣ) : B).2, fun h => (u⁻¹).ne_zero (Subtype.ext h),
    ?_⟩, fun i => (a (z i) : ℤ), ?_⟩
  · rw [inv_eq_of_mul_eq_one_right hinv]
    exact (hB _).1 (u : B).2
  · rw [hfu]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (zpow_natCast _ _).symm)

end Singularity.Charts.ValuedField

namespace Singularity.Hartogs

open Charts.ValuedField

section Perfect

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [PerfectField k]
  {θ : K →+* PowerSeries K} (hθ0 : ∀ f, PowerSeries.constantCoeff (θ f) = f)
include hθ0

/-- **A flow over a perfect field fixes the constants.** If `k` is perfect of characteristic `p'` and `θ : K → K⟦X⟧` is a ring map with constant term the identity, then `θ c = c` for `c ∈ k`: write `c = d^(p'^n)` with `p'^n` above a given degree `e ≥ 1`; then `θ c = (d + X H)^(p'^n) = c + X^(p'^n) H^(p'^n)` has no coefficient in degree `e`. -/
theorem eq_C_algebraMap_of_perfectField (p' : ℕ) [Fact p'.Prime] [CharP k p'] (c : k) :
    θ (algebraMap k K c) = PowerSeries.C (algebraMap k K c) := by
  have : CharP K p' := charP_of_injective_algebraMap (algebraMap k K).injective p'
  have : CharP (PowerSeries K) p' :=
    charP_of_injective_algebraMap (algebraMap K (PowerSeries K)).injective p'
  ext e
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hθ0, PowerSeries.coeff_zero_C]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, e < p' ^ n :=
      ⟨e, Nat.lt_pow_self (n := e) (Fact.out : p'.Prime).one_lt⟩
    set d := (iterateFrobeniusEquiv k p' n).symm c
    have hc : c = d ^ p' ^ n := by
      rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
    obtain ⟨H, hH⟩ : PowerSeries.X ∣ θ (algebraMap k K d) - PowerSeries.C (algebraMap k K d) := by
      rw [PowerSeries.X_dvd_iff, map_sub, hθ0, PowerSeries.constantCoeff_C, sub_self]
    have hG : θ (algebraMap k K d) = PowerSeries.C (algebraMap k K d) + PowerSeries.X * H := by
      rw [← hH]
      ring
    have key : θ (algebraMap k K c) =
        PowerSeries.C (algebraMap k K c) + PowerSeries.X ^ p' ^ n * H ^ p' ^ n := by
      rw [hc, map_pow, map_pow, hG, add_pow_char_pow, mul_pow, map_pow]
    rw [key, map_add, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    exacts [absurd h (by omega), add_zero _]

/-- A flow over a perfect field of characteristic `p'`, as a `k`-algebra map into `K⟦Unit⟧`. -/
noncomputable def toAlgHomOfPerfectField (p' : ℕ) [Fact p'.Prime] [CharP k p'] :
    K →ₐ[k] MvPowerSeries Unit K :=
  { θ with
    commutes' := fun c => by
      rw [MvPowerSeries.algebraMap_apply]
      exact eq_C_algebraMap_of_perfectField hθ0 p' c }

theorem toAlgHomOfPerfectField_apply (p' : ℕ) [Fact p'.Prime] [CharP k p'] (f : K) :
    toAlgHomOfPerfectField (k := k) hθ0 p' f = θ f :=
  rfl

theorem coeff_toAlgHomOfPerfectField (p' : ℕ) [Fact p'.Prime] [CharP k p'] (f : K)
    (d : Unit →₀ ℕ) :
    coeff d (toAlgHomOfPerfectField (k := k) hθ0 p' f) = PowerSeries.coeff (d ()) (θ f) := by
  conv_lhs => rw [Finsupp.unique_single d]
  rfl

end Perfect

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- Series over a subring `A` are closed under finite products. -/
private theorem coeff_prod_mem {A : Subring K} {ι : Type*} (s : Finset ι) {F : ι → PowerSeries K}
    (hF : ∀ i ∈ s, ∀ e, PowerSeries.coeff e (F i) ∈ A) (e : ℕ) :
    PowerSeries.coeff e (∏ i ∈ s, F i) ∈ A := by
  classical
  refine Finset.prod_induction F (fun G => ∀ e, PowerSeries.coeff e G ∈ A) (fun G H hG hH e => ?_)
    (fun e => ?_) hF e
  · rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (hG _) (hH _)
  · rw [PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]

/-- **A carried flow maps monomials to unit multiples.** If `β` carries the monomial chart `C` (clause (3b)), then `β b = b U` with `U` over the ring of `C` and `U(0) = 1` for every monomial `b` of `C`. -/
private theorem exists_eq_mul_of_isPushCarried {v₁ : AbsValue k K} {Cc : Chart k K}
    (hC : IsRegularLocalChart v₁ Cc) {β : K →+* PowerSeries K}
    (hβ0 : ∀ f, PowerSeries.constantCoeff (β f) = f) (hβC : IsPushCarried v₁ Cc β) {b : K}
    (hb : IsMonomial v₁ Cc b) :
    ∃ U : PowerSeries K, (∀ e, PowerSeries.coeff e U ∈ chartRing v₁ Cc) ∧
      PowerSeries.constantCoeff U = 1 ∧ β b = PowerSeries.C b * U := by
  obtain ⟨R, hR⟩ := hC.exists_subring
  have hz0 := hC.z_ne_zero
  let V : Fin Cc.r → PowerSeries K := fun i =>
    PowerSeries.mk fun e => PowerSeries.coeff e (β (Cc.z i)) / Cc.z i
  have hV : ∀ i, β (Cc.z i) = PowerSeries.C (Cc.z i) * V i := fun i => by
    ext e
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, mul_div_cancel₀ _ (hz0 i)]
  have hprod0 : ∏ i, Cc.z i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hz0 i
  refine hC.exists_flow_eq_mul_of_isMonomial hβ0 hβC.1 hprod0 ⟨∏ i, V i, fun e => ?_, ?_⟩ ?_ hb
  · rw [← hR]
    exact coeff_prod_mem _ (fun i _ e => by
      rw [SetLike.mem_coe.symm, hR, PowerSeries.coeff_mk]
      exact hβC.2 i e) e
  · simp only [map_prod]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hV i
  · rw [div_self hprod0, ← hR]
    exact R.one_mem

/-- The coefficients of `τ f`, `f ∈ z`, lie in `z[1/p]`, when `z` is a local ring of the normalized blowup of a normal `R1` in the chart of `j`, `j` divides a power of `p` in `z`, and the coefficients of `τ f`, `f ∈ R1`, lie in `R1[1/p]`. -/
private theorem coeff_mem_invPow {σ : Type*} {R1 : LocalSubring K}
    (hR1n : ∀ f : K, IsIntegral R1.toSubring f → f ∈ R1.toSubring) {F0 : Finset R1.toSubring}
    {j : R1.toSubring} {z : LocalSubring K} (hz : IsLocalRingOfNormalizedBlowup R1 F0 j z) {p : K}
    (hp : p ∈ z.toSubring) (hp0 : p ≠ 0) (hj : IsBoundarySection z.toSubring p j)
    (τ : K →ₐ[k] MvPowerSeries σ K) (hτ0 : ∀ f, constantCoeff (τ f) = f)
    (hτR : ∀ f ∈ R1.toSubring, ∀ d, ∃ n : ℕ, p ^ n * coeff d (τ f) ∈ R1.toSubring) :
    ∀ f ∈ z.toSubring, ∀ d, ∃ n : ℕ, p ^ n * coeff d (τ f) ∈ z.toSubring := by
  set Z := invPowSubring z.toSubring hp
  have hR1z : R1.toSubring ≤ z.toSubring := hz.2.2.1.1
  let W : Subring K := (MvPowerSeries.map Z.subtype).range.comap τ.toRingHom
  have hW : ∀ f, f ∈ W ↔ ∀ d, coeff d (τ f) ∈ Z := fun f => mem_range_map_subtype_iff Z (τ f)
  have hinv : ∀ g ∈ W, g ≠ 0 → g⁻¹ ∈ Z → g⁻¹ ∈ W := fun g hg hg0 hgZ => by
    obtain ⟨H, hH, hgH⟩ := exists_mul_eq_one_of_mem_range (A := Z) (F := τ g) hg
      (by rwa [hτ0]) (by rwa [hτ0])
    have h : τ g⁻¹ = H := by
      calc τ g⁻¹ = τ g⁻¹ * (τ g * H) := by rw [hgH, mul_one]
        _ = τ (g⁻¹ * g) * H := by rw [map_mul, mul_assoc]
        _ = H := by rw [inv_mul_cancel₀ hg0, map_one, one_mul]
    exact Subring.mem_comap.2 (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h]; exact hH)
  have hR1W : R1.toSubring ≤ W := fun f hf => (hW f).2 fun d => by
    obtain ⟨n, hn⟩ := hτR f hf d
    exact (mem_invPowSubring hp _).2 ⟨n, hR1z hn⟩
  obtain ⟨hj0, hjZ⟩ := hj.inv_mem hp hp0
  have hjW : (j : K)⁻¹ ∈ W := hinv _ (hR1W j.2) hj0 hjZ
  have hsW : normalizedBlowupChartRing R1.toSubring F0 j ≤ W := fun f hf => by
    obtain ⟨m, hm⟩ := exists_pow_mul_mem_of_mem_normalizedBlowup hR1n hf
    have hf' : f = (j : K) ^ m * f * ((j : K)⁻¹) ^ m := by
      rw [mul_comm, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hj0, one_pow, one_mul]
    rw [hf']
    exact W.mul_mem (hR1W hm) (W.pow_mem hjW m)
  obtain ⟨-, -, -, P, _, hzP⟩ := hz
  intro f hf d
  have hfW : f ∈ W := by
    subst hzP
    set T := (LocalSubring.ofPrime _ P).toSubring
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.mk'_surjective P.primeCompl (⟨f, hf⟩ : T)
    have hspec := IsLocalization.mk'_spec T a s
    rw [show IsLocalization.mk' T a s = ⟨f, hf⟩ from has] at hspec
    have hfs : f * (s : K) = a := congrArg Subtype.val hspec
    obtain ⟨u, hu⟩ := IsLocalization.map_units T s
    have h1 := congrArg Subtype.val u.mul_inv
    rw [hu] at h1
    have h1' : (s : K) * ((u⁻¹ : Tˣ) : T) = 1 := h1
    have hs0 : (s : K) ≠ 0 := left_ne_zero_of_mul_eq_one h1'
    have hsZ : (s : K)⁻¹ ∈ T := by
      rw [← eq_inv_of_mul_eq_one_right h1']
      exact ((u⁻¹ : Tˣ) : T).2
    rw [← mul_inv_cancel_right₀ hs0 f, hfs]
    exact W.mul_mem (hsW a.2) (hinv _ (hsW s.1.2) hs0 (le_invPowSubring hp hsZ))
  exact (mem_invPowSubring hp _).1 ((hW f).1 hfW d)

/-- **(D4) at the centre of the pushed chart.** Let `z` be a local ring of the normalized blowup of a normal local subring `R1` along `F0` in the chart of `j`, with `p^N ∈ F0`, let `C` be a monomial chart of `v₁` whose ring contains `z`, in which `p` is a monomial and with `C.R ∩ z[1/p] ⊆ z`, and let `k` be perfect of characteristic `p'`. If a one-variable flow `β` carries `C` and the coefficients of `β f`, `f ∈ R1`, lie in `R1[1/p]`, then `β` keeps `z` and maps every boundary section of `p` in `z` to a unit multiple over `z`. -/
theorem preservesRing_of_isPushCarried [PerfectField k] (p' : ℕ) [Fact p'.Prime] [CharP k p']
    {R1 : LocalSubring K} (hR1n : ∀ f : K, IsIntegral R1.toSubring f → f ∈ R1.toSubring)
    {F0 : Finset R1.toSubring} {j : R1.toSubring} {z : LocalSubring K}
    (hz : IsLocalRingOfNormalizedBlowup R1 F0 j z) {p : K} (hp : p ∈ R1.toSubring) (hp0 : p ≠ 0)
    (hpF : ∃ N : ℕ, ∃ f ∈ F0, (f : K) = p ^ N) {v₁ : AbsValue k K} {Cc : Chart k K}
    (hC : IsMonomialChart v₁ Cc) (hpC : IsMonomial v₁ Cc p)
    (hzC : (z.toSubring : Set K) ⊆ chartRing v₁ Cc)
    (hv : ∀ f ∈ chartRing v₁ Cc, ∀ n : ℕ, p ^ n * f ∈ z.toSubring → f ∈ z.toSubring)
    {β : K →+* PowerSeries K} (hβ0 : ∀ f, PowerSeries.constantCoeff (β f) = f)
    (hβR : ∀ f ∈ R1.toSubring, ∀ e, ∃ n : ℕ, p ^ n * PowerSeries.coeff e (β f) ∈ R1.toSubring)
    (hβC : IsPushCarried v₁ Cc β) :
    PreservesRing β z.toSubring ∧ ∀ b, IsBoundarySection z.toSubring p b →
      ∃ U : PowerSeries K, (∀ e, PowerSeries.coeff e U ∈ z.toSubring) ∧
        PowerSeries.constantCoeff U = 1 ∧ β b = PowerSeries.C b * U := by
  have hC' := hC.toIsRegularLocalChart
  obtain ⟨ξ, hξ⟩ := hC'.exists_subring
  have hR1z : R1.toSubring ≤ z.toSubring := hz.2.2.1.1
  have hpz := hR1z hp
  set τ := toAlgHomOfPerfectField (k := k) hβ0 p'
  have hτ : ∀ f d, coeff d (τ f) = PowerSeries.coeff (d ()) (β f) :=
    coeff_toAlgHomOfPerfectField (k := k) hβ0 p'
  have hτ0 : ∀ f, constantCoeff (τ f) = f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, hτ, Finsupp.zero_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hβ0]
  -- `j` divides a power of `p` in `z`
  have hj : IsBoundarySection z.toSubring p j := by
    obtain ⟨N, f, hfF, hfp⟩ := hpF
    have hj0 : (j : K) ≠ 0 := hz.2.1
    have hfj : (f : K) / j ∈ z.toSubring := by
      obtain ⟨-, -, -, P, _, rfl⟩ := hz
      refine LocalSubring.le_ofPrime _ P ?_
      have hB : (f : K) / j ∈ blowupChartRing R1.toSubring F0 j :=
        Subring.subset_closure (Or.inr ⟨f, hfF, rfl⟩)
      exact (integralClosure _ K).algebraMap_mem (⟨_, hB⟩ : blowupChartRing R1.toSubring F0 j)
    exact ⟨hR1z j.2, N, _, hfj, by rw [← hfp, mul_div_cancel₀ _ hj0]⟩
  have hzξ : z.toSubring ≤ ξ := fun f hf => by
    rw [← SetLike.mem_coe, hξ]
    exact hzC hf
  have hmain := preserves_of_hartogs (S := z.toSubring) hzξ hpz hp0 τ hτ0
    (fun f hf n hn => hv f (by rw [← hξ]; exact hf) n hn)
    (fun f hf => ⟨1, z.toSubring.one_mem, by rwa [mul_one],
      z.toSubring.one_mem, 1, p, hpz, by rw [pow_one, one_mul]⟩)
    (coeff_mem_invPow hR1n hz hpz hp0 hj τ hτ0 fun f hf d => by rw [hτ]; exact hβR f hf _)
    (fun f hf d => by
      rw [hτ, ← SetLike.mem_coe, hξ]
      exact hβC.1 f (by rw [← hξ]; exact hf) _)
    (fun b ⟨hbz, n, c, hcz, hpn⟩ => by
      have hpn' : IsMonomial v₁ Cc (b * c) := by
        have h := hC'.isMonomial_prod (Finset.range n) (f := fun _ => p) fun _ _ => hpC
        rwa [Finset.prod_const, Finset.card_range, hpn] at h
      obtain ⟨U, hU, hU0, hβU⟩ := exists_eq_mul_of_isPushCarried hC' hβ0 hβC
        (hC.isMonomial_of_mul_isMonomial (hzC hbz) (hzC hcz) hpn')
      exact ⟨U, fun d => by rw [← SetLike.mem_coe, hξ, ← PowerSeries.coeff_def rfl]; exact hU _,
        hU0, hβU⟩)
  refine ⟨fun f hf e => ?_, fun b hb => ?_⟩
  · have h := hmain.1 f hf (Finsupp.single () e)
    rwa [hτ, Finsupp.single_eq_same] at h
  · obtain ⟨U, hU, hU0, hβU⟩ := hmain.2 b hb
    refine ⟨U, fun e => ?_, hU0, hβU⟩
    exact hU (Finsupp.single () e)

end Singularity.Hartogs
