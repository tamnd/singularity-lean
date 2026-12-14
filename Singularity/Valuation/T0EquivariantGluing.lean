/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0EquivariantDescent

/-!
# The equivariant gluing: the commutative algebra

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes the commutative algebra of some results of Volume 9, Section 14.22 of the handbook, "The equivariant gluing". The statements are in an abstract form. They do not use the henselization, affine models or local uniformization. The file does not prove HD, EqLU, Iso, ItIso, the kernel G, the kernel K3 or the kernel P, and T0 is not proved.

## Main results

* Lemma 14.22.1, parts 1 and 2, for a group `G` that acts on a commutative ring `C`, a prime `𝔠` of `C` and an element `θ ∈ 𝔠` with `g • θ ∉ 𝔠` for each `g ≠ 1`.
  * `notMem_smul_of_ne_one`: `θ ∉ g • 𝔠` for `g ≠ 1`.
  * `smul_ne_self`, `smul_injective`: `g • 𝔠 ≠ 𝔠` for `g ≠ 1`, and the primes `g • 𝔠` are pairwise distinct.
  * `smul_eq_of_smul_le` and `eq_of_smul_le_smul`: if `G` is finite, then no `g • 𝔠` lies in another `h • 𝔠`.
  * `isolatingSet`, `isOpen_isolatingSet` and `mem_isolatingSet`: the set `U` of the primes that contain no `g • 𝔠` with `g ≠ 1` is open, and it contains `𝔠`.
  * `bot_mem_of_isOpen` and `exists_smul_eq_of_isOpen`: in a domain each nonempty open subset of `Spec C` contains the prime `0`, so no nonempty open set is disjoint from its translate.
* Proposition 14.22.2, part 1 (`mul_mem_map_comap`, `map_eq_map_map_comap`). Let `A` be an integrally closed domain with fraction field `K`, let `L/K` be finite and Galois, and let `θ ∈ L` be integral over `A` with `L = K(θ)`. Put `Δ = Q'(θ)` for `Q = minpoly K θ`. Let `J` be a `Gal(L/K)`-stable ideal of the integral closure `A'` of `A` in `L`. Then `Δ b ∈ (J ∩ A) A'` for each `b ∈ J`. So `J S = (J ∩ A) S` for each `A'`-algebra `S` in which `Δ` is a unit, for example `S = A'[1/Δ]` or `S = A'_{𝔭'}`. The proof is the trace and dual basis argument of the handbook, through `Module.Basis.traceDual_powerBasis_eq` of Mathlib.
* Proposition 14.22.2, part 2 (`map_centerLocalization_eq` and `centerLocalization_chart_eq`): for a valuation `v` of `L` with `v Δ = 1`, the ideals `J` and `(J ∩ A) A'` have the same extension to the local ring of `A'` at the center of `v`, so `𝒪(A', J, v) = 𝒪(A', (J ∩ A) A', v)`. The abstract forms are `map_centerLocalization_eq_of_mul_mem` and `centerLocalization_chart_eq_of_mul_mem`.
* Corollary 14.22.3, for a finite group `G` that acts on a commutative ring `R`.
  * `conjProd J`, the product `J* = ∏_g g • J`, and `smul_conjProd`: `h • J* = J*`.
  * `map_conjProd_eq`: if `(g • J) S = S` for `g ≠ 1`, then `J* S = J S`.
  * `not_smul_le_of_iso` and `map_conjProd_localization`: (Iso) and `g • 𝔭' ≠ 𝔭'` for `g ≠ 1` give `g • J ⊄ 𝔭'`, and so `J* R_{𝔭'} = J R_{𝔭'}`.
  * `map_conjProd_eq_map_map_comap`: with Proposition 14.22.2, `J S = J* S = (J* ∩ A) S`.
  * `centerLocalization_chart_conjProd_eq`: `𝒪(R, J, v) = 𝒪(R, J*, v)` if `g • J ⊄ 𝔭'` for `g ≠ 1`.
* Lemma 14.22.8, the step of the proof on the normal hull.
  * `exists_mul_isIntegral`: if `x` is integral over the local ring `D = (C₀)_𝔠` of a subring `C₀` of `L` at the center of `v`, then `s x` is integral over `C₀` for some `s ∈ C₀` with `v s = 1`.
  * `centerLocalization_integralClosure`: the integral closure `B̃` of `D` in `L` and the integral closure `B'` of `C₀` in `L` have the same local ring at the center of `v`. So `D̃ = B'_{𝔫'}`.

## Differences from the handbook

* Lemma 14.22.1. The ring `C` is any commutative ring with an action of a group `G`. The hypotheses `θ ∈ 𝔠` and `g • θ ∉ 𝔠` for `g ≠ 1` replace the valuation argument of the handbook, which uses `ν'(θ) > 0` and Lemma 14.21.1, part 3 (`ν'(g⁻¹(θ)) = 0` for `g ≠ 1`). That part of Lemma 14.21.1 is not in Lean. For the incomparability the handbook uses [Mat, Theorem 9.3]. The Lean proof uses the finite order of `g` in its place: if `g • 𝔠 ⊆ 𝔠`, then `𝔠 = g^n • 𝔠 ⊆ g • 𝔠`. Part 3 (the flat local map, the residue fields, the standard étale algebra and the regularity) is not in Lean. In part 2 the conclusion "no nonempty open `U₁` has `g(U₁) ∩ U₁ = ∅`" is stated as the existence of `q, q' ∈ U₁` with `g • q' = q`.
* Proposition 14.22.2. The ideal `J_A A'` is `(J.comap (algebraMap A A')).map (algebraMap A A')`. The element `Δ` of `A'` is any `δ : A'` with `(δ : L) = Δ`. The localization `A'_{𝔭'}` of part 1 is any `A'`-algebra in which `Δ` is a unit. In part 2 the local ring at the center is `centerLocalization v`, the hypothesis `Δ ∉ 𝔭'` is `v Δ = 1` (Proposition 14.21.3, part 2), and the minimal elements are given. Condition (Ext) is in the form of `centerLocalization_chart_eq_of_map_eq`, with `J_A A'` in place of `I_0 A'`. The handbook derives (Ext) for `I_0 = J A'_{𝔭'} ∩ A` from `J_A ⊆ I_0`. This step and part 3 are not in Lean. The ideal `J` need not be nonzero.
* Corollary 14.22.3. The group is any finite group `G` that acts on `R`. In the handbook `R = A'` and `G = Gal(F'/F)`. The hypothesis `g • 𝔭' ≠ 𝔭'` for `g ≠ 1` is Lemma 14.22.1, part 1, for `C = A'` (`smul_ne_self`). The first equality of local rings `𝒪(A', J, ν') = 𝒪(A', J*, ν')` is `centerLocalization_chart_conjProd_eq`, for a group that acts on a subring `R` of `L`, with the hypothesis `g • J ⊄ 𝔭'` in the form "`g • J` has an element of value `1`". The second equality is `centerLocalization_chart_eq` for `J*`. The claim on regularity is not in Lean.
* Lemma 14.22.8. Only the step on the normal hull is in Lean, for any subring `C₀` of `L` in place of `C[θ]`. The existence of the normal affine model `B` (the finiteness of integral closure [Eis95, Corollary 13.13], through Proposition 14.21.5, part 3), the equality `𝒪(A', J, ν') = C[θ]_{𝔠₁}` from (Ext), and the claim on regularity are not in Lean.
* Definition 14.22.7, Theorem 14.22.9 and the examples are not in Lean. The definition uses affine models, normal hulls and the centers of `ν'`, and ItIso is open.

## References

* Volume 9, Section 14.22 of the handbook (Lemmas 14.22.1 and 14.22.8, Proposition 14.22.2 and Corollary 14.22.3).
* [Mat] H. Matsumura, *Commutative ring theory*, 1989, Theorem 9.3.
* [Eis95] D. Eisenbud, *Commutative algebra with a view toward algebraic geometry*, 1995, Corollary 13.13.
-/

open Polynomial Pointwise

namespace Singularity.T0EquivariantGluing

open Singularity.T0GaloisDescent Singularity.T0EquivariantDescent

/-! ### Lemma 14.22.1, parts 1 and 2: trivial stabilizers -/

section Stabilizers

variable {G C : Type*} [Group G] [CommRing C] [MulSemiringAction G C]

theorem smul_mono {g : G} {I J : Ideal C} (h : I ≤ J) : g • I ≤ g • J := by
  rw [Ideal.pointwise_smul_def, Ideal.pointwise_smul_def]
  exact Ideal.map_mono h

/-- **Lemma 14.22.1, part 1, first claim.** If `θ ∈ 𝔠` and `g • θ ∉ 𝔠` for each `g ≠ 1`, then `θ ∉ g • 𝔠` for each `g ≠ 1`. In the handbook `𝔠` is the center of `ν'` on `C`, `θ ∈ 𝔠` because `ν'(θ) > 0`, and `g • θ ∉ 𝔠` because `ν'(g(θ)) = 0` (Lemma 14.21.1, part 3). -/
theorem notMem_smul_of_ne_one {𝔠 : Ideal C} {θ : C} (hθ' : ∀ g : G, g ≠ 1 → g • θ ∉ 𝔠)
    {g : G} (hg : g ≠ 1) : θ ∉ g • 𝔠 := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact hθ' g⁻¹ (inv_ne_one.2 hg)

/-- **Lemma 14.22.1, part 1, second claim.** `g • 𝔠 ≠ 𝔠` for each `g ≠ 1`. -/
theorem smul_ne_self {𝔠 : Ideal C} {θ : C} (hθ : θ ∈ 𝔠) (hθ' : ∀ g : G, g ≠ 1 → g • θ ∉ 𝔠)
    {g : G} (hg : g ≠ 1) : g • 𝔠 ≠ 𝔠 := fun h =>
  notMem_smul_of_ne_one hθ' hg (by rw [h]; exact hθ)

/-- **Lemma 14.22.1, part 1, third claim.** The ideals `g • 𝔠` are pairwise distinct. -/
theorem smul_injective {𝔠 : Ideal C} {θ : C} (hθ : θ ∈ 𝔠) (hθ' : ∀ g : G, g ≠ 1 → g • θ ∉ 𝔠)
    {g h : G} (hgh : g • 𝔠 = h • 𝔠) : g = h := by
  by_contra hne
  have h1 : h⁻¹ * g ≠ 1 := fun h1 => hne (inv_mul_eq_one.1 h1).symm
  refine smul_ne_self hθ hθ' h1 ?_
  rw [mul_smul, hgh, inv_smul_smul]

/-- If `G` is finite and `g • I ⊆ I`, then `g • I = I`. Let `n` be the order of `g`. Then `I = g^n • I ⊆ g • I`. -/
theorem smul_eq_of_smul_le [Finite G] {I : Ideal C} {g : G} (h : g • I ≤ I) : g • I = I := by
  have key : ∀ k : ℕ, g ^ (k + 1) • I ≤ g • I := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]
    | succ k ih =>
      calc g ^ (k + 1 + 1) • I = g ^ (k + 1) • g • I := by rw [pow_succ, mul_smul]
        _ ≤ g ^ (k + 1) • I := smul_mono h
        _ ≤ g • I := ih
  refine le_antisymm h ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos g).ne'
  calc I = g ^ orderOf g • I := by rw [pow_orderOf_eq_one, one_smul]
    _ ≤ g • I := by rw [hk]; exact key k

/-- **Lemma 14.22.1, part 1, fourth claim.** If `G` is finite, then no ideal `g • 𝔠` lies in another one `h • 𝔠`. The handbook uses incomparability [Mat, Theorem 9.3]. The Lean proof uses `smul_eq_of_smul_le`. -/
theorem eq_of_smul_le_smul [Finite G] {𝔠 : Ideal C} {θ : C} (hθ : θ ∈ 𝔠)
    (hθ' : ∀ g : G, g ≠ 1 → g • θ ∉ 𝔠) {g h : G} (hle : g • 𝔠 ≤ h • 𝔠) : g = h := by
  have h1 : (h⁻¹ * g) • 𝔠 ≤ 𝔠 := by
    rw [mul_smul]
    calc h⁻¹ • g • 𝔠 ≤ h⁻¹ • h • 𝔠 := smul_mono hle
      _ = 𝔠 := inv_smul_smul h 𝔠
  by_contra hne
  exact smul_ne_self (g := h⁻¹ * g) hθ hθ' (fun h2 => hne (inv_mul_eq_one.1 h2).symm)
    (smul_eq_of_smul_le h1)

variable (G) in
/-- The set `U` of Lemma 14.22.1, part 2: the primes of `C` that contain no `g • 𝔠` with `g ≠ 1`. -/
def isolatingSet (𝔠 : Ideal C) : Set (PrimeSpectrum C) :=
  {q | ∀ g : G, g ≠ 1 → ¬ g • 𝔠 ≤ q.asIdeal}

/-- **Lemma 14.22.1, part 2, first claim.** If `G` is finite, then `U` is open. -/
theorem isOpen_isolatingSet [Finite G] (𝔠 : Ideal C) : IsOpen (isolatingSet G 𝔠) := by
  have : isolatingSet G 𝔠 = ⋂ g : G, ⋂ (_ : g ≠ 1),
      (PrimeSpectrum.zeroLocus ((g • 𝔠 : Ideal C) : Set C))ᶜ := by
    ext q
    simp [isolatingSet, PrimeSpectrum.mem_zeroLocus]
  rw [this]
  exact isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun _ =>
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- **Lemma 14.22.1, part 2, second claim.** If `G` is finite, then `𝔠 ∈ U`. -/
theorem mem_isolatingSet [Finite G] {𝔠 : Ideal C} [h𝔠 : 𝔠.IsPrime] {θ : C} (hθ : θ ∈ 𝔠)
    (hθ' : ∀ g : G, g ≠ 1 → g • θ ∉ 𝔠) : (⟨𝔠, h𝔠⟩ : PrimeSpectrum C) ∈ isolatingSet G 𝔠 :=
  fun _ hg hle => smul_ne_self hθ hθ' hg (smul_eq_of_smul_le hle)

/-- **Lemma 14.22.1, part 2, third claim.** If `C` is a domain, then each nonempty open subset of `Spec C` contains the prime `0`. -/
theorem bot_mem_of_isOpen [IsDomain C] {U : Set (PrimeSpectrum C)} (hU : IsOpen U)
    (hne : U.Nonempty) : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C) ∈ U := by
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isOpen_iff U).1 hU
  obtain ⟨q, hq⟩ := hne
  have hq' : q ∉ PrimeSpectrum.zeroLocus s := by
    rw [← hs]
    exact fun h => h hq
  rw [PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hq'
  obtain ⟨a, has, haq⟩ := hq'
  by_contra hbot
  have hmem : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C) ∈ PrimeSpectrum.zeroLocus s := by
    rw [← hs]
    exact hbot
  have ha : a ∈ (⊥ : Ideal C) := (PrimeSpectrum.mem_zeroLocus _ _).1 hmem has
  rw [Ideal.mem_bot] at ha
  exact haq (ha ▸ q.asIdeal.zero_mem)

/-- **Lemma 14.22.1, part 2, fourth claim.** If `C` is a domain, then no nonempty open subset `U₁` of `Spec C` is disjoint from its translate by `g`: there are `q, q' ∈ U₁` with `g • q' = q`. Both are the prime `0`. -/
theorem exists_smul_eq_of_isOpen [IsDomain C] {U : Set (PrimeSpectrum C)} (hU : IsOpen U)
    (hne : U.Nonempty) (g : G) : ∃ q ∈ U, ∃ q' ∈ U, g • q'.asIdeal = q.asIdeal := by
  refine ⟨_, bot_mem_of_isOpen hU hne, _, bot_mem_of_isOpen hU hne, ?_⟩
  rw [Ideal.pointwise_smul_def]
  exact Ideal.map_bot

end Stabilizers

/-! ### Corollary 14.22.3: the product of the conjugates -/

section Product

variable (G : Type*) {R : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]

/-- The ideal `J* = ∏_{g ∈ G} g • J` of Corollary 14.22.3. -/
def conjProd (J : Ideal R) : Ideal R :=
  ∏ g : G, g • J

/-- **Corollary 14.22.3, first claim.** `J*` is `G`-stable: `h • J* = J*` for each `h ∈ G`. -/
theorem smul_conjProd (h : G) (J : Ideal R) : h • conjProd G J = conjProd G J := by
  unfold conjProd
  rw [Finset.smul_prod']
  simp_rw [smul_smul]
  exact Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => rfl

variable {G}

/-- **Corollary 14.22.3, the ideal near the center, in an abstract form.** Let `φ : R → S` be a ring map with `(g • J) S = S` for each `g ≠ 1`. Then `J* S = J S`. In the handbook `S = A'_{𝔭'}`. -/
theorem map_conjProd_eq {S : Type*} [CommRing S] (φ : R →+* S) {J : Ideal R}
    (h : ∀ g : G, g ≠ 1 → (g • J).map φ = ⊤) : (conjProd G J).map φ = J.map φ := by
  classical
  unfold conjProd
  have hmap : ∀ I : Ideal R, I.map φ = Ideal.mapHom φ I := fun _ => rfl
  rw [hmap, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1), one_smul,
    Finset.prod_eq_one, mul_one, ← hmap]
  intro g hg
  rw [← hmap, h g (Finset.ne_of_mem_erase hg)]
  exact Ideal.one_eq_top.symm

omit [Fintype G] in
/-- **Corollary 14.22.3, from (Iso) to the pointwise condition.** Let `R₀ → R` be a ring map whose image `G` fixes, and let `P` be a prime of `R` with `g • P ≠ P` for each `g ≠ 1` (Lemma 14.22.1, part 1, `smul_ne_self`). Let `J` satisfy (Iso): `J ⊄ q` for each prime `q ≠ P` of `R` over the same prime of `R₀` as `P`. Then `g • J ⊄ P` for each `g ≠ 1`. In the handbook `R₀ = A`, `R = A'` and `P = 𝔭'`. -/
theorem not_smul_le_of_iso {R₀ : Type*} [CommRing R₀] [Algebra R₀ R]
    (hfix : ∀ (g : G) (r : R₀), g • algebraMap R₀ R r = algebraMap R₀ R r) {P J : Ideal R}
    [P.IsPrime] (hP : ∀ g : G, g ≠ 1 → g • P ≠ P)
    (hIso : ∀ q : Ideal R, q.IsPrime → q ≠ P →
      q.comap (algebraMap R₀ R) = P.comap (algebraMap R₀ R) → ¬ J ≤ q)
    {g : G} (hg : g ≠ 1) : ¬ g • J ≤ P := by
  intro hle
  have hJ : J ≤ g⁻¹ • P := by
    have := smul_mono (g := g⁻¹) hle
    rwa [inv_smul_smul] at this
  have hprime : (g⁻¹ • P).IsPrime := by
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_isPrime _ _
  refine hIso _ hprime (hP g⁻¹ (inv_ne_one.2 hg)) ?_ hJ
  ext r
  rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv,
    hfix]

/-- **Corollary 14.22.3, the ideal near the center.** Under (Iso), `J* R_P = J R_P`. -/
theorem map_conjProd_localization (P : Ideal R) [P.IsPrime] {J : Ideal R}
    (h : ∀ g : G, g ≠ 1 → ¬ g • J ≤ P) :
    (conjProd G J).map (algebraMap R (Localization.AtPrime P)) =
      J.map (algebraMap R (Localization.AtPrime P)) := by
  refine map_conjProd_eq _ fun g hg => ?_
  obtain ⟨x, hx, hxP⟩ := Set.not_subset.1 (h g hg)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx)
    (IsLocalization.map_units (Localization.AtPrime P) (⟨x, hxP⟩ : P.primeCompl))

end Product

/-! ### Proposition 14.22.2: `G`-stable ideals come from below near the center -/

section Trace

variable (A K : Type*) {L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- **Proposition 14.22.2, part 1, the trace argument.** Let `A` be an integrally closed domain with fraction field `K`, let `L/K` be finite and Galois, and let `θ ∈ L` be integral over `A` with `L = K(θ)`. Put `Δ = Q'(θ)` for `Q = minpoly K θ`. Let `J` be an ideal of the integral closure `A'` of `A` in `L` with `g • J ⊆ J` for each `g ∈ Gal(L/K)`. Then `Δ b ∈ (J ∩ A) A'` for each `b ∈ J`. The proof is the one of the handbook: `b = ∑_j c_j b_j / Δ` with `c_j = Tr(b θ^j) = ∑_g g(b) g(θ)^j ∈ J ∩ A`, where `Q = (T - θ)(b_0 + ⋯ + b_{d-1} T^{d-1})` and `b_j ∈ A[θ]`. -/
theorem mul_mem_map_comap {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) {J : Ideal (integralClosure A L)}
    (hJ : ∀ g : L ≃ₐ[K] L, ∀ x ∈ J, g • x ∈ J) {δ : integralClosure A L}
    (hδ : (δ : L) = aeval θ (derivative (minpoly K θ))) {b : integralClosure A L} (hb : b ∈ J) :
    δ * b ∈ (J.comap (algebraMap A (integralClosure A L))).map
      (algebraMap A (integralClosure A L)) := by
  classical
  set Δ := aeval θ (derivative (minpoly K θ)) with hΔ
  have hΔ0 : Δ ≠ 0 := derivative_ne_zero K θ
  have hKθ : IsIntegral K θ := Algebra.IsIntegral.isIntegral θ
  let pb : PowerBasis K L := (Algebra.adjoin.powerBasis' hKθ).map
    ((Subalgebra.equivOfEq _ _ hgen).trans Subalgebra.topEquiv)
  have pbgen : pb.gen = θ := by simp [pb]
  -- the expansion of `b` in the dual basis `b_j / Δ`
  have hexp : (b : L) = ∑ i : Fin pb.dim, Algebra.trace K L ((b : L) * θ ^ (i : ℕ)) •
      ((minpolyDiv K θ).coeff i / Δ) := by
    conv_lhs => rw [← pb.basis.traceDual.sum_repr (b : L)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, PowerBasis.coe_basis, pbgen,
      Module.Basis.traceDual_powerBasis_eq, pbgen]
  -- the coefficients `c_j` lie in `A`
  have hbint : IsIntegral A (b : L) := (mem_integralClosure_iff A L).1 b.2
  have hc : ∀ i : ℕ, ∃ a : A,
      algebraMap A K a = Algebra.trace K L ((b : L) * θ ^ i) := fun i =>
    IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (hbint.mul (hθ.pow i)))
  choose a ha using hc
  -- `θ` as an element of `A'`
  let θ' : integralClosure A L := ⟨θ, (mem_integralClosure_iff A L).2 hθ⟩
  -- the coefficients `c_j` lie in `J`
  have hcJ : ∀ i : ℕ, algebraMap A (integralClosure A L) (a i) ∈ J := by
    intro i
    have heq : algebraMap A (integralClosure A L) (a i) =
        ∑ g : L ≃ₐ[K] L, g • (b * θ' ^ i) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change algebraMap A L (a i) = _
      rw [IsScalarTower.algebraMap_apply A K L, ha, trace_eq_sum_automorphisms]
      rfl
    rw [heq]
    exact J.sum_mem fun g _ => hJ g _ (J.mul_mem_right _ hb)
  -- the elements `b_j` lie in `A'`
  have hbj : ∀ i : ℕ, (minpolyDiv K θ).coeff i ∈ integralClosure A L := by
    intro i
    rw [← minpolyDiv_eq_of_isIntegrallyClosed K hθ]
    exact adjoin_le_integralClosure hθ (coeff_minpolyDiv_mem_adjoin θ i)
  have hsum : δ * b = ∑ i : Fin pb.dim,
      algebraMap A (integralClosure A L) (a i) * ⟨_, hbj i⟩ := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, hδ, hexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul]
    change _ = algebraMap A L (a i) * _
    rw [IsScalarTower.algebraMap_apply A K L, ha, Algebra.smul_def]
    field_simp
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ =>
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (hcJ i)))

/-- **Proposition 14.22.2, part 1.** Under the hypotheses of `mul_mem_map_comap`, let `S` be an `A'`-algebra, given by `φ : A' → S`, in which `Δ` is a unit. Then `J S = (J ∩ A) S`. For `S = A'[1/Δ]` this is `J A'[1/Δ] = J_A A'[1/Δ]`, and for `S = A'_{𝔭'}` with `Δ ∉ 𝔭'` it is `J A'_{𝔭'} = J_A A'_{𝔭'}`. -/
theorem map_eq_map_map_comap {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) {J : Ideal (integralClosure A L)}
    (hJ : ∀ g : L ≃ₐ[K] L, ∀ x ∈ J, g • x ∈ J) {δ : integralClosure A L}
    (hδ : (δ : L) = aeval θ (derivative (minpoly K θ))) {S : Type*} [CommRing S]
    (φ : integralClosure A L →+* S) (hu : IsUnit (φ δ)) :
    J.map φ = ((J.comap (algebraMap A (integralClosure A L))).map
      (algebraMap A (integralClosure A L))).map φ := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun b hb => ?_)
    (Ideal.map_mono Ideal.map_comap_le)
  rw [Ideal.mem_comap]
  have hmem := Ideal.mem_map_of_mem φ (mul_mem_map_comap A K hgen hθ hJ hδ hb)
  have : φ b = ↑hu.unit⁻¹ * φ (δ * b) := by
    rw [map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ hmem

/-- **Corollary 14.22.3 with Proposition 14.22.2.** Under the hypotheses of `map_eq_map_map_comap`, let `J` be any ideal of `A'` with `(g • J) S = S` for each `g ≠ 1` in `Gal(L/K)`. Then `J S = J* S = (J* ∩ A) S`. -/
theorem map_conjProd_eq_map_map_comap {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) {J : Ideal (integralClosure A L)} {δ : integralClosure A L}
    (hδ : (δ : L) = aeval θ (derivative (minpoly K θ))) {S : Type*} [CommRing S]
    (φ : integralClosure A L →+* S) (hu : IsUnit (φ δ))
    (h : ∀ g : L ≃ₐ[K] L, g ≠ 1 → (g • J).map φ = ⊤) :
    J.map φ = (conjProd (L ≃ₐ[K] L) J).map φ ∧
      (conjProd (L ≃ₐ[K] L) J).map φ = (((conjProd (L ≃ₐ[K] L) J).comap
        (algebraMap A (integralClosure A L))).map (algebraMap A (integralClosure A L))).map φ := by
  refine ⟨(map_conjProd_eq φ h).symm, map_eq_map_map_comap A K hgen hθ ?_ hδ φ hu⟩
  intro g x hx
  have := smul_conjProd (L ≃ₐ[K] L) g J
  rw [← this]
  exact Ideal.smul_mem_pointwise_smul g x _ hx

end Trace

/-! ### Proposition 14.22.2, part 2: the local ring at the center -/

section Center

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

/-- An element `x` of a subring `R` of `L` with `v x = 1` is a unit of the local ring of `R` at the center of `v`. -/
theorem isUnit_inclusion {R : Subring L} {x : R} (hvx : v (x : L) = 1) :
    IsUnit (Subring.inclusion (le_centerLocalization v R) x) := by
  have hx0 : (x : L) ≠ 0 := fun h => by rw [h, map_zero] at hvx; exact zero_ne_one hvx
  have hinv : (x : L)⁻¹ ∈ centerLocalization v R :=
    ⟨1, R.one_mem, x, x.2, hvx, inv_mul_cancel₀ hx0⟩
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

/-- **Proposition 14.22.2, part 2, (Ext) in an abstract form.** Let `R` be a subring of `L`, let `J₀ ⊆ J` be ideals of `R`, and let `δ ∈ R` with `v δ = 1` and `δ b ∈ J₀` for each `b ∈ J`. Then `J` and `J₀` have the same extension to the local ring of `R` at the center of `v`. -/
theorem map_centerLocalization_eq_of_mul_mem {R : Subring L} {J J₀ : Ideal R} (hle : J₀ ≤ J)
    {δ : R} (hvδ : v (δ : L) = 1) (hmul : ∀ b ∈ J, δ * b ∈ J₀) :
    J.map (Subring.inclusion (le_centerLocalization v R)) =
      J₀.map (Subring.inclusion (le_centerLocalization v R)) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun b hb => ?_) (Ideal.map_mono hle)
  have hu := isUnit_inclusion v hvδ
  rw [Ideal.mem_comap]
  have : Subring.inclusion (le_centerLocalization v R) b =
      ↑hu.unit⁻¹ * Subring.inclusion (le_centerLocalization v R) (δ * b) := by
    rw [map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hmul b hb))

/-- **Proposition 14.22.2, part 2, the local rings, in an abstract form.** Under the hypotheses of `map_centerLocalization_eq_of_mul_mem`, let `R ⊆ 𝒪_v`, and let `f` and `g` be nonzero `v`-minimal elements of `J` and `J₀`. Then `𝒪(R, J, v) = 𝒪(R, J₀, v)`. -/
theorem centerLocalization_chart_eq_of_mul_mem {R : Subring L} (hR : ∀ r ∈ R, v r ≤ 1)
    {J J₀ : Ideal R} (hle : J₀ ≤ J) {δ : R} (hvδ : v (δ : L) = 1)
    (hmul : ∀ b ∈ J, δ * b ∈ J₀) {f g : R} (hf : IsMinimal v J f) (hg : IsMinimal v J₀ g)
    (hf0 : (f : L) ≠ 0) (hg0 : (g : L) ≠ 0) :
    centerLocalization v (chart R J f) = centerLocalization v (chart R J₀ g) :=
  centerLocalization_chart_eq_of_map_eq v hR hf hg hf0 hg0
    (map_centerLocalization_eq_of_mul_mem v hle hvδ hmul)

/-- **Corollary 14.22.3, the first equality of local rings, in an abstract form.** Let a finite group `G` act on a subring `R ⊆ 𝒪_v` of `L`. Let `J` be an ideal of `R` such that each `g • J` with `g ≠ 1` has an element of value `1`, that is, `g • J ⊄ 𝔭'` for the center `𝔭'` of `v` on `R`. Let `f` and `g` be nonzero `v`-minimal elements of `J` and `J*`. Then `𝒪(R, J, v) = 𝒪(R, J*, v)`. In the handbook `R = A'`, `G = Gal(F'/F)`, and the hypothesis comes from (Iso) and Lemma 14.22.1, part 1 (`not_smul_le_of_iso`). -/
theorem centerLocalization_chart_conjProd_eq {G : Type*} [Group G] [Fintype G] {R : Subring L}
    [MulSemiringAction G R] (hR : ∀ r ∈ R, v r ≤ 1) {J : Ideal R}
    (h : ∀ g : G, g ≠ 1 → ∃ x ∈ g • J, v (x : L) = 1) {f g : R} (hf : IsMinimal v J f)
    (hg : IsMinimal v (conjProd G J) g) (hf0 : (f : L) ≠ 0) (hg0 : (g : L) ≠ 0) :
    centerLocalization v (chart R J f) = centerLocalization v (chart R (conjProd G J) g) := by
  refine centerLocalization_chart_eq_of_map_eq v hR hf hg hf0 hg0 (map_conjProd_eq _ ?_).symm
  intro g' hg'
  obtain ⟨x, hx, hvx⟩ := h g' hg'
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hx) (isUnit_inclusion v hvx)

variable (A K : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- **Proposition 14.22.2, part 2.** Under the hypotheses of `mul_mem_map_comap`, let `v` be a valuation of `L` with `v Δ = 1` (Proposition 14.21.3, part 2), and let `R = A'` as a subring of `L`. Then `J` and `J_A A'` have the same extension to the local ring of `A'` at the center of `v`. -/
theorem map_centerLocalization_eq {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) {J : Ideal (integralClosure A L)}
    (hJ : ∀ g : L ≃ₐ[K] L, ∀ x ∈ J, g • x ∈ J) {δ : integralClosure A L}
    (hδ : (δ : L) = aeval θ (derivative (minpoly K θ)))
    (hvΔ : v (aeval θ (derivative (minpoly K θ))) = 1) :
    J.map (Subring.inclusion (le_centerLocalization v (integralClosure A L).toSubring)) =
      ((J.comap (algebraMap A (integralClosure A L))).map
        (algebraMap A (integralClosure A L))).map
          (Subring.inclusion (le_centerLocalization v (integralClosure A L).toSubring)) :=
  map_centerLocalization_eq_of_mul_mem v Ideal.map_comap_le (δ := δ) (by rw [← hvΔ, hδ])
    fun _ hb => mul_mem_map_comap A K hgen hθ hJ hδ hb

/-- **Proposition 14.22.2, part 2, the local rings.** Under the hypotheses of `map_centerLocalization_eq`, let `A' ⊆ 𝒪_v`, and let `f` and `g` be nonzero `v`-minimal elements of `J` and of `J_A A'`. Then `𝒪(A', J, v) = 𝒪(A', J_A A', v)`. -/
theorem centerLocalization_chart_eq {θ : L} (hgen : Algebra.adjoin K ({θ} : Set L) = ⊤)
    (hθ : IsIntegral A θ) {J : Ideal (integralClosure A L)}
    (hJ : ∀ g : L ≃ₐ[K] L, ∀ x ∈ J, g • x ∈ J) {δ : integralClosure A L}
    (hδ : (δ : L) = aeval θ (derivative (minpoly K θ)))
    (hvΔ : v (aeval θ (derivative (minpoly K θ))) = 1)
    (hR : ∀ r ∈ (integralClosure A L).toSubring, v r ≤ 1) {f g : integralClosure A L}
    (hf : IsMinimal v (R := (integralClosure A L).toSubring) J f)
    (hg : IsMinimal v (R := (integralClosure A L).toSubring)
      ((J.comap (algebraMap A (integralClosure A L))).map (algebraMap A (integralClosure A L))) g)
    (hf0 : (f : L) ≠ 0) (hg0 : (g : L) ≠ 0) :
    centerLocalization v (chart (integralClosure A L).toSubring J f) =
      centerLocalization v (chart (integralClosure A L).toSubring
        ((J.comap (algebraMap A (integralClosure A L))).map (algebraMap A (integralClosure A L)))
        g) :=
  centerLocalization_chart_eq_of_map_eq v hR hf hg hf0 hg0
    (map_centerLocalization_eq v A K hgen hθ hJ hδ hvΔ)

end Center

/-! ### Lemma 14.22.8: the normal hull of the result of an isolated step -/

section NormalHull

variable {L : Type*} [Field L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation L Γ₀)

/-- **Lemma 14.22.8, the key step of the proof.** Let `C₀` be a subring of `L`, and let `D` be its local ring at the center of `v`. If `x ∈ L` is integral over `D`, then there is `s ∈ C₀` with `v s = 1` such that `s x` is integral over `C₀`. The handbook clears the denominators of an equation of `x` over `D`. The Lean proof shows that `D` is the localization of `C₀` at the elements of value `1`, and it uses `IsIntegral.exists_multiple_integral_of_isLocalization` of Mathlib. -/
theorem exists_mul_isIntegral (C₀ : Subring L) {x : L}
    (hx : IsIntegral (centerLocalization v C₀) x) :
    ∃ s ∈ C₀, v s = 1 ∧ IsIntegral C₀ (s * x) := by
  let M : Submonoid C₀ :=
    { carrier := {s | v (s : L) = 1}
      mul_mem' := fun {a b} ha hb => by
        change v ((a : L) * b) = 1
        rw [map_mul, ha, hb, one_mul]
      one_mem' := map_one v }
  let : Algebra C₀ (centerLocalization v C₀) :=
    (Subring.inclusion (le_centerLocalization v C₀)).toAlgebra
  have : IsScalarTower C₀ (centerLocalization v C₀) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization M (centerLocalization v C₀) := by
    refine (isLocalization_iff M _).2 ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ?_⟩
    · have hy0 : ((y : C₀) : L) ≠ 0 := fun h => by
        have := y.2
        change v ((y : C₀) : L) = 1 at this
        rw [h, map_zero] at this
        exact zero_ne_one this
      have hinv : ((y : C₀) : L)⁻¹ ∈ centerLocalization v C₀ :=
        ⟨1, C₀.one_mem, (y : C₀), (y : C₀).2, y.2, inv_mul_cancel₀ hy0⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      exact mul_inv_cancel₀ hy0
    · obtain ⟨a, ha, t, ht, hvt, hz⟩ := z.2
      exact ⟨(⟨a, ha⟩, ⟨⟨t, ht⟩, hvt⟩), Subtype.ext hz⟩
    · refine ⟨1, ?_⟩
      have : a = b := Subtype.ext (congrArg (fun y : centerLocalization v C₀ => (y : L)) hab)
      rw [this]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
  exact ⟨((m : C₀) : L), (m : C₀).2, m.2, by rwa [Submonoid.smul_def, Subring.smul_def] at hm⟩

/-- **Lemma 14.22.8, the local ring of the normal hull.** Let `C₀` be a subring of `L`, and let `D = (C₀)_𝔠` be its local ring at the center of `v`. Let `B'` be the integral closure of `C₀` in `L`, and let `B̃` be the integral closure of `D` in `L`. Then `B' ⊆ B̃ ⊆ B'_{𝔫'}`, and `B̃` and `B'` have the same local ring at the center of `v`. So `D̃ = B'_{𝔫'}`. In the handbook `C₀ = C[θ]` with `C = A[I_0/f_0]`, and `D = 𝒪(A', J, ν')`. Then `B'` is also the integral closure of `C` in `L`, because `θ` is integral over `C`. -/
theorem centerLocalization_integralClosure (C₀ : Subring L) :
    centerLocalization v (integralClosure (centerLocalization v C₀) L).toSubring =
      centerLocalization v (integralClosure C₀ L).toSubring := by
  let : Algebra C₀ (centerLocalization v C₀) :=
    (Subring.inclusion (le_centerLocalization v C₀)).toAlgebra
  have : IsScalarTower C₀ (centerLocalization v C₀) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine centerLocalization_eq_of_le v (fun x hx => ?_) (fun x hx => ?_)
  · rw [Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx ⊢
    exact hx.tower_top
  · rw [Subalgebra.mem_toSubring, mem_integralClosure_iff] at hx
    obtain ⟨s, hs, hvs, hint⟩ := exists_mul_isIntegral v C₀ hx
    refine ⟨s * x, (mem_integralClosure_iff C₀ L).2 hint, s, ?_, hvs, mul_comm x s⟩
    exact (mem_integralClosure_iff C₀ L).2 (isIntegral_algebraMap (x := (⟨s, hs⟩ : C₀)))

end NormalHull

end Singularity.T0EquivariantGluing
