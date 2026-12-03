/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Dominance
import Singularity.Valuation.T1TieRootObstruction

/-!
# The dominance at a value over the union base for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580, item B6). It proves the named hypothesis `Singularity.T2DefectStep.DominanceAtValue` of `Singularity/Valuation/T2DefectStep.lean`. This is the dominant index theorem over a union base when the distance is a value of the base (Volume 9, Theorem 5.3.8 of the handbook for `λ ∈ G'`, with Theorem 4.4.4 and Theorem 4.4.2), over the union base `B = h(k(ψ(G)))` of `G' = n₀⁻¹G`, where `ψ(u) ^ n₀ = φ(u)`. With `Singularity.T2Dominance.defectStep_of_caseOne_of_dominanceAtValue`, the hypothesis `CaseOneDichotomy` alone gives `Singularity.T2Assembly.DefectStep`. The hypothesis `CaseOneDichotomy` stays open.

## Main results

* `exists_isLinearlyDominant_of_roots`: kernel 13 over a general base `B` with a field of roots `E`.
* `exists_polynomialRepresentative`: H3 over the union base (Lemma 4.2.29 and Lemma 4.2.19).
* `exists_isLinearlyDominant_of_root`: kernel 13 over the union base of `ψ`, with the union base of the roots `ψ'(u) = ψ(u) ^ (1 / p ^ n)` as the field of roots.
* `not_root_of_oddPart`: Steps 1, 3 and 4 of the tie theorem over an algebraically maximal base, from the odd part obstruction.
* `exists_valuation_eq_pow_of_tie`: the tie theorem (Theorem 4.4.2) over a base.
* `oddPart_rootBase`: the odd part obstruction over the union base of `ψ`, in membership form, from `Singularity.T2Dominance.tieOddPartObstruction_rootBase`.
* `dominanceAtValue_holds`: the hypothesis `DominanceAtValue p r` holds.
* `defectStep_of_caseOne`: `CaseOneDichotomy p r` gives `Singularity.T2Assembly.DefectStep p r`.

## The proof

The proof follows kernel 13 of Target T1 in `Singularity/Valuation/T1DominanceAtValue.lean`, `Singularity/Valuation/T1TieValue.lean`, `Singularity/Valuation/T1TieRootObstruction.lean` and `Singularity/Valuation/T1OddPart.lean`, with these changes.

* The field of roots. Target T1 uses the field `B(y)` with `y_i ^ (p ^ n) = z_i` and the Laurent monomials of `k(z)`. Here we take the union base `E` of the map `ψ'(u) = ψ(u) ^ (1 / p ^ n)`. This is a map of groups, because the Frobenius map of `Ω` is bijective. The monomials `ψ'(g_i)` are a graded `p`-basis of `E` (`Singularity.T2Dominance.gradedPBasis_unionBase`), and `E` is algebraically maximal (`Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one`). The field `E` lies in `B(ψ'(G))` (`unionBase_le_sup`), because `B(ψ'(G))` is algebraic over the henselian field `B`.
* The radical grading. The radical grading of `L(θ, y)` is a value grading when the elements `c y ^ a` with `c ∈ B` and `a ∈ {0, ..., p ^ n - 1} ^ r` have values that separate the exponents (`isValueGrading_radicalGrading_of_ne`). Over the union base, `c y ^ a` has the value of a monomial `ψ'(p ^ n s + ∑ a_i g_i)`, and the values `g_i` are independent modulo `p`. So equal values give `p ^ n ∣ a_i - b_i` (`pow_dvd_of_sum_eq_pow_nsmul`).
* H3. The density of the base in `L` comes from `Singularity.T2Assembly.exists_valuation_sub_lt`.
* The tie value. The distance is the value of `y₀ ∈ B`, so `λ ∈ G'` and Step 0 of Theorem 5.7.9 does not change the base. The odd part obstruction over `B` is `Singularity.T2Dominance.tieOddPartObstruction_rootBase`. The root obstruction (`not_root_of_oddPart`) and the tie theorem (`exists_valuation_eq_pow_of_tie`) quantify over the elements `m ∈ B` in place of the Laurent monomials.

## What is not proved

* `CaseOneDichotomy` (Theorem 5.3.8, Case 1, off the values) is not proved here.
* Target T2 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Theorem 5.3.8, Theorem 5.3.7, Theorem 4.4.4, Theorem 4.4.2, Theorem 5.7.9, Step 2, Theorem 5.7.15, part 1, Proposition 5.4.9, Lemma 4.2.18, Lemma 4.2.19 and Lemma 4.2.29.
-/

open Polynomial hiding monomial
open IntermediateField Finset

namespace Singularity.T2DominanceAtValue

open T1DescentAssembly T1DominanceAtValue T2Assembly T2UnionMaximal T2Dominance

universe u

/-! ### Divisibility by powers of `p` -/

section Lattice

variable {M ι : Type*} [AddCommGroup M] [HasUniqueDiv M] [Fintype ι] {p : ℕ} {γ : ι → M}

/-- **Independence modulo `p ^ n`.** Let the classes of the `γ_i` be independent modulo `p`, with `p ≠ 0`. If `∑ c_i γ_i = p ^ n h`, then `p ^ n` divides each `c_i`. -/
theorem pow_dvd_of_sum_eq_pow_nsmul (hp : p ≠ 0) (hγ : IsIndependentModP p γ) (n : ℕ) :
    ∀ (c : ι → ℤ) (h : M), ∑ i, c i • γ i = p ^ n • h → ∀ i, (p : ℤ) ^ n ∣ c i := by
  induction n with
  | zero => intro c _ _ i; simp
  | succ n ih =>
    intro c h hc i
    have hdvd := hγ c (p ^ n • h) (by rw [hc, smul_smul, ← pow_succ'])
    choose e he using hdvd
    have h1 : ∑ i, e i • γ i = p ^ n • h := by
      apply nsmul_right_injective hp
      dsimp only
      rw [← mul_nsmul, ← pow_succ, ← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, mul_zsmul, natCast_zsmul, smul_comm]
    rw [he i, pow_succ']
    exact mul_dvd_mul_left _ (ih e h h1 i)

end Lattice

/-! ### Graded `p`-bases for equivalent valuations -/

section Equiv

variable {K Γ₀ Γ₀' ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₀'] [Fintype ι]

/-- **A graded `p`-basis for an equivalent valuation.** Let `v` and `v'` compare the values in the same way. Then each graded `p`-basis for `v` is a graded `p`-basis for `v'`. -/
theorem gradedPBasis_of_le_iff {v : Valuation K Γ₀} {v' : Valuation K Γ₀'}
    (hv : ∀ a b, v a ≤ v b ↔ v' a ≤ v' b) {p : ℕ} {x : ι → K} (h : GradedPBasis v p x) :
    GradedPBasis v' p x where
  ne_zero := h.ne_zero
  exists_eq_one := h.exists_eq_one
  exists_sum_eq := h.exists_sum_eq
  valuation_mul_pow_ne i j hij a b ha hb heq := by
    apply h.valuation_mul_pow_ne i j hij a b ha hb
    rw [← map_pow, ← map_mul, ← map_pow, ← map_mul] at heq ⊢
    exact le_antisymm ((hv _ _).2 heq.le) ((hv _ _).2 heq.ge)

end Equiv

/-! ### The value grading of `L(θ, y)` -/

section Grading

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {r q : ℕ}

/-- **The radical grading is a value grading.** Let each nonzero element of `S` have the value of an element of `B`, and let the elements `c y ^ a` and `c' y ^ b` with `c, c' ∈ B` nonzero and `a ≠ b` have different values. Then `radicalGrading S F y` is a value grading of `F` for the restriction of `W`. -/
theorem isValueGrading_radicalGrading_of_ne [NeZero q] {S B F : IntermediateField k Ω}
    {y : Fin r → Ω} (hS : ∀ c ∈ S, c ≠ 0 → ∃ b ∈ B, W.valuation c = W.valuation b)
    (hsep : ∀ c ∈ B, ∀ c' ∈ B, c ≠ 0 → c' ≠ 0 → ∀ a b : Fin r → Fin q, a ≠ b →
      W.valuation (c * ∏ i, y i ^ (a i : ℕ)) ≠ W.valuation (c' * ∏ i, y i ^ (b i : ℕ))) :
    IsValueGrading (W.comap (algebraMap F Ω)).valuation (radicalGrading (q := q) S F y) where
  one_mem := ⟨1, one_mem S, by simp⟩
  mul_mem := by
    rintro a x x' ⟨c, hc, hx⟩ ⟨c', hc', hx'⟩
    refine ⟨c * c', mul_mem hc hc', ?_⟩
    rw [IntermediateField.coe_mul, hx, hx']
    simp only [Pi.zero_apply, Fin.val_zero, pow_zero, prod_const_one, mul_one, mul_assoc]
  valuation_ne := by
    rintro a b x x' hab ⟨c, hc, hx⟩ ⟨c', hc', hx'⟩ hx0 hx'0 h
    have hc0 : c ≠ 0 := fun h0 => hx0 (Subtype.ext (by rw [hx, h0, zero_mul]; rfl))
    have hc'0 : c' ≠ 0 := fun h0 => hx'0 (Subtype.ext (by rw [hx', h0, zero_mul]; rfl))
    obtain ⟨d, hd, hcd⟩ := hS c hc hc0
    obtain ⟨d', hd', hcd'⟩ := hS c' hc' hc'0
    have hd0 : d ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hcd
      exact hc0 hcd
    have hd'0 : d' ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hcd'
      exact hc'0 hcd'
    have h' := (valuation_eq_iff_of_comap_eq rfl x x').1 h
    change W.valuation (x : Ω) = W.valuation (x' : Ω) at h'
    rw [hx, hx', map_mul, map_mul, hcd, hcd', ← map_mul, ← map_mul] at h'
    exact hsep d hd d' hd' hd0 hd'0 a b hab h'

end Grading

/-! ### Kernel 13 over a base with a field of roots -/

section Core

set_option maxHeartbeats 1600000 in
/-- **Kernel 13 over a base with a field of roots.** Let `θ₀` be a coordinate of `L` over a base `B`, let `L(θ)/L` be a defect step, and let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Let `E ⊇ B` be a field of roots: `E ⊆ B(T)` with `t ^ (p ^ n) ∈ B` for each `t ∈ T`, and `y_i ^ (p ^ n) = u_i` with `y_i ∈ E` and `u_i ∈ B`. Let the monomials `u ^ a` and `y ^ a` with `a ∈ {0, ..., p - 1} ^ r` be graded `p`-bases of `B` and of `E`, let `E` be algebraically maximal, and let the elements `c y ^ a` with `c ∈ B` and `a ∈ {0, ..., p ^ n - 1} ^ r` have values that separate the exponents `a`. Then the conclusion of `Singularity.T2DefectStep.DominanceAtValue` holds for this instance, from a pseudo Cauchy sequence, a representative `g₀` of degree less than `p ^ (n + 1)`, and the tie values `h4`.

The proof feeds `Singularity.T1DominanceAtValue.exists_dominantIndex_one_of_radical_of_isGLB` with `K = B`, `N = L`, `M = L(θ, T)`, `E` and the field `L(θ, T)` in the place of `Ω`. It is the proof of `Singularity.T1DominanceAtValue.exists_isLinearlyDominant_of_data` with `E` in place of `B(y)`. -/
theorem exists_isLinearlyDominant_of_roots {k Ω : Type*} [Field k] {p : ℕ} [CharP k p]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω} [MulArchimedean W.ValueGroup]
    {L B E : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {r n : ℕ} {u y : Fin r → Ω} (hu : ∀ i, u i ∈ B)
    (hyE : ∀ i, y i ∈ E) (hy : ∀ i, y i ^ p ^ n = u i) {T : Set Ω}
    (hTB : ∀ t ∈ T, t ^ p ^ n ∈ B) (hBE : B ≤ E) (hET : E ≤ B ⊔ adjoin k T)
    (hX : GradedPBasis (W.valuation.comap (algebraMap B Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨u i, hu i⟩ : B) ^ (a i : ℕ))
    (hXE : GradedPBasis (W.valuation.comap (algebraMap E Ω)) p
      fun a : Fin r → Fin p => ∏ i, (⟨y i, hyE i⟩ : E) ^ (a i : ℕ))
    (hmax : IsAlgebraicallyMaximalIn E W.valuation)
    (hvalE : ∀ b ∈ B, b ≠ 0 → ∃ d ∈ E, W.valuation b = W.valuation d ^ p ^ n)
    (hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ E, W.valuation (e - d) < 1)
    (hsep : ∀ c ∈ B, ∀ c' ∈ B, c ≠ 0 → c' ≠ 0 → ∀ a b : Fin r → Fin (p ^ n), a ≠ b →
      W.valuation (c * ∏ i, y i ^ (a i : ℕ)) ≠ W.valuation (c' * ∏ i, y i ^ (b i : ℕ)))
    {cs : ℕ → B} (hc : IsTranscendentalPseudoLimit W cs θ₀)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : B[X]} (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀))
    (hdeg : g₀.natDegree < p ^ (n + 1)) {y₀ : Ω} (hy₀ : y₀ ∈ B) (hy₀0 : y₀ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation y₀))
    (h4 : ∀ s ∈ L, ∀ g : B[X], aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) → ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) j ≤
        endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) 1) →
      endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) J =
        endpointWeight W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) 1 →
      ∃ b ∈ B, W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p) :
    ∃ c ∈ L, ∃ g : B[X], aeval θ₀ g = (θ - c) ^ p - (θ - c) ∧
      IsLinearlyDominant W.valuation θ₀ (W.valuation y₀) (g.map (algebraMap B Ω)) := by
  classical
  -- The characteristic.
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  -- The base, the coordinate and the defect step.
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hvalθ := T2DefectStep.value_of_isDefectStep hC hD
  have hθ₀L : θ₀ ∈ L := hC.mem
  have hzL : θ ^ p - θ ∈ L := hD.artinSchreier
  -- The fields.
  obtain ⟨Lθ, hLθ⟩ : ∃ Lθ : IntermediateField k Ω, L ⊔ adjoin k {θ} = Lθ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : IntermediateField k Ω, Lθ ⊔ adjoin k T = F := ⟨_, rfl⟩
  have hLLθ : L ≤ Lθ := hLθ ▸ le_sup_left
  have hθLθ : θ ∈ Lθ := hLθ ▸ (le_sup_right : adjoin k {θ} ≤ _) (subset_adjoin k _ rfl)
  have hLθF : Lθ ≤ F := hF ▸ le_sup_left
  have hBLθ : B ≤ Lθ := hBL.trans hLLθ
  have hKEP : E ≤ L ⊔ adjoin k T := hET.trans (sup_le_sup_right hBL _)
  have hLEF : L ⊔ adjoin k T ≤ F := hF ▸ sup_le_sup_right hLLθ _
  have hKEF : E ≤ F := hKEP.trans hLEF
  -- The algebras.
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  let : Algebra L F := (inclusion (hLLθ.trans hLθF)).toRingHom.toAlgebra
  let : Algebra B F := (inclusion (hBLθ.trans hLθF)).toRingHom.toAlgebra
  let : Algebra B E := (inclusion hBE).toRingHom.toAlgebra
  let : Algebra E F := (inclusion hKEF).toRingHom.toAlgebra
  have : IsScalarTower B L F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower B E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  -- The valuations.
  let WF := W.comap (algebraMap F Ω)
  have : MulArchimedean WF.ValueGroup := mulArchimedean_comap
  let wN := WF.valuation.comap (algebraMap L F)
  let v := wN.comap (algebraMap B L)
  let vE := WF.valuation.comap (algebraMap E F)
  have hwF : ∀ a b : F, WF.valuation a ≤ WF.valuation b ↔
      W.valuation (algebraMap F Ω a) ≤ W.valuation (algebraMap F Ω b) :=
    valuation_le_iff_of_comap_eq rfl
  -- The elements.
  let tL : L := ⟨θ₀, hθ₀L⟩
  let zL : L := ⟨θ ^ p - θ, hzL⟩
  let y₀B : B := ⟨y₀, hy₀⟩
  let zB : Fin r → B := fun i => ⟨u i, hu i⟩
  let yE : Fin r → E := fun i => ⟨y i, hyE i⟩
  have hyEB : ∀ i, yE i ^ p ^ n = algebraMap B E (zB i) := fun i => Subtype.ext (hy i)
  have hfeval : ∀ g : B[X], (((g.map (algebraMap B L)).eval tL : L) : Ω) = aeval θ₀ g :=
    fun g => by
      rw [eval_map_algebraMap]
      change algebraMap L Ω (aeval tL g) = _
      rw [← aeval_algebraMap_apply]
      rfl
  have hFeval : ∀ P : E[X], algebraMap F Ω (aeval (algebraMap L F tL) P) = aeval θ₀ P :=
    fun P => by
      rw [← aeval_algebraMap_apply]
      rfl
  -- The graded `p`-bases of `B` and of `E`.
  have hvB : ∀ a b : B, v a ≤ v b ↔
      W.valuation (algebraMap B Ω a) ≤ W.valuation (algebraMap B Ω b) := fun a b =>
    hwF (algebraMap L F (algebraMap B L a)) (algebraMap L F (algebraMap B L b))
  have hB : GradedPBasis v p fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ) :=
    gradedPBasis_of_le_iff (fun a b => (hvB a b).symm) hX
  have hx : ∀ a : Fin r → Fin p, ∃ d : Fin r → ℕ, ∏ i, zB i ^ (a i : ℕ) = ∏ j, zB j ^ d j :=
    fun a => ⟨fun j => a j, rfl⟩
  have hEK : ∀ e : E, ∃ b : B, e ^ p ^ n = algebraMap B E b := fun e =>
    ⟨⟨_, pow_mem_of_mem_sup hTB (hET e.2)⟩, Subtype.ext rfl⟩
  have hvKE : ∀ a b : E, vE a ≤ vE b ↔
      W.valuation (algebraMap E Ω a) ≤ W.valuation (algebraMap E Ω b) := fun a b =>
    hwF (algebraMap E F a) (algebraMap E F b)
  have hBE' : GradedPBasis vE p fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ) :=
    gradedPBasis_of_le_iff (fun a b => (hvKE a b).symm) hXE
  -- The values and residues of `F`.
  have hFpow : ∀ e ∈ F, e ^ p ^ n ∈ Lθ := fun e he =>
    pow_mem_of_mem_sup (fun t ht => hBLθ (hTB t ht)) (hF ▸ he)
  have hvalF' : ∀ e ∈ F, e ≠ 0 → ∃ d ∈ E, W.valuation e = W.valuation d := by
    intro e he he0
    obtain ⟨b, hb, hbe⟩ := hvalθ _ (hLθ ▸ hFpow e he) (pow_ne_zero _ he0)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hbe
      exact pow_ne_zero _ he0 hbe
    obtain ⟨d, hd, hdb⟩ := hvalE b hb hb0
    refine ⟨d, hd, (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.ne_zero)).1 ?_⟩
    rw [← map_pow, hbe, hdb]
  have hresF : ∀ e ∈ F, W.valuation e = 1 → ∃ d ∈ E, W.valuation (e - d) < 1 :=
    fun e _ he1 => hres e he1
  -- The immediate extensions.
  have hL : ImmediateOver v wN := by
    refine immediateOver_of_values wN (fun a b => hwF _ _) (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨b, hb, h⟩ := hC.value u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨b, hb⟩, h⟩
    · obtain ⟨b, hb, h⟩ := hC.residue u u.2 hu
      exact ⟨⟨b, hb⟩, h⟩
  have hLE : ImmediateOver vE WF.valuation := by
    refine immediateOver_of_values WF.valuation hwF (fun u hu => ?_) fun u hu => ?_
    · obtain ⟨d, hd, h⟩ := hvalF' u u.2 fun h0 => hu (Subtype.ext h0)
      exact ⟨⟨d, hd⟩, h⟩
    · obtain ⟨d, hd, h⟩ := hresF u u.2 hu
      exact ⟨⟨d, hd⟩, h⟩
  -- Lemma 4.2.30 (1) over `E`.
  have hθLE : θ ∉ L ⊔ adjoin k T := fun h =>
    hD.not_mem (mem_of_mem_sup_of_artinSchreier (n := n) (fun t ht => hBL (hTB t ht)) hzL h)
  have h5' : ∀ e ∈ E, ∀ x ∈ L ⊔ adjoin k T, θ ^ p - θ ≠ e + (x ^ p - x) :=
    fun e he x hx => artinSchreier_ne_of_isAlgebraicallyMaximalIn hmax hKEP hLEF
      (hLθF hθLθ) hθLE hvalF' hresF he hx
  -- The value grading.
  have hV := isValueGrading_radicalGrading_of_ne (q := p ^ n) (S := Lθ) (B := B) (F := F)
    (fun c hc hc0 => hvalθ c (hLθ ▸ hc) hc0) hsep
  have hV0 : ∀ u : L, algebraMap L F u ∈ radicalGrading (q := p ^ n) Lθ F y 0 :=
    fun u => ⟨u, hLLθ u.2, by simp; rfl⟩
  have hyV : ∀ a : Fin r → Fin (p ^ n), algebraMap E F (∏ i, yE i ^ (a i : ℕ)) ∈
      radicalGrading (q := p ^ n) Lθ F y a := fun a => ⟨1, one_mem _, by simp [yE]; rfl⟩
  -- The transcendental pseudo limit and the distance.
  have hT : IsTranscendentalPseudoLimit WF cs (algebraMap L F tL) :=
    isTranscendentalPseudoLimit_comap (t := algebraMap L F tL) hc
  have hℓ0 : v y₀B ≠ 0 := (Valuation.ne_zero_iff _).2 fun h0 => hy₀0 (congrArg Subtype.val h0)
  have hglbF : IsGLB (Set.range fun a : B => WF.valuation (algebraMap L F tL - algebraMap B F a))
      (v y₀B) :=
    isGLB_comap (F := F) (fun a : B => algebraMap L F tL - algebraMap B F a) (algebraMap B F y₀B)
      hglb
  -- Lemma A3.6 over `E`.
  have hT' : ∀ t ∈ T, IsIntegral L t := fun t ht =>
    IsIntegral.of_pow (pow_pos hp.pos n) (isIntegral_algebraMap (x := (⟨_, hBL (hTB t ht)⟩ : L)))
  have hA : ∀ x ∈ L ⊔ adjoin k T, ∀ e ∈ E,
      1 ≤ W.valuation ((θ ^ p - θ) - (x ^ p - x) - e) := fun x hx e he =>
    one_le_valuation_of_not_mem_add (T2DefectStep.isHenselianIn_of_isCoordinateOver hC) hT' hKEP
      ((le_sup_left : L ≤ _) hzL) h5' hx he
  have hA36N : ∀ s : L, ∀ e : E,
      1 ≤ WF.valuation (algebraMap L F (zL - (s ^ p - s)) - algebraMap E F e) := by
    intro s e
    refine one_le_valuation_comap ?_
    have h := hA s ((le_sup_left : L ≤ _) s.2) e e.2
    exact h
  have hA36 : ∀ P : E[X], ∀ b : E, 1 ≤ WF.valuation (algebraMap L F
      ((g₀.map (algebraMap B L)).eval tL) - (aeval (algebraMap L F tL) P ^ p -
        aeval (algebraMap L F tL) P) - algebraMap E F b) := by
    intro P b
    refine one_le_valuation_comap ?_
    have hPx : s₀ + aeval θ₀ P ∈ L ⊔ adjoin k T :=
      add_mem ((le_sup_left : L ≤ _) hs₀) (aeval_mem (fun e => hKEP e.2)
        ((le_sup_left : L ≤ _) hθ₀L) P)
    have h := hA _ hPx b b.2
    rw [map_sub (algebraMap F Ω), map_sub (algebraMap F Ω), map_sub (algebraMap F Ω),
      map_pow (algebraMap F Ω), hFeval]
    change 1 ≤ W.valuation (((g₀.map (algebraMap B L)).eval tL : L) - _ - (b : Ω))
    rw [hfeval, hg₀]
    convert h using 3
    rw [add_pow_char]
    ring
  -- The tie values.
  have htie : ∀ f₀ ∈ artinSchreierRep B p tL zL, ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN tL (v y₀B) f₀ j ≤ endpointWeight wN tL (v y₀B) f₀ 1) →
      endpointWeight wN tL (v y₀B) f₀ J = endpointWeight wN tL (v y₀B) f₀ 1 →
      ∃ u ∈ radicalGrading (q := p ^ n) Lθ F y 0,
        wN ((hasseDeriv J f₀).eval tL) = WF.valuation u ^ p := by
    rintro f₀ ⟨⟨g, rfl⟩, s, hs⟩ J hJ hle heq
    have hs' : aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) := by
      rw [← hfeval, hs]
      rfl
    obtain ⟨b, hb, hbv⟩ := h4 s s.2 g hs' J hJ
      (fun j hj => (endpointWeight_le_iff (F := F) tL y₀B g j 1).1 (hle j hj))
      ((endpointWeight_eq_iff (F := F) tL y₀B g J 1).1 heq)
    refine ⟨algebraMap B F ⟨b, hb⟩, ⟨b, hBLθ hb, by simp; rfl⟩, ?_⟩
    change WF.valuation (algebraMap L F _) = _
    rw [← map_pow, valuation_eq_iff_of_comap_eq rfl]
    change W.valuation ((((hasseDeriv J (g.map (algebraMap B L))).eval tL : L)) : Ω) =
      W.valuation (b ^ p)
    rw [hasseDeriv_map, hfeval, map_pow]
    exact hbv
  -- The representative.
  have hfRep : g₀.map (algebraMap B L) ∈ artinSchreierRep B p tL zL :=
    ⟨⟨g₀, rfl⟩, ⟨s₀, hs₀⟩, Subtype.ext (by rw [hfeval, hg₀]; rfl)⟩
  have hdegf : (g₀.map (algebraMap B L)).natDegree < p ^ (n + 1) :=
    natDegree_map_le.trans_lt hdeg
  have hθ₁F : θ - s₀ ∈ F := hLθF (sub_mem hθLθ (hLLθ hs₀))
  have hθ₁0 : (⟨θ - s₀, hθ₁F⟩ : F) ∈ radicalGrading (q := p ^ n) Lθ F y 0 :=
    ⟨θ - s₀, sub_mem hθLθ (hLLθ hs₀), by simp⟩
  have hθ₁ : (⟨θ - s₀, hθ₁F⟩ : F) ^ p - ⟨θ - s₀, hθ₁F⟩ =
      algebraMap F F (algebraMap L F ((g₀.map (algebraMap B L)).eval tL)) := by
    apply Subtype.ext
    change (θ - s₀) ^ p - (θ - s₀) = (((g₀.map (algebraMap B L)).eval tL : L) : Ω)
    rw [hfeval, hg₀, sub_pow_char]
    ring
  -- Kernel 13.
  obtain ⟨g, ⟨⟨g', rfl⟩, s, hs⟩, hdom, -⟩ :=
    exists_dominantIndex_one_of_radical_of_isGLB (K := B) (N := L) (M := F) (E := E) (Ω := F)
      (W := WF) (v := v) (wN := wN) (x := fun a : Fin r → Fin p => ∏ i, zB i ^ (a i : ℕ))
      (V := radicalGrading (q := p ^ n) Lθ F y) (z := zL) (nE := n) (u := zB) (y := yE)
      (deg := id) (vE := vE) (wΩ := WF.valuation)
      (xE := fun a : Fin r → Fin p => ∏ i, yE i ^ (a i : ℕ))
      (VΩ := radicalGrading (q := p ^ n) Lθ F y) hB hL (fun _ => rfl) hV hV0 hT hℓ0 hglbF
      hA36N ⟨y₀B, rfl⟩ htie hx hyEB hEK Function.injective_id hyV hBE' hLE (fun _ => rfl) hV
      (fun _ _ h => h) hfRep hdegf hθ₁0 hθ₁ hA36
  -- The conclusion in `Ω`.
  refine ⟨s, s.2, g', ?_, fun j hj => ?_⟩
  · rw [← hfeval, hs, sub_pow_char]
    change θ ^ p - θ - ((s : Ω) ^ p - s) = _
    ring
  · exact (endpointWeight_lt_iff (F := F) tL y₀B g' j 1).1 (hdom j hj)

end Core

/-! ### The union base of the roots -/

section RootBase

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {G : Type*} [Monoid G] {ψ ψ' : G →* Ωˣ} {q : ℕ}

/-- **The union base grows with the roots.** Let `ψ'(u) ^ q = ψ(u)` for each `u`. Then the union base of `ψ` is contained in the union base of `ψ'`. -/
theorem unionBase_le_of_pow (hψ' : ∀ u, (ψ' u : Ω) ^ q = ψ u) :
    unionBase k W ψ ≤ unionBase k W ψ' := by
  refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
    (isHenselizationIn_henselization W.valuation _).isHenselianIn ?_
  rw [adjoin_le_iff]
  rintro _ ⟨u, rfl⟩
  change (ψ u : Ω) ∈ unionBase k W ψ'
  rw [← hψ' u]
  exact pow_mem (mem_unionBase ψ' u) q

/-- **The union base of the roots is generated by the roots.** Let `q > 0` and `ψ'(u) ^ q = ψ(u)` for each `u`. Then the union base of `ψ'` is contained in `B(ψ'(G))`, with `B` the union base of `ψ`. The field `B(ψ'(G))` is algebraic over the henselian field `B`, so it is henselian, and it contains `k(ψ'(G))`. -/
theorem unionBase_le_sup (hq : 0 < q) (hψ' : ∀ u, (ψ' u : Ω) ^ q = ψ u) :
    unionBase k W ψ' ≤ unionBase k W ψ ⊔ adjoin k (Set.range fun u => (ψ' u : Ω)) := by
  refine (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _ ?_ le_sup_right
  have hint : ∀ y ∈ Set.range (fun u => (ψ' u : Ω)), IsIntegral (unionBase k W ψ) y := by
    rintro _ ⟨u, rfl⟩
    refine IsIntegral.of_pow hq ?_
    change IsIntegral _ ((ψ' u : Ω) ^ q)
    rw [hψ' u]
    exact isIntegral_algebraMap (x := (⟨_, mem_unionBase ψ u⟩ : unionBase k W ψ))
  have := isAlgebraic_adjoin hint
  have hB : IsHenselianIn W.valuation (unionBase k W ψ) :=
    (isHenselizationIn_henselization W.valuation _).isHenselianIn
  rw [← restrictScalars_adjoin_eq_sup]
  exact isHenselianIn_restrictScalars_of_isAlgebraic (N := unionBase k W ψ) W.valuation hB _

end RootBase

/-! ### Kernel 13 over the union base -/

section Roots

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {ψ ψ' : V.ValueGroupˣ →* Ωˣ} {n : ℕ}

omit [IsAlgClosed k] [CharP k p] in
/-- **The monomials of the roots separate the exponents.** Let a monomial `ψ(u)` of value `1` have `u = 1`, and let `ψ'(u) ^ (p ^ n) = ψ(u)`. Let `y_i = ψ'(g_i)` with `g` independent modulo `p`. Let `c, c'` be nonzero elements of the union base `B` of `ψ`, and let `a ≠ b` be exponents in `{0, ..., p ^ n - 1} ^ r`. Then `w(c y ^ a) ≠ w(c' y ^ b)`. The value of `c` is the value of `ψ(s) = ψ'(s) ^ (p ^ n)`, so `c y ^ a` has the value of the monomial `ψ'(p ^ n s + ∑ a_i g_i)`. Equal values give `∑ (a_i - b_i) g_i ∈ p ^ n G`, and so `p ^ n` divides each `a_i - b_i`. -/
theorem valuation_mul_prod_ne [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    (hψ' : ∀ u, (ψ' u : Ω) ^ p ^ n = ψ u) :
    ∀ c ∈ unionBase k W ψ, ∀ c' ∈ unionBase k W ψ, c ≠ 0 → c' ≠ 0 →
      ∀ a b : Fin r → Fin (p ^ n), a ≠ b →
        W.valuation (c * ∏ i, monomial ψ' (g i) ^ (a i : ℕ)) ≠
          W.valuation (c' * ∏ i, monomial ψ' (g i) ^ (b i : ℕ)) := by
  have hp : p.Prime := Fact.out
  have h1' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun u hu =>
    h1 u (by rw [← hψ' u, map_pow, hu, one_pow])
  have key : ∀ (s : V.ValueGroupˣ) (a : Fin r → Fin (p ^ n)),
      (ψ s : Ω) * ∏ i, monomial ψ' (g i) ^ (a i : ℕ) =
        monomial ψ' (p ^ n • Additive.ofMul s + ∑ i, (a i : ℕ) • g i) := by
    intro s a
    rw [monomial_add, monomial_nsmul, monomial_sum]
    simp only [monomial_nsmul]
    congr 1
    exact (hψ' s).symm
  intro c hc c' hc' hc0 hc'0 a b hab heq
  obtain ⟨s, hs⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 hc hc0
  obtain ⟨s', hs'⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 hc' hc'0
  rw [map_mul, map_mul, ← hs, ← hs', ← map_mul, ← map_mul, key, key] at heq
  have hmon := eq_of_valuation_monomial_eq h1' heq
  have hlin : ∑ i, (((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)) • g i =
      p ^ n • (Additive.ofMul s' - Additive.ofMul s) := by
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, smul_sub]
    rw [sub_eq_sub_iff_add_eq_add, add_comm, ← hmon, add_comm]
  apply hab
  funext i
  have hdvd := pow_dvd_of_sum_eq_pow_nsmul hp.ne_zero hd.independent n _ _ hlin i
  have hdvd' : ((p ^ n : ℕ) : ℤ) ∣ ((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ) := by
    rw [Nat.cast_pow]
    exact hdvd
  have hlt := (a i).isLt
  have hlt' := (b i).isLt
  have h0 : ((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hdvd' ?_
    rw [abs_lt]
    constructor <;> omega
  exact Fin.ext (by omega)

omit [IsAlgClosed k] [IsScalarTower k K Ω] [IsScalarTower k V K] in
/-- **H3 over the union base** (Volume 9, Lemma 4.2.29 and Lemma 4.2.19, in the setting of Target T2). Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Then there are `s ∈ L` and `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`. This is the proof of `Singularity.T1DominanceInputs.polynomialRepresentative_holds`, with the density of `Singularity.T2Assembly.exists_valuation_sub_lt`. -/
theorem exists_polynomialRepresentative [MulArchimedean W.ValueGroup]
    (hS : IsT2Setting r k K Ω V W) {B L : IntermediateField k Ω} {θ₀ θ : Ω}
    (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ) :
    ∃ s ∈ L, ∃ g : B[X], aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s) := by
  have hp : Fact p.Prime := ⟨T1DefectStep.prime_of_isDefectStep hD⟩
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hgL : ∀ g : B[X], aeval θ₀ g ∈ L := fun g => aeval_mem (fun e => hBL e.2) hC.mem g
  -- An approximation of `℘(θ)` in `B(θ₀)`.
  have hF₀ : θ ^ p - θ ∈ henselization W.valuation (B ⊔ adjoin k {θ₀}) := by
    rw [hC.henselization_eq]
    exact hD.artinSchreier
  obtain ⟨c, hc, huc⟩ := T2Assembly.exists_valuation_sub_lt hS _ hF₀ one_ne_zero
  rw [map_one] at huc
  have hcB : c ∈ adjoin B {θ₀} := by
    rw [← restrictScalars_adjoin_eq_sup] at hc
    exact hc
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff _ c).1 hcB
  -- A polynomial approximation.
  obtain ⟨g, hg⟩ : ∃ g : B[X], W.valuation ((θ ^ p - θ) - aeval θ₀ g) < 1 := by
    rcases eq_or_ne (aeval θ₀ Q) 0 with hq | hq
    · refine ⟨0, ?_⟩
      rw [hq, div_zero] at huc
      rwa [map_zero]
    obtain ⟨b, hb, hqb⟩ := hC.value _ (hgL Q) hq
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hqb
      exact hq hqb
    have hqb1 : W.valuation (aeval θ₀ Q / b) = 1 := by
      rw [map_div₀, hqb, div_self ((Valuation.ne_zero_iff _).2 hb0)]
    obtain ⟨b', hb', hqb'⟩ := hC.residue _ (div_mem (hgL Q) (hBL hb)) hqb1
    have hlt : W.valuation (aeval θ₀ Q - b * b') < W.valuation (aeval θ₀ Q) := by
      have heq : aeval θ₀ Q - b * b' = b * (aeval θ₀ Q / b - b') := by
        rw [mul_sub, mul_div_cancel₀ _ hb0]
      rw [heq, map_mul, hqb]
      exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb0)) hqb'
    have hbb : W.valuation (b * b') = W.valuation (aeval θ₀ Q) :=
      Valuation.map_eq_of_sub_lt W.valuation (by rwa [Valuation.map_sub_swap])
    obtain ⟨g, hg⟩ := T1DominanceInputs.exists_valuation_div_sub_aeval_lt_one θ₀ P Q
      (⟨b * b', mul_mem hb hb'⟩ : B)
      (by
        change W.valuation (b * b' - aeval θ₀ Q) < W.valuation (b * b')
        rw [Valuation.map_sub_swap, hbb]
        exact hlt)
    refine ⟨g, ?_⟩
    have h := Valuation.map_add_lt W.valuation huc hg
    rwa [sub_add_sub_cancel] at h
  -- Hensel's lemma in `L`.
  have hEL : (θ ^ p - θ) - aeval θ₀ g ∈ L := sub_mem hD.artinSchreier (hgL g)
  have hPh := T2DefectStep.isHenselianIn_of_isCoordinateOver hC
  have hP : HenselianLocalRing (W.comap (algebraMap L Ω)) := by
    unfold IsHenselianIn at hPh
    rwa [ValuationSubring.valuationSubring_valuation] at hPh
  have : HenselianLocalRing (W.comap (algebraMap L Ω)).valuation.valuationSubring := by
    rwa [ValuationSubring.valuationSubring_valuation]
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨s, hs⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.comap (algebraMap L Ω)).valuation (p := p) (E := ⟨_, hEL⟩) (valuation_comap_lt_one hg)
  have hs' : (s : Ω) ^ p - s = (θ ^ p - θ) - aeval θ₀ g := congrArg Subtype.val hs
  refine ⟨s, s.2, g, ?_⟩
  rw [hs', sub_sub_cancel]

/-- **Kernel 13 over the union base of the roots** (Volume 9, Theorem 4.4.4, in the setting of Target T2). Let `ψ'(u) ^ (p ^ n) = ψ(u)`, and let the union base `B` of `ψ` carry the data of `Singularity.T2DefectStep.DominanceAtValue`. Let `g₀ ∈ B[X]` have degree less than `p ^ (n + 1)` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`. Then the conclusion of `DominanceAtValue` holds, from the tie values `h4`. The field of roots is the union base of `ψ'`: its monomials `ψ'(g_i)` are a graded `p`-basis (`Singularity.T2Dominance.gradedPBasis_unionBase`), it is algebraically maximal (`Singularity.T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one`), and it lies in `B(ψ'(G))`. -/
theorem exists_isLinearlyDominant_of_root [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    (hψ' : ∀ u, (ψ' u : Ω) ^ p ^ n = ψ u) {L : IntermediateField k Ω} {θ₀ θ : Ω}
    (hC : IsCoordinateOver W (unionBase k W ψ) L θ₀) (hD : IsDefectStep p k W L θ)
    {cs : ℕ → unionBase k W ψ} (hc : IsTranscendentalPseudoLimit W cs θ₀)
    {s₀ : Ω} (hs₀ : s₀ ∈ L) {g₀ : (unionBase k W ψ)[X]}
    (hg₀ : aeval θ₀ g₀ = (θ ^ p - θ) - (s₀ ^ p - s₀)) (hdeg : g₀.natDegree < p ^ (n + 1))
    {y₀ : Ω} (hy₀ : y₀ ∈ unionBase k W ψ) (hy₀0 : y₀ ≠ 0)
    (hglb : IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
      (W.valuation y₀))
    (h4 : ∀ s ∈ L, ∀ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ ^ p - θ) - (s ^ p - s) → ∀ J,
      2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω)) j ≤
        endpointWeight W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω)) 1) →
      endpointWeight W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω)) J =
        endpointWeight W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω)) 1 →
      ∃ b ∈ unionBase k W ψ, W.valuation (aeval θ₀ (hasseDeriv J f)) = W.valuation b ^ p) :
    ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
      IsLinearlyDominant W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω)) := by
  have hp : p.Prime := Fact.out
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  have h1' : ∀ u : V.ValueGroupˣ, W.valuation (ψ' u : Ω) = 1 → u = 1 := fun u hu =>
    h1 u (by rw [← hψ' u, map_pow, hu, one_pow])
  have hTB : ∀ t ∈ Set.range (fun u => (ψ' u : Ω)), t ^ p ^ n ∈ unionBase k W ψ := by
    rintro _ ⟨u, rfl⟩
    change (ψ' u : Ω) ^ p ^ n ∈ _
    rw [hψ' u]
    exact mem_unionBase ψ u
  have hvalE : ∀ b ∈ unionBase k W ψ, b ≠ 0 →
      ∃ d ∈ unionBase k W ψ', W.valuation b = W.valuation d ^ p ^ n := by
    intro b hb hb0
    obtain ⟨u, hu⟩ := T2DefectStep.exists_valuation_root_eq g hS h1 hb hb0
    exact ⟨ψ' u, mem_unionBase ψ' u, by rw [← hu, ← hψ' u, map_pow]⟩
  have hres : ∀ e : Ω, W.valuation e = 1 → ∃ d ∈ unionBase k W ψ', W.valuation (e - d) < 1 := by
    intro e he
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS he.le
    exact ⟨_, IntermediateField.algebraMap_mem _ c, hc⟩
  exact exists_isLinearlyDominant_of_roots hC hD (u := fun i => monomial ψ (g i))
    (y := fun i => monomial ψ' (g i)) (fun i => mem_unionBase ψ _) (fun i => mem_unionBase ψ' _)
    (fun i => hψ' _) hTB (unionBase_le_of_pow hψ') (unionBase_le_sup (pow_pos hp.pos n) hψ')
    (gradedPBasis_unionBase hS hd h1 _ fun _ _ => Iff.rfl)
    (gradedPBasis_unionBase hS hd h1' _ fun _ _ => Iff.rfl)
    (T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1') hvalE hres
    (valuation_mul_prod_ne hS hd h1 hψ') hc hs₀ hg₀ hdeg hy₀ hy₀0 hglb h4

end Roots

/-! ### The tie over a base -/

section TieCore

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **The Artin-Schreier closure of `L`** (Volume 9, Lemma 4.2.19 of the handbook, in the setting of Target T2). Let `θ₀` be a coordinate of `L` over `B`. Then each `u ∈ L` with `w(u) ≤ 1` is `y ^ p - y` for some `y ∈ L`. This is the proof of `Singularity.T1TieRootObstruction.exists_pow_sub_self_eq_of_isCoordinate`: the residue field of `Ω` is `k`, the field `k` is algebraically closed, and `L` is henselian. -/
theorem exists_pow_sub_self_eq_of_isCoordinateOver [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    {B L : IntermediateField k Ω} {θ₀ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (u : L) (hu : W.valuation (u : Ω) ≤ 1) : ∃ y : L, y ^ p - y = u := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS hu
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : k, r₀ ^ p - r₀ = e := by
    have hdeg : (X ^ p - (X + C e) : k[X]).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      rw [degree_X_add_C]
      exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _
      (by rw [hdeg]; exact_mod_cast (Fact.out : p.Prime).ne_zero)
    refine ⟨r, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hr
    linear_combination hr
  have : HenselianLocalRing (W.comap (algebraMap L Ω)).valuation.valuationSubring := by
    have hPh := T2DefectStep.isHenselianIn_of_isCoordinateOver hC
    unfold IsHenselianIn at hPh
    rw [ValuationSubring.valuationSubring_valuation] at hPh ⊢
    exact hPh
  have hlt : (W.comap (algebraMap L Ω)).valuation (u - algebraMap k L e) < 1 := by
    refine valuation_comap_lt_one ?_
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact he
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one _ hlt
  refine ⟨y + algebraMap k L r₀, ?_⟩
  have h1 : (y + algebraMap k L r₀) ^ p = y ^ p + algebraMap k L r₀ ^ p := add_pow_char _ _ _
  have h2 := congrArg (algebraMap k L) hr₀
  rw [map_sub, map_pow] at h2
  rw [h1]
  linear_combination hy + h2

set_option maxHeartbeats 800000 in
/-- **No Artin-Schreier root for an odd monomial over a base** (Volume 9, Theorem 4.4.2, Steps 1, 3 and 4, and Theorem 5.7.9, Step 2, of the handbook). Let `θ₀` be a coordinate of `L` over an algebraically maximal base `B`, let `L(θ)/L` be a defect step, and let the distance of `θ₀` to `B` be the value of `y₀`. Let `g ∈ B[X]` with `g(θ₀) = ℘(θ) - ℘(s)`, and let the weight of `g` at the index `1` be the largest weight. Let `m ∈ B` have this weight as its value, and let it not be the `p`-th power of a value of `L`. Then for each `c ∈ k^×` and each `A ∈ B` the equation `X ^ p - X = (c m)⁻¹ (g(θ₀) - A)` has no root `X ∈ L`, from the odd part obstruction `hobs` over `B`.

This is the proof of `Singularity.T1TieRootObstruction.tieRootObstruction_of_oddPartObstruction` over the base `B`. -/
theorem not_root_of_oddPart [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    {B L : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) (hmax : IsAlgebraicallyMaximalIn B W.valuation)
    {cs : ℕ → B} (hcs : IsTranscendentalPseudoLimit W cs θ₀)
    (hobs : ∀ θ' : Ω, ∀ κ ∈ B, ∀ A ∈ B, W.valuation κ < 1 →
      (∀ y ∈ L, W.valuation κ ≠ W.valuation y ^ p) →
      (∀ b ∈ B, 1 < W.valuation κ * W.valuation (θ' - b) ^ p) →
      (∀ ρ : W.ValueGroup, 1 < ρ → ∃ b ∈ B, W.valuation κ * W.valuation (θ' - b) ^ p < ρ) →
      ∀ X ∈ L, X ^ p - X ≠ κ * (θ' ^ p - θ' - A))
    {y₀ : Ω} (hy₀0 : y₀ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation y₀))
    {s : Ω} (hs : s ∈ L) {g : B[X]} (hg : aeval θ₀ g = (θ ^ p - θ) - (s ^ p - s))
    (hle : ∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀)
    {m : Ω} (hm : m ∈ B) (hμ : W.valuation m = W.valuation (aeval θ₀ (hasseDeriv 1 g)) *
      W.valuation y₀) (hnp : ∀ y ∈ L, W.valuation m ≠ W.valuation y ^ p)
    {c : k} (hc : c ≠ 0) {A : Ω} (hA : A ∈ B) {X : Ω} (hX : X ∈ L) :
    X ^ p - X ≠ (m * algebraMap k Ω c)⁻¹ * (aeval θ₀ g - A) := by
  intro hXeq
  classical
  have hp : p.Prime := Fact.out
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  -- The shifted generator `θ' = θ - s`.
  have hD' : IsDefectStep p k W L (θ - s) := T1TieRootObstruction.isDefectStep_sub hD hs
  have hθ' : (θ - s) ^ p - (θ - s) = aeval θ₀ g := by
    rw [hg, sub_pow_char]
    ring
  -- The weights.
  obtain ⟨M, hMdef⟩ : ∃ M, W.valuation m = M := ⟨_, rfl⟩
  rw [hMdef] at hμ hnp
  have hM : M = W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ := hμ
  have hle' : ∀ j, 1 ≤ j →
      W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤ M := fun j hj =>
    (hle j hj).trans_eq hμ.symm
  have hM0 : M ≠ 0 := fun h0 => hnp 0 (zero_mem L) (by rw [h0, map_zero, zero_pow hp.ne_zero])
  have hM0' : 0 < M := zero_lt_iff.2 hM0
  have hdeg : 0 < g.natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hM0 ?_
    rw [hM, hasseDeriv_eq_zero_of_lt_natDegree g 1 (by omega), map_zero, map_zero, zero_mul]
  -- Step 1: the distance of `g(θ₀)` to `B` is `M`.
  have hdist_le : ∀ b : B, M < W.valuation (aeval θ₀ g - algebraMap B Ω b) := by
    intro b
    obtain ⟨a, ha⟩ := hcs.exists_taylorMax_lt g hdeg b
    refine lt_of_le_of_lt ?_ ha
    rw [hM]
    calc W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀
        ≤ W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation (θ₀ - algebraMap B Ω a) ^ 1 := by
          rw [pow_one]
          exact mul_le_mul_right (hglb.1 (Set.mem_range_self a)) _
      _ ≤ taylorMax W θ₀ g (W.valuation (θ₀ - algebraMap B Ω a)) :=
          le_taylorMax g _ (Finset.mem_Icc.2 ⟨le_rfl, hdeg⟩)
  have hdense := hcs.dense_of_isGLB hy₀0 hglb
  have hdist_ge : ∀ ρ, M < ρ → ∃ b : B, W.valuation (aeval θ₀ g - algebraMap B Ω b) < ρ := by
    intro ρ hρ
    have hx : 1 < ρ * M⁻¹ := by
      rw [lt_mul_inv_iff₀ hM0', one_mul]
      exact hρ
    obtain ⟨y, hy1, hyd⟩ := exists_one_lt_pow_lt hdense g.natDegree hx
    have hy₀v : 0 < W.valuation y₀ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy₀0)
    have hlt : W.valuation y₀ < W.valuation y₀ * y := lt_mul_of_one_lt_right hy₀v hy1
    obtain ⟨_, ⟨a, rfl⟩, -, ha⟩ := hglb.exists_between hlt
    refine ⟨g.eval a, ?_⟩
    rw [Valuation.map_sub_swap]
    refine lt_of_le_of_lt (valuation_eval_sub_aeval_le_taylorMax g a) ?_
    rw [taylorMax, Finset.sup_lt_iff (lt_of_le_of_lt bot_le (hM0'.trans hρ))]
    intro j hj
    obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.1 hj
    calc W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation (θ₀ - algebraMap B Ω a) ^ j
        ≤ W.valuation (aeval θ₀ (hasseDeriv j g)) * (W.valuation y₀ * y) ^ j :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le ha.le j) _
      _ = W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j * y ^ j := by
          rw [mul_pow, mul_assoc]
      _ ≤ M * y ^ g.natDegree := mul_le_mul' (hle' j hj1) (pow_le_pow_right₀ hy1.le hjd)
      _ < M * (ρ * M⁻¹) := mul_lt_mul_of_pos_left hyd hM0'
      _ = ρ := by rw [mul_comm ρ, ← mul_assoc, mul_inv_cancel₀ hM0, one_mul]
  -- Step 2: the distance of `θ - s` to `B` is not attained.
  have hnot : ∀ b : B, ∃ b' : B,
      W.valuation (θ - s - algebraMap B Ω b') < W.valuation (θ - s - algebraMap B Ω b) := by
    intro b
    have hθ : θ ∈ L ⊔ adjoin k {θ} := (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ})
      (mem_adjoin_simple_self k θ)
    have hmem : θ - s - (b : Ω) ∈ L ⊔ adjoin k {θ} :=
      sub_mem (sub_mem hθ (le_sup_left (b := adjoin k {θ}) hs))
        (le_sup_left (b := adjoin k {θ}) (hBL b.2))
    have hne : θ - s - (b : Ω) ≠ 0 := fun h0 => hD.not_mem (by
      rw [show θ = (θ - s - b) + s + b by ring, h0, zero_add]
      exact add_mem hs (hBL b.2))
    obtain ⟨b₁, hb₁, hlt⟩ := T1Perturbation.exists_sub_lt_of_immediate
      (hBL.trans le_sup_left) (T2DefectStep.value_of_isDefectStep hC hD)
      (T2DefectStep.residue_of_isDefectStep hC hD) hmem hne
    refine ⟨⟨(b : Ω) + b₁, add_mem b.2 hb₁⟩, ?_⟩
    change W.valuation (θ - s - ((b : Ω) + b₁)) < W.valuation (θ - s - b)
    rw [← sub_sub]
    exact hlt
  -- Step 3: best approximation, the roots of `X ^ p - X - a` and the bound `w(θ - s - b) > 1`.
  have hbest : ∀ α : Ω, IsAlgebraic B α → ∃ b₀ : B, ∀ b : B,
      W.valuation (α - algebraMap B Ω b₀) ≤ W.valuation (α - algebraMap B Ω b) :=
    fun α hα => exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hmax hα
  have hsep : ∀ α : Ω, IsAlgebraic B α →
      ∃ b : B, W.valuation (θ - s - algebraMap B Ω b) < W.valuation (θ - s - α) :=
    fun _ hα => exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox W.valuation hnot hbest hα
  have hroot : ∀ a : B, ∃ α : Ω, α ^ p - α = algebraMap B Ω a := by
    intro a
    have hdeg :
        (Polynomial.X ^ p - (Polynomial.X + C (algebraMap B Ω a)) : Polynomial Ω).degree = p := by
      rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
      rw [degree_X_add_C]
      exact_mod_cast hp.one_lt
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; exact_mod_cast hp.ne_zero)
    refine ⟨α, ?_⟩
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hα
    linear_combination hα
  have hfar : ∀ b : B, 1 < W.valuation (θ - s - algebraMap B Ω b) := fun b =>
    one_lt_valuation_sub_algebraMap (K := L) (W.valuation.comap (algebraMap L Ω)) W.valuation
      (fun _ => rfl) (θ := θ - s) (a := ⟨_, hD'.artinSchreier⟩) rfl
      (fun u hu => exists_pow_sub_self_eq_of_isCoordinateOver hS hC u hu)
      (fun c' h' => hD'.not_mem (by rw [h']; exact c'.2)) ⟨b, hBL b.2⟩
  -- Step 4: the sign of `μ`.
  have hM1 : 1 < M := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun h1 => ?_
    · obtain ⟨a, ha⟩ := hdist_ge 1 hlt
      exact absurd (one_lt_valuation_sub_of_artinSchreier W.valuation hθ' hfar hroot hsep a)
        (not_lt.2 ha.le)
    · exact hnp 1 (one_mem L) (by rw [map_one, one_pow, h1])
  -- Step 5: the scaling `κ = (c m)⁻¹`.
  have hcv : W.valuation (algebraMap k Ω c) = 1 := valuation_algebraMap_eq_one_of_isT2Setting hS hc
  have hκB : (m * algebraMap k Ω c)⁻¹ ∈ B :=
    inv_mem (mul_mem hm (IntermediateField.algebraMap_mem B c))
  have hκM : W.valuation (m * algebraMap k Ω c)⁻¹ * M = 1 := by
    rw [map_inv₀, map_mul, hcv, mul_one, hMdef, inv_mul_cancel₀ hM0]
  have hκinv : W.valuation (m * algebraMap k Ω c)⁻¹ = M⁻¹ :=
    eq_inv_of_mul_eq_one_left hκM
  have hκ0 : 0 < W.valuation (m * algebraMap k Ω c)⁻¹ := by
    rw [hκinv]
    exact inv_pos.2 hM0'
  refine hobs (θ - s) _ hκB A hA ?_ ?_ ?_ ?_ X hX ?_
  · rw [hκinv]
    exact inv_lt_one_of_one_lt₀ hM1
  · intro y hy heq
    refine hnp y⁻¹ (inv_mem hy) ?_
    rw [map_inv₀, inv_pow, ← heq, hκinv, inv_inv]
  · intro b hb
    have h1 := valuation_sub_artinSchreier_eq_pow W.valuation hθ' (hfar ⟨b, hb⟩)
    have h2 := hdist_le (⟨b, hb⟩ ^ p - ⟨b, hb⟩)
    rw [h1] at h2
    exact hκM.symm.trans_lt (mul_lt_mul_of_pos_left h2 hκ0)
  · intro ρ hρ
    obtain ⟨a, ha⟩ := hdist_ge (ρ * M) (lt_mul_of_one_lt_left hM0' hρ)
    obtain ⟨b, hb⟩ := exists_valuation_pow_lt_of_artinSchreier W.valuation hθ' hfar hroot hsep a
    refine ⟨b, b.2, ?_⟩
    calc W.valuation (m * algebraMap k Ω c)⁻¹ * W.valuation (θ - s - b) ^ p
        < W.valuation (m * algebraMap k Ω c)⁻¹ * (ρ * M) :=
          mul_lt_mul_of_pos_left (hb.trans ha) hκ0
      _ = ρ := by rw [mul_left_comm, hκM, mul_one]
  · rw [hθ']
    exact hXeq

set_option maxHeartbeats 800000 in
/-- **The tie theorem over a base** (Volume 9, Theorem 4.4.2, in the setting of Target T2). Let `θ₀` be a coordinate of `L` over `B`, let `L(θ)/L` be a defect step, and let the distance of `θ₀` to `B` be the value of `y₀ ∈ B`. Let `g ∈ B[X]`, let the weight of `g` at the index `1` be the largest weight, and let the weight at an index `J ≥ 2` be equal to it. Then `w(g_J(θ₀))` is the `p`-th power of a value of `B`, from the root obstruction `h7` for each `m ∈ B` with this weight as its value.

This is the proof of `Singularity.T1TieValue.exists_valuation_eq_pow_of_data` over the base `B`. -/
theorem exists_valuation_eq_pow_of_tie (hS : IsT2Setting r k K Ω V W)
    {B L : IntermediateField k Ω} {θ₀ θ : Ω} (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {c : ℕ → B} (hc : IsTranscendentalPseudoLimit W c θ₀)
    {y₀ : Ω} (hy₀ : y₀ ∈ B) (hy₀0 : y₀ ≠ 0)
    (hglb : IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap B Ω b)) (W.valuation y₀))
    {g : B[X]}
    (h7 : ∀ m ∈ B, W.valuation m =
        W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ →
      (∀ y ∈ L, W.valuation m ≠ W.valuation y ^ p) →
      ∀ e : k, e ≠ 0 → ∀ A ∈ B, ∀ X ∈ L,
        X ^ p - X ≠ (m * algebraMap k Ω e)⁻¹ * (aeval θ₀ g - A))
    {J : ℕ} (hJ : 2 ≤ J)
    (hle : ∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀)
    (heq : W.valuation (aeval θ₀ (hasseDeriv J g)) * W.valuation y₀ ^ J =
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀) :
    ∃ b ∈ B, W.valuation (aeval θ₀ (hasseDeriv J g)) = W.valuation b ^ p := by
  classical
  -- The characteristic.
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP B p := charP_of_injective_algebraMap (algebraMap k B).injective p
  have hy₀v : W.valuation y₀ ≠ 0 := (Valuation.ne_zero_iff _).2 hy₀0
  -- The case `g_1(θ₀) = 0`.
  by_cases h10 : W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ = 0
  · refine ⟨0, zero_mem B, ?_⟩
    rw [h10] at heq
    rw [map_zero, zero_pow hp.ne_zero]
    exact (mul_eq_zero.1 heq).resolve_right (pow_ne_zero _ hy₀v)
  -- The base and the coordinate.
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hθ₀L : θ₀ ∈ L := hC.mem
  -- The algebras.
  let : Algebra B L := (inclusion hBL).toRingHom.toAlgebra
  have : IsScalarTower B L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- The valuation of `L`.
  let WL := W.comap (algebraMap L Ω)
  have : HenselianLocalRing WL := by
    have hPh := T2DefectStep.isHenselianIn_of_isCoordinateOver hC
    unfold IsHenselianIn at hPh
    rwa [ValuationSubring.valuationSubring_valuation] at hPh
  -- The elements.
  let tL : L := ⟨θ₀, hθ₀L⟩
  let ΛL : L := ⟨y₀, hBL hy₀⟩
  have hev : ∀ P : B[X], algebraMap L Ω (aeval tL P) = aeval θ₀ P := fun P => by
    rw [← aeval_algebraMap_apply]
    rfl
  -- The element `m`.
  obtain ⟨m, hmB, hμ⟩ : ∃ m ∈ B, W.valuation m =
      W.valuation (aeval θ₀ (hasseDeriv 1 g)) * W.valuation y₀ := by
    have hu : algebraMap L Ω (aeval tL (hasseDeriv 1 g) * ΛL) ∈ L := (aeval tL _ * ΛL).2
    have hu0 : algebraMap L Ω (aeval tL (hasseDeriv 1 g) * ΛL) ≠ 0 := by
      intro h0
      apply h10
      rw [map_mul (algebraMap L Ω), hev] at h0
      rw [← W.valuation.map_mul]
      exact (Valuation.zero_iff _).2 h0
    obtain ⟨b, hb, hub⟩ := hC.value _ hu hu0
    refine ⟨b, hb, ?_⟩
    rw [← hub, map_mul (algebraMap L Ω), hev, W.valuation.map_mul]
    rfl
  let mL : L := ⟨m, hBL hmB⟩
  -- The comparison of the weights.
  have hprod : ∀ j, algebraMap L Ω (aeval tL (hasseDeriv j g) * ΛL ^ j) =
      aeval θ₀ (hasseDeriv j g) * y₀ ^ j := fun j => by
    rw [map_mul (algebraMap L Ω), map_pow (algebraMap L Ω), hev]
    rfl
  have hwle : ∀ j, WL.valuation (aeval tL (hasseDeriv j g)) * WL.valuation ΛL ^ j ≤
      WL.valuation mL ↔
        W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j ≤ W.valuation m :=
      fun j => by
    rw [← WL.valuation.map_pow, ← WL.valuation.map_mul,
      valuation_le_iff_of_comap_eq (f := algebraMap L Ω) rfl, hprod, W.valuation.map_mul,
      W.valuation.map_pow]
    rfl
  have hweq : ∀ j, WL.valuation (aeval tL (hasseDeriv j g)) * WL.valuation ΛL ^ j =
      WL.valuation mL ↔
        W.valuation (aeval θ₀ (hasseDeriv j g)) * W.valuation y₀ ^ j = W.valuation m :=
      fun j => by
    rw [← WL.valuation.map_pow, ← WL.valuation.map_mul,
      valuation_eq_iff_of_comap_eq (f := algebraMap L Ω) rfl, hprod, W.valuation.map_mul,
      W.valuation.map_pow]
    rfl
  -- The inputs of the tie theorem.
  have hT : IsTranscendentalPseudoLimit WL c tL := isTranscendentalPseudoLimit_comap (t := tL) hc
  have hΛ : ΛL ≠ 0 := fun h0 => hy₀0 (congrArg Subtype.val h0)
  have hglbL : IsGLB (Set.range fun a : B => WL.valuation (tL - algebraMap B L a))
      (WL.valuation ΛL) :=
    isGLB_comap (F := L) (fun a : B => tL - algebraMap B L a) ΛL hglb
  have hμle : ∀ j ∈ Icc 1 g.natDegree,
      WL.valuation (aeval tL (hasseDeriv j g)) * WL.valuation ΛL ^ j ≤ WL.valuation mL :=
    fun j hj => (hwle j).2 ((hle j (Finset.mem_Icc.1 hj).1).trans_eq hμ.symm)
  have h1L : WL.valuation (aeval tL (hasseDeriv 1 g)) * WL.valuation ΛL = WL.valuation mL := by
    have h := (hweq 1).2 (by rw [hμ, pow_one])
    rwa [pow_one] at h
  have hJL : WL.valuation (aeval tL (hasseDeriv J g)) * WL.valuation ΛL ^ J =
      WL.valuation mL := (hweq J).2 (heq.trans hμ.symm)
  have hJd : J ≤ g.natDegree := by
    by_contra hlt
    rw [hasseDeriv_eq_zero_of_lt_natDegree g J (not_le.1 hlt), map_zero, map_zero,
      zero_mul] at heq
    exact h10 heq.symm
  have hι : ∀ e : k, e ≠ 0 → WL.valuation (algebraMap k L e) = 1 := fun e he =>
    (valuation_eq_one_iff_of_comap_eq (f := algebraMap L Ω) rfl _).2
      (valuation_algebraMap_eq_one_of_isT2Setting hS he)
  have hres : ∀ y : L, WL.valuation y ≤ 1 → ∃ e : k, WL.valuation (y - algebraMap k L e) < 1 := by
    intro y hy
    have hy' := (valuation_le_iff_of_comap_eq (A := W) (f := algebraMap L Ω) rfl y 1).1
      (by rwa [map_one])
    rw [map_one, map_one] at hy'
    obtain ⟨e, he⟩ := exists_valuation_sub_lt_one_of_isT2Setting hS hy'
    refine ⟨e, valuation_comap_lt_one ?_⟩
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact he
  have hSc : ∀ n, algebraMap B L (c n) ∈ Set.range (algebraMap B L) := fun n => ⟨c n, rfl⟩
  have hobs : TieObstruction WL.valuation (algebraMap k L) p (g.map (algebraMap B L)) tL mL
      (Set.range (algebraMap B L)) := by
    rintro hnp e he _ ⟨a, rfl⟩ X hX
    refine h7 m hmB hμ (fun y hy hyp => hnp ⟨y, hy⟩ ?_) e he _ (g.eval a).2 X X.2 ?_
    · rw [← WL.valuation.map_pow, valuation_eq_iff_of_comap_eq (f := algebraMap L Ω) rfl,
        map_pow (algebraMap L Ω), W.valuation.map_pow]
      exact hyp
    · have h := congrArg (algebraMap L Ω) hX
      have hevb : algebraMap L Ω ((g.map (algebraMap B L)).eval (algebraMap B L a)) =
          ((g.eval a : B) : Ω) := by
        rw [eval_map_algebraMap, ← aeval_algebraMap_apply, ← IsScalarTower.algebraMap_apply,
          aeval_algebraMap_apply, coe_aeval_eq_eval]
        rfl
      rw [map_sub, map_pow, map_mul, map_inv₀, map_mul, map_sub, hevb, eval_map_algebraMap,
        hev, ← IsScalarTower.algebraMap_apply] at h
      exact h
  -- The tie theorem.
  obtain ⟨y, hy⟩ := hT.tie_value_mem_pGroup (k := k) g hΛ hglbL hμle h1L (by omega) hJd hJL
    (algebraMap k L) hι hres hSc hobs
  rw [← WL.valuation.map_pow, valuation_eq_iff_of_comap_eq (f := algebraMap L Ω) rfl,
    map_pow (algebraMap L Ω), W.valuation.map_pow, hev] at hy
  -- The value of `y` is a value of `B`.
  by_cases hy0 : y = 0
  · refine ⟨0, zero_mem B, ?_⟩
    rw [hy, hy0, map_zero]
  · have hyΩ : algebraMap L Ω y ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
    obtain ⟨b, hb, hyb⟩ := hC.value _ y.2 hyΩ
    exact ⟨b, hb, hy.trans (congrArg (· ^ p) hyb)⟩

end TieCore

/-! ### The odd part obstruction over the union base -/

section TieRoot

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {φ ψ : V.ValueGroupˣ →* Ωˣ} {n₀ : ℕ}

/-- **The odd part obstruction over the union base, in membership form** (Volume 9, Theorem 5.7.9, Step 2, and Theorem 5.7.15, part 1, of the handbook). Let `B` be the union base of `ψ` with `ψ(u) ^ n₀ = φ(u)`, and let `L ⊇ B` have the values of `B`. Then the conclusion of `Singularity.T2Dominance.tieOddPartObstruction_rootBase` for `N = L` holds with the membership in `B` and `L` in place of the maps of a tower. -/
theorem oddPart_rootBase [Fact p.Prime] (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x) (hφ : IsMonomialMap k K V W g x φ) (hn₀ : 0 < n₀)
    (hcop : n₀.Coprime p) (hψ : ∀ u, ψ u ^ n₀ = φ u) {L : IntermediateField k Ω}
    (hBL : unionBase k W ψ ≤ L)
    (hval : ∀ y ∈ L, y ≠ 0 → ∃ b ∈ unionBase k W ψ, W.valuation y = W.valuation b) (θ' : Ω) :
    ∀ κ ∈ unionBase k W ψ, ∀ A ∈ unionBase k W ψ, W.valuation κ < 1 →
      (∀ y ∈ L, W.valuation κ ≠ W.valuation y ^ p) →
      (∀ b ∈ unionBase k W ψ, 1 < W.valuation κ * W.valuation (θ' - b) ^ p) →
      (∀ ρ : W.ValueGroup, 1 < ρ →
        ∃ b ∈ unionBase k W ψ, W.valuation κ * W.valuation (θ' - b) ^ p < ρ) →
      ∀ X ∈ L, X ^ p - X ≠ κ * (θ' ^ p - θ' - A) := by
  let : Algebra (unionBase k W ψ) L := (inclusion hBL).toRingHom.toAlgebra
  have : IsScalarTower (unionBase k W ψ) L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h := tieOddPartObstruction_rootBase hS hd hφ hn₀ hcop hψ (N := L) θ'
  intro κ hκ A hA hκ1 hnp hfar hnear X hX
  refine h (fun y => ?_) ⟨κ, hκ⟩ ⟨A, hA⟩ hκ1 (fun y => hnp y y.2) (fun b => hfar b b.2)
    (fun ρ hρ => ?_) ⟨X, hX⟩
  · by_cases hy : (y : Ω) = 0
    · refine ⟨0, ?_⟩
      change W.valuation (y : Ω) = W.valuation (algebraMap _ Ω 0)
      simp only [hy, map_zero]
    · obtain ⟨b, hb, hyb⟩ := hval y y.2 hy
      exact ⟨⟨b, hb⟩, hyb⟩
  · obtain ⟨b, hb, hbρ⟩ := hnear ρ hρ
    exact ⟨⟨b, hb⟩, hbρ⟩

end TieRoot

/-! ### The dominance at a value -/

section Main

/-- **The dominance at a value holds** (Volume 9, Theorem 5.3.8, for `λ ∈ G'`, with Theorem 4.4.4 and Theorem 4.4.2 of the handbook). The hypothesis `Singularity.T2DefectStep.DominanceAtValue p r` holds.

The proof. Let `B` be the union base of `ψ`. H3 gives `s₀ ∈ L` and `g₀ ∈ B[X]` with `g₀(θ₀) = ℘(θ) - ℘(s₀)`. Let `n` be the degree of `g₀`, and let `ψ'(u)` be the `p ^ n`-th root of `ψ(u)` in `Ω`. Kernel 13 over the union base of `ψ'` (`exists_isLinearlyDominant_of_root`) gives the conclusion from the tie values. The tie values come from the tie theorem over `B` (`exists_valuation_eq_pow_of_tie`), with the root obstruction `not_root_of_oddPart` and the odd part obstruction `oddPart_rootBase`. -/
theorem dominanceAtValue_holds (p r : ℕ) : T2DefectStep.DominanceAtValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD
    y₀ hy₀ hy₀0 hglb
  have hp : p.Prime := T1DefectStep.prime_of_isDefectStep hD
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1 := fun _ hu =>
    T2DefectStep.eq_one_of_valuation_root_eq_one hS hφ hψ hu
  have hM := T2DefectStep.isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd h1
  have := mulArchimedean_of_isT2Setting hS
  have : MulArchimedean W.ValueGroup := T1DominanceInputs.mulArchimedean_of_units
  obtain ⟨cs, hcs⟩ := exists_isTranscendentalPseudoLimit hC hM
  obtain ⟨s₀, hs₀, g₀, hg₀⟩ := exists_polynomialRepresentative hS hC hD
  -- The roots `ψ'(u) = ψ(u) ^ (1 / p ^ n)`.
  let ψ' : V.ValueGroupˣ →* Ωˣ :=
    (Units.map (iterateFrobeniusEquiv Ω p g₀.natDegree).symm.toMonoidHom).comp ψ
  have hψ' : ∀ u, (ψ' u : Ω) ^ p ^ g₀.natDegree = ψ u := fun u => by
    have h := (iterateFrobeniusEquiv Ω p g₀.natDegree).apply_symm_apply (ψ u : Ω)
    rw [iterateFrobeniusEquiv_def] at h
    exact h
  have hdeg : g₀.natDegree < p ^ (g₀.natDegree + 1) :=
    (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  -- The odd part obstruction.
  have hobs := oddPart_rootBase hS hd hφ hn₀ hcop hψ
    (T2Perturbation.IsCoordinateOver.base_le hC) hC.value
  refine exists_isLinearlyDominant_of_root hS hd h1 hψ' hC hD hcs hs₀ hg₀ hdeg hy₀ hy₀0 hglb
    fun s hs f hf J hJ hle heq => ?_
  have hw : ∀ j, endpointWeight W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω)) j =
      W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation y₀ ^ j := fun j => by
    rw [endpointWeight, hasseDeriv_map, eval_map_algebraMap]
  have hle' : ∀ j, 1 ≤ j → W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation y₀ ^ j ≤
      W.valuation (aeval θ₀ (hasseDeriv 1 f)) * W.valuation y₀ := fun j hj => by
    have h := hle j hj
    rwa [hw, hw, pow_one] at h
  refine exists_valuation_eq_pow_of_tie hS hC hD hcs hy₀ hy₀0 hglb
    (fun m hm hμ hnp e he A hA X hX => ?_) hJ hle' ?_
  · exact not_root_of_oddPart hS hC hD hM hcs hobs hy₀0 hglb hs hf hle' hm hμ hnp he hA hX
  · have h := heq
    rwa [hw, hw, pow_one] at h

/-- **Proposition 5.4.9 from the dichotomy of Case 1** (Volume 9 of the handbook). `CaseOneDichotomy p r` implies `Singularity.T2Assembly.DefectStep p r`. The dominance at a value is `dominanceAtValue_holds`, and Case 2 off the values is `Singularity.T2Dominance.caseTwoOffValue_holds`. Target T2 is not proved here. -/
theorem defectStep_of_caseOne {p r : ℕ} (h₁ : T2DefectStep.CaseOneDichotomy.{u} p r) :
    T2Assembly.DefectStep.{u} p r :=
  defectStep_of_caseOne_of_dominanceAtValue (dominanceAtValue_holds p r) h₁

end Main

end Singularity.T2DominanceAtValue
