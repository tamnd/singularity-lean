/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Dominance
import Singularity.Valuation.T1TieRootObstruction

/-!
# The dominance at a value over the union base

MODULE_DOC_PLACEHOLDER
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

end Singularity.T2DominanceAtValue
