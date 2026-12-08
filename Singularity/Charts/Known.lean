/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussExtension
import Singularity.Charts.GaussFlow
import Singularity.Charts.GaussShape
import Singularity.Charts.RadiusPos

/-!
# The known cases of Statement C

Section 21.2 of Volume 10 of the handbook. Proposition 21.2.1: when there is no translation and every flow is a torus flow, a datum of Statement C has a solution with no new variables and with the given flows (`Charts.solution_of_torusFlows`).

## The proof

By Lemma 20.2.9(c), `T` is a Gauss tuple over `K₀` (`Charts.isGaussTuple_of_isGenericFlow`). Theorem 20.4.1 with property (P) (`Charts.hasLMWith_gaussExtension`) gives a monomial chart `C` of `K = K₀(T)` with monomial denominators over `A`, with every `ψ ∈ Ψ` adapted, whose ring is the local ring of `D = R₀[ξ]`, where `R₀ ⊆ K₀` and the `ξ` and the monomial coordinates have the form `λ T^β` with `λ ∈ K₀`. A torus flow `g` for `T_i` with `g(T_i) = T_i (1 + a_l)` fixes `K₀` and maps `λ T^β` to `λ T^β (1 + a_l)^{β_i}` (`Charts.IsLaurentIn.map_eq`), and `g⁻¹` maps it to `λ T^β (1 + a_l)^{-β_i}`. Since `|1 + a_l| = 1`, every integer power of `1 + a_l` lies in `H(C, a)`. So `g` and `g⁻¹` map `D` into `H(C, a)`, Lemma 21.1.7(d) gives `g(H(C, a)) = H(C, a)`, and `g(z_i) / z_i` is a power of `1 + a_l`.

## The choices

The proposition is stated for a datum `D` with the hypotheses that its proof uses: `K₀` is finitely generated over `k` and has LM, `T` is algebraically independent over `K₀`, `a` is a Gauss tuple of radius `1` over `K`, the flows are generic flows over `(K, a)` for a class of isometric automorphisms, every flow is a torus flow for some `T_i` and every `T_i` has one, there is no translation, `A` is an affine model of `K` and `Ψ` is a finite subset of `K^×`. As the book remarks, the proof uses neither fullness of `K` nor LM of `K₀` at other embeddings, and it uses neither `γ` nor that `k` is perfect, so these are not hypotheses.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A ring automorphism `h` of `Ω` that fixes `L`, multiplies `b_i` by `w` and fixes the other `b_{i'}` maps an element `λ b^β` with `λ ∈ L` to `λ b^β w^{β_i}`. -/
theorem IsLaurentIn.map_eq {L : IntermediateField k (HahnSeries ℝ κ)} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {b : ι → HahnSeries ℝ κ} {h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hL : ∀ f ∈ L, h f = f) {i : ι} {w : HahnSeries ℝ κ} (hi : h (b i) = b i * w)
    (hi' : ∀ i', i' ≠ i → h (b i') = b i') {f : HahnSeries ℝ κ} (hf : IsLaurentIn L b f) :
    ∃ n : ℤ, h f = f * w ^ n := by
  obtain ⟨c, hc, -, β, rfl⟩ := hf
  refine ⟨β i, ?_⟩
  have he : ∏ j ∈ Finset.univ.erase i, h (b j) ^ β j = ∏ j ∈ Finset.univ.erase i, b j ^ β j :=
    Finset.prod_congr rfl fun j hj => by rw [hi' j (Finset.ne_of_mem_erase hj)]
  rw [map_mul, hL c hc, map_prod]
  simp only [map_zpow₀]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => h (b j) ^ β j) (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => b j ^ β j) (Finset.mem_univ i), he, hi, mul_zpow]
  ring

/-- **Proposition 21.2.1** (Volume 10), torus flows without translations. Let `D` be a datum of Statement C in which `K₀` is finitely generated over `k` and has LM, `T` is algebraically independent over `K₀`, `a` is a Gauss tuple of radius `1` over `K = K₀(T)`, every `g_t` is a generic flow over `(K, a)` and a torus flow for some `T_i` over `K₀`, every `T_i` has such a flow, and there is no translation. If the class `G` of generic flows consists of isometric automorphisms, `A` is an affine model of `K` and `Ψ ⊆ K^×`, then `D` has a solution with no new variables and with `g'_t = g_t` for all `t`: a monomial chart of `K` with monomial denominators over `A`, in which every `ψ ∈ Ψ` is an adapted monomial, at which every `g_t` is stable. -/
theorem solution_of_torusFlows {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ g, G g → IsIsometric g) {D : Datum k κ} (hfg : D.K₀.FG) (hlm : HasLM D.K₀)
    (hT : AlgebraicIndependent D.K₀ D.T) (ha : IsGaussTuple D.field D.a fun _ => 1)
    (hflow : ∀ t, IsGenericFlow G D.field D.a (D.g t))
    (htorus : ∀ i, ∃ t, IsTorusFlow D.K₀ D.T i D.a (D.g t))
    (htorus' : ∀ t, ∃ i, IsTorusFlow D.K₀ D.T i D.a (D.g t)) (hm : D.m = 0)
    (hA : IsAffineModelIn D.field D.A) (hΨ : ∀ ψ ∈ D.Ψ, ψ ∈ D.field ∧ ψ ≠ 0) :
    ∃ S : D.Solution, S.IsSolution G ∧ S.d = 0 ∧ ∀ t, S.g' t = D.g t := by
  classical
  have hTG : IsGaussTuple D.K₀ D.T fun i => absVal (D.T i) :=
    isGaussTuple_of_isGenericFlow hG ha fun i =>
      (htorus i).elim fun t h => ⟨D.g t, hflow t, h⟩
  have hc : ∀ i, 0 < absVal (D.T i) := fun i => by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hT.ne_zero i
  obtain ⟨C, hC, hden, hadapt, C₀, hC₀, Ξ, hΞ, hz, hR⟩ :=
    hasLMWith_gaussExtension hlm hfg hTG hc D.A hA D.Ψ hΨ
  set E := Algebra.adjoin k ((C₀.ring : Set (HahnSeries ℝ κ)) ∪ Ξ)
  set H := hensClosure (Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a))
  have hHc : IsHenselClosed H := isHenselClosed_hensClosure _
  have hH : ∀ x ∈ C.ring, x ∈ H := fun x hx =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hx))
  have hER : ∀ x ∈ E, x ∈ C.ring := fun x hx => by
    rw [hR]
    exact Monomialization.mem_localRing_of_mem hx
  have hmap : ∀ (h : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (i : Fin D.j) (v : HahnSeries ℝ κ),
      (∀ f ∈ D.K₀, h f = f) → h (D.T i) = D.T i * v → (∀ i', i' ≠ i → h (D.T i') = D.T i') →
      (∀ n : ℤ, v ^ n ∈ H) → ∀ x ∈ E, h x ∈ chartHensel C D.a := by
    intro h i v hK hi hi' hv x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · rw [hK x (hC₀.model.localRing_subset hx)]
        exact hH x (hER x (Algebra.subset_adjoin (Or.inl hx)))
      · obtain ⟨n, hn⟩ := (hΞ x hx).map_eq hK hi hi'
        rw [hn]
        exact H.mul_mem (hH x (hER x (Algebra.subset_adjoin (Or.inr hx)))) (hv n)
    | algebraMap c =>
      rw [hK _ (IntermediateField.algebraMap_mem _ c)]
      exact hH _ (Subalgebra.algebraMap_mem _ c)
    | add x y _ _ hx hy =>
      rw [map_add]
      exact H.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact H.mul_mem hx hy
  have hstable : ∀ t, IsStableAt C D.a (D.g t) := fun t => by
    obtain ⟨i, hfix, ⟨l, hl⟩, hother⟩ := htorus' t
    set w := 1 + D.a l
    have hw1 : absVal w = 1 := by
      have h := (ha.mul_add (ε := 1) (e := 1) (fun _ => by simp) fun _ => by simp).absVal_eq l
      simpa [w, add_comm] using h
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw1
    have hwH : w ∈ H := H.add_mem H.one_mem (le_hensClosure _ (Subring.subset_closure
      (Or.inr ⟨l, rfl⟩)))
    have hwn : ∀ n : ℤ, w ^ n ∈ H := fun n => by
      rcases n with n | n
      · rw [Int.ofNat_eq_natCast, zpow_natCast]
        exact H.pow_mem hwH n
      · rw [zpow_negSucc]
        exact hHc.1 _ (H.pow_mem hwH _) (by rw [map_pow, hw1, one_pow])
    have hga := (hflow t).2.1
    have hgw : D.g t w = w := by simp only [w, map_add, map_one, hga]
    have hK' : ∀ f ∈ D.K₀, (D.g t).symm f = f := fun f hf => by
      rw [RingEquiv.symm_apply_eq]
      exact (hfix f hf).symm
    have hi' : (D.g t).symm (D.T i) = D.T i * w⁻¹ := by
      rw [RingEquiv.symm_apply_eq, map_mul, hl, map_inv₀, hgw, mul_inv_cancel_right₀ hw0]
    have hother' : ∀ i', i' ≠ i → (D.g t).symm (D.T i') = D.T i' := fun i' h => by
      rw [RingEquiv.symm_apply_eq]
      exact (hother i' h).symm
    refine ⟨image_chartHensel_eq_of_le_localRing hR.le (hG _ (hflow t).1) hga
      (hmap _ i w hfix hl hother hwn)
      (hmap _ i w⁻¹ hK' hi' hother' fun n => by rw [inv_zpow']; exact hwn _), fun i'' => ?_⟩
    obtain ⟨n, hn⟩ := (hz i'').map_eq hfix hl hother
    rw [hn, mul_div_cancel_left₀ _ (hC.z_ne_zero i'')]
    exact hwn n
  let S : D.Solution :=
    { d := 0
      u := fun b => HahnSeries.C (Fin.elim0 b : κ)
      c := fun _ => 1
      ℓ := fun l => (Fin.cast hm l).elim0
      C := C
      g' := D.g
      θ := fun _ => RingEquiv.refl _
      α' := fun l => (Fin.cast hm l).elim0 }
  have hS : S.field = D.field := adjoinTuple_of_isEmpty _ _
  have hu : Set.range S.u = ∅ := Set.range_eq_empty_iff.2 ⟨fun b => b.elim0⟩
  refine ⟨S, { radius_pos := fun b => b.elim0
               radius_lt_one := fun b => b.elim0
               gauss := isGaussTuple_C _ _ algebraicIndependent_empty_type
               chart := by rw [hS]; exact hC
               denominators := by rw [hu, Set.union_empty, Algebra.adjoin_eq]; exact hden
               adapted_Ψ := hadapt
               adapted_u := fun b => b.elim0
               flow := fun t => by rw [hS]; exact hflow t
               flow_eq := fun _ _ _ => rfl
               flow_fix := fun _ b => b.elim0
               flow_stable := hstable
               torus := fun b => b.elim0
               torus_isTorusFlow := fun b => b.elim0
               torus_stable := fun b => b.elim0
               extension := fun l => (Fin.cast hm l).elim0
               extension_fix := fun l => (Fin.cast hm l).elim0
               cap := fun l => (Fin.cast hm l).elim0
               radius := fun l => (Fin.cast hm l).elim0
               integral := fun l => (Fin.cast hm l).elim0
               integral_z := fun l => (Fin.cast hm l).elim0
               visible := fun l => (Fin.cast hm l).elim0 }, rfl, fun _ => rfl⟩

end Charts

end Singularity
