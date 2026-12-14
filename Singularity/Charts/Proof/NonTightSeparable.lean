/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TaylorMap
import Singularity.Charts.Proof.TightSeparable
import Singularity.Charts.Proof.ColumnRankResidue
import Mathlib.FieldTheory.SeparableClosure

/-!
# Separable non-tight entries

Theorem NT of Lemma AB in the proof of Statement C (Volume 10, Section 21.3, issue #1435), for an entry `f` that is only separable over `L(x)`, where `x` is a non-tight axis and `L` the field of the other axes. The entries are the coefficients of the Taylor map `τ` at `x` over `L` (`Charts.IsTaylorAt`). The centre condition, that the constant term of `τ(f)` is `f`, is carried as the hypothesis `hτf`.

## Main results

* `Charts.isSeparable_of_mem_adjoinTuple` (T2a): if every axis `z_j` is separable over `K(x)`, then every `f ∈ C(z)` is separable over `L(x)` for any `L` containing `K` and `C`.
* `Charts.map_coeff_taylor_eq` (T2b): an automorphism `σ` with `σx = x`, `σf = f`, `σ(L) ⊆ G` and `x ∉ G^alg` fixes every coefficient of `τ(f)`.
* `Charts.map_mem_algHull_adjoinTuple`: `W(K) ⊆ B(W x)^alg` when `K` is algebraic over `k(x)`.
* `Charts.isAlgebraic_residue_of_taylor` (T2c): the residue of a scaled coefficient is algebraic over the residue field of `B(W x)`.
* `Charts.rank_le_of_nonTight_separable` (T2d): Theorem NT (a) and (b) for separable entries.

## The proofs

T2b: let `τ_G` be the Taylor map on `G(x)` (T1a), `μ` the minimal polynomial of `f` over `L(x)` and `P` the one over `G(x)`. On `L(x)`, `τ = τ_G` (T1b) and `σ ∘ τ = τ_G ∘ σ`, since both are ring maps that agree on `L` and on `x`. So `τ(f)` is a root of `μ^{τ_G}` and `σ(τ(f))` one of `(μ^σ)^{τ_G}`. `P` divides `μ` and `μ^σ`, and `f` is a simple root of both, so the cofactors do not vanish at `f`; their images have non-zero constant term at the two roots, whose constant term is `f`. Hence both are roots of `P^{τ_G}`, and formal root uniqueness (T1c) gives `σ(τ(f)) = τ(f)`. T2c: T2b and P2a give distance `0` from `B(W x)^alg`, and P2b gives the residue.
-/

open Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **T2a. (Sep_k) in assembly form.** If every axis `z_j` is separable over `K(x)`, then every `f`
in `C(z)` is separable over `L(x)` for any `L` containing `K` and `C`. -/
theorem isSeparable_of_mem_adjoinTuple {K L C : IntermediateField k (HahnSeries ℝ κ)} (hKL : K ≤ L)
    (hCL : C ≤ L) {x : HahnSeries ℝ κ} {ι : Type*} {z : ι → HahnSeries ℝ κ}
    (hsep : ∀ j, IsSeparable (adjoinOne K x) (z j)) {f : HahnSeries ℝ κ}
    (hf : f ∈ adjoinTuple C z) :
    IsSeparable (adjoinOne L x) f := by
  have hsub : ∀ y ∈ adjoinOne L x, IsSeparable (adjoinOne L x) y := fun y hy =>
    isSeparable_algebraMap (⟨y, hy⟩ : adjoinOne L x)
  have hKL' : adjoinOne K x ≤ adjoinOne L x :=
    adjoinOne_le (hKL.trans (le_adjoinOne L x)) mem_adjoinOne_self
  have hle : adjoinTuple C z ≤
      (separableClosure (adjoinOne L x) (HahnSeries ℝ κ)).restrictScalars k := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun c hc => ?_) ?_)
    · exact mem_separableClosure_iff.2 (hsub c (le_adjoinOne L x (hCL hc)))
    · rintro _ ⟨j, rfl⟩
      exact mem_separableClosure_iff.2
        (isSeparable_of_forall_mem_isSeparable (fun y hy => hsub y (hKL' hy)) (hsep j))
  exact mem_separableClosure_iff.1 (hle hf)

/-- **T2b. NT-1'' (σ fixes the expansion).** Let `L ≤ G`, `σ(L) ⊆ G`, `x ∉ G^alg` and `σx = x`.
Let `f` be separable over `L(x)` with `σf = f`, and let `τ` be a Taylor map at `x` over `L` on a
field `F ⊇ L(x)` containing `f`, with constant term `f` at `f` (the centre condition). Then `σ`
fixes every coefficient of `τ(f)`. -/
theorem map_coeff_taylor_eq {L G : IntermediateField k (HahnSeries ℝ κ)} (hL : L ≤ G)
    {σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hσL : ∀ c ∈ L, σ c ∈ G) {x f : HahnSeries ℝ κ}
    (hx : x ∉ algHull G) (hσx : σ x = x) (hσf : σ f = f) (hf : IsSeparable (adjoinOne L x) f)
    {F : IntermediateField k (HahnSeries ℝ κ)} (hLF : adjoinOne L x ≤ F) (hfF : f ∈ F)
    {τ : F →+* PowerSeries (HahnSeries ℝ κ)} (hτ : IsTaylorAt L x τ)
    (hτf : PowerSeries.constantCoeff (τ ⟨f, hfF⟩) = f) (q : ℕ) :
    σ (PowerSeries.coeff q (τ ⟨f, hfF⟩)) = PowerSeries.coeff q (τ ⟨f, hfF⟩) := by
  classical
  set Lx := adjoinOne L x
  set Gx := adjoinOne G x
  obtain ⟨τG, hτG, hτG0⟩ := exists_isTaylorAt hx
  have hσLx : ∀ a ∈ IntermediateField.adjoin k ((L : Set (HahnSeries ℝ κ)) ∪
      Set.range fun _ : Unit => x), σ a ∈ Gx := by
    intro a ha
    induction ha using IntermediateField.adjoin_induction with
    | mem a ha =>
      rcases ha with ha | ⟨_, rfl⟩
      · exact le_adjoinOne G x (hσL a ha)
      · change σ x ∈ Gx
        rw [hσx]
        exact mem_adjoinOne_self
    | algebraMap c => exact le_adjoinOne G x (hσL _ (L.algebraMap_mem c))
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [map_inv₀]; exact inv_mem ha
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  let ιL : Lx →+* Gx := (IntermediateField.inclusion
    (adjoinOne_le (hL.trans (le_adjoinOne G x)) mem_adjoinOne_self)).toRingHom
  let ψ : Lx →+* Gx :=
    { toFun := fun a => ⟨σ (a : HahnSeries ℝ κ), hσLx _ a.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b => Subtype.ext (map_mul σ (a : HahnSeries ℝ κ) b)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b => Subtype.ext (map_add σ (a : HahnSeries ℝ κ) b) }
  let ιF : Lx →+* F := (IntermediateField.inclusion hLF).toRingHom
  let σ' : PowerSeries (HahnSeries ℝ κ) →+* PowerSeries (HahnSeries ℝ κ) :=
    PowerSeries.map (σ : HahnSeries ℝ κ →+* HahnSeries ℝ κ)
  have hGx : ∀ h : σ x ∈ Gx, τG ⟨σ x, h⟩ = PowerSeries.C x + PowerSeries.X := fun h => by
    rw [show (⟨σ x, h⟩ : Gx) = ⟨x, mem_adjoinOne_self⟩ from Subtype.ext hσx, hτG.2]
  have h1 : τG.comp ιL = τ.comp ιF := adjoinTuple_ringHom_ext
    (fun c hc => (hτG.1 _ _ (hL hc)).trans (hτ.1 _ _ hc).symm)
    (fun _ => (hτG.2 _).trans (hτ.2 _).symm)
  have h2 : τG.comp ψ = σ'.comp (τ.comp ιF) := adjoinTuple_ringHom_ext
    (fun c hc => by
      change τG ⟨σ c, _⟩ = σ' (τ ⟨c, _⟩)
      rw [hτG.1 _ _ (hσL c hc), hτ.1 _ _ hc, PowerSeries.map_C]
      rfl)
    (fun _ => by
      change τG ⟨σ x, _⟩ = σ' (τ ⟨x, _⟩)
      rw [hGx, hτ.2, map_add, PowerSeries.map_C, PowerSeries.map_X]
      change _ = PowerSeries.C (σ x) + _
      rw [hσx])
  -- Constant terms of `τ_G`-images of polynomials at a series with constant term `f`.
  have hcc : ∀ (S : Gx[X]) (Φ : PowerSeries (HahnSeries ℝ κ)), PowerSeries.constantCoeff Φ = f →
      PowerSeries.constantCoeff ((S.map τG).eval Φ) = aeval f S := by
    intro S Φ hΦ
    rw [eval_map, hom_eval₂, hΦ, aeval_def]
    congr 1
    exact RingHom.ext hτG0
  set μ := minpoly Lx f
  set P := minpoly Gx f
  have hroot : ∀ Q : Gx[X], aeval f Q = 0 → aeval f (derivative Q) ≠ 0 →
      ∀ Φ, PowerSeries.constantCoeff Φ = f → (Q.map τG).eval Φ = 0 → (P.map τG).eval Φ = 0 := by
    intro Q hQ hQ' Φ hΦ hΦQ
    obtain ⟨R, hR⟩ := minpoly.dvd Gx f hQ
    have hRf : aeval f R ≠ 0 := fun h0 => hQ' (by
      rw [hR, derivative_mul, map_add, map_mul, map_mul, h0, minpoly.aeval, zero_mul, mul_zero,
        add_zero])
    have hne : (R.map τG).eval Φ ≠ 0 := fun h0 => hRf (by rw [← hcc R Φ hΦ, h0, map_zero])
    rw [hR, Polynomial.map_mul, eval_mul] at hΦQ
    exact (mul_eq_zero.1 hΦQ).resolve_right hne
  have hιL : (algebraMap Gx (HahnSeries ℝ κ)).comp ιL = algebraMap Lx (HahnSeries ℝ κ) :=
    RingHom.ext fun _ => rfl
  have hψ : (algebraMap Gx (HahnSeries ℝ κ)).comp ψ =
      (σ : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (algebraMap Lx (HahnSeries ℝ κ)) :=
    RingHom.ext fun _ => rfl
  have hμ1 : aeval f (μ.map ιL) = 0 := by
    rw [aeval_def, eval₂_map, hιL, ← aeval_def, minpoly.aeval]
  have hμ2 : aeval f (μ.map ψ) = 0 := by
    have h := congrArg (σ : HahnSeries ℝ κ →+* HahnSeries ℝ κ) (minpoly.aeval Lx f)
    rw [aeval_def, hom_eval₂, map_zero, RingEquiv.coe_toRingHom, hσf] at h
    rwa [aeval_def, eval₂_map, hψ]
  have hsep : μ.Separable := hf
  have hP : P.Separable := (hsep.map (f := ιL)).of_dvd (minpoly.dvd Gx f hμ1)
  set Φ := τ ⟨f, hfF⟩
  have hF0 : (μ.map ιF).eval ⟨f, hfF⟩ = 0 := by
    apply (algebraMap F (HahnSeries ℝ κ)).injective
    rw [map_zero, eval_map, hom_eval₂, show (algebraMap F (HahnSeries ℝ κ)).comp ιF =
      algebraMap Lx (HahnSeries ℝ κ) from RingHom.ext fun _ => rfl]
    exact minpoly.aeval Lx f
  have hr1 : ((μ.map ιL).map τG).eval Φ = 0 := by
    rw [Polynomial.map_map, h1, ← Polynomial.map_map, eval_map, eval₂_hom, hF0, map_zero]
  have hr2 : ((μ.map ψ).map τG).eval (σ' Φ) = 0 := by
    rw [Polynomial.map_map, h2, ← Polynomial.map_map, ← Polynomial.map_map, eval_map, eval₂_hom,
      eval_map, eval₂_hom, hF0, map_zero, map_zero]
  have hσΦ : PowerSeries.constantCoeff (σ' Φ) = f := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hτf]
    exact hσf
  have heq := PowerSeries.eq_of_eval_eq_zero
    (hroot _ hμ1 (hsep.map.aeval_derivative_ne_zero hμ1) Φ hτf hr1)
    (hroot _ hμ2 (hsep.map.aeval_derivative_ne_zero hμ2) (σ' Φ) hσΦ hr2)
    (hτf.trans hσΦ.symm)
    (by rw [derivative_map, hcc _ _ hτf]; exact hP.aeval_derivative_ne_zero (minpoly.aeval Gx f))
  have := congrArg (PowerSeries.coeff q) heq
  rw [PowerSeries.coeff_map] at this
  exact this.symm

/-- `W(K) ⊆ B(W x)^alg` when `K` is algebraic over `k(x)` and the ring automorphism `W` fixes `k`. -/
theorem map_mem_algHull_adjoinTuple {B K : IntermediateField k (HahnSeries ℝ κ)} {n : ℕ}
    (x : Fin n → HahnSeries ℝ κ)
    (hK : ∀ f ∈ K, IsAlgebraic (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f)
    (W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hWk : ∀ c : k, W (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c)
    {f : HahnSeries ℝ κ} (hf : f ∈ K) : W f ∈ algHull (adjoinTuple B fun i => W (x i)) := by
  let W' : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ := AlgEquiv.ofRingEquiv hWk
  let M0 := adjoinTuple B fun i => W (x i)
  have hle : adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x ≤
      M0.map W'.symm.toAlgHom := by
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun a ha => ?_) ?_)
    · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 ha
      exact IntermediateField.algebraMap_mem _ c
    · rintro _ ⟨i, rfl⟩
      exact (IntermediateField.mem_map _).2
        ⟨W (x i), mem_adjoinTuple B _ i, W'.symm_apply_apply (x i)⟩
  have hWF : ∀ a ∈ adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x, W a ∈ M0 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := (IntermediateField.mem_map _).1 (hle ha)
    exact (W'.apply_symm_apply b).symm ▸ hb
  let φ : adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x →+* M0 :=
    RingHom.codRestrict (W.toRingHom.comp (algebraMap
      (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (HahnSeries ℝ κ))) M0
      fun a => hWF a a.2
  exact mem_algHull.2 <|
    (hK f hf).ringHom_of_comp_eq φ W.toRingHom φ.injective (RingHom.ext fun _ => rfl)

/-- **T2c. The bridge to hres.** One scaled expansion coefficient `s = coeff q (τ f) · ν` with
`|s| ≤ 1`. Suppose every isometric `σ` fixing `B` and `W(K)` fixes `y`, `f` and `ν` (`hfix`) and maps
`L` into a field `G` with `L ≤ G` and `y ∉ G^alg` (`hH2`). Then the residue of `s` is algebraic over
the residue field of `B(W x)`. -/
theorem isAlgebraic_residue_of_taylor [IsAlgClosed κ] (hk : IsLarge k κ)
    {B K : IntermediateField k (HahnSeries ℝ κ)} (hB : Algebra.trdeg k B ≤ Cardinal.aleph0)
    {n : ℕ} (x : Fin n → HahnSeries ℝ κ)
    (hK : ∀ f ∈ K, IsAlgebraic (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f)
    (W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hWk : ∀ c : k, W (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c)
    {L F : IntermediateField k (HahnSeries ℝ κ)} {y f ν : HahnSeries ℝ κ}
    (hLF : adjoinOne L y ≤ F) (hfF : f ∈ F) (hf : IsSeparable (adjoinOne L y) f)
    {τ : F →+* PowerSeries (HahnSeries ℝ κ)} (hτ : IsTaylorAt L y τ)
    (hτf : PowerSeries.constantCoeff (τ ⟨f, hfF⟩) = f) (q : ℕ) {s : HahnSeries ℝ κ}
    (hs : s = PowerSeries.coeff q (τ ⟨f, hfF⟩) * ν) (hs1 : absVal s ≤ 1)
    (hfix : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ c ∈ B, σ c = c) →
      (∀ c ∈ K, σ (W c) = W c) → σ y = y ∧ σ f = f ∧ σ ν = ν)
    (hH2 : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ c ∈ B, σ c = c) →
      (∀ c ∈ K, σ (W c) = W c) → ∃ G : IntermediateField k (HahnSeries ℝ κ),
        L ≤ G ∧ (∀ c ∈ L, σ c ∈ G) ∧ y ∉ algHull G) :
    IsAlgebraic (IntermediateField.adjoin k (residueSet (adjoinTuple B fun i => W (x i))))
      (residue s) := by
  set M0 := adjoinTuple B fun i => W (x i)
  have hM : Algebra.trdeg k (algHull M0) ≤ Cardinal.aleph0 := by
    rw [trdeg_eq_of_isAlgebraic (le_algHull M0) fun _ hy => mem_algHull.1 hy]
    exact trdeg_adjoinTuple_le_aleph0 hB _
  have hd := distance_algHull_eq_zero_of_forall_isIsometric hk hM (s := s) fun σ hσ hσM => by
    have hσB : ∀ c ∈ B, σ c = c := fun c hc => hσM c (le_algHull _ (le_adjoinTuple B _ hc))
    have hσK : ∀ c ∈ K, σ (W c) = W c := fun c hc =>
      hσM _ (map_mem_algHull_adjoinTuple x hK W hWk hc)
    obtain ⟨hy, hσf, hν⟩ := hfix σ hσ hσB hσK
    obtain ⟨G, hLG, hσL, hyG⟩ := hH2 σ hσ hσB hσK
    rw [hs, map_mul, map_coeff_taylor_eq hLG hσL hyG hy hσf hf hLF hfF hτ hτf q, hν]
  rw [algHull_algHull] at hd
  exact isAlgebraic_residue_of_distance_algHull_eq_zero hs1 hd

/-- **T2d. Theorem NT (a) and (b) for separable entries.** `r` scaled expansion coefficients with
algebraically independent residues over the residue field of `B` number at most `n`. -/
theorem rank_le_of_nonTight_separable [IsAlgClosed κ] (hk : IsLarge k κ)
    {B K : IntermediateField k (HahnSeries ℝ κ)} (hB : Algebra.trdeg k B ≤ Cardinal.aleph0)
    {n : ℕ} (x : Fin n → HahnSeries ℝ κ)
    (hK : ∀ f ∈ K, IsAlgebraic (adjoinTuple (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f)
    (W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)
    (hWk : ∀ c : k, W (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k (HahnSeries ℝ κ) c)
    {r : ℕ} (s : Fin r → HahnSeries ℝ κ) (hs1 : ∀ i, absVal (s i) ≤ 1)
    (L F : Fin r → IntermediateField k (HahnSeries ℝ κ)) (y f ν : Fin r → HahnSeries ℝ κ)
    (hLF : ∀ i, adjoinOne (L i) (y i) ≤ F i) (hfF : ∀ i, f i ∈ F i)
    (hf : ∀ i, IsSeparable (adjoinOne (L i) (y i)) (f i))
    (τ : ∀ i, F i →+* PowerSeries (HahnSeries ℝ κ)) (hτ : ∀ i, IsTaylorAt (L i) (y i) (τ i))
    (hτf : ∀ i, PowerSeries.constantCoeff (τ i ⟨f i, hfF i⟩) = f i) (q : Fin r → ℕ)
    (hs : ∀ i, s i = PowerSeries.coeff (q i) (τ i ⟨f i, hfF i⟩) * ν i)
    (hfix : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ c ∈ B, σ c = c) →
      (∀ c ∈ K, σ (W c) = W c) → ∀ i, σ (y i) = y i ∧ σ (f i) = f i ∧ σ (ν i) = ν i)
    (hH2 : ∀ σ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric σ → (∀ c ∈ B, σ c = c) →
      (∀ c ∈ K, σ (W c) = W c) → ∀ i, ∃ G : IntermediateField k (HahnSeries ℝ κ),
        L i ≤ G ∧ (∀ c ∈ L i, σ c ∈ G) ∧ y i ∉ algHull G)
    (hind : AlgebraicIndependent (IntermediateField.adjoin k (residueSet B)) (residue ∘ s)) :
    r ≤ n :=
  rank_le_of_residue_isAlgebraic (fun i => W (x i)) s (fun i =>
    isAlgebraic_residue_of_taylor hk hB x hK W hWk (hLF i) (hfF i) (hf i) (hτ i) (hτf i) (q i)
      (hs i) (hs1 i) (fun σ hσ hσB hσK => hfix σ hσ hσB hσK i)
      (fun σ hσ hσB hσK => hH2 σ hσ hσB hσK i)) hind

end Singularity.Charts
