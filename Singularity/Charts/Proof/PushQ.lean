/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushBase
import Singularity.Charts.GaussEmbedding
import Singularity.Charts.GaussTower

/-!
# The push on `K(u)`

Move 2 of the corank step pushes `K(u)` along a tower record `R`, for a Gauss tuple `(u, s′)` of
radii `(r, 1, …, 1)` over `K`. The push `Q₀` of `K` at `τ = s′ / u` (`exists_pushBase`) extends to
a `k`-embedding `Q` of `K(u)` with `Q u = u`.

## Main statements

* `Charts.isGaussTuple_cons_div`: `(u, s / u)` is a Gauss tuple of radii `(r, r⁻¹, …, r⁻¹)`.
* `Charts.isGaussTuple_div_sumElim`: the same tuple, split as `(s / u, u)`.
* `Charts.exists_ringHom_adjoinTuple_of_injective`: an embedding `σ` of `F` and a tuple `a'` with
  `P ↦ P^σ(a')` injective give an embedding of `F(a)` sending `a` to `a'`, for `a` algebraically
  independent over `F`.
* `Charts.Tower.TowerData.mem_limitClosure_of_top`: the top lift at `τ` sends `K` into the
  closure of `K(τ)`.
* `Charts.Tower.TowerData.exists_pushQ`: the push on `K(u)`.

## The proofs

`Q₀` sends `K` into the closure of `K(τ)`, since on the ring of `C₃` its value is a series in `τ`
with coefficients in the closure of `K`. By the Laurent tuple, `u` is Gauss of radius `r` over
`K(τ)`, so over its closure, so `u` is transcendental over `Q₀(K)` and `Q₀` extends with `u ↦ u`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Laurent coordinates of a Gauss tuple.** If `(u, s_1, …, s_e)` is Gauss of radii
`(r, 1, …, 1)` over `F` with `r > 0`, then `(u, s_1 / u, …, s_e / u)` is Gauss of radii
`(r, r⁻¹, …, r⁻¹)`. For `P` of total degree `N`, `u^N P(u, s / u)` is a polynomial in `(u, s)`
whose coefficient at `(d₀ + N - |d′|, d′)` is `P_d`. -/
theorem isGaussTuple_cons_div {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {u : HahnSeries ℝ κ} {s : Fin e → HahnSeries ℝ κ} {r : ℝ≥0} (hr : 0 < r)
    (h : IsGaussTuple F (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s)
      (Fin.cons (α := fun _ => ℝ≥0) r 1)) :
    IsGaussTuple F (Fin.cons (α := fun _ => HahnSeries ℝ κ) u fun i => s i / u)
      (Fin.cons (α := fun _ => ℝ≥0) r fun _ => r⁻¹) := by
  classical
  have hu : absVal u = r := by simpa using h.absVal_eq 0
  have hs (i : Fin e) : absVal (s i) = 1 := by simpa using h.absVal_eq i.succ
  have hu0 : u ≠ 0 := fun h0 => hr.ne' (by rw [← hu, h0, map_zero])
  have hb (i : Fin (e + 1)) :
      absVal (Fin.cons (α := fun _ => HahnSeries ℝ κ) u (fun i => s i / u) i) ≤
        Fin.cons (α := fun _ => ℝ≥0) r (fun _ => r⁻¹) i := by
    induction i using Fin.cases with
    | zero => simp [hu]
    | succ i => simp [map_div₀, hs, hu]
  intro P
  refine le_antisymm (absVal_aeval_le_gaussNorm hb P) (Finset.sup_le fun d hd => ?_)
  set N := P.totalDegree
  have hdeg (d : Fin (e + 1) →₀ ℕ) (hd : d ∈ P.support) : d 0 + ∑ i : Fin e, d i.succ ≤ N := by
    have := MvPolynomial.le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_succ] at this
  set E : (Fin (e + 1) →₀ ℕ) → (Fin (e + 1) →₀ ℕ) :=
    fun d => Finsupp.cons (d 0 + (N - ∑ i : Fin e, d i.succ)) (Finsupp.tail d) with hE
  set H : MvPolynomial (Fin (e + 1)) F :=
    ∑ d ∈ P.support, MvPolynomial.monomial (E d) (P.coeff d) with hH
  have hval : MvPolynomial.aeval (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s) H =
      u ^ N * MvPolynomial.aeval (Fin.cons (α := fun _ => HahnSeries ℝ κ) u fun i => s i / u)
        P := by
    conv_rhs => rw [P.as_sum]
    rw [hH, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hN : u ^ N = u ^ (N - ∑ i : Fin e, d i.succ) * u ^ (∑ i : Fin e, d i.succ) := by
      rw [← pow_add, Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hdeg d hd))]
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod_pow,
      Finsupp.prod_pow, Fin.prod_univ_succ, Fin.prod_univ_succ, hN]
    simp only [hE, Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ,
      Finsupp.tail_apply, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_add]
    have hu' : u ^ (∑ i : Fin e, d i.succ) ≠ 0 := pow_ne_zero _ hu0
    field_simp
  have hEinj (d₁ d₂ : Fin (e + 1) →₀ ℕ) (h12 : E d₁ = E d₂) : d₁ = d₂ := by
    simp only [hE] at h12
    obtain ⟨h0, ht⟩ := Finsupp.cons_injective2 h12
    have hS : ∑ i : Fin e, d₁ i.succ = ∑ i : Fin e, d₂ i.succ := by
      simpa only [Finsupp.tail_apply] using congrArg (fun t : Fin e →₀ ℕ => ∑ i, t i) ht
    have h0' : d₁ 0 = d₂ 0 := by rw [hS] at h0; omega
    rw [← Finsupp.cons_tail d₁, ← Finsupp.cons_tail d₂, h0', ht]
  have hcoeff : H.coeff (E d) = P.coeff d := by
    rw [hH, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
    · simp [MvPolynomial.coeff_monomial]
    · intro d' _ hd'
      simp only [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun heq => absurd (hEinj _ _ heq) hd'
    · exact fun h' => absurd hd h'
  have hG := coeff_mul_le_gaussNorm H (Fin.cons (α := fun _ => ℝ≥0) r 1) (E d)
  rw [hcoeff, Finsupp.prod_pow, Fin.prod_univ_succ] at hG
  simp only [hE, Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ,
    Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at hG
  have hGH : gaussNorm H (Fin.cons (α := fun _ => ℝ≥0) r 1) =
      absVal (MvPolynomial.aeval (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s) H) := (h H).symm
  rw [hGH, hval, map_mul, map_pow, hu] at hG
  have hS : ∑ i : Fin e, d i.succ ≤ N := (Nat.le_add_left _ _).trans (hdeg d hd)
  have key : r ^ (d 0 + (N - ∑ i : Fin e, d i.succ)) =
      r ^ d 0 * r⁻¹ ^ (∑ i : Fin e, d i.succ) * r ^ N := by
    rw [pow_add, inv_pow, pow_sub₀ r hr.ne' hS]
    ring
  rw [key] at hG
  simp only [Finsupp.prod_pow, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_pow_eq_pow_sum]
  exact le_of_mul_le_mul_right ((le_of_eq (by ring)).trans (hG.trans_eq (by ring))) (pow_pos hr N)

/-- **The Laurent tuple, split.** If `(u, s)` is Gauss of radii `(r, 1, …, 1)` over `F` with
`r > 0`, then `(s / u, u)`, indexed by `Fin e ⊕ Fin 1`, is Gauss of radii `(r⁻¹, …, r⁻¹, r)`. -/
theorem isGaussTuple_div_sumElim {F : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    {u : HahnSeries ℝ κ} {s : Fin e → HahnSeries ℝ κ} {r : ℝ≥0} (hr : 0 < r)
    (h : IsGaussTuple F (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s)
      (Fin.cons (α := fun _ => ℝ≥0) r 1)) :
    IsGaussTuple F (Sum.elim (fun i => s i / u) ![u]) (Sum.elim (fun _ => r⁻¹) fun _ => r) := by
  have hg : Function.Injective (Sum.elim Fin.succ fun _ : Fin 1 => (0 : Fin (e + 1))) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Fin.succ_injective _ h)
    · exact absurd h (Fin.succ_ne_zero i)
    · exact absurd h.symm (Fin.succ_ne_zero j)
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have h' := (isGaussTuple_cons_div hr h).comp hg
  have e1 : (Fin.cons (α := fun _ => HahnSeries ℝ κ) u fun i => s i / u) ∘
      Sum.elim Fin.succ (fun _ : Fin 1 => (0 : Fin (e + 1))) =
      Sum.elim (fun i => s i / u) ![u] := by
    funext x
    rcases x with i | i
    · exact Fin.cons_succ _ _ _
    · obtain rfl := Fin.fin_one_eq_zero i
      rfl
  have e2 : (Fin.cons (α := fun _ => ℝ≥0) r fun _ => r⁻¹) ∘
      Sum.elim Fin.succ (fun _ : Fin 1 => (0 : Fin (e + 1))) =
      Sum.elim (fun _ => r⁻¹) fun _ => r := by
    funext x
    rcases x with i | i
    · exact Fin.cons_succ _ _ _
    · rfl
  rwa [e1, e2] at h'

/-- **Embeddings along algebraically independent tuples.** Let `σ : F → Ω` be an embedding, `a`
algebraically independent over `F`, and `a'` a tuple with `P ↦ P^σ(a')` injective. Then some
embedding of `F(a)` extends `σ` and sends `a` to `a'`. -/
theorem exists_ringHom_adjoinTuple_of_injective {F : IntermediateField k (HahnSeries ℝ κ)}
    {ι : Type*} {σ : F →+* HahnSeries ℝ κ} {a a' : ι → HahnSeries ℝ κ}
    (hind : AlgebraicIndependent F a) (hψ : Function.Injective (MvPolynomial.eval₂Hom σ a')) :
    ∃ τ : adjoinTuple F a →+* HahnSeries ℝ κ,
      (∀ f : F, τ ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2)⟩ = σ f) ∧
      ∀ i, τ ⟨a i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ = a' i := by
  set Fa := IntermediateField.adjoin F (Set.range a)
  have hle : adjoinTuple F a ≤ Fa.restrictScalars k := by
    rw [adjoinTuple, ← IntermediateField.restrictScalars_adjoin]
  let R : Fa →ₐ[F] FractionRing (MvPolynomial ι F) := AlgebraicIndependent.reprField hind
  let L : FractionRing (MvPolynomial ι F) →+* HahnSeries ℝ κ :=
    IsFractionRing.lift (K := FractionRing (MvPolynomial ι F)) hψ
  let e : adjoinTuple F a →+* Fa :=
    { toFun := fun x => ⟨x.1, hle x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨L.comp ((R : Fa →+* FractionRing (MvPolynomial ι F)).comp e), fun f => ?_, fun i => ?_⟩
  · have h1 : e ⟨f, IntermediateField.subset_adjoin k _ (Or.inl f.2)⟩ = algebraMap F Fa f := rfl
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, RingHom.coe_coe, AlgHom.commutes,
      IsScalarTower.algebraMap_apply F (MvPolynomial ι F) (FractionRing (MvPolynomial ι F)),
      IsFractionRing.lift_algebraMap]
    simp [MvPolynomial.algebraMap_eq]
  · have h1 : e ⟨a i, IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩)⟩ =
        AlgebraicIndependent.aevalEquivField hind (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by
        rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]; rfl)
    have h2 : R (AlgebraicIndependent.aevalEquivField hind
        (algebraMap _ _ (MvPolynomial.X i : MvPolynomial ι F))) =
        algebraMap _ (FractionRing (MvPolynomial ι F)) (MvPolynomial.X i : MvPolynomial ι F) :=
      (AlgebraicIndependent.aevalEquivField hind).symm_apply_apply _
    rw [RingHom.comp_apply, RingHom.comp_apply, h1, RingHom.coe_coe, h2,
      IsFractionRing.lift_algebraMap]
    simp

namespace Tower

namespace TowerData

variable {K : IntermediateField k (HahnSeries ℝ κ)} {p N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ}
  {ℓA : Fin nA → Letter.HenselianPointAction K 1}

/-- **The push lands in the closure of `K(τ)`.** A `k`-embedding `Q′` of `K` that is the top lift
at `τ` on the ring of `C₃`, with `|τ_i| = 1 / r` and `1 < ρ r`, sends `K` into the closure of
`K(τ)`. -/
theorem mem_limitClosure_of_top (R : TowerData p K a FF ℓA) {τ : Fin R.e → HahnSeries ℝ κ}
    {r : ℝ≥0} (hr : 0 < r) (hρr : 1 < R.ρ * r) (hτ : ∀ i, absVal (τ i) = r⁻¹)
    (Q' : K →ₐ[k] HahnSeries ℝ κ) (hQ : ∀ f : chartSub K R.C₃, Q' f =
      R.T₄ (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : HahnSeries ℝ κ) * τ i) f)
    (x : K) : Q' x ∈ limitClosure (adjoinTuple K τ) := by
  have hR := absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart
  have hν : absVal ((R.ν₄ : K) : HahnSeries ℝ κ) ≤ r :=
    le_of_mul_le_mul_left (R.ν_le.2.2.trans hρr.le) (zero_lt_one.trans R.one_lt_ρ)
  have hντ (i : Fin R.e) : absVal (((R.ν₄ : K) : HahnSeries ℝ κ) * τ i) ≤ 1 := by
    rw [map_mul, hτ i]
    calc absVal ((R.ν₄ : K) : HahnSeries ℝ κ) * r⁻¹ ≤ r * r⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hr.ne'
  have hsub (f : chartSub K R.C₃) : Q' f ∈ limitClosure (adjoinTuple K τ) := by
    obtain ⟨b, -, hb, hsum⟩ := R.h₄.exists_isSeriesSum_mul hR f
    rw [hQ]
    exact (hsum _ hντ).mem_limitClosure (fun n => limitClosure_mono (le_adjoinTuple K τ) (hb n))
      fun i => le_limitClosure _ (IntermediateField.subset_adjoin k _ (Or.inr ⟨i, rfl⟩))
  have := isFractionRing_chartSub R.mono.2.2.1.toIsRegularLocalChart
  obtain ⟨f, g, -, rfl⟩ := IsFractionRing.div_surjective (chartSub K R.C₃) x
  rw [map_div₀]
  exact div_mem (hsub f) (hsub g)

/-- **The push on `K(u)`.** Let `(u, s′)` be Gauss of radii `(r, 1, …, 1)` over `K` with `r > 0`
and `1 < ρ r`; then `τ = s′ / u` has `|τ_i| = 1 / r`, which is what `exists_pushBase` asks. Some
`k`-embedding `Q` of `K(u)` fixes `u` and is the top lift of `R` at `ν₄ τ` on the ring of `C₃`. -/
theorem exists_pushQ (R : TowerData p K a FF ℓA) {u : HahnSeries ℝ κ}
    {s' : Fin R.e → HahnSeries ℝ κ} {r : ℝ≥0} (hr : 0 < r) (hρr : 1 < R.ρ * r)
    (hus : IsGaussTuple K (Fin.cons (α := fun _ => HahnSeries ℝ κ) u s')
      (Fin.cons (α := fun _ => ℝ≥0) r 1)) :
    ∃ Q : adjoinTuple K ![u] →ₐ[k] HahnSeries ℝ κ,
      (∀ g : adjoinTuple K ![u], (g : HahnSeries ℝ κ) = u → Q g = u) ∧
      ∀ (f : chartSub K R.C₃) (g : adjoinTuple K ![u]),
        (g : HahnSeries ℝ κ) = ((f : K) : HahnSeries ℝ κ) →
        Q g = R.T₄ (extendPt (restrictPt K.val R.C₄)
          fun i => ((R.ν₄ : K) : HahnSeries ℝ κ) * (s' i / u)) f := by
  classical
  -- The Laurent tuple, split as `(τ, u)`.
  have hsplit := isGaussTuple_div_sumElim hr hus
  have hτ := hsplit.comp Sum.inl_injective
  rw [Sum.elim_comp_inl, Sum.elim_comp_inl] at hτ
  obtain ⟨Q₀, hQ₀⟩ := R.exists_pushBase hr hρr hτ
  -- `u` is Gauss of radius `r` over `K(τ)`, over its closure, and over `K`.
  have huτ : IsGaussTuple (adjoinTuple K fun i => s' i / u) ![u] fun _ => r := hsplit.of_sumElim
  set L := limitClosure (adjoinTuple K fun i => s' i / u)
  have huL : IsGaussTuple L ![u] fun _ => r := huτ.of_limit fun f hf => mem_limitClosure.1 hf
  have huK : IsGaussTuple K ![u] fun _ => r := huτ.of_limit fun f hf ε hε =>
    ⟨f, IntermediateField.subset_adjoin k _ (Or.inl hf), by rwa [sub_self, map_zero]⟩
  -- `Q₀` sends `K` into `L`.
  have hmem (x : K) : Q₀ x ∈ L :=
    R.mem_limitClosure_of_top hr hρr (fun i => hτ.absVal_eq i) Q₀ hQ₀ x
  -- `P ↦ P^{Q₀}(u)` is injective, since `u` is algebraically independent over `L`.
  let Q₁ : K →+* L := (Q₀ : K →+* HahnSeries ℝ κ).codRestrict L hmem
  have hinj : Function.Injective (MvPolynomial.eval₂Hom (Q₀ : K →+* HahnSeries ℝ κ) ![u]) := by
    have hc : (algebraMap L (HahnSeries ℝ κ)).comp Q₁ = (Q₀ : K →+* HahnSeries ℝ κ) :=
      RingHom.ext fun _ => rfl
    have hev (P : MvPolynomial (Fin 1) K) : MvPolynomial.aeval ![u] (MvPolynomial.map Q₁ P) =
        MvPolynomial.eval₂Hom (Q₀ : K →+* HahnSeries ℝ κ) ![u] P := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc]
    intro P₁ P₂ h12
    exact MvPolynomial.map_injective Q₁ Q₁.injective
      (algebraicIndependent_iff_injective_aeval.1 (huL.algebraicIndependent fun _ => hr)
        (by rw [hev, hev]; exact h12))
  obtain ⟨T, hTf, hTu⟩ :=
    exists_ringHom_adjoinTuple_of_injective (huK.algebraicIndependent fun _ => hr) hinj
  refine ⟨{ T with commutes' := fun c => ?_ }, fun g hg => ?_, fun f g hg => ?_⟩
  · have h1 := hTf (algebraMap k K c)
    simp only [RingHom.coe_coe, AlgHom.commutes] at h1
    exact (congrArg T (Subtype.ext rfl : algebraMap k (adjoinTuple K ![u]) c =
      ⟨_, IntermediateField.subset_adjoin k _ (Or.inl (algebraMap k K c).2)⟩)).trans h1
  · exact (congrArg T (Subtype.ext hg :
      g = ⟨u, IntermediateField.subset_adjoin k _ (Or.inr ⟨0, rfl⟩)⟩)).trans (hTu 0)
  · exact (congrArg T (Subtype.ext hg :
      g = ⟨_, IntermediateField.subset_adjoin k _ (Or.inl (f : K).2)⟩)).trans
      ((hTf (f : K)).trans (hQ₀ f))

end TowerData

end Tower

end Singularity.Charts
