/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit
import Singularity.Flows.Proof.Wound.VirtualPBasis
import Singularity.Flows.Terminal.HasseBound

/-!
# A separating leaf basis of the model field

Part of the leaf route to `Singularity.Model.ExistsFibreSystem` in the plan for Statement F (issue
#1434), step E3b. Let `S` be a power series model at level `j + 1` over a state frame
`t_0, ..., t_{n-1}` of `K / k`, with `k` perfect, and let `M` be its subfield. Write `D_b(h)` for
the coefficient of `X_b` in `Φ(h)`. There are `y_0 = t_j, y_1, ..., y_{n-j-1}` in `M`, algebraically
independent over `M ∩ k(t_0, ..., t_{j-1})`, such that `M` is separable over the field they
generate, and the fibre matrix `(D_{j+b}(y_a))_{a, b ≥ 1}` is invertible.

* `M` is finitely generated over `k`. The field `E = k(s^q)`, for generators `s` of `K` and
  `q = p^a`, lies in `M` and contains `K^q`, so `K` is finite over `E`, and `M = E(u)` for finitely
  many `u`.
* The linear parts of the `Φ(h)` span `P^n`, so their restrictions to the fibre variables
  `X_{j+1}, ..., X_{n-1}` span, and some `z_1, ..., z_{n-j-1}` in `M` have an invertible fibre
  matrix. The base Jacobian of `t_0, ..., t_j` is invertible, and `Φ(t_b)` has no fibre variables
  for `b ≤ j`, so the matrix `(D_b(z_a))` of `z = (t_0, ..., t_j, z_1, ..., z_{n-j-1})` is block
  triangular with invertible diagonal blocks. So `z` is an absolute `p`-basis of `M`, hence a
  separating transcendence basis of `M / k`, and `y = (t_j, z_1, ..., z_{n-j-1})` is algebraically
  independent over `k(t_0, ..., t_{j-1})`, with `M` separable over the field it generates.

## Main results

* `Singularity.Model.essFiniteType_of_pow_mem`
* `Singularity.Model.exists_det_ne_zero_of_span_eq_top`
* `Singularity.Model.PowerSeriesModel.exists_leafBasis`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

/-- A subfield `M` of a finitely generated field `K / k` of characteristic `p` that contains the
`p^a`-th powers is finitely generated over `k`. -/
theorem essFiniteType_of_pow_mem {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ}
    [hp : Fact p.Prime] [CharP K p] (hK : (⊤ : IntermediateField k K).FG)
    (M : IntermediateField k K) {a : ℕ} (hM : ∀ g : K, g ^ p ^ a ∈ M) :
    Algebra.EssFiniteType k M := by
  have : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨s, hs⟩ := hK
  have hTM : IntermediateField.adjoin k ((· ^ p ^ a) '' (s : Set K)) ≤ M :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨g, -, rfl⟩; exact hM g)
  have hpow : ∀ g : K, g ^ p ^ a ∈ IntermediateField.adjoin k ((· ^ p ^ a) '' (s : Set K)) := by
    intro g
    have hle : (IntermediateField.adjoin k (s : Set K)).toSubfield ≤
        (IntermediateField.adjoin k ((· ^ p ^ a) '' (s : Set K))).toSubfield.comap
          (iterateFrobenius K p a) := by
      refine IntermediateField.adjoin_le_subfield k _ ?_ ?_
      · rintro _ ⟨c, rfl⟩
        change algebraMap k K c ^ p ^ a ∈ IntermediateField.adjoin k _
        rw [← map_pow]
        exact IntermediateField.algebraMap_mem _ _
      · intro x hx
        change x ^ p ^ a ∈ IntermediateField.adjoin k ((· ^ p ^ a) '' (s : Set K))
        exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
    have hg : g ∈ (IntermediateField.adjoin k (s : Set K)).toSubfield := by
      rw [hs]
      exact (IntermediateField.mem_top : g ∈ (⊤ : IntermediateField k K))
    exact hle hg
  have : FiniteDimensional (IntermediateField.adjoin k ((· ^ p ^ a) '' (s : Set K))) K :=
    finiteDimensional_of_pow_mem ⟨s, hs⟩ _ hpow
  have : IsNoetherian (IntermediateField.adjoin k ((· ^ p ^ a) '' (s : Set K))) K :=
    IsNoetherian.iff_fg.2 this
  obtain ⟨u, hu⟩ := IntermediateField.fg_of_noetherian (IntermediateField.extendScalars hTM)
  refine IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_def.2
    ⟨(· ^ p ^ a) '' (s : Set K) ∪ u, (s.finite_toSet.image _).union u.finite_toSet, ?_⟩)
  rw [← IntermediateField.adjoin_adjoin_left, hu]
  exact IntermediateField.ext fun _ => Iff.rfl

/-- If the rows `f(x)`, `x ∈ X`, span `P^ι`, then some `|ι|` of them form an invertible matrix. -/
theorem exists_det_ne_zero_of_span_eq_top {X P ι : Type*} [Field P] [Fintype ι] [DecidableEq ι]
    {f : X → ι → P} (hf : Submodule.span P (Set.range f) = ⊤) :
    ∃ z : ι → X, (Matrix.of fun a b => f (z a) b).det ≠ 0 := by
  obtain ⟨κ, c, -, hspan, hli⟩ := exists_linearIndependent' P f
  let B := Module.Basis.mk hli (hspan.trans hf).ge
  let e : ι ≃ κ := (Pi.basisFun P ι).indexEquiv B
  refine ⟨c ∘ e, fun h0 => ?_⟩
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hli' : LinearIndependent P (Matrix.of fun a b => f ((c ∘ e) a) b).row :=
    hli.comp e e.injective
  exact hu (Matrix.vecMul_injective_iff.2 hli' (hu0.trans (Matrix.zero_vecMul _).symm))

/-- The fibre variables `X_i`, `i ≥ j + 1`, indexed by `0, ..., n - j - 2`. -/
private def leafFibreEquiv (n j : ℕ) : {i : Fin n // ¬ (i : ℕ) < j + 1} ≃ Fin (n - j - 1) where
  toFun i := ⟨i.1 - (j + 1), by have := i.1.2; have := i.2; omega⟩
  invFun b := ⟨⟨j + 1 + b, by have := b.2; omega⟩, by
    show ¬ (j + 1 + (b : ℕ) < j + 1)
    omega⟩
  left_inv i := Subtype.ext (Fin.ext (by
    have := i.2
    show j + 1 + ((i.1 : ℕ) - (j + 1)) = i.1
    omega))
  right_inv b := Fin.ext (by
    show j + 1 + (b : ℕ) - (j + 1) = b
    omega)

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [Fact p.Prime] [CharP K p] [ExpChar P p] {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0}
  {η : K →ₐ[k] P} {n s j : ℕ} {t : Fin n → K}

/-- **A separating leaf basis.** For a model `S` at level `j + 1` over a state frame, with `k`
perfect, there are `y_0 = t_j, y_1, ..., y_{n-j-1}` in the subfield `M` of `S`, algebraically
independent over `M ∩ k(t_0, ..., t_{j-1})`, such that `M` is separable over the field they generate
and the coefficients of the fibre variables `X_{j+1}, ..., X_{n-1}` in `Φ(y_1), ..., Φ(y_{n-j-1})`
form an invertible matrix. -/
theorem exists_leafBasis [PerfectField k] (hS : StateFrame k p v t s) (hj : j + 1 ≤ n)
    (S : PowerSeriesModel p w η t (j + 1)) :
    ∃ y₀ : Fin (n - j) → S.M, (y₀ ⟨0, by omega⟩ : K) = lastBase t hj ∧
      AlgebraicIndependent ((baseField k t j).comap S.M.val) y₀ ∧
      Algebra.IsSeparable
        (IntermediateField.adjoin ((baseField k t j).comap S.M.val) (Set.range y₀)) S.M ∧
      (Matrix.of fun a b : Fin (n - j - 1) =>
        coeff (Finsupp.single (⟨j + 1 + (b : ℕ), by have := b.2; omega⟩ : Fin n) 1)
          (S.Φ (y₀ ⟨(a : ℕ) + 1, by have := a.2; omega⟩))).det ≠ 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : CharP P p := (expChar_prime_iff P hp).1 inferInstance
  have : CharP S.M p :=
    (RingHom.charP_iff (algebraMap S.M K) (algebraMap S.M K).injective p).mpr ‹_›
  have hΦ := S.isVirtualCoordinates
  -- Rows with an invertible fibre matrix.
  have hspan : Submodule.span P (Set.range fun (h : S.M) (b : Fin (n - j - 1)) =>
      coeff (Finsupp.single ((leafFibreEquiv n j).symm b : Fin n) 1) (S.Φ h)) = ⊤ := by
    have h := congrArg (Submodule.map (LinearMap.funLeft P P
      fun b : Fin (n - j - 1) => ((leafFibreEquiv n j).symm b : Fin n)))
      hΦ.span_range_linearCoeff_eq_top
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective (R := P) (M := P) _
        fun b b' hb => (leafFibreEquiv n j).symm.injective (Subtype.ext hb))] at h
    exact h
  obtain ⟨zf, hzf⟩ := exists_det_ne_zero_of_span_eq_top hspan
  -- The full family `z = (t_0, ..., t_j, zf)`.
  obtain ⟨z, hz_base, hz_fib⟩ : ∃ z : Fin n → S.M,
      (∀ (i : Fin n) (h : (i : ℕ) < j + 1), z i = ⟨t i, S.base_mem ⟨i, h⟩⟩) ∧
        ∀ (i : Fin n) (h : ¬ (i : ℕ) < j + 1), z i = zf (leafFibreEquiv n j ⟨i, h⟩) :=
    ⟨fun i => if h : (i : ℕ) < j + 1 then ⟨t i, S.base_mem ⟨i, h⟩⟩
      else zf (leafFibreEquiv n j ⟨i, h⟩), fun i h => dif_pos h, fun i h => dif_neg h⟩
  have hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (S.Φ (z a))).det ≠ 0 := by
    set A := Matrix.of fun a b => coeff (Finsupp.single b 1) (S.Φ (z a))
    let eS := Equiv.sumCompl fun i : Fin n => (i : ℕ) < j + 1
    have h12 : (A.submatrix eS eS).toBlocks₁₂ = 0 := by
      ext a b
      change coeff (Finsupp.single b.1 1) (S.Φ (z a.1)) = 0
      rw [hz_base a.1 a.2]
      exact S.coeff_Φ_base_eq_zero a (by simp) (not_lt.1 (show ¬ ((b.1 : ℕ) < j + 1) from b.2))
    have h11 : (A.submatrix eS eS).toBlocks₁₁ = S.baseJacobian.transpose := by
      ext a b
      change coeff (Finsupp.single b.1 1) (S.Φ (z a.1)) = _
      rw [hz_base a.1 a.2]
      all_goals rfl
    have h22 : (A.submatrix eS eS).toBlocks₂₂ = (Matrix.of fun a b =>
        coeff (Finsupp.single ((leafFibreEquiv n j).symm b : Fin n) 1) (S.Φ (zf a))).submatrix
          (leafFibreEquiv n j) (leafFibreEquiv n j) := by
      ext a b
      change coeff (Finsupp.single b.1 1) (S.Φ (z a.1)) =
        coeff (Finsupp.single ((leafFibreEquiv n j).symm (leafFibreEquiv n j b) : Fin n) 1)
          (S.Φ (zf (leafFibreEquiv n j a)))
      rw [Equiv.symm_apply_apply, hz_fib a.1 a.2]
    obtain ⟨C, hC⟩ := exists_mul_baseJacobian_eq_one hS S
    rw [← Matrix.det_submatrix_equiv_self eS A, ← Matrix.fromBlocks_toBlocks (A.submatrix eS eS),
      h12, Matrix.det_fromBlocks_zero₁₂, h11, h22, Matrix.det_transpose,
      Matrix.det_submatrix_equiv_self]
    exact mul_ne_zero (Matrix.det_ne_zero_of_left_inverse hC) hzf
  have hτ := hΦ.isAbsolutePBasis_of_det_ne_zero (pDegreeLE hS S) hdet
  have : Algebra.EssFiniteType k S.M := essFiniteType_of_pow_mem hS.isFunctionField S.M S.pow_mem
  have hT := hτ.isTranscendenceBasis (k := k)
  have hsep := hτ.isSeparable_adjoin (k := k)
  -- Split `z` into the base part `x = (t_0, ..., t_{j-1})` and the leaf part `y₀`.
  obtain ⟨e₂, he₂l, he₂r⟩ : ∃ e₂ : Fin j ⊕ Fin (n - j) ≃ Fin n,
      (∀ b, (e₂ (.inl b) : ℕ) = b) ∧ ∀ a, (e₂ (.inr a) : ℕ) = j + a :=
    ⟨finSumFinEquiv.trans (finCongr (by omega)), fun b => by simp, fun a => by simp⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin j → S.M, ∀ b, x b = z (e₂ (.inl b)) := ⟨_, fun _ => rfl⟩
  obtain ⟨y₀, hy⟩ : ∃ y₀ : Fin (n - j) → S.M, ∀ a, y₀ a = z (e₂ (.inr a)) := ⟨_, fun _ => rfl⟩
  have hxt : ∀ b, (x b : K) = t (e₂ (.inl b)) := fun b => by
    have h : (e₂ (.inl b) : ℕ) < j + 1 := by
      have := b.2
      rw [he₂l]
      omega
    exact (congrArg Subtype.val (hx b)).trans (congrArg Subtype.val (hz_base _ h))
  have hBM : (baseField k t j).comap S.M.val = IntermediateField.adjoin k (Set.range x) := by
    have hset : S.M.val '' Set.range x = t '' {m | (m : ℕ) < j} := by
      ext y
      constructor
      · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
        exact ⟨e₂ (.inl b), by simp [he₂l], (hxt b).symm⟩
      · rintro ⟨m, hm, rfl⟩
        have hm' : e₂ (.inl ⟨m, hm⟩) = m := Fin.ext (he₂l _)
        exact ⟨x ⟨m, hm⟩, ⟨_, rfl⟩, (hxt _).trans (congrArg t hm')⟩
    rw [← IntermediateField.comap_map S.M.val (IntermediateField.adjoin k (Set.range x)),
      IntermediateField.adjoin_map, hset]
    rfl
  refine ⟨y₀, ?_, ?_, ?_, ?_⟩
  · have h0 : (e₂ (.inr ⟨0, by omega⟩) : ℕ) < j + 1 := by
      rw [he₂r]
      show j + 0 < j + 1
      omega
    show ((y₀ ⟨0, _⟩ : S.M) : K) = t (Fin.castLE hj (Fin.last j))
    rw [hy, hz_base _ h0]
    exact congrArg t (Fin.ext (by rw [he₂r]; simp))
  · rw [hBM]
    have h0 : Sum.elim y₀ x = z ∘ ((Equiv.sumComm _ _).trans e₂) := by
      funext c
      rcases c with a | b
      · exact hy a
      · exact hx b
    have hAI : AlgebraicIndependent k (Sum.elim y₀ x) := by
      rw [h0]
      exact hT.1.comp _ ((Equiv.sumComm _ _).trans e₂).injective
    open IntermediateField.algebraAdjoinAdjoin in
    exact (AlgebraicIndependent.sumElim_iff.1 hAI).2.extendScalars _
  · rw [hBM]
    set E₂ := IntermediateField.adjoin (IntermediateField.adjoin k (Set.range x)) (Set.range y₀)
    have hle : IntermediateField.adjoin k (Set.range z) ≤ E₂.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, rfl⟩ := e₂.surjective i
      rcases c with b | a
      · rw [← hx]
        refine (IntermediateField.mem_restrictScalars k).2 ?_
        exact IntermediateField.algebraMap_mem E₂
          (⟨x b, IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩⟩ :
            IntermediateField.adjoin k (Set.range x))
      · rw [← hy]
        exact (IntermediateField.mem_restrictScalars k).2
          (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
    -- `E₂` read as a field over `k(z)`
    let M' := IntermediateField.extendScalars hle
    have hM' : Algebra.IsSeparable M' S.M :=
      Algebra.isSeparable_tower_top_of_isSeparable (IntermediateField.adjoin k (Set.range z)) M' S.M
    let e₁ : M' ≃+* E₂ :=
      { toFun := fun a => ⟨a.1, a.2⟩
        invFun := fun a => ⟨a.1, a.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
    exact Algebra.IsSeparable.of_equiv_equiv e₁ (RingEquiv.refl S.M) (RingHom.ext fun _ => rfl)
  · have hsucc : ∀ (a : ℕ) (ha : a + 1 < n - j), y₀ ⟨a + 1, ha⟩ = zf ⟨a, by omega⟩ := by
      intro a ha
      have hn : ¬ (e₂ (.inr ⟨a + 1, ha⟩) : ℕ) < j + 1 := by
        rw [he₂r]
        show ¬ (j + (a + 1) < j + 1)
        omega
      rw [hy, hz_fib _ hn]
      congr 1
      refine Fin.ext ?_
      show (e₂ (.inr ⟨a + 1, ha⟩) : ℕ) - (j + 1) = a
      rw [he₂r]
      show j + (a + 1) - (j + 1) = a
      omega
    refine ne_of_eq_of_ne (congrArg Matrix.det ?_) hzf
    ext a b
    simp only [Matrix.of_apply]
    rw [hsucc]
    all_goals rfl

end PowerSeriesModel

end Model

end Singularity
