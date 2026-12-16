/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Known.FrobeniusDefect
import Singularity.Monomialization.Main.FFiniteCurve

/-!
# Initial-form `p`-bases

This file proves parts (a) and (b) and the first claim of part (c) of Proposition 19.3.2 of Volume 10 of the handbook. Let `v : K → ℝ≥0` be a valuation of a field `K` of characteristic `p`, with value group `Γ_v` and residue field `κ_v`. Elements `τ_1, ..., τ_e ∈ K^×` and units `u_1, ..., u_s` of `v` form an *initial-form `p`-basis* if the values `v(τ_i)` map to a basis of `Γ_v / pΓ_v` over `𝔽_p` and the residues of the `u_j` form a `p`-basis of `κ_v`. Here the units are the lifts `ℓ(y)`, `y ∈ T`, of the elements of a `p`-basis `T` of `κ_v`, for any lift `ℓ` of the residues.

## Main definitions

* `Singularity.valueClass V p x`: the class of the value of `x` in `Γ_V / pΓ_V`, written `ModN (Additive V.ValueGroupˣ) p` as in `frobeniusValueNumber`.
* `Singularity.IsInitialFormPBasis v p τ T`: the values of the `τ_i` map to a basis of `Γ_v / pΓ_v` and `T` is a `p`-basis of `κ_v`.
* `Singularity.initialMonomial τ ℓ (I, β)`: the monomial `τ^I ∏_{y ∈ T} ℓ(y)^{β(y)}` for exponents `I : ι → {0, ..., p - 1}` and `β : T → {0, ..., p - 1}`.

## Main results

* `Singularity.exists_isInitialFormPBasis`: Proposition 19.3.2(a). For a function field over an F-finite field and a valuation trivial on the constants, an initial-form `p`-basis with `e'(v)` elements `τ_i` exists.
* `Singularity.valuation_sum_initialMonomial`: Proposition 19.3.2(b), `|∑_I τ^I a_I^p| = max_I |τ^I a_I^p|`.
* `Singularity.linearIndependent_initialMonomial`: Proposition 19.3.2(c), first claim. The monomials of an initial-form `p`-basis are linearly independent over `K^p`, which is `p`-independence.

## Proof

The book's. The class of the value of a component `τ^I a_I^p` in `Γ_v / pΓ_v` is `∑_i I_i [v(τ_i)]`, since the `ℓ(y)` are units. So the sums `S_I` of the components with the same `I` have distinct values when they are not zero, and the value of the whole sum is the largest of them. The components of one `S_I` are compared after division by the largest coefficient, and their residues do not cancel since `T` is `p`-independent (`exists_valuation_sum_pow_mul_prod_eq`).

The extension of an initial-form `p`-basis to a `p`-basis of `K`, and parts (d) and (e), are in `Singularity.Flows.OrthogonalPBasis`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing Module Singularity.Algebra Singularity.Monomialization.Curve

universe u

namespace Singularity

section ValueClass

variable {K : Type*} [Field K] (V : ValuationSubring K) (p : ℕ)

open scoped Classical in
/-- The class of the value of `x ≠ 0` in `Γ_V / pΓ_V`, and `0` for `x = 0`. -/
noncomputable def valueClass (x : K) : ModN (Additive V.ValueGroupˣ) p :=
  if hx : x = 0 then 0 else
    ModN.mkQ p (Additive.ofMul (Units.mk0 (V.valuation x) ((Valuation.ne_zero_iff _).2 hx)))

variable {V p}

theorem valueClass_one : valueClass V p (1 : K) = 0 := by
  have h : Units.mk0 (V.valuation 1) ((Valuation.ne_zero_iff _).2 one_ne_zero) = 1 := by
    ext
    simp
  simp only [valueClass, dite_eq_right one_ne_zero, h, ofMul_one, map_zero]

theorem valueClass_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    valueClass V p (x * y) = valueClass V p x + valueClass V p y := by
  simp only [valueClass, dite_eq_right hx, dite_eq_right hy, dite_eq_right (mul_ne_zero hx hy)]
  rw [← map_add, ← ofMul_mul]
  congr 2
  ext
  simp

theorem valueClass_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    valueClass V p (x ^ n) = n • valueClass V p x := by
  induction n with
  | zero => rw [pow_zero, valueClass_one, zero_smul]
  | succ n ih => rw [pow_succ, valueClass_mul (pow_ne_zero n hx) hx, ih, succ_nsmul]

/-- The class of a `p`-th power is `0`. -/
theorem valueClass_pow_self (c : K) : valueClass V p (c ^ p) = 0 := by
  by_cases hc : c = 0
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · rw [hp, pow_zero, valueClass_one]
    · simp [valueClass, hc, zero_pow hp.ne']
  rw [valueClass_pow hc, valueClass, dite_eq_right hc, ← map_nsmul]
  exact (Submodule.Quotient.mk_eq_zero _).2
    ⟨Additive.ofMul (Units.mk0 (V.valuation c) ((Valuation.ne_zero_iff _).2 hc)), by simp⟩

theorem valueClass_prod_pow {ι : Type*} [Fintype ι] {τ : ι → K} (hτ : ∀ i, τ i ≠ 0)
    (I : ι → ℕ) : valueClass V p (∏ i, τ i ^ I i) = ∑ i, I i • valueClass V p (τ i) := by
  classical
  suffices h : ∀ s : Finset ι,
      valueClass V p (∏ i ∈ s, τ i ^ I i) = ∑ i ∈ s, I i • valueClass V p (τ i) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [valueClass_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, valueClass_mul (pow_ne_zero _ (hτ a))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hτ i)), valueClass_pow (hτ a), ih]

/-- Elements with the same value have the same class. -/
theorem valueClass_eq_of_valuation_eq {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation K Γ₀} {x y : K} (h : v x = v y) :
    valueClass v.valuationSubring p x = valueClass v.valuationSubring p y := by
  have h' := (Valuation.IsEquiv.eq_iff v.isEquiv_valuation_valuationSubring).1 h
  by_cases hx : x = 0
  · have hy : y = 0 := v.zero_iff.1 (by rw [← h, hx, map_zero])
    rw [hx, hy]
  have hy : y ≠ 0 := fun hy => hx (v.zero_iff.1 (by rw [h, hy, map_zero]))
  simp only [valueClass, dite_eq_right hx, dite_eq_right hy]
  congr 2
  exact Units.ext h'

end ValueClass

section InitialForm

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) (p : ℕ) {ι : Type*} [Fintype ι]

/-- **Initial-form `p`-bases**, Section 19.3. The elements `τ_i` are not zero, the classes of their values form a basis of `Γ_v / pΓ_v` over `𝔽_p`, and `T` is a `p`-basis of the residue field `κ_v`. The initial-form `p`-basis of the book is `τ` together with lifts `ℓ(y)`, `y ∈ T`, of the elements of `T`. -/
def IsInitialFormPBasis (τ : ι → K) (T : Finset (ResidueField v.valuationSubring)) : Prop :=
  (∀ i, τ i ≠ 0) ∧
    LinearIndependent (ZMod p) (fun i => valueClass v.valuationSubring p (τ i)) ∧
    Submodule.span (ZMod p) (Set.range fun i => valueClass v.valuationSubring p (τ i)) = ⊤ ∧
    IsPBasis (⊥ : Subfield (ResidueField v.valuationSubring)) p T

variable {v p}

/-- The monomial `τ^I ∏_{y ∈ T} ℓ(y)^{β(y)}` of the initial-form `p`-basis `τ, ℓ(T)`, for exponents `I` and `β` less than `p`. -/
noncomputable def initialMonomial (τ : ι → K) {T : Finset (ResidueField v.valuationSubring)}
    (ℓ : ResidueField v.valuationSubring → v.valuationSubring) (j : (ι → Fin p) × (T → Fin p)) :
    K :=
  (∏ i, τ i ^ (j.1 i : ℕ)) * ∏ y : T, (ℓ y : K) ^ (j.2 y : ℕ)

open scoped Classical in
/-- **Proposition 19.3.2(b).** Let the `τ_i` be nonzero with classes of values linearly independent in `Γ_v / pΓ_v`, let `T` be `p`-independent in `κ_v` and let `ℓ` lift the residues. Then for all coefficients `a_j`, `|∑_j a_j^p m_j| = max_j |a_j^p m_j|`, where `m_j` runs over the monomials `τ^I ∏_y ℓ(y)^{β(y)}`. -/
theorem valuation_sum_initialMonomial [Fact p.Prime] {τ : ι → K} (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : LinearIndependent (ZMod p) fun i => valueClass v.valuationSubring p (τ i))
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) (a : (ι → Fin p) × (T → Fin p) → K) :
    v (∑ j, a j ^ p * initialMonomial τ ℓ j) =
      Finset.univ.sup fun j => v (a j ^ p * initialMonomial τ ℓ j) := by
  classical
  refine le_antisymm (v.map_sum_le fun j _ => Finset.le_sup (f := fun j =>
    v (a j ^ p * initialMonomial τ ℓ j)) (Finset.mem_univ j)) (Finset.sup_le fun j _ => ?_)
  -- Group the components by `I`: `S_I = τ^I ∑_β a_{I, β}^p ∏_y ℓ(y)^{β(y)}`.
  obtain ⟨S, hS⟩ : ∃ S : (ι → Fin p) → K, ∀ I, S I = (∏ i, τ i ^ (I i : ℕ)) *
      ∑ β, a (I, β) ^ p * ∏ y : T, (ℓ y : K) ^ (β y : ℕ) := ⟨_, fun _ => rfl⟩
  have hsum : ∑ j, a j ^ p * initialMonomial τ ℓ j = ∑ I, S I := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [initialMonomial]
    ring
  choose d hd hG using fun I => exists_valuation_sum_pow_mul_prod_eq v hT hℓ fun β => a (I, β)
  have hm0 : ∀ I : ι → Fin p, ∏ i, τ i ^ (I i : ℕ) ≠ 0 := fun I =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hτ0 i)
  -- Each component is at most `|S_I|`.
  have hterm : v (a j ^ p * initialMonomial τ ℓ j) ≤ v (S j.1) := by
    obtain ⟨I, β⟩ := j
    have h1 : v (∏ y : T, (ℓ y : K) ^ (β y : ℕ)) ≤ 1 :=
      (v.mem_valuationSubring_iff _).1 (prod_mem fun y _ => pow_mem (ℓ y).2 _)
    simp only [hS, initialMonomial, map_mul, map_pow]
    rw [hG I]
    calc v (a (I, β)) ^ p * (v (∏ i, τ i ^ (I i : ℕ)) * v (∏ y : T, (ℓ y : K) ^ (β y : ℕ)))
        ≤ v (d I) ^ p * (v (∏ i, τ i ^ (I i : ℕ)) * 1) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hd I β) p) (mul_le_mul' le_rfl h1)
      _ = v (∏ i, τ i ^ (I i : ℕ)) * v (d I) ^ p := by ring
  -- The class of a nonzero `S_I` is `∑_i I_i [v(τ_i)]`.
  have hclass : ∀ I, S I ≠ 0 → valueClass v.valuationSubring p (S I) =
      ∑ i, (I i : ℕ) • valueClass v.valuationSubring p (τ i) := by
    intro I hS0
    rw [hS] at hS0 ⊢
    rw [valueClass_mul (hm0 I) (right_ne_zero_of_mul hS0), valueClass_prod_pow hτ0,
      valueClass_eq_of_valuation_eq ((hG I).trans (map_pow v (d I) p).symm), valueClass_pow_self,
      add_zero]
  -- So nonzero `S_I` with the same value have the same `I`.
  have hinj : ∀ I I', S I ≠ 0 → v (S I) = v (S I') → I = I' := by
    intro I I' hS0 h
    have hS0' : S I' ≠ 0 := fun h0 => hS0 (v.zero_iff.1 (by rw [h, h0, map_zero]))
    have hc := (hclass I hS0).symm.trans
      ((valueClass_eq_of_valuation_eq h).trans (hclass I' hS0'))
    funext i
    have h := Fintype.linearIndependent_iffₛ.1 hτ (fun i => ((I i : ℕ) : ZMod p))
      (fun i => ((I' i : ℕ) : ZMod p)) (by simpa only [Nat.cast_smul_eq_nsmul] using hc) i
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (I i).2, Nat.mod_eq_of_lt (I' i).2] at h
    exact Fin.ext h
  obtain ⟨I₀, -, hI₀⟩ := Finset.exists_max_image Finset.univ (fun I => v (S I))
    Finset.univ_nonempty
  have hmax : v (∑ I, S I) = v (S I₀) := by
    by_cases h0 : S I₀ = 0
    · have hS0 : ∀ I, S I = 0 := fun I => v.zero_iff.1 (le_antisymm
        ((hI₀ I (Finset.mem_univ I)).trans (by rw [h0, map_zero])) zero_le)
      simp [hS0]
    refine v.map_sum_eq_of_lt (Finset.mem_univ I₀) fun I hI => lt_of_le_of_ne
      (hI₀ I (Finset.mem_univ I)) fun h => ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hI
    exact hI.2 (hinj I₀ I h0 h.symm).symm
  rw [hsum, hmax]
  exact hterm.trans (hI₀ j.1 (Finset.mem_univ _))

/-- A `p`-independent set does not contain `0`. -/
theorem zero_notMem_of_isPIndependent {L : Type*} [Field L] [hp : Fact p.Prime] {T : Finset L}
    (hT : IsPIndependent (⊥ : Subfield L) p T) : (0 : L) ∉ T := by
  classical
  intro h0
  refine LinearIndependent.ne_zero (fun b => if b = ⟨0, h0⟩ then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩) hT ?_
  exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, h0⟩) (by simp)

open scoped Classical in
/-- **Proposition 19.3.2(c)**, first claim. The monomials `τ^I ∏_y ℓ(y)^{β(y)}` of an initial-form `p`-basis are linearly independent over `K^p`: the elements of an initial-form `p`-basis are `p`-independent. -/
theorem linearIndependent_initialMonomial [Fact p.Prime] [CharP K p] {τ : ι → K}
    (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : LinearIndependent (ZMod p) fun i => valueClass v.valuationSubring p (τ i))
    {T : Finset (ResidueField v.valuationSubring)}
    (hT : IsPIndependent (⊥ : Subfield (ResidueField v.valuationSubring)) p T)
    {ℓ : ResidueField v.valuationSubring → v.valuationSubring}
    (hℓ : ∀ y, residue v.valuationSubring (ℓ y) = y) :
    LinearIndependent (frobenius K p).fieldRange (initialMonomial (p := p) (T := T) τ ℓ) := by
  classical
  have hℓ0 : ∀ y : T, (ℓ y : K) ≠ 0 := fun y h => by
    have hy : (y : ResidueField v.valuationSubring) = 0 := by
      rw [← hℓ y, show ℓ y = 0 from Subtype.ext h, map_zero]
    exact zero_notMem_of_isPIndependent hT (hy ▸ y.2)
  have hm0 : ∀ j, initialMonomial (p := p) (T := T) τ ℓ j ≠ 0 := fun j =>
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hτ0 i))
      (Finset.prod_ne_zero_iff.2 fun y _ => pow_ne_zero _ (hℓ0 y))
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  choose c hc using fun j => RingHom.mem_fieldRange.1 (g j).2
  have hsum : ∑ j, c j ^ p * initialMonomial τ ℓ j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Subfield.smul_def, ← hc j, frobenius_def, smul_eq_mul]
  have h := valuation_sum_initialMonomial hτ0 hτ hT hℓ c
  rw [hsum, map_zero] at h
  have hj : v (c j ^ p * initialMonomial τ ℓ j) = 0 := le_antisymm
    ((Finset.le_sup (f := fun j => v (c j ^ p * initialMonomial τ ℓ j))
      (Finset.mem_univ j)).trans h.ge) zero_le
  have hcj : c j = 0 := (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1
    ((mul_eq_zero.1 (v.zero_iff.1 hj)).resolve_right (hm0 j))
  exact Subtype.ext (by simp [← hc j, hcj])

end InitialForm

section Existence

variable {p : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP k p]

/-- **Proposition 19.3.2(a).** Let `k` be F-finite, `K / k` a function field and `v` a valuation of `K` trivial on `k`. Then an initial-form `p`-basis exists, with `e'(v)` elements `τ_i`. -/
theorem exists_isInitialFormPBasis (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K] :
    ∃ (τ : Fin (frobeniusValueNumber p v.valuationSubring) → K)
      (T : Finset (ResidueField v.valuationSubring)), IsInitialFormPBasis v p τ T := by
  classical
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  obtain ⟨hr, hs⟩ := Cardinal.add_lt_aleph0_iff.mp
    ((abhyankar_inequality (k := k) v.valuationSubring).trans_lt (trdeg_lt_aleph0 k K))
  -- `Γ_v / pΓ_v` is finite dimensional, and a basis lifts to values of elements `τ_i`.
  rw [(TensorProduct.isBaseChange ℤ (Additive v.valuationSubring.ValueGroupˣ) ℚ).rank_eq] at hr
  have : Module.Finite (ZMod p) (ModN (Additive v.valuationSubring.ValueGroupˣ) p) :=
    finite_modN_of_rank_lt_aleph0 (p := p) hr
  let b : Basis (Fin (frobeniusValueNumber p v.valuationSubring)) (ZMod p)
      (ModN (Additive v.valuationSubring.ValueGroupˣ) p) :=
    Module.finBasis (ZMod p) (ModN (Additive v.valuationSubring.ValueGroupˣ) p)
  have hb : ∀ i, ∃ x : K, x ≠ 0 ∧ valueClass v.valuationSubring p x = b i := fun i => by
    obtain ⟨g, hg⟩ := Submodule.mkQ_surjective _ (b i)
    obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective _
      ((Additive.toMul g : v.valuationSubring.ValueGroupˣ) : v.valuationSubring.ValueGroup)
    have hx0 : x ≠ 0 := fun h => (Additive.toMul g).ne_zero (by rw [← hx, h, map_zero])
    have hg' : Additive.ofMul (Units.mk0 (v.valuationSubring.valuation x)
        ((Valuation.ne_zero_iff _).2 hx0)) = g := by
      rw [← ofMul_toMul g]
      exact congrArg Additive.ofMul (Units.ext hx)
    refine ⟨x, hx0, ?_⟩
    rw [valueClass, dite_eq_right hx0, hg']
    exact hg
  choose τ hτ0 hτ using hb
  -- A finite `p`-basis of `κ_v`, since `pdeg κ_v ≤ s(v) + pdeg k`.
  obtain ⟨T, hT⟩ := isFFiniteField_iff_hasPBasis.1 (pDegree_lt_top_iff.1
    ((pDegree_le_trdeg_add hk hs).trans_lt
      (ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.mpr hk⟩)))
  refine ⟨τ, T, hτ0, ?_, ?_, hT⟩
  · simpa only [hτ] using b.linearIndependent
  · simpa only [hτ] using b.span_eq

end Existence

end Singularity
