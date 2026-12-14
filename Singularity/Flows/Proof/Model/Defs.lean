/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Polydisc.Reduction
import Singularity.Flows.Thick
import Singularity.Statements.FunctionField

/-!
# Virtual coordinates, state frames and power series models

This file is item F18 of the plan for Statement F (issue #1434). It sets up the objects on which the descent of the proof of Statement F runs. The function field `K` over `k`, with its rank one valuation `v`, is embedded isometrically by a `k`-algebra map `η : K → P` into a large valued field `P` (`Singularity.IsLargeValuedField`). A power series model at level `j` expands the elements of a subfield `M` of `K` as power series in `n = trdeg_k K` variables over `P`. The first `j` variables are the base variables, and the others are the fibre variables. The proof starts at level `n`, where every variable is a base variable, and lowers the level.

* Series in a set of variables. A power series lies in `Singularity.Polydisc.varsIn S` when every monomial with a nonzero coefficient involves only variables of `S`. These series form a subalgebra. The restriction `Singularity.Polydisc.restrictVars q f` keeps the monomials in the variables that satisfy `q`, which sets the other variables to `0`.
* Virtual coordinates. A `k`-algebra map `Φ : F → P[[X]]` is a system of virtual coordinates over `η : F → P` (`Singularity.Model.IsVirtualCoordinates`) when the constant term of `Φ(h)` is `η(h)`, every coefficient of `Φ(h)` has absolute value at most `|η(h)|`, and every variable `X_m` is approximately a combination `∑_s a_s Φ(h_s)` with `|a_s| |η(h_s)|` at most any given `c > 1`. The approximation is exact on the monomials whose exponents are less than a given power `p^N`.
* State frames. `Singularity.Model.StateFrame k p v t s` collects the data fixed along the descent. It holds when the following are true.
  * The field: `K` is a function field over `k`, and `v` is nontrivial and trivial on `k`.
  * Thickness: `v` has bounded derivations over `k`.
  * Separability: the family `t` is a separating transcendence basis of `K` over `k`.
  * Grading: the first `s` members of `t` are a graded `p`-basis of `(K, v)` (`Singularity.Model.IsGradedPBasis`).
  * Level: `s ≤ n`.
* Power series models. `Singularity.Model.PowerSeriesModel p w η t j` is a subfield `M` of `K` that contains every `p^a`-th power and the base members `t_m`, `m < j`, with virtual coordinates `Φ : M → P[[X_0, ..., X_{n-1}]]` over `η`, such that `Φ(t_m)` involves only base variables for `m < j`. Fibre coordinates for the model (`Singularity.Model.PowerSeriesModel.HasFibreCoordinates`) are series `Y_l`, one for each fibre variable. Each `Y_l` is a combination of the `Φ(h)` and has coefficients of absolute value at most `1` in all variables. Let `y_l` be the restriction of `Y_l` to the fibre variables. The coefficients of a polynomial `G` are bounded by the coefficients of `G(y)`.

## Main definitions

* `Singularity.Polydisc.varsIn S`: the series in the variables of `S`, as a subalgebra.
* `Singularity.Polydisc.restrictVars q f`: the restriction of `f` to the variables satisfying `q`.
* `Singularity.Model.IsVirtualCoordinates p w η Φ`: virtual coordinates.
* `Singularity.Model.IsGradedPBasis p v t s` and `Singularity.Model.StateFrame k p v t s`: graded `p`-bases and state frames.
* `Singularity.Model.PowerSeriesModel p w η t j`, `Singularity.Model.PowerSeriesModel.HasFibreCoordinates` and `Singularity.Model.ExistsPowerSeriesModel k p v t j`: power series models at level `j`.

## Main results

* `Singularity.Polydisc.X_mem_varsIn`, `Singularity.Polydisc.restrictVars_X` and `Singularity.Polydisc.restrictVars_C`: the variables and constants.
* `Singularity.Model.IsVirtualCoordinates.gaussNorm_eq`: the sup norm of `Φ(h)` on the unit polydisc is `|η(h)|`.
* `Singularity.Model.IsVirtualCoordinates.map`: virtual coordinates pass along an isometric embedding of `P`.
* `Singularity.Model.IsGradedPBasis.valuation_sum_eq_sup`: the value of a combination of the monomials of a graded `p`-basis is the largest value of its terms.
* `Singularity.Model.StateFrame.natCast_eq_trdeg`: the length `n` of the frame is `trdeg_k K`.
* `Singularity.Model.PowerSeriesModel.restrictVars_Φ_base`: on the fibre over the base point, `Φ(t_m)` is the constant `η(t_m)` for `m < j`.
* `Singularity.Model.PowerSeriesModel.map`: a power series model passes along an isometric embedding of `P`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Vars

variable {σ R : Type*} [CommSemiring R]

/-- The power series in the variables of `S`: every monomial with a nonzero coefficient is a
product of variables of `S`. They form a subalgebra. -/
def varsIn (S : Set σ) : Subalgebra R (MvPowerSeries σ R) where
  carrier := {f | ∀ u : σ →₀ ℕ, coeff u f ≠ 0 → ∀ i, u i ≠ 0 → i ∈ S}
  mul_mem' {f g} hf hg u hu i hi := by
    classical
    rw [coeff_mul] at hu
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [Finset.mem_antidiagonal] at hx
    rw [← hx, Finsupp.add_apply] at hi
    by_cases h1 : x.1 i = 0
    · exact hg x.2 (right_ne_zero_of_mul hne) i (by omega)
    · exact hf x.1 (left_ne_zero_of_mul hne) i h1
  add_mem' {f g} hf hg u hu i hi := by
    rw [map_add] at hu
    by_cases h : coeff u f = 0
    · rw [h, zero_add] at hu
      exact hg u hu i hi
    · exact hf u h i hi
  algebraMap_mem' c u hu i hi := by
    classical
    rw [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one] at hu
    split_ifs at hu with h
    · simp [h] at hi
    · simp at hu

theorem mem_varsIn {S : Set σ} {f : MvPowerSeries σ R} :
    f ∈ varsIn S ↔ ∀ u : σ →₀ ℕ, coeff u f ≠ 0 → ∀ i, u i ≠ 0 → i ∈ S :=
  Iff.rfl

/-- A series in the variables of `S` has coefficient `0` at a monomial with a variable outside
`S`. -/
theorem coeff_eq_zero_of_mem_varsIn {S : Set σ} {f : MvPowerSeries σ R} (hf : f ∈ varsIn S)
    {u : σ →₀ ℕ} {i : σ} (hi : u i ≠ 0) (hiS : i ∉ S) : coeff u f = 0 :=
  by_contra fun h => hiS (hf u h i hi)

theorem varsIn_mono {S T : Set σ} (h : S ⊆ T) : varsIn (R := R) S ≤ varsIn T :=
  fun _ hf u hu i hi => h (hf u hu i hi)

theorem varsIn_univ : varsIn (R := R) (Set.univ : Set σ) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ _ _ => Set.mem_univ _

/-- The constants are series in any set of variables. -/
theorem C_mem_varsIn (S : Set σ) (c : R) : (C c : MvPowerSeries σ R) ∈ varsIn S := by
  classical
  intro u hu i hi
  rw [coeff_C] at hu
  split_ifs at hu with h
  · simp [h] at hi
  · exact absurd rfl hu

/-- The variable `X_i` is a series in the variables of `S` when `i ∈ S`. -/
theorem X_mem_varsIn {S : Set σ} {i : σ} (hi : i ∈ S) : (X i : MvPowerSeries σ R) ∈ varsIn S := by
  classical
  intro u hu l hl
  rw [coeff_X] at hu
  split_ifs at hu with h
  · subst h
    rw [Finsupp.single_apply] at hl
    split_ifs at hl with hil
    · exact hil ▸ hi
    · exact absurd rfl hl
  · exact absurd rfl hu

/-- The coefficientwise image of a series in the variables of `S` is a series in the variables of
`S`. -/
theorem map_mem_varsIn {S' : Type*} [CommSemiring S'] (φ : R →+* S') {S : Set σ}
    {f : MvPowerSeries σ R} (hf : f ∈ varsIn S) : map φ f ∈ varsIn S := by
  intro u hu i hi
  rw [coeff_map] at hu
  exact hf u (fun h => hu (by rw [h, map_zero])) i hi

/-- The restriction of the series `f` to the variables that satisfy `q`: the other variables are
set to `0`, so the coefficient of a monomial in the variables of `q` is its coefficient in `f`. -/
def restrictVars (q : σ → Prop) (f : MvPowerSeries σ R) : MvPowerSeries (Subtype q) R :=
  fun u => coeff (Finsupp.mapDomain Subtype.val u) f

theorem coeff_restrictVars (q : σ → Prop) (f : MvPowerSeries σ R) (u : Subtype q →₀ ℕ) :
    coeff u (restrictVars q f) = coeff (Finsupp.mapDomain Subtype.val u) f :=
  rfl

/-- The restriction to the variables satisfying `q`, as a linear map. -/
def restrictVarsₗ (q : σ → Prop) : MvPowerSeries σ R →ₗ[R] MvPowerSeries (Subtype q) R where
  toFun := restrictVars q
  map_add' f g := by
    ext u
    simp [coeff_restrictVars]
  map_smul' c f := by
    ext u
    simp [coeff_restrictVars]

@[simp]
theorem restrictVarsₗ_apply (q : σ → Prop) (f : MvPowerSeries σ R) :
    restrictVarsₗ q f = restrictVars q f :=
  rfl

/-- The restriction keeps the constants. -/
theorem restrictVars_C (q : σ → Prop) (c : R) :
    restrictVars q (C c : MvPowerSeries σ R) = C c := by
  classical
  ext u
  have e : Finsupp.mapDomain Subtype.val u = 0 ↔ u = 0 :=
    ⟨fun h => Finsupp.mapDomain_injective Subtype.val_injective (by rw [h, Finsupp.mapDomain_zero]),
      fun h => by rw [h, Finsupp.mapDomain_zero]⟩
  rw [coeff_restrictVars, coeff_C, coeff_C]
  simp only [e]

/-- The restriction keeps the variables that satisfy `q`. -/
theorem restrictVars_X {q : σ → Prop} {i : σ} (hi : q i) :
    restrictVars q (X i : MvPowerSeries σ R) = X ⟨i, hi⟩ := by
  classical
  ext u
  have e : (Finsupp.single i 1 : σ →₀ ℕ) =
      Finsupp.mapDomain Subtype.val (Finsupp.single (⟨i, hi⟩ : Subtype q) 1) := by
    rw [Finsupp.mapDomain_single]
  rw [coeff_restrictVars, coeff_X, coeff_X, e]
  simp only [(Finsupp.mapDomain_injective Subtype.val_injective).eq_iff]

/-- The restriction sends the variables that fail `q` to `0`. -/
theorem restrictVars_X_of_not {q : σ → Prop} {i : σ} (hi : ¬ q i) :
    restrictVars q (X i : MvPowerSeries σ R) = 0 := by
  classical
  ext u
  rw [coeff_restrictVars, coeff_X, map_zero]
  split_ifs with h
  · have h1 := congrArg (fun x : σ →₀ ℕ => x i) h
    simp only [Finsupp.single_eq_same] at h1
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨x, rfl⟩; exact hi x.2)] at h1
    exact absurd h1 zero_ne_one
  · rfl

/-- The restriction of a series in the variables of `S` to variables outside `S` is its constant
term. -/
theorem restrictVars_eq_C_of_mem_varsIn {q : σ → Prop} {S : Set σ} (hqS : ∀ i, q i → i ∉ S)
    {f : MvPowerSeries σ R} (hf : f ∈ varsIn S) : restrictVars q f = C (constantCoeff f) := by
  classical
  ext u
  rw [coeff_restrictVars, coeff_C]
  by_cases h : u = 0
  · simp only [h, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply, ite_true]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
    refine coeff_eq_zero_of_mem_varsIn hf (i := i.1) ?_ (hqS i.1 i.2)
    rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

end Vars

end Polydisc

namespace Model

open Polydisc

/-- The base variables at level `j`: the indices `m < j` among `0, ..., n - 1`. -/
abbrev BaseIndex (n j : ℕ) : Type := {m : Fin n // (m : ℕ) < j}

/-- The fibre variables at level `j`: the indices `m ≥ j` among `0, ..., n - 1`. -/
abbrev FibreIndex (n j : ℕ) : Type := {m : Fin n // j ≤ (m : ℕ)}

section Virtual

variable {k F P : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] (p : ℕ)
  (w : Valuation P ℝ≥0) {σ : Type*}

/-- The `k`-algebra map `Φ : F → P[[X]]` is a system of virtual coordinates over `η : F → P` for
the absolute value `w` of `P`.

* The constant term of `Φ(h)` is `η(h)`.
* Every coefficient of `Φ(h)` has absolute value at most `|η(h)|`.
* Every variable `X_m` is approximately a combination of the `Φ(h)`: for each `N` and each
  `c > 1` there are finitely many `h_s ∈ F` and `a_s ∈ P` with `|a_s| |η(h_s)| ≤ c`, such that
  `∑_s a_s Φ(h_s)` and `X_m` have the same coefficient at every monomial whose exponents are less
  than `p^N`. -/
structure IsVirtualCoordinates (η : F →ₐ[k] P) (Φ : F →ₐ[k] MvPowerSeries σ P) : Prop where
  constantCoeff_eq : ∀ h, constantCoeff (Φ h) = η h
  valuation_coeff_le : ∀ h u, w (coeff u (Φ h)) ≤ w (η h)
  exists_sum : ∀ (N : ℕ) (m : σ) (c : ℝ≥0), 1 < c → ∃ (r : ℕ) (h : Fin r → F) (a : Fin r → P),
    (∀ s, w (a s) * w (η (h s)) ≤ c) ∧ ∀ u : σ →₀ ℕ, (∀ i, u i < p ^ N) →
      coeff u (∑ s, a s • Φ (h s)) = coeff u (X m : MvPowerSeries σ P)

variable {p w}

namespace IsVirtualCoordinates

variable {η : F →ₐ[k] P} {Φ : F →ₐ[k] MvPowerSeries σ P}

/-- The map `η` is the constant term of the virtual coordinates. -/
theorem eq_constantCoeff (hΦ : IsVirtualCoordinates p w η Φ) (h : F) :
    η h = constantCoeff (Φ h) :=
  (hΦ.constantCoeff_eq h).symm

/-- The series `Φ(h)` is bounded on the closed unit polydisc. -/
theorem isGaussBounded (hΦ : IsVirtualCoordinates p w η Φ) (h : F) :
    IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 (Φ h) :=
  ⟨w (η h), fun u => by
    rw [gaussTerm_one]
    exact_mod_cast hΦ.valuation_coeff_le h u⟩

/-- The sup norm of `Φ(h)` on the closed unit polydisc is `|η(h)|`: the constant term has this
absolute value, and it bounds every coefficient. -/
theorem gaussNorm_eq (hΦ : IsVirtualCoordinates p w η Φ) (h : F) :
    gaussNorm (seminormOfValuation w (RingHom.id P)) 1 (Φ h) = w (η h) := by
  refine le_antisymm (gaussNorm_le_of_forall_le (by positivity) fun u => ?_) ?_
  · rw [gaussTerm_one]
    exact_mod_cast hΦ.valuation_coeff_le h u
  · have := (hΦ.isGaussBounded h).gaussTerm_le 0
    rwa [gaussTerm_one, coeff_zero_eq_constantCoeff_apply, hΦ.constantCoeff_eq] at this

/-- Virtual coordinates pass along an isometric embedding `φ : P → Q`: the coefficientwise image
of `Φ` is a system of virtual coordinates over `φ ∘ η`. -/
theorem map {Q : Type*} [Field Q] [Algebra k Q] {w' : Valuation Q ℝ≥0}
    (hΦ : IsVirtualCoordinates p w η Φ) (φ : P →ₐ[k] Q) (hφ : ∀ x, w' (φ x) = w x) :
    IsVirtualCoordinates p w' (φ.comp η) ((mapAlgHom φ).comp Φ) where
  constantCoeff_eq h := by
    rw [AlgHom.comp_apply, mapAlgHom_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, hΦ.constantCoeff_eq, AlgHom.comp_apply]
    rfl
  valuation_coeff_le h u := by
    rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, AlgHom.comp_apply]
    change w' (φ _) ≤ w' (φ _)
    rw [hφ, hφ]
    exact hΦ.valuation_coeff_le h u
  exists_sum N m c hc := by
    obtain ⟨r, h, a, ha, hsum⟩ := hΦ.exists_sum N m c hc
    refine ⟨r, h, fun s => φ (a s), fun s => ?_, fun u hu => ?_⟩
    · rw [AlgHom.comp_apply, hφ, hφ]
      exact ha s
    · have e : ∑ s, φ (a s) • ((mapAlgHom φ).comp Φ) (h s) =
          MvPowerSeries.map (φ : P →+* Q) (∑ s, a s • Φ (h s)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, AlgHom.comp_apply, mapAlgHom_apply]
        rfl
      rw [e, coeff_map, hsum u hu, ← map_X (φ : P →+* Q) m, coeff_map]

end IsVirtualCoordinates

end Virtual

section State

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (p : ℕ)
  (v : Valuation K ℝ≥0)

/-- The first `s` members `t_m`, `m < s`, of the family `t` form a graded `p`-basis of `(K, v)`.

* Every `t_m` with `m < s` is nonzero.
* The monomials are orthogonal: for coefficients `a_I`, `I ∈ {0, ..., p - 1}^s`, every term
  `t^J a_J^p` has value at most the value of `∑_I t^I a_I^p`.
* They approximate every element: for each `g ≠ 0` there is a combination `∑_I t^I a_I^p` with
  `|g - ∑_I t^I a_I^p| < |g|`. -/
def IsGradedPBasis {n : ℕ} (t : Fin n → K) (s : ℕ) : Prop :=
  (∀ m : BaseIndex n s, t m ≠ 0) ∧
  (∀ (a : (BaseIndex n s → Fin p) → K) (J : BaseIndex n s → Fin p),
    v ((∏ m : BaseIndex n s, t m.1 ^ (J m : ℕ)) * a J ^ p) ≤ v (∑ I, (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p)) ∧
  ∀ g : K, g ≠ 0 → ∃ a : (BaseIndex n s → Fin p) → K,
    v (g - ∑ I, (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p) < v g

/-- The state frame of the descent: the data that stay fixed while the level goes down.

* The field: `K` is a function field over `k`, and the valuation `v` is nontrivial and trivial
  on `k`.
* Thickness: `v` has bounded derivations over `k`.
* Separability: `t_0, ..., t_{n-1}` is a separating transcendence basis of `K` over `k`.
* Grading: `t_0, ..., t_{s-1}` is a graded `p`-basis of `(K, v)`.
* Level: `s ≤ n`. -/
structure StateFrame {n : ℕ} (t : Fin n → K) (s : ℕ) : Prop where
  isFunctionField : IsFunctionField k K
  isNontrivial : v.IsNontrivial
  valuation_algebraMap : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1
  isThick : IsThick k v
  isTranscendenceBasis : IsTranscendenceBasis k t
  isSeparable : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K
  isGradedPBasis : IsGradedPBasis p v t s
  le : s ≤ n

variable {k p v}

namespace IsGradedPBasis

variable {n s : ℕ} {t : Fin n → K}

theorem ne_zero (h : IsGradedPBasis p v t s) (m : BaseIndex n s) : t m ≠ 0 :=
  h.1 m

theorem valuation_le (h : IsGradedPBasis p v t s) (a : (BaseIndex n s → Fin p) → K)
    (J : BaseIndex n s → Fin p) :
    v ((∏ m : BaseIndex n s, t m.1 ^ (J m : ℕ)) * a J ^ p) ≤ v (∑ I, (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p) :=
  h.2.1 a J

theorem exists_valuation_sub_lt (h : IsGradedPBasis p v t s) {g : K} (hg : g ≠ 0) :
    ∃ a : (BaseIndex n s → Fin p) → K, v (g - ∑ I, (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p) < v g :=
  h.2.2 g hg

/-- The value of a combination of the monomials of a graded `p`-basis is the largest value of its
terms. -/
theorem valuation_sum_eq_sup (h : IsGradedPBasis p v t s) (a : (BaseIndex n s → Fin p) → K) :
    v (∑ I, (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p) =
      Finset.univ.sup fun I => v ((∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p) :=
  le_antisymm (v.map_sum_le fun _ hI =>
    Finset.le_sup (f := fun I => v ((∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) * a I ^ p)) hI)
    (Finset.sup_le fun J _ => h.valuation_le a J)

end IsGradedPBasis

namespace StateFrame

variable {n s : ℕ} {t : Fin n → K}

/-- The members of the frame are distinct. -/
theorem injective (h : StateFrame k p v t s) : Function.Injective t :=
  h.isTranscendenceBasis.1.injective

/-- The length `n` of the frame is the transcendence degree of `K` over `k`. -/
theorem natCast_eq_trdeg (h : StateFrame k p v t s) : (n : Cardinal) = Algebra.trdeg k K := by
  have := IsTranscendenceBasis.lift_cardinalMk_eq_trdeg h.isTranscendenceBasis
  simpa using this

/-- The elements of `k` have value at most `1`. -/
theorem valuation_algebraMap_le_one (h : StateFrame k p v t s) (c : k) :
    v (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (h.valuation_algebraMap c hc).le

end StateFrame

end State

section Model

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] (p : ℕ)
  (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ)

/-- A power series model at level `j` of the family `t : Fin n → K`, over the embedding
`η : K → P`.

* `M` is a subfield of `K` over `k` that contains `g^(p^a)` for every `g ∈ K`, and the base
  members `t_m`, `m < j`.
* `Φ : M → P[[X_0, ..., X_{n-1}]]` is a system of virtual coordinates over `η` restricted to `M`.
* For `m < j` the series `Φ(t_m)` involves only the base variables `X_0, ..., X_{j-1}`. -/
structure PowerSeriesModel where
  /-- The subfield of `K` expanded by the model. -/
  M : IntermediateField k K
  /-- The exponent: `M` contains the `p^a`-th powers. -/
  a : ℕ
  pow_mem : ∀ g : K, g ^ p ^ a ∈ M
  base_mem : ∀ m : BaseIndex n j, t m ∈ M
  /-- The virtual coordinates of the model. -/
  Φ : M →ₐ[k] MvPowerSeries (Fin n) P
  isVirtualCoordinates : IsVirtualCoordinates p w (η.comp M.val) Φ
  base : ∀ m : BaseIndex n j, Φ ⟨t m, base_mem m⟩ ∈ varsIn {m' : Fin n | (m' : ℕ) < j}

namespace PowerSeriesModel

variable {p w η t j}

/-- Fibre coordinates for the model: series `Y_l`, one for each fibre variable `X_l`, `l ≥ j`, with
the following properties.

* Each `Y_l` is a combination over `P` of the series `Φ(h)`, `h ∈ M`, in all `n` variables.
* The coefficients of each `Y_l` have absolute value at most `1`, in all variables, not only in
  the fibre variables. So `Y_l` stays integral after a translation by a point of the closed unit
  polydisc, and fibre coordinates pass to the Taylor model of the level at its generic point.
* Let `y_l` be the restriction of `Y_l` to the fibre variables, which sets the base variables to
  `0`. The coefficients of every polynomial `G` over `P` in the fibre variables are bounded by the
  coefficients of `G(y)`: each coefficient of `G` has absolute value at most that of some
  coefficient of `G(y)`.

The restrictions `y_l` are combinations over `P` of the restrictions of the `Φ(h)`
(`Singularity.Model.PowerSeriesModel.HasFibreCoordinates.exists_restrict`). -/
def HasFibreCoordinates (S : PowerSeriesModel p w η t j) : Prop :=
  ∃ Y : FibreIndex n j → MvPowerSeries (Fin n) P,
    (∀ l, Y l ∈ Submodule.span P (Set.range S.Φ) ∧ ∀ u, w (coeff u (Y l)) ≤ 1) ∧
    ∀ (G : MvPolynomial (FibreIndex n j) P) (u : FibreIndex n j →₀ ℕ),
      ∃ u', w (G.coeff u) ≤ w (coeff u' (MvPolynomial.aeval
        (fun l => restrictVars (fun m : Fin n => j ≤ (m : ℕ)) (Y l)) G))

/-- Fibre coordinates restricted to the fibre: series `y_l` in the fibre variables, each a
combination over `P` of the restrictions of the `Φ(h)` to the fibre variables, with coefficients
of absolute value at most `1`, such that the coefficients of every polynomial `G` over `P` are
bounded by the coefficients of `G(y)`. -/
theorem HasFibreCoordinates.exists_restrict {S : PowerSeriesModel p w η t j}
    (hS : S.HasFibreCoordinates) :
    ∃ y : FibreIndex n j → MvPowerSeries (FibreIndex n j) P,
      (∀ l, y l ∈ Submodule.span P
          (Set.range fun h : S.M => restrictVars (fun m : Fin n => j ≤ (m : ℕ)) (S.Φ h)) ∧
        ∀ u, w (coeff u (y l)) ≤ 1) ∧
      ∀ (G : MvPolynomial (FibreIndex n j) P) (u : FibreIndex n j →₀ ℕ),
        ∃ u', w (G.coeff u) ≤ w (coeff u' (MvPolynomial.aeval y G)) := by
  obtain ⟨Y, hY, hG⟩ := hS
  refine ⟨fun l => restrictVars (fun m : Fin n => j ≤ (m : ℕ)) (Y l), fun l => ⟨?_, fun u => ?_⟩,
    hG⟩
  · have hmem := Submodule.mem_map_of_mem (f := restrictVarsₗ (fun m : Fin n => j ≤ (m : ℕ)))
      (hY l).1
    rw [Submodule.map_span, ← Set.range_comp] at hmem
    exact hmem
  · rw [coeff_restrictVars]
    exact (hY l).2 _

variable (S : PowerSeriesModel p w η t j)

theorem constantCoeff_Φ (h : S.M) : constantCoeff (S.Φ h) = η h :=
  S.isVirtualCoordinates.constantCoeff_eq h

theorem valuation_coeff_Φ_le (h : S.M) (u : Fin n →₀ ℕ) : w (coeff u (S.Φ h)) ≤ w (η h) :=
  S.isVirtualCoordinates.valuation_coeff_le h u

/-- The sup norm of `Φ(h)` on the closed unit polydisc is `|η(h)|`. -/
theorem gaussNorm_Φ (h : S.M) :
    gaussNorm (seminormOfValuation w (RingHom.id P)) 1 (S.Φ h) = w (η h) :=
  S.isVirtualCoordinates.gaussNorm_eq h

/-- The subfield `M` contains the `p^b`-th powers for every `b ≥ a`. -/
theorem pow_mem_of_le {b : ℕ} (hb : S.a ≤ b) (g : K) : g ^ p ^ b ∈ S.M := by
  have := S.pow_mem (g ^ p ^ (b - S.a))
  rwa [← pow_mul, ← pow_add, Nat.sub_add_cancel hb] at this

/-- For `m < j`, the series `Φ(t_m)` has coefficient `0` at every monomial with a fibre
variable. -/
theorem coeff_Φ_base_eq_zero (m : BaseIndex n j) {u : Fin n →₀ ℕ} {i : Fin n} (hi : u i ≠ 0)
    (hij : j ≤ (i : ℕ)) : coeff u (S.Φ ⟨t m, S.base_mem m⟩) = 0 :=
  coeff_eq_zero_of_mem_varsIn (S.base m) hi (by simpa using hij)

/-- On the fibre over the base point, `Φ(t_m)` is the constant `η(t_m)` for `m < j`: setting the
base variables to `0` leaves only the constant term. -/
theorem restrictVars_Φ_base (m : BaseIndex n j) :
    restrictVars (fun i : Fin n => j ≤ (i : ℕ)) (S.Φ ⟨t m, S.base_mem m⟩) = C (η (t m)) := by
  rw [restrictVars_eq_C_of_mem_varsIn (fun i hi => by simpa using hi) (S.base m),
    S.constantCoeff_Φ]

/-- A power series model passes along an isometric embedding `φ : P → Q`. -/
def map {Q : Type*} [Field Q] [Algebra k Q] {w' : Valuation Q ℝ≥0} (φ : P →ₐ[k] Q)
    (hφ : ∀ x, w' (φ x) = w x) : PowerSeriesModel p w' (φ.comp η) t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := (mapAlgHom φ).comp S.Φ
  isVirtualCoordinates := S.isVirtualCoordinates.map φ hφ
  base m := map_mem_varsIn (φ : P →+* Q) (S.base m)

end PowerSeriesModel

end Model

/-- A power series model at level `j` exists for the family `t` of `(K, v)`: there are a large
valued field `(P, w)` over `k` in the universe of `K`, an isometric `k`-embedding `η : K → P`,
and a power series model at level `j` over `η` with fibre coordinates. -/
def ExistsPowerSeriesModel (k : Type u) [Field k] (p : ℕ) {K : Type u} [Field K] [Algebra k K]
    (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K) (j : ℕ) : Prop :=
  ∃ (P : Type u) (_ : Field P) (_ : Algebra k P) (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
    IsLargeValuedField k w ∧ (∀ g, w (η g) = v g) ∧
      ∃ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates

end Model

end Singularity
