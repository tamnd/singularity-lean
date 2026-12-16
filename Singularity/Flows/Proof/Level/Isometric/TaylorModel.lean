/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.SimpleRoot
import Singularity.Flows.Proof.Level.Isometric.TaylorSum
import Singularity.Flows.Proof.Level.Isometric.TaylorVirtual

/-!
# The model over the generic embedding

This file is parts 5 to 7 of step F26-2 of item F26 of the plan for Statement F (issue #1434), the
step `Singularity.Model.ExistsTaylorData`. The Taylor data of the input
`Singularity.Model.ExistsIsometricLevel` (paragraph *The inputs at one level.* of the subsection
"The descent on levels" of Section 19.3) contain a model `S'` over the generic embedding `η'`,
expanding the same subfield `M` as the model `S`, whose coefficient of `Φ'(h)` at `I` is `ξ` of
the divided derivative of order `I` of `Φ(h)`. Here `Φ'` is constructed as the Taylor map `tayj` of
the field `KKj` of the level after `η'`, and the approximation of the variables by combinations of
the `Φ'(h)` is `Singularity.Model.LevelTower.isVirtualCoordinates_of_coeff` (step F26-14).

## Main results

* `Singularity.eq_C_of_forall_exists_pow_eq`: in characteristic `p`, a power series with a
  `p^N`-th root for every `N` is constant.
* `Singularity.Model.LevelTower.tayj_eq_extendVars`: on the field `Kj` the Taylor map of `KKj` is
  the Taylor map `tayKj` of `Kj` in the `j` base variables.
* `Singularity.Model.LevelTower.ΦM`: the expansion `Φ'(h) = tayj(η'(h))` of `M`, a `k`-algebra
  map whose coefficient at `I` is `ξ(D^(I) Φ(h))`.
* `Singularity.Model.LevelTower.modelM`: the model `S'` over `η'` with virtual coordinates `Φ'`.
* `Singularity.Model.LevelTower.tayKj_eq_subst_W'M`: on `K'` the Taylor map of `Kj` is `tay'`
  followed by the substitution of the quotient coordinates `W'_i = tayKj(u_i) - u_i`.
* `Singularity.Model.LevelTower.baseMap_modelM`: the base map of `S'` factors through `W'` by the
  bounded series `β'_m = tay'(η'(t_m))`.
* `Singularity.Model.LevelTower.baseKK_eq_subst`: the base series are the images of `W'` under the
  substitution of the coordinate change `c`.
* `Singularity.Model.LevelTower.taylorData`: the Taylor data of a level tower.
* `Singularity.Model.existsTaylorData`: the step `Singularity.Model.ExistsTaylorData`.

## Proof

The coefficients of `tayj(ξ(f))` are the values `ξ(D^(I) f)` (the Taylor formula at the generic
point), and `ξ(Φ(h)) = η'(h)`. The elements `i(c)` are `p^N`-th powers for every `N`, since `P` is
perfect, so `tayj(i(c)) = i(c)` and `Φ'` is a `k`-algebra map. The base variables give an
orthonormal `p`-basis `uj` of `Kj` with `uj_i = εj_i`, so by the uniqueness of Taylor maps `tayj` on
`Kj` is the Taylor map of `Kj` with the base variables put in. The base members `t_m`, `m < j`, lie
in the base field, so `η'(t_m)` lies in `K' ⊆ Kj`, and `Φ'(t_m)` involves only the base
variables.

The quotient coordinates of `S'` are `W'_i = tayKj(u_i) - u_i`. Both `tayKj` on `K'` and `tay'`
followed by the substitution of `W'` are Taylor maps of `K'` for the orthonormal `p`-basis `u`, so
they agree. Hence the base map `tayKj(η'(t_m))` of `S'` is `W'` substituted into
`β'_m = tay'(η'(t_m))`, which is bounded on the closed unit polydisc. Applying the coordinate
change `taylorKK = c ∘ tayj` to `tayKj(u_i) = W'_i + u_i` gives the base series as the images of
`W'` under `c`.

The Taylor data collect these with the Taylor maps of `KK`, `KKj` and `K'`, the expansion `Φ` of
`K` and the coordinate changes of part 4. The exponent `p` is prime, being the characteristic of
`K` and the exponential characteristic of the big extension, and `P` is algebraically closed of
characteristic `p`, hence perfect.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

section Constant

variable {σ R : Type*} [Fintype σ] [CommRing R] {p : ℕ} [hp : Fact p.Prime] [ExpChar R p]

variable (p) in
/-- **Series with all `p^N`-th roots are constant.** In characteristic `p`, a power series that is
a `p^N`-th power for every `N` is its constant term: at a monomial `u ≠ 0` take `N` with all
exponents of `u` less than `p^N`. -/
theorem eq_C_of_forall_exists_pow_eq {f : MvPowerSeries σ R}
    (hf : ∀ N, ∃ g : MvPowerSeries σ R, g ^ p ^ N = f) : f = C (constantCoeff f) := by
  classical
  ext u
  rw [coeff_C]
  split_ifs with hu
  · rw [hu, coeff_zero_eq_constantCoeff_apply]
  · obtain ⟨g, rfl⟩ := hf (∑ i, u i)
    exact coeff_pow_pow_of_lt g _ (fun i =>
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt
        (Nat.lt_pow_self hp.out.one_lt)) hu

end Constant

namespace Model

open Polydisc Hull PowerSeriesModel

section Vars

variable {R : Type*} [Field R] {n j : ℕ} (hj : j ≤ n)

/-- A series in the `j` base variables, as a series in all `n` variables, involves only the base
variables. -/
theorem extendVars_mem_varsIn (f : MvPowerSeries (Fin j) R) :
    extendVars hj f ∈ varsIn {m : Fin n | (m : ℕ) < j} := by
  intro u hu i hi
  by_contra hij
  rw [extendVars_eq_rename] at hu
  refine hu (coeff_rename_eq_zero _ _ ?_)
  rintro ⟨d, rfl⟩
  refine hi (Finsupp.mapDomain_of_notMem_range _ _ ?_)
  rintro ⟨m, rfl⟩
  exact hij m.2

end Vars

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] (L : LevelTower S hj W E)

/-- The elements `i(c)` lie in the field of the level. -/
theorem i_mem_KKj (c : P) : E.i c ∈ L.KKj :=
  L.K'_le_KKj (L.i_mem_K' c)

/-- The base variables are the first `j` members of the orthonormal `p`-basis of `KKj`. -/
theorem uj_eq_εj (i : Fin j) : (L.uj i : E.Q) = L.εj (Fin.castLE hj i) :=
  (L.uj_eq i ⟨X (Fin.castLE hj i), isUnitBounded_X _⟩ rfl).trans
    (L.εj_eq _ ⟨X (Fin.castLE hj i), isUnitBounded_X _⟩ rfl).symm

/-- The base members `η'(t_m)`, `m < j`, lie in the field of the base. -/
theorem η'_t_mem_K' (m : BaseIndex n j) : L.η' (t m) ∈ L.K' :=
  L.map_mem_K' _ (IntermediateField.subset_adjoin k _ (Set.mem_image_of_mem t m.2))

variable [hp : Fact p.Prime]

theorem charP_Kj : CharP L.Kj p :=
  (expChar_prime_iff (R := L.Kj) hp.out).mp inferInstance

/-- The Taylor map `Kj → E[[X]]` in the `j` base variables, for the orthonormal `p`-basis `uj` of
`Kj`. -/
def tayKj : L.Kj →+* MvPowerSeries (Fin j) E.Q :=
  haveI := L.charP_Kj
  (L.isOrthonormalPBasis_uj.1.1.isRingPBasis).taylorMap L.Kj.subtype

theorem constantCoeff_tayKj (x : L.Kj) : constantCoeff (L.tayKj x) = x :=
  haveI := L.charP_Kj
  (L.isOrthonormalPBasis_uj.1.1.isRingPBasis).constantCoeff_taylorMap L.Kj.subtype x

theorem tayKj_uj (i : Fin j) : L.tayKj (L.uj i) = C (L.uj i : E.Q) + X i :=
  haveI := L.charP_Kj
  (L.isOrthonormalPBasis_uj.1.1.isRingPBasis).taylorMap_coord L.Kj.subtype i

theorem valuation_coeff_tayKj_le (x : L.Kj) (u : Fin j →₀ ℕ) :
    E.val (coeff u (L.tayKj x)) ≤ E.val x :=
  haveI := L.charP_Kj
  (L.isOrthonormalPBasis_uj.1.1.isRingPBasis).valuation_coeff_taylorMap_le L.Kj.subtype
    L.isOrthonormalPBasis_uj x u

/-- **The Taylor map of `KKj` on `Kj`.** On `Kj` the Taylor map of `KKj` is the Taylor map of `Kj`
in the base variables. -/
theorem tayj_eq_extendVars (x : L.Kj) :
    L.tayj (Subfield.inclusion L.Kj_le_KKj x) = extendVars hj (L.tayKj x) := by
  have := L.charP_Kj
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  exact (L.isOrthonormalPBasis_uj.1.1.isRingPBasis).eq_subst_taylorMap L.Kj.subtype
    (θ := L.tayj.comp (Subfield.inclusion L.Kj_le_KKj))
    (c := fun i => (X (Fin.castLE hj i) : MvPowerSeries (Fin n) E.Q))
    (fun i => constantCoeff_X _) (fun g => L.constantCoeff_tayj _) (fun i => by
      have h : Subfield.inclusion L.Kj_le_KKj (L.uj i) = L.εj (Fin.castLE hj i) :=
        Subtype.ext (L.uj_eq_εj i)
      rw [RingHom.comp_apply, h, L.tayj_εj]
      change C (L.εj (Fin.castLE hj i) : E.Q) + _ = C ((L.uj i : L.Kj) : E.Q) + _
      rw [L.uj_eq_εj]) x

variable [CharP P p] [PerfectRing P p]

/-- The Taylor map of `KKj` is constant on `i(P)`, whose elements are `p^N`-th powers for all
`N`. -/
theorem tayj_i (c : P) : L.tayj ⟨E.i c, L.i_mem_KKj c⟩ = C (E.i c) := by
  have h := eq_C_of_forall_exists_pow_eq p (f := L.tayj ⟨E.i c, L.i_mem_KKj c⟩) fun N =>
    ⟨L.tayj ⟨E.i ((iterateFrobeniusEquiv P p N).symm c), L.i_mem_KKj _⟩, by
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, ← map_pow, ← iterateFrobeniusEquiv_def,
        RingEquiv.apply_symm_apply]⟩
  rw [h, L.constantCoeff_tayj]

/-- **The expansion of `M` at the generic point.** The `k`-algebra map `Φ'(h) = tayj(η'(h))` on the
subfield `M` of the model. -/
def ΦM : S.M →ₐ[k] MvPowerSeries (Fin n) E.Q where
  toRingHom := L.tayj.comp (((L.η' : K →+* E.Q).comp S.M.val.toRingHom).codRestrict L.KKj
    fun h => L.η'_mem_KKj h)
  commutes' r := by
    show L.tayj ⟨L.η' (algebraMap k S.M r), L.η'_mem_KKj _⟩ = _
    have h : (⟨L.η' (algebraMap k S.M r), L.η'_mem_KKj _⟩ : L.KKj) =
        ⟨E.i (algebraMap k P r), L.i_mem_KKj _⟩ := by
      apply Subtype.ext
      change L.η' (S.M.val (algebraMap k S.M r)) = E.i (algebraMap k P r)
      rw [S.M.val.commutes, L.η'.commutes, E.i.commutes]
    rw [h, L.tayj_i, MvPowerSeries.algebraMap_apply, E.i.commutes]

theorem ΦM_apply (h : S.M) : L.ΦM h = L.tayj ⟨L.η' h, L.η'_mem_KKj h⟩ :=
  rfl

/-- **The coefficients of `Φ'`.** The coefficient of `Φ'(h)` at `I` is `ξ` of the divided
derivative of order `I` of `Φ(h)`. -/
theorem coeff_ΦM (h : S.M) (I : Fin n →₀ ℕ)
    (f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}) (hf : f.1 = hasseDeriv I (S.Φ h)) :
    coeff I (L.ΦM h) = L.ξ f := by
  have hg : (⟨L.η' h, L.η'_mem_KKj h⟩ : L.KKj) =
      ⟨L.ξ ⟨S.Φ h, S.isVirtualCoordinates.isGaussBounded h⟩, L.ξ_mem_KKj _⟩ :=
    Subtype.ext (L.ξ_Φ h _ rfl).symm
  rw [ΦM_apply, hg]
  exact L.coeff_tayj_ξ _ f I hf

/-- For `m < j` the series `Φ'(t_m)` involves only the base variables. -/
theorem ΦM_mem_varsIn (m : BaseIndex n j) :
    L.ΦM ⟨t m, S.base_mem m⟩ ∈ varsIn {m' : Fin n | (m' : ℕ) < j} := by
  show L.tayj (Subfield.inclusion L.Kj_le_KKj ⟨L.η' (t m), L.K'_le_Kj (L.η'_t_mem_K' m)⟩) ∈ _
  rw [tayj_eq_extendVars]
  exact extendVars_mem_varsIn hj _

/-- **The model over `η'`.** The series `Φ'` are virtual coordinates of `M` over `η'`, and they
form a model at level `j` expanding the same subfield `M` with the same exponent as `S`. -/
def modelM : PowerSeriesModel p E.val L.η' t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := L.ΦM
  isVirtualCoordinates := L.isVirtualCoordinates_of_coeff L.ΦM L.coeff_ΦM
  base := L.ΦM_mem_varsIn

/-- The model over `η'` expands the same subfield as `S`. -/
theorem modelM_M : L.modelM.M = S.M :=
  rfl

/-- The coefficient of the virtual coordinates of the model over `η'` at `I` is `ξ` of the divided
derivative of order `I` of the virtual coordinates of `S`. -/
theorem coeff_modelM_Φ (h : S.M) (h' : L.modelM.M) (I : Fin n →₀ ℕ)
    (f : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f}) (hh : (h' : K) = h)
    (hf : f.1 = hasseDeriv I (S.Φ h)) : coeff I (L.modelM.Φ h') = L.ξ f := by
  obtain rfl : h' = h := Subtype.ext hh
  exact L.coeff_ΦM _ I f hf

/-- The quotient coordinates `W'_i = tayKj(u_i) - u_i` of the model over `η'`: the expansion of
the quotient coordinates `W` at the generic point. -/
def W'M (i : Fin j) : MvPowerSeries (Fin j) E.Q :=
  L.tayKj (Subfield.inclusion L.K'_le_Kj (L.u i)) - C (L.u i : E.Q)

omit [CharP P p] [PerfectRing P p] in
theorem constantCoeff_W'M (i : Fin j) : constantCoeff (L.W'M i) = 0 := by
  rw [W'M, map_sub, constantCoeff_tayKj, constantCoeff_C]
  exact sub_self _

omit [CharP P p] [PerfectRing P p] in
/-- **The coordinate change from `tay'`.** On `K'` the Taylor map of `Kj` is the Taylor map of
`K'` followed by the substitution of `W'`. -/
theorem tayKj_eq_subst_W'M (x : L.K') :
    L.tayKj (Subfield.inclusion L.K'_le_Kj x) = subst L.W'M (L.tay' x) := by
  have := L.charP_K'
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  exact (L.isOrthonormalPBasis_u.1.1.isRingPBasis).eq_subst_taylorMap L.K'.subtype
    (θ := L.tayKj.comp (Subfield.inclusion L.K'_le_Kj)) L.constantCoeff_W'M
    (fun g => L.constantCoeff_tayKj _) (fun i => by
      rw [RingHom.comp_apply, W'M]
      change _ = C ((L.u i : L.K') : E.Q) + _
      ring) x

/-- The factorisation `β'_m = tay'(η'(t_m))` of the base map of the model over `η'`. -/
def β'M (m : Fin j) : MvPowerSeries (Fin j) E.Q :=
  L.tay' ⟨L.η' (t (Fin.castLE hj m)), L.η'_t_mem_K' ⟨Fin.castLE hj m, m.2⟩⟩

omit [CharP P p] [PerfectRing P p] in
/-- The series `β'_m` are bounded on the closed unit polydisc. -/
theorem isUnitBounded_β'M (m : Fin j) : IsUnitBounded E.val (L.β'M m) :=
  ⟨E.val (L.η' (t (Fin.castLE hj m))), fun J => by
    rw [gaussTerm_one]
    exact_mod_cast L.valuation_coeff_tay'_le _ J⟩

/-- The coefficients of `extendVars hj g` at the base exponents give back `g`. -/
theorem frameCoeff_extendVars_zero {R : Type*} [Field R] (g : MvPowerSeries (Fin j) R) :
    frameCoeff hj (extendVars hj g) 0 = g := by
  ext J
  change coeff (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val 0)
    (extendVars hj g) = _
  rw [Finsupp.mapDomain_zero, add_zero, coeff_extendVars]

/-- **The base map of the model over `η'`** factors through `W'` by the bounded series `β'`. -/
theorem baseMap_modelM (m : Fin j) :
    IsUnitBounded E.val (L.β'M m) ∧ L.modelM.baseMap hj m = subst L.W'M (L.β'M m) := by
  refine ⟨L.isUnitBounded_β'M m, ?_⟩
  change frameCoeff hj (L.tayj (Subfield.inclusion L.Kj_le_KKj (Subfield.inclusion L.K'_le_Kj
    ⟨L.η' (t (Fin.castLE hj m)), L.η'_t_mem_K' ⟨Fin.castLE hj m, m.2⟩⟩))) 0 = _
  rw [tayj_eq_extendVars, tayKj_eq_subst_W'M, frameCoeff_extendVars_zero]
  rfl

omit [CharP P p] [PerfectRing P p] in
/-- **The base series through `W'`.** The base series `taylorKK(u_i) - u_i` are the images of
`W'_i` under the substitution of the coordinate change `c`. -/
theorem baseKK_eq_subst (i : Fin j) : L.baseKK i = subst L.cKK (extendVars hj (L.W'M i)) := by
  have ha : HasSubst L.cKK := hasSubst_of_constantCoeff_zero L.constantCoeff_cKK
  have h1 : L.taylorKK ⟨L.u i, L.K'_le (L.u i).2⟩ = subst L.cKK
      (L.tayj (Subfield.inclusion L.Kj_le_KKj (Subfield.inclusion L.K'_le_Kj (L.u i)))) :=
    L.taylorKK_eq_subst_cKK (Subfield.inclusion L.Kj_le_KKj (Subfield.inclusion L.K'_le_Kj (L.u i)))
      (L.K'_le (L.u i).2)
  have h2 : L.tayKj (Subfield.inclusion L.K'_le_Kj (L.u i)) = L.W'M i + C (L.u i : E.Q) := by
    rw [W'M]
    ring
  rw [baseKK_eq, sub_eq_iff_eq_add, h1, tayj_eq_extendVars, h2, extendVars_eq_rename,
    extendVars_eq_rename, map_add, rename_C, subst_add ha, subst_C]

/-- **The Taylor data of a level tower**, from the Taylor maps of `KK`, `KKj` and `K'`, the
expansion `Φ` of `K` over `η'`, the model `S'` over `η'` and its quotient coordinates `W'`, `β'`. -/
def taylorData : L.TaylorData where
  ε := L.εKK
  isOrthonormalPBasis_ε := L.isOrthonormalPBasis_εKK
  taylor := L.taylorKK
  constantCoeff_taylor := L.constantCoeff_taylorKK
  taylor_ε := L.taylorKK_εKK
  valuation_coeff_taylor_le := L.valuation_coeff_taylorKK_le
  Φ := L.ΦKK
  constantCoeff_Φ := L.constantCoeff_ΦKK
  valuation_coeff_Φ_le := L.valuation_coeff_ΦKK_le
  taylor_map := L.taylorKK_η'
  base := L.baseKK
  base_eq := L.baseKK_eq
  S' := L.modelM
  M_eq := L.modelM_M
  coeff_Φ := L.coeff_modelM_Φ
  tayj := L.tayj
  constantCoeff_tayj := L.constantCoeff_tayj
  tayj_εj := L.tayj_εj
  valuation_coeff_tayj_le := L.valuation_coeff_tayj_le
  c := L.cKK
  valuation_coeff_c_le := L.valuation_coeff_cKK_le
  constantCoeff_c := L.constantCoeff_cKK
  taylor_eq := L.taylorKK_eq_subst_cKK
  W' := L.W'M
  β' := L.β'M
  baseMap_eq := L.baseMap_modelM
  base_eq_subst := L.baseKK_eq_subst
  tay' := L.tay'
  constantCoeff_tay' := L.constantCoeff_tay'
  tay'_u := L.tay'_u
  valuation_coeff_tay'_le := L.valuation_coeff_tay'_le
  taylor_eq_subst_base := L.taylorKK_eq_subst_baseKK
  β'_eq _ _ := rfl

end LevelTower

variable (k p) in
/-- **Taylor data** (step F26-2 of item F26). Every level tower has Taylor data. The exponent `p`
is prime, since it is the characteristic of `K` and the exponential characteristic of the big
extension, and the large field `P` is algebraically closed of characteristic `p`, hence perfect. -/
theorem existsTaylorData : ExistsTaylorData k p := by
  intro K _ _ _ v n t s j hj P _ _ w η κ S W β hS E _ L
  have hp : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one E.Q p).resolve_right (CharP.char_ne_one (R := K) p)⟩
  have : CharP P p := charP_of_injective_ringHom (f := η.toRingHom) η.toRingHom.injective p
  have : ExpChar P p := (expChar_prime_iff (R := P) hp.out).mpr inferInstance
  have := hS.isLarge.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  exact ⟨L.taylorData⟩

end Model

end Singularity
