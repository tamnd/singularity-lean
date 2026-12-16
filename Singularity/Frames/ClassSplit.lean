/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogBlowupChartSplit
import Singularity.Frames.ClassBlowup
import Singularity.Frames.Toric.ConeComplex

/-!
# The class zero split of the chart of `D'_{y'}`

This file proves part 3 of (DS.3c) of the plan for P2 (`LinkFrame.CubeSliceGluing`, item PC.5c.2
of issue #1432): the ring-level class zero split. Let `Ch` be a homogeneous chart of `D_y` for `π`
with monoid `P` and free parameters `z_1, …, z_c`, and let `D'_{y'}` be the localization at `𝔮`
of a chart `B_j` of the log blowup of the boundary chart `Ch.boundary` (monoid `P × ℕ^c`), as in
(DS.3b). Its chart `C₁ = Ch.boundary.blowupChart` has monoid `Q'`.

The claim is that `D'_{y'}` has a log chart for `π D'_{y'}` (any ideal with the same radical),
with homogeneous monomials, whose monomial ideal together with homogeneous fractions `z'_k` of
weight in `H_{y'}` is the monomial ideal of `C₁`. Dropping the `z'_k` from the boundary is what
the chart for `π` needs, and their weights are what (W0) needs.

## The proof

* `σ = (P × ℕ^c)^∨` is a toric cone with free coordinates `F` the last `c`
  (`Toric.isFreeFactor_monoidDual_prodOrthant`). The boundary monomial `a = (a₀, 0)` of `π` is
  interior off `F` (`Toric.eq_zero_of_dotProduct_eq_zero`). So `LogBlowup.exists_chartAtMonoid_split`
  gives `Q' ≅ Q'' × ℕ^m`, and `LogChart.split` gives the chart for `π` with monoid `Q''`.
* The radical: `√(π (B_j)_𝔮) = √(e^{φ(a)})` (`LogBlowup.radical_map_eq_span_chartAtMono_of_mem`),
  transported along `(B_j)_𝔮 ≅ D'_{y'}`.
* The weights: the free generator `z'_k` has weight `deg s(z'_k) = deg z_k + deg l` with `z_k` of
  class `0` and `l` in the lattice `L` of the face. Here `deg z_k ∈ eℤ ⊆ H_y ⊆ H_{y'}`, and the
  monomial `e^l` is a homogeneous unit of `D'_{y'}`, so `deg l ∈ H_{y'}`
  (`HomChart.deg_mem_unitDegrees`).

## Main results

* `Singularity.Toric.isFreeFactor_monoidDual_prodOrthant`: the last `c` coordinates are free for
  `(P × ℕ^c)^∨`.
* `Singularity.LogBlowup.radical_map_eq_span_chartAtMono_of_mem`: the radical of `I (B_j)_𝔮` for
  `√I = √(e^a)`.
* `Singularity.WallQuotient.HomChart.deg_mem_unitDegrees`: the weights of the lattice of the face
  lie in `H_{y'}`.
* `Singularity.WallQuotient.HomChart.exists_classZero_split`: the class zero split of the chart
  of `D'_{y'}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open scoped Matrix

open LaurentPolynomial IsLocalRing

namespace Singularity

namespace Toric

variable {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

theorem castAdd_ne_natAdd (i : Fin r) (l : Fin c) : Fin.castAdd c i ≠ Fin.natAdd r l := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

variable (r c) in
/-- The free coordinates `r + 1, …, r + c` of `ℤ^{r + c}`. -/
def orthantCoords : Finset (Fin (r + c)) :=
  Finset.univ.image (Fin.natAdd r)

theorem mem_orthantCoords {k : Fin (r + c)} : k ∈ orthantCoords r c ↔ ∃ l, Fin.natAdd r l = k := by
  simp [orthantCoords]

/-- **The free coordinates of `(Q × ℕ^c)^∨`.** For `u` in the dual cone, `u_k ≥ 0` at a free
coordinate `k`, and `u + s e_k` stays in the cone when `u_k + s ≥ 0`: for `a ∈ Q × ℕ^c`,
`⟨a, u + s e_k⟩ = ⟨a - a_k e_k, u⟩ + a_k (u_k + s)`. -/
theorem isFreeFactor_monoidDual_prodOrthant :
    IsFreeFactor (monoidDual (prodOrthant Q c)) (orthantCoords r c) := by
  intro u hu k hk
  obtain ⟨l, rfl⟩ := mem_orthantCoords.1 hk
  have hsingle : (Pi.single (Fin.natAdd r l) 1 : Fin (r + c) → ℤ) ∈ prodOrthant Q c := by
    refine mem_prodOrthant.2 ⟨?_, fun i => ?_⟩
    · convert Q.zero_mem using 1
      funext i
      simp [castAdd_ne_natAdd]
    · by_cases hi : i = l
      · subst hi
        simp
      · simp [Fin.natAdd_inj, hi]
  have hk0 : 0 ≤ u (Fin.natAdd r l) := by
    have h := hu _ hsingle
    rwa [← ClassFan.pair_apply, ClassFan.pair_single] at h
  refine ⟨hk0, fun s hs a ha => ?_⟩
  obtain ⟨ha1, ha2⟩ := mem_prodOrthant.1 ha
  have hmem : a - a (Fin.natAdd r l) • Pi.single (Fin.natAdd r l) 1 ∈ prodOrthant Q c := by
    refine mem_prodOrthant.2 ⟨?_, fun i => ?_⟩
    · convert ha1 using 1
      funext i
      simp [castAdd_ne_natAdd]
    · by_cases hi : i = l
      · subst hi
        simp
      · simpa [Pi.single_apply, Fin.natAdd_inj, hi] using ha2 i
  have h1 := hu _ hmem
  rw [← ClassFan.pair_apply, map_sub, map_zsmul, ClassFan.pair_single, zsmul_eq_mul] at h1
  rw [← ClassFan.pair_apply, ClassFan.pair_add_smul_single]
  have h2 : 0 ≤ (a (Fin.natAdd r l) : ℝ) * (u (Fin.natAdd r l) + s) :=
    mul_nonneg (by exact_mod_cast ha2 l) hs
  nlinarith

theorem append_single_zero (i : Fin r) :
    Fin.append (Pi.single i 1 : Fin r → ℤ) (0 : Fin c → ℤ) = Pi.single (Fin.castAdd c i) 1 := by
  funext k
  induction k using Fin.addCases with
  | left k =>
    rw [Fin.append_left]
    by_cases hk : k = i
    · subst hk
      simp
    · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne fun h => hk (Fin.castAdd_injective _ _ h)]
  | right k =>
    rw [Fin.append_right, Pi.single_eq_of_ne (castAdd_ne_natAdd i k).symm, Pi.zero_apply]

/-- **The boundary monomial is interior off the free coordinates.** If `a₀` is interior in the
toric monoid `Q` and `u ∈ (Q × ℕ^c)^∨` has `⟨(a₀, 0), u⟩ = 0`, then `u` vanishes off the free
coordinates: `⟨(b, 0), u⟩` is `≥ 0` and `≤ ⟨(N a₀, 0), u⟩ = 0` for `b ∈ Q`, so it vanishes on the
group `ℤ^r` generated by `Q`. -/
theorem eq_zero_of_dotProduct_eq_zero (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    {a₀ : Fin r → ℤ} (ha₀ : IsInteriorElement Q a₀) {u : Fin (r + c) → ℝ}
    (hu : u ∈ monoidDual (prodOrthant Q c)) (h0 : toReal (Fin.append a₀ 0) ⬝ᵥ u = 0)
    (k : Fin (r + c)) (hk : k ∉ orthantCoords r c) : u k = 0 := by
  let φ : (Fin r → ℤ) →+ ℝ := (ClassFan.pair u).comp
    (appendHom.comp (AddMonoidHom.inl (Fin r → ℤ) (Fin c → ℤ)))
  have hφ : ∀ b, φ b = toReal (Fin.append b 0) ⬝ᵥ u := fun _ => rfl
  have hmem : ∀ b ∈ Q, Fin.append b (0 : Fin c → ℤ) ∈ prodOrthant Q c := fun b hb =>
    append_mem_prodOrthant.2 ⟨hb, fun _ => le_rfl⟩
  have hker : ∀ b ∈ Q, b ∈ φ.ker := fun b hb => by
    obtain ⟨N, hN⟩ := ha₀.2 b hb
    have h1 : 0 ≤ φ b := (hφ b).symm ▸ hu _ (hmem b hb)
    have h2 : 0 ≤ φ (N • a₀ - b) := (hφ _).symm ▸ hu _ (hmem _ hN)
    rw [map_sub, map_nsmul, hφ a₀, h0, smul_zero, zero_sub, neg_nonneg] at h2
    exact AddMonoidHom.mem_ker.2 (le_antisymm h2 h1)
  have htop : ∀ x, φ x = 0 := fun x => AddMonoidHom.mem_ker.1
    ((AddSubgroup.closure_le φ.ker).2 hker (hQ ▸ AddSubgroup.mem_top x))
  induction k using Fin.addCases with
  | left i =>
    have h := htop (Pi.single i 1)
    rwa [hφ, append_single_zero, ← ClassFan.pair_apply, ClassFan.pair_single] at h
  | right l => exact absurd (mem_orthantCoords.2 ⟨l, rfl⟩) hk

end Toric

namespace LogBlowup

open LogChart

variable {R : Type*} [CommRing R] [IsLocalRing R] {P : Ideal R} (C : LogChart R P) {n : ℕ}
  (q : Fin n → C.monoid) (j : Fin n) (𝔮 : Ideal (chartAlg C q j)) [𝔮.IsPrime]

/-- **The radical of `I (B_j)_𝔮`.** If `√I = √(e^a)` for `a ∈ Q`, then
`√(I (B_j)_𝔮) = √(e^{φ(a)})`: `e^a` is `e^{s(φ(a))}` times the unit `e^{a - s(φ(a))}`. -/
theorem radical_map_eq_span_chartAtMono_of_mem {a : Fin C.rank → ℤ} (ha : a ∈ C.monoid)
    {I : Ideal R} (hI : I.radical = (Ideal.span {C.mono ⟨a, ha⟩}).radical) :
    (I.map (algebraMap R (Localization.AtPrime 𝔮))).radical =
      (Ideal.span {(chartAtMono C q j 𝔮
        ⟨_, proj_mem_chartAtMonoid (monoid_le_chartMonoid C q j ha)⟩)}).radical := by
  have hrad : ∀ J : Ideal R, (J.map (algebraMap R (Localization.AtPrime 𝔮))).radical =
      (J.radical.map (algebraMap R (Localization.AtPrime 𝔮))).radical := fun J =>
    le_antisymm (Ideal.radical_mono (Ideal.map_mono Ideal.le_radical))
      (by
        conv_rhs => rw [← Ideal.radical_idem]
        exact Ideal.radical_mono (Ideal.map_radical_le _))
  have hl : a - chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 a) ∈ faceLattice C q j 𝔮 := by
    rw [← neg_sub]
    exact neg_mem (sect_proj_sub_mem C q j 𝔮 a)
  have e : algebraMap R (Localization.AtPrime 𝔮) (C.mono ⟨a, ha⟩) =
      chartAtMono C q j 𝔮 ⟨_, proj_mem_chartAtMonoid (monoid_le_chartMonoid C q j ha)⟩ *
        algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮)
          (faceLocMono (mem_faceLocMonoid_of_mem_faceLattice hl)) := by
    rw [chartAtMono, ← map_mul, IsScalarTower.algebraMap_apply R (faceLocAlg C q j 𝔮)]
    congr 1
    apply Subtype.ext
    change algebraMap R (Localization C.monoSubmonoid) (C.mono ⟨a, ha⟩) =
      C.locMono (chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 a)) *
        C.locMono (a - chartAtSect C q j 𝔮 (chartAtProj C q j 𝔮 a))
    rw [← locMono_add, add_sub_cancel, ← C.locMono_coe]
  rw [hrad, hI, ← hrad, Ideal.map_span, Set.image_singleton, e,
    Ideal.span_singleton_mul_right_unit ((isUnit_faceLocMono hl).map _)]

/-- `e^l e^{q₂} = e^{q₁}` in `(B_j)_𝔮` for `l = q₁ - q₂ ∈ P_j + L`. -/
theorem faceLocMono_mul_eq {l : Fin C.rank → ℤ} (hl : l ∈ faceLocMonoid C q j 𝔮)
    (q₁ q₂ : C.monoid) (hq : (q₁ : Fin C.rank → ℤ) - q₂ = l) :
    algebraMap (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮) (faceLocMono hl) *
        algebraMap R (Localization.AtPrime 𝔮) (C.mono q₂) =
      algebraMap R (Localization.AtPrime 𝔮) (C.mono q₁) := by
  have h1 : faceLocMono hl * algebraMap R (faceLocAlg C q j 𝔮) (C.mono q₂) =
      algebraMap R (faceLocAlg C q j 𝔮) (C.mono q₁) :=
    Subtype.ext (C.locMono_mul_eq q₁ q₂ hq)
  rw [IsScalarTower.algebraMap_apply R (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮),
    IsScalarTower.algebraMap_apply R (faceLocAlg C q j 𝔮) (Localization.AtPrime 𝔮)
      (C.mono q₁), ← map_mul, h1]

end LogBlowup

namespace WallQuotient

variable {F : Type u} [Field F]

section Map

variable {D D' : Subring F[T;T⁻¹]} {h : D ≤ D'} {y : Ideal D} [y.IsPrime] {y' : Ideal D'}
  [y'.IsPrime] (hy : y'.comap (Subring.inclusion h) = y)

include hy in
/-- `H_y ⊆ H_{y'}`. -/
theorem mem_unitDegrees_map {d : ℤ} (hd : d ∈ unitDegrees D y) : d ∈ unitDegrees D' y' := by
  obtain ⟨κ, hκ, h1, h2⟩ := mem_unitDegrees.1 hd
  exact mem_unitDegrees.2 ⟨κ, hκ, h1.map hy, h2.map hy⟩

/-- `√(P' ∩ A) = √(I A)` for `A ≅ D'_{y'}` over `D_y` and `√P' = √(I D'_{y'})`. -/
theorem radical_comap_eq {A : Type*} [CommRing A] [Algebra (Localization.AtPrime y) A]
    {ε : A ≃+* Localization.AtPrime y'} (hε : ∀ x, ε (algebraMap _ A x) = localMap h hy x)
    {I : Ideal (Localization.AtPrime y)} {P' : Ideal (Localization.AtPrime y')}
    (hP' : P'.radical = (I.map (localMap h hy)).radical) :
    (P'.comap ε).radical = (I.map (algebraMap (Localization.AtPrime y) A)).radical := by
  have : algebraMap (Localization.AtPrime y) A =
      (ε.symm : Localization.AtPrime y' →+* A).comp (localMap h hy) :=
    RingHom.ext fun x => (ε.symm_apply_apply _).symm.trans (congrArg ε.symm (hε x))
  have hmap : I.map (algebraMap (Localization.AtPrime y) A) = (I.map (localMap h hy)).comap ε :=
    (congrArg (Ideal.map · I) this).trans ((Ideal.map_map (localMap h hy)
      (ε.symm : Localization.AtPrime y' →+* A)).symm.trans (Ideal.map_comap_of_equiv ε.symm))
  calc (P'.comap ε).radical = P'.radical.comap ε := (Ideal.comap_radical ε P').symm
    _ = (I.map (localMap h hy)).radical.comap ε := congrArg (Ideal.comap ε) hP'
    _ = ((I.map (localMap h hy)).comap ε).radical := Ideal.comap_radical ε _
    _ = _ := congrArg Ideal.radical hmap.symm

end Map

/-- `√J = √(ε(x))` when `√(J ∩ A) = √(x)` for a ring isomorphism `ε : A ≅ B`. -/
theorem radical_eq_of_comap {A B : Type*} [CommRing A] [CommRing B] (ε : A ≃+* B) {J : Ideal B}
    {x : A} (hJ : (J.comap ε).radical = (Ideal.span {x}).radical) :
    J.radical = (Ideal.span {ε x}).radical := by
  rw [← Ideal.map_comap_of_surjective ε ε.surjective J, ← Ideal.comap_symm, ←
    Ideal.comap_radical, hJ, Ideal.comap_radical, Ideal.comap_symm, Ideal.map_span,
    Set.image_singleton]

namespace HomChart

open LogBlowup Toric

variable {D : Subring F[T;T⁻¹]} {y : Ideal D} [y.IsPrime] {π : Ideal (Localization.AtPrime y)}
  (Ch : HomChart D y π)

section Lattice

variable {D' : Subring F[T;T⁻¹]} {h : D ≤ D'} {y' : Ideal D'} [y'.IsPrime]
  {hy : y'.comap (Subring.inclusion h) = y} {n : ℕ} (q : Fin n → Ch.chart.monoid) (j : Fin n)
  (𝔮 : Ideal (chartAlg Ch.chart q j)) [𝔮.IsPrime]
  (ε : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime y')

/-- **The lattice of the face has weights in `H_{y'}`.** For `l` in the lattice `L` of the face
of `𝔮`, `e^l` is a unit of `D'_{y'}` with `e^l e^{q₂} = e^{q₁}` for `l = q₁ - q₂`, so it is a
homogeneous fraction of weight `deg l` whose inverse is one too. -/
theorem deg_mem_unitDegrees (hD' : IsGraded D') (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
    {l : Fin Ch.chart.rank → ℤ} (hl : l ∈ faceLattice Ch.chart q j 𝔮) :
    Ch.deg l ∈ unitDegrees D' y' := by
  obtain ⟨q₁, q₂, hq⟩ := Ch.chart.exists_sub_eq l
  have hl' := mem_faceLocMonoid_of_mem_faceLattice hl
  have hu : IsUnit (ε (algebraMap (faceLocAlg Ch.chart q j 𝔮) (Localization.AtPrime 𝔮)
      (faceLocMono hl'))) := ((isUnit_faceLocMono hl).map _).map ε
  have e₁ : localMap h hy (Ch.chart.mono q₁) = frac D' y' (Ch.coef q₁) (Ch.deg q₁) :=
    (congrArg (localMap h hy) (Ch.mono_eq q₁)).trans (localMap_frac hy (Ch.isFrac_coef q₁))
  have e₂ : localMap h hy (Ch.chart.mono q₂) = frac D' y' (Ch.coef q₂) (Ch.deg q₂) :=
    (congrArg (localMap h hy) (Ch.mono_eq q₂)).trans (localMap_frac hy (Ch.isFrac_coef q₂))
  have hm₀ : ε (algebraMap (faceLocAlg Ch.chart q j 𝔮) (Localization.AtPrime 𝔮)
      (faceLocMono hl')) * localMap h hy (Ch.chart.mono q₂) =
        localMap h hy (Ch.chart.mono q₁) :=
    (congrArg (_ * ·) (hε _).symm).trans ((map_mul ε _ _).symm.trans
      ((congrArg ε (faceLocMono_mul_eq Ch.chart q j 𝔮 hl' q₁ q₂ hq)).trans (hε _)))
  have hm : ε (algebraMap (faceLocAlg Ch.chart q j 𝔮) (Localization.AtPrime 𝔮)
      (faceLocMono hl')) * frac D' y' (Ch.coef q₂) (Ch.deg q₂) =
        frac D' y' (Ch.coef q₁) (Ch.deg q₁) :=
    (congrArg (_ * ·) e₂.symm).trans (hm₀.trans e₁)
  have hκ : Ch.coef q₂ ≠ 0 := by
    intro h0
    have := nonZeroDivisors.ne_zero (Ch.chart.mono_mem q₂)
    rw [Ch.mono_eq, h0, frac_zero] at this
    exact this rfl
  obtain ⟨hf, hx⟩ := exists_isFrac_of_mul_eq hD' ((Ch.isFrac_coef q₁).map hy)
    ((Ch.isFrac_coef q₂).map hy) hκ hm
  obtain ⟨hκ', hinv⟩ := hf.inv_of_notMem fun hmem =>
    mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (hx ▸ hmem)) hu
  rw [← hq, map_sub]
  exact mem_unitDegrees.2 ⟨_, hκ', hf, hinv⟩

end Lattice

section Split

variable [IsNoetherianRing D]

omit [IsNoetherianRing D] in
theorem boundaryDeg_append (a : Fin Ch.chart.rank → ℤ) :
    Ch.boundaryDeg (Fin.append a 0) = Ch.deg a := by
  change Ch.deg (fun i => Fin.append a 0 (Fin.castAdd _ i)) +
    ∑ k, Fin.append a (0 : Fin Ch.chart.dim → ℤ) (Fin.natAdd _ k) * Ch.dz k = _
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero]

theorem boundary_mono_append {a : Fin Ch.chart.rank → ℤ} (ha : a ∈ Ch.chart.monoid)
    (ha' : Fin.append a 0 ∈ Ch.boundary.chart.monoid) :
    Ch.boundary.chart.mono ⟨Fin.append a 0, ha'⟩ = Ch.chart.mono ⟨a, ha⟩ := by
  have hx : (⟨Fin.append a 0, ha'⟩ : prodOrthant Ch.chart.monoid Ch.chart.dim) =
      prodOrthantEquiv.symm (0, ⟨a, ha⟩) := by
    refine Subtype.ext (funext fun k => ?_)
    induction k using Fin.addCases <;> simp [prodOrthantEquiv_symm_apply_coe]
  change Ch.boundaryMono ⟨Fin.append a 0, ha'⟩ = _
  rw [hx, boundaryMono_symm]
  simp [monoParam]

variable {D' : Subring F[T;T⁻¹]} {h : D ≤ D'} {y' : Ideal D'} [y'.IsPrime]
  {hy : y'.comap (Subring.inclusion h) = y} {n : ℕ} (q : Fin n → Ch.boundary.chart.monoid)
  (j : Fin n) (𝔮 : Ideal (chartAlg Ch.boundary.chart q j)) [𝔮.IsPrime]
  (ε : Localization.AtPrime 𝔮 ≃+* Localization.AtPrime y')
  (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 (Localization.AtPrime y)] [Algebra 𝕜 (Localization.AtPrime y')]
  [∀ (S : Type u) [CommRing S], Subsingleton (𝕜 →+* S)] [IsNoetherianRing D']

omit [Algebra 𝕜 (Localization.AtPrime y')] [IsNoetherianRing D'] in
/-- **The radical of `π` on the blowup chart.** If `√π = √(e^{a₀})`, then `√P'' = √(e^x)` for
`√P'' = √(π D'_{y'})` and `x = φ(a₀, 0)`. -/
theorem radical_eq_blowupChart_mono (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x)
    {P'' : Ideal (Localization.AtPrime y')} (hP'' : P''.radical = (π.map (localMap h hy)).radical)
    {a₀ : Fin Ch.chart.rank → ℤ} (ha₀ : a₀ ∈ Ch.chart.monoid)
    (hπ : π.radical = (Ideal.span {Ch.chart.mono ⟨a₀, ha₀⟩}).radical)
    (x : chartAtMonoid Ch.boundary.chart q j 𝔮)
    (hx : (x : Fin (chartAtRank Ch.boundary.chart q j 𝔮) → ℤ) =
      chartAtProj Ch.boundary.chart q j 𝔮 (Fin.append a₀ 0)) :
    P''.radical = (Ideal.span {(Ch.boundary.blowupChart q j 𝔮 ε 𝕜 hε
      ((π * Ideal.span {∏ k, Ch.chart.param k}).map (localMap h hy)) rfl).mono x}).radical := by
  have ha : Fin.append a₀ 0 ∈ Ch.boundary.chart.monoid :=
    append_mem_prodOrthant.2 ⟨ha₀, fun _ => le_rfl⟩
  obtain rfl : x = ⟨_, proj_mem_chartAtMonoid (monoid_le_chartMonoid Ch.boundary.chart q j ha)⟩ :=
    Subtype.ext hx
  change P''.radical = (Ideal.span {ε (chartAtMono Ch.boundary.chart q j 𝔮
    ⟨_, proj_mem_chartAtMonoid (monoid_le_chartMonoid Ch.boundary.chart q j ha)⟩)}).radical
  refine radical_eq_of_comap ε ((radical_comap_eq hy hε hP'').trans ?_)
  refine radical_map_eq_span_chartAtMono_of_mem Ch.boundary.chart q j 𝔮 ha ?_
  rw [Ch.boundary_mono_append ha₀]
  exact hπ

omit [IsNoetherianRing D'] in
/-- **The weights of the free generators.** If `x - z ∈ L` with `z` of class `0` and `e ∈ H_y`,
then `deg x ∈ H_{y'}`: `deg z ∈ eℤ ⊆ H_{y'}`, and `deg (x - z) ∈ H_{y'}`. -/
theorem boundary_deg_mem_unitDegrees (hD' : IsGraded D')
    (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x) {e : ℕ} (he : (e : ℤ) ∈ unitDegrees D y)
    {x z : Fin Ch.boundary.chart.rank → ℤ} (hz : Ch.boundary.classMap e z = 0)
    (hxz : x - z ∈ faceLattice Ch.boundary.chart q j 𝔮) :
    Ch.boundary.deg x ∈ unitDegrees D' y' := by
  rw [← sub_add_cancel x z, map_add]
  refine add_mem (Ch.boundary.deg_mem_unitDegrees q j 𝔮 ε hD' hε hxz) ?_
  rw [classMap_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨d, hd⟩ := hz
  rw [hd, mul_comm, ← smul_eq_mul]
  exact mem_unitDegrees_map hy (AddSubgroup.zsmul_mem _ he d)

open Classical in
/-- **(DS.3c), the class zero split of the chart of `D'_{y'}`.** Let `D'_{y'}` be the
localization at `𝔮` of a chart `B_j` of the log blowup of `Ch.boundary` along the class product,
with exponents `q_i = ∑_{c ≠ 0} g_c` of class generators, let `t ∈ P` be a boundary monomial of
class `1` and let `e ∈ H_y`. Then `D'_{y'}` has a log chart `C'` for every `P''` with
`√P'' = √(π D'_{y'})`, with homogeneous monomials, and there are homogeneous fractions
`z'_1, …, z'_m` of weights in `H_{y'}` such that the monomial ideal of the blowup chart `C₁` is the
monomial ideal of `C'` plus `(z'_1, …, z'_m)`. -/
theorem exists_classZero_split (hD' : IsGraded D')
    (hε : ∀ x, ε (algebraMap _ _ x) = localMap h hy x) {e : ℕ} [NeZero e]
    (he : (e : ℤ) ∈ unitDegrees D y) {t : Fin Ch.chart.rank → ℤ} (ht : t ∈ Ch.chart.monoid)
    (hχt : (Ch.deg t : ZMod e) = 1) (G : ZMod e → Finset (Fin Ch.boundary.chart.rank → ℤ))
    (hG : IsClassGenerators (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim))
      (Ch.boundary.classMap e) G)
    (hq : Set.range (fun i => (q i : Fin Ch.boundary.chart.rank → ℤ)) =
      {m | ∃ g : ZMod e → Fin Ch.boundary.chart.rank → ℤ, (∀ c, c ≠ 0 → g c ∈ G c) ∧
        m = ∑ c ∈ Finset.univ.erase 0, g c})
    (P'' : Ideal (Localization.AtPrime y')) (hP'' : P''.radical = (π.map (localMap h hy)).radical) :
    ∃ (C' : LogChart (Localization.AtPrime y') P'') (deg' : (Fin C'.rank → ℤ) →+ ℤ)
      (coef' : C'.monoid → F) (m : ℕ) (z : Fin m → F × ℤ),
      (∀ a, IsFrac D' y' (coef' a) (deg' a)) ∧ (∀ a, C'.mono a = frac D' y' (coef' a) (deg' a)) ∧
      (∀ k, IsFrac D' y' (z k).1 (z k).2 ∧ (z k).2 ∈ unitDegrees D' y') ∧
      Ideal.span (Set.range fun a : {a : (Ch.boundary.blowupChart q j 𝔮 ε 𝕜 hε
          ((π * Ideal.span {∏ k, Ch.chart.param k}).map (localMap h hy)) rfl).monoid // a ≠ 0} =>
            (Ch.boundary.blowupChart q j 𝔮 ε 𝕜 hε _ rfl).mono a) =
        Ideal.span (Set.range fun a : {a : C'.monoid // a ≠ 0} => C'.mono a) ⊔
          Ideal.span (Set.range fun k => frac D' y' (z k).1 (z k).2) := by
  -- The cone `σ = (P × ℕ^c)^∨` and its free coordinates.
  -- (`Exists.elim` rather than `obtain`: `cases` on this goal is slow.)
  refine (exists_monoidDual_eq (isToricMonoid_prodOrthant (m := Ch.chart.dim)
    Ch.chart.isToric)).elim fun g₀ hg₀ => ?_
  have hσ' : IsToricCone (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim)) :=
    hg₀.1 ▸ hg₀.2.1
  have hQ' : Ch.boundary.chart.monoid =
      monoid (monoidDual (prodOrthant Ch.chart.monoid Ch.chart.dim)) := hg₀.1 ▸ hg₀.2.2
  have happ : ∀ b ∈ Ch.chart.monoid, Fin.append b 0 ∈ Ch.boundary.chart.monoid := fun b hb =>
    append_mem_prodOrthant.2 ⟨hb, fun _ => le_rfl⟩
  have happF : ∀ b : Fin Ch.chart.rank → ℤ, ∀ k ∈ orthantCoords Ch.chart.rank Ch.chart.dim,
      Fin.append b (0 : Fin Ch.chart.dim → ℤ) k = 0 := fun b k hk => by
    obtain ⟨l, rfl⟩ := mem_orthantCoords.1 hk
    rw [Fin.append_right, Pi.zero_apply]
  -- The boundary monomial of `π` and the class `1` monomial.
  refine Ch.chart.radical_eq.elim fun a₀ H => H.elim fun ha₀ hπ => ?_
  have hχt' : Ch.boundary.classMap e (Fin.append t 0 : Fin Ch.boundary.chart.rank → ℤ) = 1 :=
    (Ch.boundary.classMap_apply e _).trans
      ((congrArg (fun d : ℤ => (d : ZMod e)) (Ch.boundaryDeg_append t)).trans hχt)
  refine (exists_chartAtMonoid_split Ch.boundary.chart q j 𝔮 hσ' hQ'
      isFreeFactor_monoidDual_prodOrthant (Ch.boundary.classMap e) (hQ' ▸ happ t ht)
      (happF t) hχt' G hG hq (happ a₀ ha₀.1) (happF a₀)
      fun u hu h0 k hk => eq_zero_of_dotProduct_eq_zero Ch.chart.isToric.closure_eq_top ha₀ hu
        h0 k hk).elim fun r H => H.elim fun m H => H.elim fun Q H => H.elim fun E H =>
          H.elim fun ι H => H.elim fun z H => ?_
  have hQ := H.1
  have hrank := H.2.1
  have hEι := H.2.2.1
  have hz := H.2.2.2.1
  have hzL := H.2.2.2.2.1
  refine H.2.2.2.2.2.elim fun b H => H.elim fun hb hEb => ?_
  -- The homogeneous monomials of the blowup chart.
  refine (exists_blowupChart_mono_eq (Ch := Ch.boundary) (q := q) (j := j)
    (𝔮 := 𝔮) (ε := ε) 𝕜 hD' hε
    (P' := (π * Ideal.span {∏ k, Ch.chart.param k}).map (localMap h hy)) rfl).elim
      fun coef₁ hcoef₁ => ?_
  let deg' : (Fin r → ℤ) →+ ℤ :=
    Ch.boundary.deg.comp ((chartAtSect Ch.boundary.chart q j 𝔮).toAddMonoidHom.comp ι)
  have hdeg : ∀ a : Q, Ch.boundary.deg (chartAtSect Ch.boundary.chart q j 𝔮 (E (a, 0))) =
      deg' a := fun a => by
    change _ = Ch.boundary.deg (chartAtSect Ch.boundary.chart q j 𝔮 (ι a))
    rw [hEι]
  refine ⟨(Ch.boundary.blowupChart q j 𝔮 ε 𝕜 hε _ rfl).split E hQ hrank 𝕜 P''
      ⟨b, hb, radical_eq_blowupChart_mono Ch q j 𝔮 ε 𝕜 hε hP'' ha₀.1 hπ _ hEb⟩, deg',
    fun a => coef₁ (E (a, 0)), m,
    fun k => (coef₁ (E (0, Finsupp.single k 1)),
      Ch.boundary.deg (chartAtSect Ch.boundary.chart q j 𝔮 (E (0, Finsupp.single k 1)))),
    fun a => (hcoef₁ (E (a, 0))).1.of_eq rfl (hdeg a),
    fun a => (hcoef₁ (E (a, 0))).2.trans (congrArg (frac D' y' (coef₁ (E (a, 0)))) (hdeg a)),
    fun k => ⟨(hcoef₁ _).1, Ch.boundary_deg_mem_unitDegrees q j 𝔮 ε hD' hε he (hz k) (hzL k)⟩,
    ((Ch.boundary.blowupChart q j 𝔮 ε 𝕜 hε _ rfl).span_mono_eq_split E).trans
      (congrArg (_ ⊔ ·) (congrArg (fun f => Ideal.span (Set.range f))
        (funext fun k => (hcoef₁ _).2)))⟩

end Split

end HomChart

end WallQuotient

end Singularity
