/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ChartEquiv
import Singularity.Control.LogRegularCohenMacaulay
import Singularity.Control.ModelLifting
import Singularity.Reduction.SncOpen
import Singularity.Scheme.FiniteBirationalBlowup
import Singularity.Scheme.FiniteNormalization
import Singularity.Scheme.IdealComap
import Singularity.Scheme.LogRegularNormal
import Singularity.Statements.Embedded

/-!
# Theorem 6.3.5(2) in characteristic `p` from charts spread out

Theorem 6.3.5(2) of Volume 10 of the handbook, item A.3.1(b) of Appendix A, says that the log regular locus of a scheme `W` of finite type over an F-finite field `k` is open. In characteristic `p` it is the statement `KatoLogRegularLocusOpen p`. This file derives it from `KatoChartNear p`, Appendix A.3.2 for the schemes of finite type over `k` whose local rings are normal domains (`katoLogRegularLocusOpen_of_katoChartNear`).

`KatoChartNear p` asks for normal domain local rings on all of `W` and for `π ≠ 0`, and `KatoLogRegularLocusOpen p` asks for neither. Three facts bridge the gap.

1. A log chart for `P` forces `P ≠ 0` (`LogChart.ne_bot`, in `Singularity/Control/ModelLifting.lean`). So the log regular locus of `π = 0` is empty (`logRegularLocus_bot`).
2. Log regularity is local: a point `z` of an open set `U` is log regular for the pullback of `π` to `U` exactly when it is log regular for `π`, since a chart moves along the isomorphism of local rings (`isLogRegularAt_comap_ι_iff`).
3. On a scheme locally of finite type over a field, a point whose local ring is a normal domain has an affine open neighbourhood on which all local rings are normal domains (`exists_isAffineOpen_forall_isDomain_isIntegrallyClosed`). On an affine open with ring `A` and `x` at the prime `𝔭`, the kernel of `A → A_𝔭` is finitely generated, so some `t ∉ 𝔭` kills it, and `A_t` is a domain. Its normalization is finite (Emmy Noether), and the conductor criterion (`isIntegrallyClosed_localization_iff`) gives a basic open set around `x` on which the local rings are normal domains (`exists_notMem_forall_isDomain_isIntegrallyClosed`).

The local ring at a log regular point is a normal domain (`LogChart.isDomain`, `LogChart.isIntegrallyClosed`). So `KatoChartNear p` applies to the affine neighbourhood of fact 3 with the pullback of `π`, and it gives an open neighbourhood of the point inside the locus.

## Main results

* `logRegularLocus_bot`: the log regular locus of the zero ideal sheaf is empty.
* `isLogRegularAt_comap_ι_iff`: log regularity on an open subscheme.
* `exists_notMem_isDomain_away`: if `A_𝔭` is a domain and `A` is Noetherian, `A_t` is a domain for some `t ∉ 𝔭`.
* `exists_notMem_forall_isDomain_isIntegrallyClosed`: the normal domain locus of a Noetherian ring with universally finite normalizations is open.
* `exists_isAffineOpen_forall_isDomain_isIntegrallyClosed`: the same on a scheme locally of finite type over a field.
* `katoLogRegularLocusOpen_of_katoChartNear`: Theorem 6.3.5(2) in characteristic `p` from `KatoChartNear p`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

variable {W : Scheme.{u}}

/-- The log regular locus of the zero ideal sheaf is empty (`LogChart.ne_bot`). -/
theorem logRegularLocus_bot : logRegularLocus (⊥ : W.IdealSheafData) = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x ⟨C⟩ => C.ne_bot (stalkIdeal_bot x)

/-- Log regularity on an open subscheme: a point `z` of an open set `U` is log regular for the pullback of `π` to `U` if and only if it is log regular for `π`. The local ring of `U` at `z` is the local ring of `W` at `z`, and the stalk of the pullback of `π` is the image of the stalk of `π` (`stalkIdeal_comap`), so charts move along the isomorphism (`LogChart.mapEquiv`). -/
theorem isLogRegularAt_comap_ι_iff (π : W.IdealSheafData) (U : W.Opens) (z : U.toScheme) :
    IsLogRegularAt (π.comap U.ι) z ↔ IsLogRegularAt π (U.ι z) := by
  let ψ := (asIso (U.ι.stalkMap z)).commRingCatIsoToRingEquiv
  have hP : (stalkIdeal π (U.ι z)).map ψ = stalkIdeal (π.comap U.ι) z := by
    rw [stalkIdeal_comap]
    rfl
  constructor
  · rintro ⟨C⟩
    refine ⟨C.mapEquiv ψ.symm ?_⟩
    rw [← hP]
    exact Ideal.map_of_equiv ψ
  · rintro ⟨C⟩
    exact ⟨C.mapEquiv ψ hP⟩

section NormalLocus

variable {A : Type u} [CommRing A]

/-- Let `A` be a Noetherian ring and `𝔭` a prime of `A` with `A_𝔭` a domain. Then `A_t` is a domain for some `t ∉ 𝔭`. The kernel of `A → A_𝔭` is finitely generated, each generator is killed by an element outside `𝔭`, and `t` is their product. Then `A_t → A_𝔭` is injective. -/
theorem exists_notMem_isDomain_away [IsNoetherianRing A] (𝔭 : Ideal A) [𝔭.IsPrime]
    [IsDomain (Localization.AtPrime 𝔭)] : ∃ t ∉ 𝔭, IsDomain (Localization.Away t) := by
  classical
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (RingHom.ker (algebraMap A (Localization.AtPrime 𝔭)))
  have hs : ∀ g ∈ G, ∃ s ∈ 𝔭.primeCompl, s * g = 0 := fun g hg => by
    have hg' : g ∈ RingHom.ker (algebraMap A (Localization.AtPrime 𝔭)) :=
      hG ▸ Submodule.subset_span hg
    obtain ⟨⟨s, hs⟩, h⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl _ g).1 hg'
    exact ⟨s, hs, h⟩
  choose! s hs hsg using hs
  set t := ∏ g ∈ G, s g
  have ht : t ∈ 𝔭.primeCompl := Submonoid.prod_mem _ fun g hg => hs g hg
  have hker : RingHom.ker (algebraMap A (Localization.AtPrime 𝔭)) ≤
      RingHom.ker (algebraMap A (Localization.Away t)) := by
    rw [← hG]
    refine Submodule.span_le.2 fun g hg => ?_
    refine (IsLocalization.map_eq_zero_iff (Submonoid.powers t) _ g).2
      ⟨⟨t, Submonoid.mem_powers t⟩, ?_⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem s hg
    have htc : t = s g * c := hc
    show t * g = 0
    rw [htc, mul_comm (s g) c, mul_assoc, hsg g hg, mul_zero]
  have hu : IsUnit (algebraMap A (Localization.AtPrime 𝔭) t) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 t).2 ht
  let φ : Localization.Away t →+* Localization.AtPrime 𝔭 := IsLocalization.Away.lift t hu
  have hφ : Function.Injective φ := IsLocalization.injective_of_map_algebraMap_zero
    (M := Submonoid.powers t) (Localization.Away t) φ fun a ha => by
      rw [IsLocalization.Away.lift_eq] at ha
      exact hker ha
  exact ⟨t, ht, hφ.isDomain φ⟩

/-- **The normal domain locus is open** for a Noetherian ring `A` with universally finite normalizations, for instance a ring of finite type over a field. If `A_𝔭` is an integrally closed domain, some `t ∉ 𝔭` has `A_𝔮` an integrally closed domain for every prime `𝔮` with `t ∉ 𝔮`. By `exists_notMem_isDomain_away`, `A_t` is a domain for some `t ∉ 𝔭`. Its normalization is finite, and the conductor criterion (`isIntegrallyClosed_localization_iff`) at the prime of `𝔭` gives an element `a ∉ 𝔭` of `A` whose image lies in the conductor. Then `t a` works. -/
theorem exists_notMem_forall_isDomain_isIntegrallyClosed [IsNoetherianRing A]
    (hA : Algebra.UniversallyFiniteNormalization A) (𝔭 : Ideal A) [𝔭.IsPrime]
    [IsDomain (Localization.AtPrime 𝔭)] [IsIntegrallyClosed (Localization.AtPrime 𝔭)] :
    ∃ t ∉ 𝔭, ∀ (𝔮 : Ideal A) [𝔮.IsPrime], t ∉ 𝔮 →
      IsDomain (Localization.AtPrime 𝔮) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔮) := by
  obtain ⟨t, ht, _⟩ := exists_notMem_isDomain_away 𝔭
  have : Algebra.FiniteType A (Localization.Away t) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers t) _
  have : Module.Finite (Localization.Away t)
      (integralClosure (Localization.Away t) (FractionRing (Localization.Away t))) := hA _
  have corr : ∀ (𝔮 : Ideal A) [𝔮.IsPrime], t ∉ 𝔮 → ∃ Q : Ideal (Localization.Away t),
      Q.IsPrime ∧ Q.comap (algebraMap A (Localization.Away t)) = 𝔮 := fun 𝔮 h𝔮 ht𝔮 => by
    have hd : Disjoint (Submonoid.powers t : Set A) 𝔮 :=
      (Ideal.disjoint_powers_iff_notMem t h𝔮.isRadical).2 ht𝔮
    exact ⟨_, IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers t) _ 𝔮 h𝔮 hd,
      IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers t) _ h𝔮 hd⟩
  have tr : ∀ (Q : Ideal (Localization.Away t)) [Q.IsPrime],
      Nonempty (Localization.AtPrime (Q.comap (algebraMap A (Localization.Away t))) ≃+*
        Localization.AtPrime Q) := fun Q _ =>
    ⟨(IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers t) Q).toRingEquiv⟩
  obtain ⟨P, _, hP⟩ := corr 𝔭 ht
  subst hP
  obtain ⟨e⟩ := tr P
  have : IsIntegrallyClosed (Localization.AtPrime P) := IsIntegrallyClosed.of_equiv e
  obtain ⟨s, hs, hsc⟩ := (isIntegrallyClosed_localization_iff P).1 this
  obtain ⟨⟨a, n⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) s
  have ha : algebraMap A (Localization.Away t) a ∉ P := fun h => hs (IsLocalization.mk'_mem_iff.2 h)
  have hac : ∀ b ∈ integralClosure (Localization.Away t) (FractionRing (Localization.Away t)),
      IsLocalization.IsInteger (Localization.Away t) (algebraMap A (Localization.Away t) a • b) :=
    fun b hb => by
      rw [← IsLocalization.mk'_spec (Localization.Away t) a n, mul_comm, mul_smul]
      exact IsLocalization.isInteger_smul (hsc b hb)
  refine ⟨t * a, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim ht ha, fun 𝔮 _ h𝔮 => ?_⟩
  have ht𝔮 : t ∉ 𝔮 := fun h => h𝔮 (Ideal.mul_mem_right _ _ h)
  have ha𝔮 : a ∉ 𝔮 := fun h => h𝔮 (Ideal.mul_mem_left _ _ h)
  obtain ⟨Q, _, hQ⟩ := corr 𝔮 ht𝔮
  subst hQ
  obtain ⟨e⟩ := tr Q
  have : IsDomain (Localization.AtPrime Q) :=
    IsLocalization.isDomain_localization Q.primeCompl_le_nonZeroDivisors
  have : IsIntegrallyClosed (Localization.AtPrime Q) :=
    (isIntegrallyClosed_localization_iff Q).2 ⟨_, ha𝔮, hac⟩
  exact ⟨e.injective.isDomain e.toRingHom, IsIntegrallyClosed.of_equiv e.symm⟩

end NormalLocus

/-- The local ring of `W` at a point `z` of an affine open set `V` is an integrally closed domain if and only if the localization of `Γ(W, V)` at the prime of `z` is one. -/
theorem isDomain_isIntegrallyClosed_stalk_iff {V : W.Opens} (hV : IsAffineOpen V) (z : V) :
    (IsDomain (W.presheaf.stalk z) ∧ IsIntegrallyClosed (W.presheaf.stalk z)) ↔
      (IsDomain (Localization.AtPrime (hV.primeIdealOf z).asIdeal) ∧
        IsIntegrallyClosed (Localization.AtPrime (hV.primeIdealOf z).asIdeal)) := by
  let _ := W.presheaf.algebra_section_stalk z
  have := hV.isLocalization_stalk z
  let e := (IsLocalization.algEquiv (hV.primeIdealOf z).asIdeal.primeCompl
    (W.presheaf.stalk z) (Localization.AtPrime (hV.primeIdealOf z).asIdeal)).toRingEquiv
  constructor
  · rintro ⟨_, _⟩
    exact ⟨e.symm.injective.isDomain e.symm.toRingHom, IsIntegrallyClosed.of_equiv e⟩
  · rintro ⟨_, _⟩
    exact ⟨e.injective.isDomain e.toRingHom, IsIntegrallyClosed.of_equiv e.symm⟩

/-- **The normal domain locus is open** on a scheme `W` locally of finite type over a field `k`: a point `x` whose local ring is an integrally closed domain has an affine open neighbourhood on which every local ring is an integrally closed domain. On an affine open neighbourhood `V` whose ring of sections has universally finite normalizations (`LocallyUniversallyFiniteNormalization.of_field`), `exists_notMem_forall_isDomain_isIntegrallyClosed` gives a basic open set (`mem_basicOpen_iff_notMem_primeIdealOf`). -/
theorem exists_isAffineOpen_forall_isDomain_isIntegrallyClosed {k : Type u} [Field k]
    (f : W ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : W) [IsDomain (W.presheaf.stalk x)]
    [IsIntegrallyClosed (W.presheaf.stalk x)] :
    ∃ U : W.Opens, IsAffineOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, IsDomain (W.presheaf.stalk z) ∧ IsIntegrallyClosed (W.presheaf.stalk z) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨V, hxV, hV⟩ := LocallyUniversallyFiniteNormalization.of_field f x
  have : IsNoetherianRing Γ(W, V) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨_, _⟩ := (isDomain_isIntegrallyClosed_stalk_iff V.2 ⟨x, hxV⟩).1 ⟨‹_›, ‹_›⟩
  obtain ⟨t, ht, H⟩ := exists_notMem_forall_isDomain_isIntegrallyClosed hV
    (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal
  refine ⟨W.basicOpen t, V.2.basicOpen t,
    (mem_basicOpen_iff_notMem_primeIdealOf V.2 hxV t).2 ht, fun z hz => ?_⟩
  have hzV : z ∈ V.1 := W.basicOpen_le t hz
  exact (isDomain_isIntegrallyClosed_stalk_iff V.2 ⟨z, hzV⟩).2
    (H _ ((mem_basicOpen_iff_notMem_primeIdealOf V.2 hzV t).1 hz))

/-- **Theorem 6.3.5(2) of Volume 10 in characteristic `p`** (item A.3.1(b) of Appendix A), from charts spread out (`KatoChartNear p`, Appendix A.3.2). Let `x` be log regular for `π`, with chart `C`. The local ring at `x` is a normal domain (`LogChart.isDomain`, `LogChart.isIntegrallyClosed`), so `x` has an affine open neighbourhood `U` on which the local rings are normal domains (`exists_isAffineOpen_forall_isDomain_isIntegrallyClosed`). `U` is of finite type over `k`, the point `x` of `U` is log regular for the pullback of `π` (`isLogRegularAt_comap_ι_iff`), and the pullback is not zero (`LogChart.ne_bot`). `KatoChartNear p` on `U` gives an open neighbourhood of `x` in `U` inside the locus, and its image in `W` lies in the log regular locus of `π`. -/
theorem katoLogRegularLocusOpen_of_katoChartNear {p : ℕ} [Fact p.Prime]
    (hK : KatoChartNear.{u} p) : KatoLogRegularLocusOpen.{u} p := by
  intro k _ _ hk W f _ _ π
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨C⟩ := id hx
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian f
  have : CharP (W.presheaf.stalk x) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr (natCast_eq_zero_stalk k f x)
  let _ := ZMod.algebra (W.presheaf.stalk x) p
  have : IsDomain (W.presheaf.stalk x) := C.isDomain (ZMod p)
  have : IsIntegrallyClosed (W.presheaf.stalk x) := C.isIntegrallyClosed (ZMod p)
  obtain ⟨U, hU, hxU, hUn⟩ := exists_isAffineOpen_forall_isDomain_isIntegrallyClosed f x
  have : IsAffine U := hU
  have : QuasiCompact (U.ι ≫ f) := quasiCompact_of_compactSpace _
  have hD : ∀ z : U.toScheme, IsDomain (U.toScheme.presheaf.stalk z) := fun z => by
    have : IsDomain (W.presheaf.stalk (U.ι z)) := (hUn _ z.2).1
    let e := (asIso (U.ι.stalkMap z)).commRingCatIsoToRingEquiv
    exact e.symm.injective.isDomain e.symm.toRingHom
  have hN : ∀ z : U.toScheme, IsIntegrallyClosed (U.toScheme.presheaf.stalk z) := fun z => by
    have : IsDomain (W.presheaf.stalk (U.ι z)) := (hUn _ z.2).1
    have : IsIntegrallyClosed (W.presheaf.stalk (U.ι z)) := (hUn _ z.2).2
    exact IsIntegrallyClosed.of_equiv (asIso (U.ι.stalkMap z)).commRingCatIsoToRingEquiv
  let xU : U.toScheme := ⟨x, hxU⟩
  obtain ⟨C'⟩ := (isLogRegularAt_comap_ι_iff π U xU).2 hx
  have hπ : π.comap U.ι ≠ ⊥ := fun h => C'.ne_bot (by rw [h, stalkIdeal_bot])
  obtain ⟨V₀, -, e, -, -, -, V, hxV, hV₀, hV⟩ :=
    hK k hk U.toScheme (U.ι ≫ f) hD hN (π.comap U.ι) hπ xU C'
  refine ⟨U.ι ''ᵁ V, ?_, (U.ι ''ᵁ V).isOpen, ⟨xU, hxV, rfl⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (isLogRegularAt_comap_ι_iff π U z).1 (hV z hz).1

end Singularity
