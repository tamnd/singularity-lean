/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.QuadricConeBlowup
import Singularity.Frames.CubeRestrict
import Singularity.Link.ToricLink

/-!
# Example 9.3.4 of Volume 10: the monomial points and their centres on `X_{I'}`

Let `k` be a field, `X = A² = Spec k[x, y]` with boundary `π = (x)`, and `X_{I'}` the normalized blowup of `X` along `I' = (x, y²)`, whose chart `x ≠ 0` is the quadric cone `k[S_σ]` (`Singularity.QuadricCone.xChartEquiv`). For a weight `n` with `|f|_n ≤ 1` on `k[S_σ]`, the monomial seminorm `|·|_n` of `k[S_σ]` gives a point of `X_{I'}^beth` centred at the point of the chart over the prime `{f : |f|_n < 1}`. Its image in `X^beth` is the monomial point of `k[x, y]` with the same weight, since `k[x, y] → k[S_σ]` sends `χ^m` to `χ^m`. For `n_0 = 1` this point is in the link `L(X, π)`, as `|x| = e^{-1}`.

For the two weights `(1, 3/4)` and `(1, 1/2)` of the example, the centres on `X_{I'}` are the vertex `P` of the chart and the generic point of the curve `x = y = 0`.

## The proof

* A bounded seminorm `v` on a ring `A` extends to the localization `A_𝔭` at its centre `𝔭` (`Singularity.extendAtCentre`). If the local ring of a scheme at `y` is isomorphic to `A_𝔭`, this gives a point of the scheme centred at `y` (`Singularity.BethPoint.ofStalkEquiv`).
* The local ring of `X_{I'}` at the point of the chart over `𝔭` is `k[S_σ]_𝔭` (`Singularity.QuadricCone.chartStalkEquiv`), and the germ of `f ∈ k[x, y]` goes to the image of `f` in `k[S_σ]_𝔭` (`Singularity.QuadricCone.chartStalkEquiv_stalkMap_germ`).
* The seminorm `|·|_n` of `k[S_σ]` restricted to `k[x, y]` is `|·|_n` of `k[x, y]`: the monomials of `f` and of its image have the same exponents (`Singularity.Toric.toricNorm_mapDomain`).

## Main results

* `Singularity.BethPoint.ofStalkEquiv`: the point centred at `y` given by a bounded seminorm `v` on `A` and an isomorphism of the local ring at `y` with the localization of `A` at the centre of `v`.
* `Singularity.QuadricCone.chartBethPoint`: the point of `X_{I'}^beth` given by `|·|_n` on the quadric cone.
* `Singularity.QuadricCone.planePoint`: its image in `X^beth`, with `sectionValue_planePoint`: `|f| = |f|_n` for `f ∈ k[x, y]`.
* `Singularity.QuadricCone.planeLinkPoint`: for `n_0 = 1`, the point of the link `L(X, π)`.
* `Singularity.QuadricCone.chartBethPoint_centre_vertexWeight`, `Singularity.QuadricCone.chartBethPoint_centre_edgeWeight`: the centres of the two points of the example on `X_{I'}`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}} {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

/-- Let `v` be a multiplicative seminorm on `A` bounded by `1`, with centre `𝔭 = {f : v f < 1}`, and let `S` be the localization of `A` at `𝔭`. An isomorphism `e` of the local ring of `X` at `x` with `S` gives a point of `X^beth` centred at `x`, whose seminorm is the extension of `v` to `S` (Proposition 7.1.5(4)). -/
noncomputable def ofStalkEquiv (x : X) (v : MulRingSeminorm A) (hv : ∀ a, v a ≤ 1)
    [IsLocalization.AtPrime S (centreIdeal v hv)] (e : X.presheaf.stalk x ≃+* S) :
    BethPoint X where
  centre := x
  seminorm :=
    { toFun := fun g => extendAtCentre v hv S (e g)
      map_zero' := by simp
      add_le' := fun g h => by simpa only [map_add] using map_add_le_add (extendAtCentre v hv S) _ _
      neg' := fun g => by simp
      map_one' := by simp
      map_mul' := fun g h => by simp }
  le_one _ := extendAtCentre_le_one v hv S _
  lt_one g hg := extendAtCentre_lt_one v hv S fun hu =>
    (mem_maximalIdeal _).1 hg (by simpa using hu.map e.symm)

/-- The seminorm of `ofStalkEquiv` is the extension of `v` to `S`, taken through `e`. -/
theorem ofStalkEquiv_seminorm (x : X) (v : MulRingSeminorm A) (hv : ∀ a, v a ≤ 1)
    [IsLocalization.AtPrime S (centreIdeal v hv)] (e : X.presheaf.stalk x ≃+* S)
    (g : X.presheaf.stalk x) :
    (ofStalkEquiv x v hv e).seminorm g = extendAtCentre v hv S (e g) :=
  rfl

end BethPoint

namespace Toric

variable {k : Type u} [Field k] {r : ℕ} {σ τ : PointedCone ℝ (Fin r → ℝ)}

/-- If `ι` maps the monoid of `σ` to that of `τ` keeping the exponents, then `|·|_n` of `k[S_τ]` at the image of `f` under `ι` is `|f|_n`: the monomials of `f` and of its image have the same exponents. -/
theorem toricNorm_mapDomain (n : Fin r → ℝ) {ι : monoid σ → monoid τ}
    (hι : ∀ m, (ι m : Fin r → ℤ) = m) (f : toricRing k σ) :
    toricNorm n (AddMonoidAlgebra.mapDomain ι f : toricRing k τ) = toricNorm n f := by
  have hinj : Function.Injective ι := fun a b h => Subtype.ext (by rw [← hι a, ← hι b, h])
  have hw : ∀ m, weight n (ι m) = weight n m := fun m => by rw [weight, weight, hι]
  have hs : (AddMonoidAlgebra.mapDomain ι f).coeff.support = f.coeff.support.image ι :=
    Finsupp.mapDomain_support_of_injective hinj _
  refine le_antisymm (toricNorm_le n (toricNorm_nonneg n f) fun m hm => ?_)
    (toricNorm_le n (toricNorm_nonneg n _) fun m hm => ?_)
  · rw [hs, Finset.mem_image] at hm
    obtain ⟨m, hm, rfl⟩ := hm
    rw [hw]
    exact le_toricNorm n hm
  · rw [← hw]
    exact le_toricNorm n (by rw [hs]; exact Finset.mem_image_of_mem ι hm)

end Toric

namespace Algebra

variable {A : Type u} [CommRing A] {I : Ideal A} {x : A}

/-- Let `y` be a point of the chart `Spec A[I/x]` of the blowup of `Spec A` along `I`. The isomorphism `blowupSchemeChartStalkEquiv` of the local ring at the image of `y` with `A[I/x]_y` sends the germ of `a ∈ A` to the image of `a` in `A[I/x]_y`. -/
theorem blowupSchemeChartStalkEquiv_stalkMap_germ (hx : x ∈ I)
    (y : Spec (CommRingCat.of (idealChart I x))) (a : A) :
    blowupSchemeChartStalkEquiv hx y ((blowupSchemeToSpec I).stalkMap (blowupSchemeChartι hx y)
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ _ trivial
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a))) =
      algebraMap (idealChart I x) (Localization.AtPrime y.asIdeal (hp := y.isPrime))
        (algebraMap A (idealChart I x) a) := by
  have key : ∀ f : Spec (CommRingCat.of (idealChart I x)) ⟶ Spec (CommRingCat.of A),
      f = Spec.map (CommRingCat.ofHom (algebraMap A (idealChart I x))) →
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
        (Spec (CommRingCat.of A)).presheaf.germ ⊤ (f y) trivial ≫ f.stalkMap y =
      CommRingCat.ofHom (algebraMap A (idealChart I x)) ≫
        CommRingCat.ofHom (algebraMap (idealChart I x)
          (Localization.AtPrime y.asIdeal (hp := y.isPrime))) ≫
        (Spec.stalkIso (CommRingCat.of (idealChart I x)) y).inv := by
    rintro f rfl
    refine Eq.trans ?_ (congrArg (CommRingCat.ofHom (algebraMap A (idealChart I x)) ≫ ·)
      (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of (idealChart I x)) (x := y))).symm
    rw [Scheme.ΓSpecIso_inv_naturality_assoc]
    congr 1
    exact Scheme.Hom.germ_stalkMap _ _ _ _
  have h := ConcreteCategory.congr_hom (key _ (blowupSchemeChartι_toSpec hx)) a
  simp only [CategoryTheory.comp_apply, Scheme.Hom.stalkMap_comp] at h
  exact (congrArg (Spec.stalkIso (CommRingCat.of (idealChart I x)) y).hom h).trans
    (Iso.inv_hom_id_apply _ _)

end Algebra

namespace QuadricCone

open Toric AddMonoidAlgebra

variable (k : Type u) [Field k]

/-- The local ring of `X_{I'}` at the point of the chart `x ≠ 0` over a prime `𝔭` of the quadric cone is the localization of the quadric cone at `𝔭`. -/
noncomputable def chartStalkEquiv (p : Ideal (toricRing k quadricCone)) [p.IsPrime] :
    (Algebra.blowupScheme (blowupIdeal k)).presheaf.stalk (chartPoint k p) ≃+*
      Localization.AtPrime p :=
  (Algebra.blowupSchemeChartStalkEquiv (planeX_mem_blowupIdeal k) (chartPrime k p)).trans
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (chartPrime k p).asIdeal)
      (Localization.AtPrime p) (xChartEquiv k) (map_primeCompl_chartPrime k p))

/-- An exponent `m ≥ 0` of `k[x, y]` is an exponent of the quadric cone. -/
def planeToCone (m : monoid (cone planeBasis)) : monoid quadricCone :=
  ⟨m, mem_monoid_quadricCone.2 ⟨(mem_monoid_planeBasis.1 m.2).2, by
    have := mem_monoid_planeBasis.1 m.2
    omega⟩⟩

/-- The map `planeToCone` keeps the exponents. -/
theorem planeToCone_coe (m : monoid (cone planeBasis)) :
    ((planeToCone m : monoid quadricCone) : Fin 2 → ℤ) = m :=
  Subtype.coe_mk _ _

/-- The map `k[x, y] → k[S_σ]`, through the chart `x ≠ 0`, sends `χ^m` to `χ^m`. -/
theorem xChartEquiv_algebraMap (f : toricRing k (cone planeBasis)) :
    xChartEquiv k (algebraMap _ (idealChart (blowupIdeal k) (planeX k)) f) =
      mapDomain planeToCone f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, mapDomain_add]
  | single m c =>
    rw [xChartEquiv, RingEquiv.trans_apply, idealChartEquivMonoidAlgebra_algebraMap,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomainRingEquiv_single, AddMonoidAlgebra.mapDomain_single]
    rfl

/-- The isomorphism `chartStalkEquiv` sends the germ of `f ∈ k[x, y]` to the image of `f` in the localization of the quadric cone. -/
theorem chartStalkEquiv_stalkMap_germ (p : Ideal (toricRing k quadricCone)) [p.IsPrime]
    (f : toricRing k (cone planeBasis)) :
    chartStalkEquiv k p ((Algebra.blowupSchemeToSpec (blowupIdeal k)).stalkMap (chartPoint k p)
      ((toricScheme k (cone planeBasis)).presheaf.germ ⊤ _ trivial
        (toricSection k (cone planeBasis) f))) =
      algebraMap _ (Localization.AtPrime p)
        (xChartEquiv k (algebraMap _ (idealChart (blowupIdeal k) (planeX k)) f)) := by
  exact (congrArg (IsLocalization.ringEquivOfRingEquiv _ _ (xChartEquiv k)
    (map_primeCompl_chartPrime k p)) (Algebra.blowupSchemeChartStalkEquiv_stalkMap_germ
      (planeX_mem_blowupIdeal k) (chartPrime k p) f)).trans
    (IsLocalization.ringEquivOfRingEquiv_eq _ _)

variable {k} {n : Fin 2 → ℝ} (hn : ∀ f, toricSeminorm k quadricCone n f ≤ 1)

/-- The point of `X_{I'}^beth` given by the monomial seminorm `|·|_n` of the quadric cone, centred at the point of the chart `x ≠ 0` over the prime `{f : |f|_n < 1}`. -/
noncomputable def chartBethPoint : BethPoint (Algebra.blowupScheme (blowupIdeal k)) :=
  BethPoint.ofStalkEquiv (chartPoint k (centreIdeal (toricSeminorm k quadricCone n) hn))
    (toricSeminorm k quadricCone n) hn (chartStalkEquiv k _)

/-- The monomial point of `X^beth` with weight `n`: the image of `chartBethPoint` in `X = Spec k[x, y]`. -/
noncomputable def planePoint : BethPoint (toricScheme k (cone planeBasis)) :=
  (chartBethPoint hn).comap (Algebra.blowupSchemeToSpec (blowupIdeal k))

/-- The point `planePoint` is the monomial point of `k[x, y]` with weight `n`: `|f| = |f|_n`. -/
theorem sectionValue_planePoint (f : toricRing k (cone planeBasis)) :
    BethPoint.sectionValue ⊤ (planePoint hn) (toricSection k (cone planeBasis) f) =
      toricNorm n f := by
  rw [BethPoint.sectionValue_of_mem (w := planePoint hn) (by simp)]
  refine (congrArg (extendAtCentre (toricSeminorm k quadricCone n) hn _)
    (chartStalkEquiv_stalkMap_germ k _ f)).trans ?_
  rw [extendAtCentre_algebraMap, xChartEquiv_algebraMap]
  exact toricNorm_mapDomain n planeToCone_coe f

/-- The ideal sheaf `π = (x)` on `A²` is the toric boundary of `χ^(1, 0)`. -/
theorem specIdealSheaf_planeX :
    Algebra.specIdealSheaf (Ideal.span {planeX k}) = toricBoundary k (cone planeBasis) (blowupExp 0) := by
  rw [Algebra.specIdealSheaf, Ideal.map_span, Set.image_singleton, toricBoundary, toricSection]

/-- For `n_0 = 1`, the monomial point with weight `n` lies in the link `L(X, π)`: `|x| = e^{-1}`. -/
theorem idealNorm_planePoint (hn0 : n 0 = 1) :
    (planePoint hn).idealNorm (Algebra.specIdealSheaf (Ideal.span {planeX k})) = Real.exp (-1) := by
  rw [specIdealSheaf_planeX, ← toricValue_eq_idealNorm, sectionValue_planePoint,
    toricNorm_single n _ one_ne_zero]
  simp [weight, blowupExp, toReal, dotProduct, Fin.sum_univ_two, hn0]

/-- **Example 9.3.4 of Volume 10**: for `n_0 = 1`, the monomial point of `A²` with weight `n`, a point of the link `L(X, π)` of `X = A²` with `π = (x)`. -/
noncomputable def planeLinkPoint (hn0 : n 0 = 1) :
    LinkPoint (toricScheme k (cone planeBasis)) (Algebra.specIdealSheaf (Ideal.span {planeX k})) :=
  ⟨planePoint hn, idealNorm_planePoint hn hn0⟩

variable (k)

/-- The monomial seminorm with weight `(1, 3/4)` is bounded by `1` on the quadric cone. -/
theorem toricSeminorm_vertexWeight_le_one (f : toricRing k quadricCone) :
    toricSeminorm k quadricCone vertexWeight f ≤ 1 :=
  toricNorm_vertexWeight_le_one f

/-- The monomial seminorm with weight `(1, 1/2)` is bounded by `1` on the quadric cone. -/
theorem toricSeminorm_edgeWeight_le_one (f : toricRing k quadricCone) :
    toricSeminorm k quadricCone edgeWeight f ≤ 1 :=
  toricNorm_edgeWeight_le_one f

/-- The centre of `|·|_{(1, 3/4)}` on the quadric cone is its vertex. -/
theorem centreIdeal_vertexWeight :
    centreIdeal (toricSeminorm k quadricCone vertexWeight) (toricSeminorm_vertexWeight_le_one k) =
      vertexIdeal k :=
  Ideal.ext fun _ => toricNorm_vertexWeight_lt_one_iff

/-- The centre of `|·|_{(1, 1/2)}` on the quadric cone is the prime of the curve `x = y = 0`. -/
theorem centreIdeal_edgeWeight :
    centreIdeal (toricSeminorm k quadricCone edgeWeight) (toricSeminorm_edgeWeight_le_one k) =
      edgeIdeal k :=
  Ideal.ext fun _ => toricNorm_edgeWeight_lt_one_iff

/-- Equal primes of the quadric cone give equal points of the chart `x ≠ 0`. -/
theorem chartPoint_congr {p q : Ideal (toricRing k quadricCone)} [p.IsPrime] [q.IsPrime]
    (h : p = q) : chartPoint k p = chartPoint k q := by
  subst h
  rfl

/-- **Example 9.3.4 of Volume 10**: the centre on `X_{I'}` of the monomial point with `|x| = e^{-1}` and `|y| = e^{-3/4}` is the vertex `P` of the chart `x ≠ 0`. -/
theorem chartBethPoint_centre_vertexWeight :
    (chartBethPoint (toricSeminorm_vertexWeight_le_one k)).centre = vertexPoint k :=
  chartPoint_congr k (centreIdeal_vertexWeight k)

/-- **Example 9.3.4 of Volume 10**: the centre on `X_{I'}` of the monomial point with `|x| = e^{-1}` and `|y| = e^{-1/2}` is the generic point of the curve `x = y = 0`. -/
theorem chartBethPoint_centre_edgeWeight :
    (chartBethPoint (toricSeminorm_edgeWeight_le_one k)).centre = edgePoint k :=
  chartPoint_congr k (centreIdeal_edgeWeight k)

end QuadricCone

end Singularity
