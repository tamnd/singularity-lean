/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Polynomial.Basic
import Singularity.Control.LogRegular
import Singularity.Scheme.StalkIdeal

/-!
# Spreading out a log chart

Let `W` be a scheme, `x` a point of `W` and `C` a log chart of the local ring `𝒪_{W,x}`, with toric monoid `Q` and monomials `e^a`, `a ∈ Q`. This file spreads `C` out to a neighbourhood of `x`, the first part of Appendix A.3.2 of Volume 10 of the handbook ([Kat94, (7.1), (11.6)]): there are an affine open `V₀` containing `x` and sections `e^a ∈ Γ(W, V₀)` with `e^0 = 1` and `e^(a + b) = e^a e^b` whose germs at `x` are the monomials of `C`. This is a step towards `KatoChartNear` in `Singularity.Control.LogRegular`.

* The monoid `Q` is a quotient of `ℕ^n` (`AddSubmonoid.fg_iff_exists_fin_addMonoidHom`). Lift the images `q_i` of the basis vectors to sections `t_i` near `x`. The kernel of `ℤ[X_1, …, X_n] → 𝒪_{W,x}`, `X_i ↦ e^{q_i}`, contains the binomials `X^v - X^w` with `∑ v_i q_i = ∑ w_i q_i`. They generate a finitely generated ideal, so they vanish on a neighbourhood of `x`. There `e^a = t^v`, for any `v` over `a`, is well defined and multiplicative (`exists_spread_of_fg`, `LogChart.exists_spread`).
* On a locally Noetherian scheme, `√π_x = √(e^{a₀})` for an interior element `a₀` of `Q` (condition 3 of Definition 9.1.1) spreads out as well: on an affine `V₀`, `π(V₀)` has finitely many generators, and the relations at `x` hold on a basic open set. The equality then holds at every point of `V₀` and for every interior element (`LogChart.exists_spread_radical`).
* If moreover the local rings of `W` are domains, `V₀` can be chosen with `Γ(W, V₀)` a domain. The kernel of `Γ(W, V) → 𝒪_{W,x}` is killed by some `f` with `x ∈ D(f)`, so `Γ(W, D(f)) → 𝒪_{W,x}` is injective. The germs of the `e^a` at every point of `V₀` are then nonzero divisors (`LogChart.exists_spread_integral`).

## Main results

* `Singularity.exists_spread_of_fg`: a multiplicative map from a finitely generated monoid to a stalk lifts to a multiplicative map to the sections over an affine neighbourhood.
* `Singularity.LogChart.exists_spread`: the monomials of a log chart at `x` are germs of multiplicative sections over an affine neighbourhood `V₀` of `x`.
* `Singularity.LogChart.exists_spread_radical`: on a locally Noetherian scheme, also `√π_z = √(e^a)` for every `z ∈ V₀` and every interior element `a`.
* `Singularity.LogChart.exists_spread_integral`: if the local rings are domains, also `Γ(W, V₀)` is a domain and the germs of the `e^a` at every point of `V₀` are nonzero divisors.
* `Singularity.germ_injective_of_isAffineOpen`: the germ maps out of an affine open with domain sections are injective.

## References

* [Kat94] K. Kato, *Toric singularities*, Amer. J. Math. 116 (1994).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Opposite Topology

universe u

namespace Singularity

/-! ### Multiplicative maps out of a monoid -/

section Mul

variable {M S : Type*} [AddCommMonoid M] [CommMonoid S] (ε : M → S)

/-- A map `ε` with `ε 0 = 1` and `ε (a + b) = ε a * ε b` sends `k • a` to `ε a ^ k`. -/
theorem map_nsmul_of_map_add (h0 : ε 0 = 1) (hε : ∀ a b, ε (a + b) = ε a * ε b) (k : ℕ)
    (a : M) : ε (k • a) = ε a ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, h0]
  | succ k ih => rw [succ_nsmul, hε, ih, pow_succ]

/-- A map `ε` with `ε 0 = 1` and `ε (a + b) = ε a * ε b` sends sums to products. -/
theorem map_sum_of_map_add (h0 : ε 0 = 1) (hε : ∀ a b, ε (a + b) = ε a * ε b) {ι : Type*}
    (s : Finset ι) (f : ι → M) : ε (∑ i ∈ s, f i) = ∏ i ∈ s, ε (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, h0]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, hε, ih]

end Mul

section Interior

variable {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type*} [CommRing S] (ε : Q → S)

/-- For a multiplicative map `ε` on a monoid `Q ⊆ ℤ^r` and interior elements `a₀`, `a₁`, `√(ε a₀) = √(ε a₁)`. -/
theorem radical_span_eq_of_isInteriorElement (h0 : ε 0 = 1)
    (hε : ∀ a b, ε (a + b) = ε a * ε b) {a₀ a₁ : Fin r → ℤ} (h₀ : IsInteriorElement Q a₀)
    (h₁ : IsInteriorElement Q a₁) :
    (Ideal.span {ε ⟨a₀, h₀.1⟩}).radical = (Ideal.span {ε ⟨a₁, h₁.1⟩}).radical := by
  have hle : ∀ {c : Fin r → ℤ} (hc : IsInteriorElement Q c) (b : Q),
      (Ideal.span {ε ⟨c, hc.1⟩}).radical ≤ (Ideal.span {ε b}).radical := fun {c} hc b => by
    rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    obtain ⟨n, hn⟩ := hc.2 b b.2
    refine Ideal.mem_radical_iff.2 ⟨n, Ideal.mem_span_singleton.2 ⟨ε ⟨_, hn⟩, ?_⟩⟩
    rw [← map_nsmul_of_map_add ε h0 hε, ← hε]
    exact congrArg ε (Subtype.ext (by simp))
  exact le_antisymm (hle h₀ _) (hle h₁ _)

end Interior

/-! ### Sections near a point -/

section Sections

variable {W : Scheme.{u}}

/-- A neighbourhood of `x` contains an affine open neighbourhood of `x`. -/
theorem exists_isAffineOpen_of_eventually {x : W} {p : W → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ V : W.Opens, IsAffineOpen V ∧ x ∈ V ∧ ∀ y ∈ V, p y := by
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.1 h
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVt⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open hxt ht
  exact ⟨V, hV, hxV, fun y hy => hts (hVt hy)⟩

/-- The germ of a restriction is the germ of the section. -/
theorem germ_map_homOfLE {U V : W.Opens} (h : V ≤ U) {z : W} (hz : z ∈ V) (s : Γ(W, U)) :
    (W.presheaf.germ V z hz).hom ((W.presheaf.map (homOfLE h).op).hom s) =
      (W.presheaf.germ U z (h hz)).hom s :=
  W.presheaf.germ_res_apply (homOfLE h) z hz s

/-- A section that vanishes on an open `O` vanishes on every smaller open `V`. -/
theorem map_eq_zero_of_le {U O V : W.Opens} (iO : O ⟶ U) (iV : V ⟶ U) (hVO : V ≤ O)
    {s : Γ(W, U)} (hs : (W.presheaf.map iO.op).hom s = 0) : (W.presheaf.map iV.op).hom s = 0 := by
  rw [show iV = homOfLE hVO ≫ iO from Subsingleton.elim _ _, op_comp, Functor.map_comp,
    CommRingCat.hom_comp, RingHom.comp_apply, hs, map_zero]

/-- Let `V` be an affine open, `x ∈ V`, `J` an ideal of `Γ(W, V)` and `a` a section whose germ at `x` lies in `J 𝒪_{W,x}`. Then `c a ∈ J` for some section `c` that is a unit at `x`. -/
theorem exists_basicOpen_mul_mem {V : W.Opens} (hV : IsAffineOpen V) {x : W} (hx : x ∈ V)
    (J : Ideal Γ(W, V)) {a : Γ(W, V)}
    (ha : (W.presheaf.germ V x hx).hom a ∈ J.map (W.presheaf.germ V x hx).hom) :
    ∃ c : Γ(W, V), x ∈ W.basicOpen c ∧ c * a ∈ J := by
  let _ : Algebra Γ(W, V) (W.presheaf.stalk x) := W.presheaf.algebra_section_stalk ⟨x, hx⟩
  have : IsLocalization.AtPrime (W.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  set P := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have hmem : algebraMap Γ(W, V) (W.presheaf.stalk x) a ∈
      J.map (algebraMap Γ(W, V) (W.presheaf.stalk x)) := ha
  obtain ⟨⟨⟨b, hb⟩, s⟩, hbs⟩ := (IsLocalization.mem_map_algebraMap_iff P _).1 hmem
  rw [← map_mul] at hbs
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists P _).1 hbs
  refine ⟨((c * s : P) : Γ(W, V)), ?_, ?_⟩
  · rw [Scheme.mem_basicOpen _ _ _ hx]
    exact IsLocalization.map_units (W.presheaf.stalk x) (c * s)
  · rw [Submonoid.coe_mul, show (c : Γ(W, V)) * s * a = c * (a * s) by ring, hc]
    exact Ideal.mul_mem_left _ _ hb

/-- The germ maps out of an affine open `V` with `Γ(W, V)` a domain are injective: the stalk is a localization of `Γ(W, V)` at a prime. -/
theorem germ_injective_of_isAffineOpen {V : W.Opens} (hV : IsAffineOpen V) [IsDomain Γ(W, V)]
    {z : W} (hz : z ∈ V) : Function.Injective (W.presheaf.germ V z hz).hom := by
  let _ : Algebra Γ(W, V) (W.presheaf.stalk z) := W.presheaf.algebra_section_stalk ⟨z, hz⟩
  have : IsLocalization.AtPrime (W.presheaf.stalk z) (hV.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hV.isLocalization_stalk ⟨z, hz⟩
  exact IsLocalization.injective (W.presheaf.stalk z)
    (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl_le_nonZeroDivisors

end Sections

/-! ### Spreading out a multiplicative map -/

section Spread

variable {W : Scheme.{u}}

/-- **Spreading out a multiplicative map.** Let `M` be a finitely generated commutative monoid and `ε : M → 𝒪_{W,x}` a map with `ε 0 = 1` and `ε (a + b) = ε a ε b`. Inside any open `U` containing `x` there are an affine open `V₀` containing `x` and a map `e : M → Γ(W, V₀)` with the same properties whose germs at `x` are the values of `ε`. Write `M` as a quotient of `ℕ^n` and lift the images `q_i` of the basis vectors to sections `t_i`. The binomials `X^v - X^w` of `ℤ[X_1, …, X_n]` with `∑ v_i q_i = ∑ w_i q_i` generate a finitely generated ideal and vanish at `x`, so they vanish near `x`, and there `e(a) = t^v` for any `v` over `a`. -/
theorem exists_spread_of_fg {M : Type*} [AddCommMonoid M] (hM : (⊤ : AddSubmonoid M).FG)
    {x : W} (ε : M → W.presheaf.stalk x) (h0 : ε 0 = 1) (hε : ∀ a b, ε (a + b) = ε a * ε b)
    (U : W.Opens) (hxU : x ∈ U) :
    ∃ (V₀ : W.Opens) (hx : x ∈ V₀), IsAffineOpen V₀ ∧ V₀ ≤ U ∧ ∃ e : M → Γ(W, V₀),
      (∀ a, (W.presheaf.germ V₀ x hx).hom (e a) = ε a) ∧ e 0 = 1 ∧
        ∀ a b, e (a + b) = e a * e b := by
  classical
  obtain ⟨n, l, hl⟩ := AddSubmonoid.fg_iff_exists_fin_addMonoidHom.1 hM
  have hsurj : ∀ a : M, ∃ v, l v = a := fun a => by
    have : a ∈ AddMonoidHom.mrange l := hl ▸ AddSubmonoid.mem_top a
    exact this
  -- Lift the generators `q_i = l (e_i)`.
  choose U' hxU' s hs using fun i : Fin n => W.presheaf.exists_germ_eq (ε (l (Pi.single i 1)))
  obtain ⟨V, hV, hxV, hVp⟩ := exists_isAffineOpen_of_eventually (x := x)
    (p := fun y => y ∈ U ∧ ∀ i, y ∈ U' i)
    ((U.isOpen.eventually_mem hxU).and
      (Filter.eventually_all.2 fun i => (U' i).isOpen.eventually_mem (hxU' i)))
  have hVU : V ≤ U := fun y hy => (hVp y hy).1
  have hVU' : ∀ i, V ≤ U' i := fun i y hy => (hVp y hy).2 i
  let t : Fin n → Γ(W, V) := fun i => (W.presheaf.map (homOfLE (hVU' i)).op).hom (s i)
  have ht : ∀ i, (W.presheaf.germ V x hxV).hom (t i) = ε (l (Pi.single i 1)) := fun i =>
    (germ_map_homOfLE (hVU' i) hxV (s i)).trans (hs i)
  let φ : MvPolynomial (Fin n) ℤ →+* Γ(W, V) := MvPolynomial.eval₂Hom (Int.castRingHom _) t
  let mon : (Fin n → ℕ) → MvPolynomial (Fin n) ℤ := fun v => ∏ i, MvPolynomial.X i ^ v i
  have hmon_add : ∀ v w, mon (v + w) = mon v * mon w := fun v w => by
    simp only [mon, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hmon_zero : mon 0 = 1 := by simp [mon]
  have hl_sum : ∀ v, l v = ∑ i, v i • l (Pi.single i 1) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_nsmul]
    congr 1
    ext j
    rcases eq_or_ne j i with rfl | h <;> simp [*]
  have hkey : ∀ v, (W.presheaf.germ V x hxV).hom (φ (mon v)) = ε (l v) := fun v => by
    rw [hl_sum v, map_sum_of_map_add ε h0 hε]
    simp only [mon, map_prod, map_pow, φ, MvPolynomial.eval₂Hom_X', ht,
      map_nsmul_of_map_add ε h0 hε]
  -- The binomials vanish at `x`, hence near `x`.
  let B : Set (MvPolynomial (Fin n) ℤ) := {f | ∃ v w, l v = l w ∧ f = mon v - mon w}
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (Ideal.span B) : (Ideal.span B).FG)
  have hT' : Ideal.span (T : Set (MvPolynomial (Fin n) ℤ)) = Ideal.span B := hT
  have hBx : Ideal.span B ≤ RingHom.ker ((W.presheaf.germ V x hxV).hom.comp φ) := by
    rw [Ideal.span_le]
    rintro _ ⟨v, w, hvw, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, map_sub, map_sub, hkey, hkey, hvw,
      sub_self]
  have hvan : ∀ f : T, ∃ (O : W.Opens) (_ : x ∈ O) (iO : O ⟶ V),
      (W.presheaf.map iO.op).hom (φ f) = 0 := fun f => by
    have hf : (W.presheaf.germ V x hxV).hom (φ f) = 0 :=
      hBx (hT' ▸ Ideal.subset_span f.2)
    obtain ⟨O, hxO, iO, iV, h⟩ := W.presheaf.germ_eq x hxV hxV (φ f) 0 (by rw [map_zero]; exact hf)
    exact ⟨O, hxO, iO, h.trans (map_zero _)⟩
  choose O hxO iO hO using hvan
  obtain ⟨V₀, hV₀, hxV₀, hV₀p⟩ := exists_isAffineOpen_of_eventually (x := x)
    (p := fun y => y ∈ V ∧ ∀ f : T, y ∈ O f)
    ((V.isOpen.eventually_mem hxV).and
      (Filter.eventually_all.2 fun f => (O f).isOpen.eventually_mem (hxO f)))
  have hV₀V : V₀ ≤ V := fun y hy => (hV₀p y hy).1
  have hker : Ideal.span B ≤
      RingHom.ker ((W.presheaf.map (homOfLE hV₀V).op).hom.comp φ) := by
    rw [← hT', Ideal.span_le]
    intro f hf
    exact map_eq_zero_of_le (iO ⟨f, hf⟩) (homOfLE hV₀V) (fun y hy => (hV₀p y hy).2 ⟨f, hf⟩)
      (hO ⟨f, hf⟩)
  have hbin : ∀ v w, l v = l w → (W.presheaf.map (homOfLE hV₀V).op).hom (φ (mon v)) =
      (W.presheaf.map (homOfLE hV₀V).op).hom (φ (mon w)) := fun v w h => by
    have := hker (Ideal.subset_span ⟨v, w, h, rfl⟩)
    rwa [RingHom.mem_ker, RingHom.comp_apply, map_sub, map_sub, sub_eq_zero] at this
  choose c hc using hsurj
  refine ⟨V₀, hxV₀, hV₀, hV₀V.trans hVU,
    fun a => (W.presheaf.map (homOfLE hV₀V).op).hom (φ (mon (c a))), fun a => ?_, ?_,
    fun a b => ?_⟩
  · exact (germ_map_homOfLE hV₀V hxV₀ _).trans ((hkey _).trans (congrArg ε (hc a)))
  · dsimp only
    rw [hbin (c 0) 0 (by rw [hc, map_zero]), hmon_zero, map_one, map_one]
  · dsimp only
    rw [hbin (c (a + b)) (c a + c b) (by rw [hc, map_add, hc, hc]), hmon_add, map_mul, map_mul]

variable {x : W}

/-- **A log chart spreads out (A1).** For a log chart `C` of the local ring of `W` at `x` and an open `U` containing `x`, there are an affine open `V₀ ⊆ U` containing `x` and sections `e^a ∈ Γ(W, V₀)`, `a ∈ Q`, with `e^0 = 1` and `e^(a + b) = e^a e^b`, whose germs at `x` are the monomials of `C`. -/
theorem LogChart.exists_spread {P : Ideal (W.presheaf.stalk x)}
    (C : LogChart (W.presheaf.stalk x) P) (U : W.Opens) (hxU : x ∈ U) :
    ∃ (V₀ : W.Opens) (hx : x ∈ V₀), IsAffineOpen V₀ ∧ V₀ ≤ U ∧ ∃ e : C.monoid → Γ(W, V₀),
      (∀ a, (W.presheaf.germ V₀ x hx).hom (e a) = C.mono a) ∧ e 0 = 1 ∧
        ∀ a b, e (a + b) = e a * e b :=
  exists_spread_of_fg (AddMonoid.fg_def.1 ((AddMonoid.fg_iff_addSubmonoid_fg _).2 C.isToric.fg))
    C.mono C.mono_zero C.mono_add U hxU

/-- **A log chart spreads out with its radical condition (A2).** On a locally Noetherian scheme `W`, let `C` be a log chart of the local ring at `x` for the stalk of an ideal sheaf `π`, and `U` an open containing `x`. Then the sections `e^a` of `LogChart.exists_spread` can be chosen on an affine open `V₀ ⊆ U` containing `x` such that `√π_z = √(e^a 𝒪_{W,z})` for every `z ∈ V₀` and every interior element `a` of `Q`. The relations `e^{N a₀} ∈ π_x` and `g^M ∈ e^{a₀} 𝒪_{W,x}` for the finitely many generators `g` of `π` on an affine open hold on a basic open set. -/
theorem LogChart.exists_spread_radical [IsLocallyNoetherian W] {π : W.IdealSheafData}
    (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) (U : W.Opens) (hxU : x ∈ U) :
    ∃ (V₀ : W.Opens) (hx : x ∈ V₀), IsAffineOpen V₀ ∧ V₀ ≤ U ∧ ∃ e : C.monoid → Γ(W, V₀),
      (∀ a, (W.presheaf.germ V₀ x hx).hom (e a) = C.mono a) ∧ e 0 = 1 ∧
        (∀ a b, e (a + b) = e a * e b) ∧
        ∀ (a₀ : Fin C.rank → ℤ) (h : IsInteriorElement C.monoid a₀) (z : W) (hz : z ∈ V₀),
          (stalkIdeal π z).radical =
            (Ideal.span {(W.presheaf.germ V₀ z hz).hom (e ⟨a₀, h.1⟩)}).radical := by
  classical
  obtain ⟨V₁, hx₁, hV₁, hV₁U, e₁, he₁, he₁0, he₁add⟩ := C.exists_spread U hxU
  obtain ⟨a₀, h₀, hrad⟩ := C.radical_eq
  have : IsNoetherianRing Γ(W, V₁) := IsLocallyNoetherian.component_noetherian ⟨V₁, hV₁⟩
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (π.ideal ⟨V₁, hV₁⟩) : (π.ideal ⟨V₁, hV₁⟩).FG)
  have hG' : Ideal.span (G : Set Γ(W, V₁)) = π.ideal ⟨V₁, hV₁⟩ := hG
  have hstalk : ∀ z (hz : z ∈ V₁),
      stalkIdeal π z = (π.ideal ⟨V₁, hV₁⟩).map (W.presheaf.germ V₁ z hz).hom :=
    fun z hz => stalkIdeal_eq_map_germ π ⟨V₁, hV₁⟩ hz
  -- `e^{N a₀} ∈ π` near `x`.
  obtain ⟨N, hN⟩ : ∃ N, C.mono ⟨a₀, h₀.1⟩ ^ N ∈ stalkIdeal π x :=
    Ideal.mem_radical_iff.1 (hrad ▸ Ideal.le_radical (Ideal.mem_span_singleton_self _))
  obtain ⟨c₁, hc₁x, hc₁⟩ := exists_basicOpen_mul_mem hV₁ hx₁ (π.ideal ⟨V₁, hV₁⟩)
    (a := e₁ ⟨a₀, h₀.1⟩ ^ N) (by rw [map_pow, he₁, ← hstalk]; exact hN)
  -- `g^M ∈ e^{a₀}` near `x` for the generators `g` of `π`.
  have hgen : ∀ g ∈ G, ∃ c : Γ(W, V₁), x ∈ W.basicOpen c ∧
      ∃ M : ℕ, c * g ^ M ∈ Ideal.span {e₁ ⟨a₀, h₀.1⟩} := by
    intro g hg
    have hgx : (W.presheaf.germ V₁ x hx₁).hom g ∈ (Ideal.span {C.mono ⟨a₀, h₀.1⟩}).radical := by
      rw [← hrad, hstalk x hx₁, ← hG']
      exact Ideal.le_radical (Ideal.mem_map_of_mem _ (Ideal.subset_span hg))
    obtain ⟨M, hM⟩ := Ideal.mem_radical_iff.1 hgx
    obtain ⟨c, hcx, hc⟩ := exists_basicOpen_mul_mem hV₁ hx₁ (Ideal.span {e₁ ⟨a₀, h₀.1⟩})
      (a := g ^ M) (by rw [Ideal.map_span, Set.image_singleton, map_pow, he₁]; exact hM)
    exact ⟨c, hcx, M, hc⟩
  choose! c hcx M hc using hgen
  obtain ⟨V₀, hV₀, hx₀, hV₀p⟩ := exists_isAffineOpen_of_eventually (x := x)
    (p := fun y => y ∈ V₁ ∧ y ∈ W.basicOpen c₁ ∧ ∀ g ∈ G, y ∈ W.basicOpen (c g))
    ((V₁.isOpen.eventually_mem hx₁).and (((W.basicOpen c₁).isOpen.eventually_mem hc₁x).and
      ((Filter.eventually_all_finset G).2 fun g hg =>
        (W.basicOpen (c g)).isOpen.eventually_mem (hcx g hg))))
  have hV₀V₁ : V₀ ≤ V₁ := fun y hy => (hV₀p y hy).1
  refine ⟨V₀, hx₀, hV₀, hV₀V₁.trans hV₁U, fun a => (W.presheaf.map (homOfLE hV₀V₁).op).hom (e₁ a),
    fun a => (germ_map_homOfLE hV₀V₁ hx₀ _).trans (he₁ a), by dsimp only; rw [he₁0, map_one],
    fun a b => by dsimp only; rw [he₁add, map_mul], fun a₁ h₁ z hz => ?_⟩
  dsimp only
  have hz₁ : z ∈ V₁ := hV₀V₁ hz
  rw [germ_map_homOfLE hV₀V₁ hz]
  let ε : C.monoid → W.presheaf.stalk z := fun a => (W.presheaf.germ V₁ z hz₁).hom (e₁ a)
  have hε0 : ε 0 = 1 := by simp only [ε, he₁0, map_one]
  have hεadd : ∀ a b, ε (a + b) = ε a * ε b := fun a b => by simp only [ε, he₁add, map_mul]
  refine Eq.trans ?_ (radical_span_eq_of_isInteriorElement ε hε0 hεadd h₀ h₁)
  apply le_antisymm
  · rw [Ideal.radical_le_radical_iff, hstalk z hz₁, ← hG', Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    have hcu : IsUnit ((W.presheaf.germ V₁ z hz₁).hom (c g)) :=
      (Scheme.mem_basicOpen _ _ _ hz₁).1 ((hV₀p z hz).2.2 g hg)
    have hm := Ideal.mem_map_of_mem (W.presheaf.germ V₁ z hz₁).hom (hc g hg)
    rw [map_mul, map_pow, Ideal.map_span, Set.image_singleton] at hm
    exact Ideal.mem_radical_iff.2 ⟨M g, (Ideal.unit_mul_mem_iff_mem _ hcu).1 hm⟩
  · rw [Ideal.radical_le_radical_iff, Ideal.span_singleton_le_iff_mem]
    have hcu : IsUnit ((W.presheaf.germ V₁ z hz₁).hom c₁) :=
      (Scheme.mem_basicOpen _ _ _ hz₁).1 (hV₀p z hz).2.1
    have hm := Ideal.mem_map_of_mem (W.presheaf.germ V₁ z hz₁).hom hc₁
    rw [map_mul, map_pow, ← hstalk z hz₁] at hm
    exact Ideal.mem_radical_iff.2 ⟨N, (Ideal.unit_mul_mem_iff_mem _ hcu).1 hm⟩

/-- **A log chart spreads out over an integral affine open (A3).** If moreover the local rings of `W` are domains, the affine open `V₀` of `LogChart.exists_spread_radical` can be chosen with `Γ(W, V₀)` a domain, and then the germ of every `e^a` at every point of `V₀` is a nonzero divisor. The kernel of the germ map `Γ(W, V) → 𝒪_{W,x}` is finitely generated, so it is killed by a section `f` that is a unit at `x`, and `Γ(W, D(f)) → 𝒪_{W,x}` is injective. -/
theorem LogChart.exists_spread_integral [IsLocallyNoetherian W]
    (hd : ∀ z : W, IsDomain (W.presheaf.stalk z)) {π : W.IdealSheafData}
    (C : LogChart (W.presheaf.stalk x) (stalkIdeal π x)) (U : W.Opens) (hxU : x ∈ U) :
    ∃ (V₀ : W.Opens) (hx : x ∈ V₀), IsAffineOpen V₀ ∧ V₀ ≤ U ∧ IsDomain Γ(W, V₀) ∧
      ∃ e : C.monoid → Γ(W, V₀),
      (∀ a, (W.presheaf.germ V₀ x hx).hom (e a) = C.mono a) ∧ e 0 = 1 ∧
        (∀ a b, e (a + b) = e a * e b) ∧
        (∀ (a₀ : Fin C.rank → ℤ) (h : IsInteriorElement C.monoid a₀) (z : W) (hz : z ∈ V₀),
          (stalkIdeal π z).radical =
            (Ideal.span {(W.presheaf.germ V₀ z hz).hom (e ⟨a₀, h.1⟩)}).radical) ∧
        ∀ a (z : W) (hz : z ∈ V₀),
          (W.presheaf.germ V₀ z hz).hom (e a) ∈ nonZeroDivisors (W.presheaf.stalk z) := by
  classical
  obtain ⟨V₂, hx₂, hV₂, hV₂U, e₂, he₂, he₂0, he₂add, he₂rad⟩ := C.exists_spread_radical U hxU
  have : IsNoetherianRing Γ(W, V₂) := IsLocallyNoetherian.component_noetherian ⟨V₂, hV₂⟩
  obtain ⟨H, hH⟩ := (IsNoetherian.noetherian (RingHom.ker (W.presheaf.germ V₂ x hx₂).hom) :
    (RingHom.ker (W.presheaf.germ V₂ x hx₂).hom).FG)
  have hk : ∀ k ∈ H, ∃ c : Γ(W, V₂), x ∈ W.basicOpen c ∧ c * k = 0 := by
    intro k hkH
    have hkK : k ∈ RingHom.ker (W.presheaf.germ V₂ x hx₂).hom := hH ▸ Submodule.subset_span hkH
    obtain ⟨c, hcx, hc⟩ := exists_basicOpen_mul_mem hV₂ hx₂ ⊥ (a := k)
      (by rw [Ideal.map_bot]; exact hkK)
    exact ⟨c, hcx, (Submodule.mem_bot _).1 hc⟩
  choose! c hcx hc using hk
  set f := ∏ k ∈ H, c k with hf
  have hfx : x ∈ W.basicOpen f := by
    rw [Scheme.mem_basicOpen _ _ _ hx₂, hf, map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun k hk => (Scheme.mem_basicOpen _ _ _ hx₂).1 (hcx k hk)
  have hfK : ∀ a ∈ RingHom.ker (W.presheaf.germ V₂ x hx₂).hom, f * a = 0 := by
    intro a ha
    rw [← hH] at ha
    induction ha using Submodule.span_induction with
    | mem k hk =>
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem c hk
      rw [show f = c k * m from hm, mul_comm (c k), mul_assoc, hc k hk, mul_zero]
    | zero => exact mul_zero f
    | add a b _ _ ha hb => rw [mul_add, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, mul_left_comm, ha, mul_zero]
  have hV₀V₂ : W.basicOpen f ≤ V₂ := W.basicOpen_le f
  let _ : Algebra Γ(W, V₂) Γ(W, W.basicOpen f) := (W.presheaf.map (homOfLE hV₀V₂).op).hom.toAlgebra
  have : IsLocalization.Away f Γ(W, W.basicOpen f) := hV₂.isLocalization_basicOpen f
  have hinj : Function.Injective (W.presheaf.germ (W.basicOpen f) x hfx).hom := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, hab⟩ := IsLocalization.surj (Submonoid.powers f) b
    have ha : a ∈ RingHom.ker (W.presheaf.germ V₂ x hx₂).hom := by
      rw [RingHom.mem_ker, ← germ_map_homOfLE hV₀V₂ hfx]
      change (W.presheaf.germ (W.basicOpen f) x hfx).hom (algebraMap _ _ a) = 0
      rw [← hab, map_mul, hb, zero_mul]
    have hu : IsUnit (algebraMap Γ(W, V₂) Γ(W, W.basicOpen f) (f * f ^ n)) :=
      IsLocalization.map_units _ (⟨f * f ^ n, n + 1, pow_succ' f n⟩ :
        Submonoid.powers f)
    have h1 : algebraMap Γ(W, V₂) Γ(W, W.basicOpen f) (f * f ^ n) * b = 0 := by
      rw [map_mul, mul_assoc, mul_comm _ b, hab, ← map_mul, hfK a ha, map_zero]
    exact (hu.mul_right_eq_zero).1 h1
  have hdom : IsDomain Γ(W, W.basicOpen f) := by
    have := hd x
    exact Function.Injective.isDomain _ hinj
  refine ⟨W.basicOpen f, hfx, hV₂.basicOpen f, hV₀V₂.trans hV₂U, hdom,
    fun a => (W.presheaf.map (homOfLE hV₀V₂).op).hom (e₂ a),
    fun a => (germ_map_homOfLE hV₀V₂ hfx _).trans (he₂ a), by dsimp only; rw [he₂0, map_one],
    fun a b => by dsimp only; rw [he₂add, map_mul], fun a₁ h₁ z hz => ?_, fun a z hz => ?_⟩
  · dsimp only
    rw [germ_map_homOfLE hV₀V₂ hz]
    exact he₂rad a₁ h₁ z _
  · dsimp only
    have hx' := (germ_map_homOfLE hV₀V₂ hfx (e₂ a)).trans (he₂ a)
    have hne : (W.presheaf.map (homOfLE hV₀V₂).op).hom (e₂ a) ≠ 0 := fun h =>
      nonZeroDivisors.ne_zero (C.mono_mem a) (by rw [← hx', h, map_zero])
    have := hd z
    exact mem_nonZeroDivisors_of_ne_zero fun h =>
      hne (germ_injective_of_isAffineOpen (hV₂.basicOpen f) hz (h.trans (map_zero _).symm))

end Spread

end Singularity
