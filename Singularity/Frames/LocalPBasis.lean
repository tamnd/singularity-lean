/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorLocus
import Singularity.Frames.ChainConditionsIntegral
import Singularity.Frames.StableBasicOpen

/-!
# A local `p`-basis spreads to a torus stable neighbourhood

For Statement P (node SG0V10110G), item PC.9, on issue #1432. Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `V` an affine open set of `X` with graded sections, and `r` a family of homogeneous sections on `V` whose germs at `x` are a `p`-basis of the stalk at `x`: every germ at `x` is a sum `∑_c g_c^p r^c` over `c ∈ {0, …, p - 1}^n`. Then there is a homogeneous section `t` on `V`, a unit at `x`, such that the germs of `r` are a `p`-basis in this sense at every point of `D(t)`. So `r` is a local `p`-basis (`LinkFrame.IsLocalPBasis`) of the torus stable open set `D(t)`.

Let `R` be the ring of sections on `V` and `M = R^p[r]`. The images of `M` and of the ideal `𝔟` of the `s` with `s^p R ⊆ M` in the function field are graded, since `(∑ b_ℓ)^p = ∑ b_ℓ^p` and the homogeneous parts of `s^p a` have the distinct weights `pℓ + μ`. As `k` is F-finite and `X` is of finite type over `k`, `R` is a finite module over `R^p` (`finite_frobeniusPushforward_sections`). Clearing denominators at `x` for finitely many generators gives an `s ∈ 𝔟` that is a unit at `x`, hence a homogeneous `t ∈ 𝔟` that is a unit at `x` (`LinkFrame.exists_homogeneous_mem_basicOpen`). At `z ∈ D(t)` a germ is `a / v = (v t)^(-p) t^p a v^(p - 1)` with `t^p a v^(p - 1) ∈ M`. That the stalk at `x` has such a homogeneous `p`-basis `r` is a separate input.

## Main definitions

* `Singularity.frobeniusColon p M`: the ideal of the `s` with `s^p R ⊆ M`.

## Main results

* `Singularity.isGradedBy_frobeniusAdjoin`: `R^p[r]` has graded image for homogeneous `r`.
* `Singularity.isGradedBy_frobeniusColon`: so has the ideal of the `s` with `s^p R ⊆ M`, for `M` with graded image.
* `LinkFrame.exists_basicOpen_frobeniusAdjoin_stalk`: a `p`-basis of the stalk at `x` by homogeneous sections is a `p`-basis of the stalks on `D(t)` for a homogeneous `t` that is a unit at `x`.
* `LinkFrame.StableOpen.exists_isLocalPBasis_basicOpen`: the same on a chart of a torus stable open set, as a local `p`-basis of the frame restricted to `D(t)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Finset Singularity.Algebra Singularity.Algebra.FrobeniusPushforward

universe u

namespace Singularity

section Graded

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The ideal of the elements `s` with `s^p a ∈ M` for every `a`. -/
def frobeniusColon (M : Subring R) : Ideal R where
  carrier := {s | ∀ a, s ^ p * a ∈ M}
  add_mem' {s s'} hs hs' a := by
    rw [add_pow_char, add_mul]
    exact add_mem (hs a) (hs' a)
  zero_mem' a := by
    rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    exact zero_mem _
  smul_mem' c s hs a := by
    rw [smul_eq_mul, mul_pow, mul_comm (c ^ p), mul_assoc]
    exact hs _

variable {p}

theorem mem_frobeniusColon {M : Subring R} {s : R} : s ∈ frobeniusColon p M ↔ ∀ a, s ^ p * a ∈ M :=
  Iff.rfl

variable {L : Type*} [Field L] {r : ℕ} {W : (Fin r → ℤ) → AddSubgroup L} (hW : IsWeightFamily W)
  {ψ : R →+* L} (hψ : Function.Injective ψ) (hR : IsGradedBy W ψ.range.toAddSubgroup)
include hW hψ hR

omit [Fact p.Prime] [CharP R p] hψ hR in
private theorem mem_weight_taylorMonomial {ι : Type*} [Fintype ι] {y : ι → R}
    {m : ι → Fin r → ℤ} (hy : ∀ i, ψ (y i) ∈ W (m i)) (e : ι → ℕ) :
    ψ (taylorMonomial y e) ∈ W (∑ l, (e l : ℤ) • m l) := by
  classical
  rw [taylorMonomial, map_prod]
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simpa using hW.one_mem
  | insert l s hl ih =>
    rw [prod_insert hl, sum_insert hl, map_pow]
    exact hW.mul_mem (hW.pow_mem (hy l) _) ih

/-- **`R^p[y]` is graded** (item PC.9). Let `ψ : R → L` be injective with graded image, and `y` a finite family of elements of `R` with homogeneous images. Then the subring of the sums `∑_c g_c^p y^c` has graded image: the homogeneous parts of `ψ(g_c)` give `ψ(g_c)^p = ∑ ψ(b_ℓ)^p`, a sum of homogeneous images of elements `b_ℓ^p y^c`. -/
theorem isGradedBy_frobeniusAdjoin {ι : Type*} [Fintype ι] [DecidableEq ι] {y : ι → R}
    (hy : ∀ i, ∃ m, ψ (y i) ∈ W m) :
    IsGradedBy W ((frobeniusAdjoin p y).toAddSubgroup.map ψ.toAddMonoidHom) := by
  have := charP_of_injective_ringHom hψ p
  choose m hm using hy
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rintro _ ⟨q, ⟨g, rfl⟩, rfl⟩
  change ψ (∑ c, _) ∈ _
  rw [map_sum]
  refine sum_mem fun c _ => ?_
  rw [map_mul, map_pow]
  have hg : ψ (g c) ∈ ⨆ ℓ, ψ.range.toAddSubgroup ⊓ W ℓ := by
    rw [← hR]
    exact ⟨g c, rfl⟩
  refine AddSubgroup.iSup_induction _ hg (C := fun q => q ^ p * ψ (taylorMonomial y
    fun l => (c l : ℕ)) ∈ ⨆ ℓ, (frobeniusAdjoin p y).toAddSubgroup.map ψ.toAddMonoidHom ⊓ W ℓ)
    (fun ℓ q hq => ?_) (by rw [zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]; exact zero_mem _)
    fun q q' hq hq' => by rw [add_pow_char, add_mul]; exact add_mem hq hq'
  obtain ⟨⟨b, rfl⟩, hb⟩ := AddSubgroup.mem_inf.1 hq
  refine AddSubgroup.mem_iSup_of_mem _ (AddSubgroup.mem_inf.2 ⟨⟨_, pow_mul_mem_frobeniusAdjoin p b
    (taylorMonomial_mem_frobeniusAdjoin p y fun l => (c l : ℕ)), ?_⟩,
    hW.mul_mem (hW.pow_mem hb p) (mem_weight_taylorMonomial hW hm _)⟩)
  change ψ (_ * _) = _
  rw [map_mul, map_pow]

/-- **The Frobenius colon of a graded subring is graded** (item PC.9). Let `ψ : R → L` be injective with graded image and `M` a subring with graded image. Then the ideal of the `s` with `s^p R ⊆ M` has graded image. For `s = ∑ b_ℓ` with homogeneous parts `b_ℓ` and a homogeneous `d` of weight `μ`, the element `s^p d = ∑ b_ℓ^p d` of `M` has its parts in the distinct weights `pℓ + μ`, so each `b_ℓ^p d` lies in `M`. -/
theorem isGradedBy_frobeniusColon (hind : iSupIndep W) {M : Subring R}
    (hM : IsGradedBy W (M.toAddSubgroup.map ψ.toAddMonoidHom)) :
    IsGradedBy W ((frobeniusColon p M).toAddSubgroup.map ψ.toAddMonoidHom) := by
  classical
  have hdec : ∀ s, ∃ (F : Finset (Fin r → ℤ)) (b : (Fin r → ℤ) → R), (∀ ℓ, ψ (b ℓ) ∈ W ℓ) ∧
      s = ∑ ℓ ∈ F, b ℓ := fun s => by
    have hs : ψ s ∈ ⨆ ℓ, ψ.range.toAddSubgroup ⊓ W ℓ := by
      rw [← hR]
      exact ⟨s, rfl⟩
    obtain ⟨F, v, hv, hsv⟩ := exists_finset_sum_of_mem_iSup hs
    choose b hb using fun ℓ => RingHom.mem_range.1 (AddSubgroup.mem_inf.1 (hv ℓ)).1
    refine ⟨F, b, fun ℓ => (hb ℓ) ▸ (AddSubgroup.mem_inf.1 (hv ℓ)).2, hψ ?_⟩
    rw [map_sum, hsv]
    exact sum_congr rfl fun ℓ _ => (hb ℓ).symm
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨F, b, hb, rfl⟩ := hdec s
  change ψ (∑ ℓ ∈ F, b ℓ) ∈ _
  rw [map_sum]
  refine sum_mem fun ℓ hℓ => AddSubgroup.mem_iSup_of_mem ℓ
    (AddSubgroup.mem_inf.2 ⟨⟨b ℓ, mem_frobeniusColon.2 fun a => ?_, rfl⟩, hb ℓ⟩)
  obtain ⟨G, d, hd, rfl⟩ := hdec a
  rw [mul_sum]
  refine sum_mem fun μ _ => ?_
  have hsd := mem_frobeniusColon.1 hs (d μ)
  rw [sum_pow_char, sum_mul, ← add_sum_erase F (fun ℓ' => b ℓ' ^ p * d μ) hℓ] at hsd
  have hmem : ∀ ℓ', ψ (b ℓ' ^ p * d μ) ∈ W ((p : ℤ) • ℓ' + μ) := fun ℓ' => by
    rw [map_mul, map_pow]
    exact hW.mul_mem (hW.pow_mem (hb ℓ') p) (hd μ)
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hv : -ψ (∑ ℓ' ∈ F.erase ℓ, b ℓ' ^ p * d μ) ∈
      ⨆ (ν) (_ : ν ≠ (p : ℤ) • ℓ + μ), W ν := by
    rw [map_sum]
    exact neg_mem (sum_mem fun ℓ' hℓ' => AddSubgroup.mem_iSup_of_mem _
      (AddSubgroup.mem_iSup_of_mem (fun h => ne_of_mem_erase hℓ'
        (smul_right_injective _ hp (add_right_cancel h))) (hmem ℓ')))
  have huv : ψ (b ℓ ^ p * d μ) - -ψ (∑ ℓ' ∈ F.erase ℓ, b ℓ' ^ p * d μ) ∈
      M.toAddSubgroup.map ψ.toAddMonoidHom := by
    refine ⟨_, hsd, ?_⟩
    change ψ _ = _
    rw [sub_neg_eq_add, map_add]
  obtain ⟨q, hq, hqe⟩ := IsWeightFamily.mem_of_isGradedBy hind hM (hmem ℓ) hv huv
  rwa [← hψ hqe]

end Graded

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **A `p`-basis of a stalk spreads to a basic open set** (item PC.9). Let `k` be F-finite, `V` an affine open set with graded sections and `r` homogeneous sections on `V` whose germs at `x` are a `p`-basis of the stalk: every germ at `x` is `∑_c g_c^p r^c`. Then there is a homogeneous section `t` on `V`, a unit at `x`, such that the same holds at every point of `D(t)`. The finitely many generators whose denominators are cleared at `x` exist because `k` is F-finite and `X` is of finite type over `k`, so `R` is finite over `R^p`. -/
theorem exists_basicOpen_frobeniusAdjoin_stalk (hk : IsFFiniteField k p) (V : A.X.affineOpens)
    {x : A.X} (hx : x ∈ (V : A.X.Opens))
    (hV : IsGradedBy A.weight (sectionsToFunctionField (V : A.X.Opens) x hx).range.toAddSubgroup)
    {n : Type*} [Fintype n] [DecidableEq n] (r : n → Γ(A.X, V))
    (hr : ∀ i, ∃ m, sectionsToFunctionField (V : A.X.Opens) x hx (r i) ∈ A.weight m)
    (hbasis : ∀ f : A.X.presheaf.stalk x, ∃ g : (n → Fin p) → A.X.presheaf.stalk x,
      f = ∑ c, g c ^ p * taylorMonomial (fun i => (A.X.presheaf.germ _ x hx).hom (r i))
        fun l => (c l : ℕ)) :
    ∃ t : Γ(A.X, V), (∃ m, sectionsToFunctionField (V : A.X.Opens) x hx t ∈ A.weight m) ∧
      x ∈ A.X.basicOpen t ∧ ∀ z (hz : z ∈ A.X.basicOpen t) (f : A.X.presheaf.stalk z),
        ∃ g : (n → Fin p) → A.X.presheaf.stalk z, f = ∑ c, g c ^ p * taylorMonomial
          (fun i => (A.X.presheaf.germ _ z (A.X.basicOpen_le t hz)).hom (r i)) fun l => (c l : ℕ) := by
  classical
  have : CharP Γ(A.X, V) p := charP_sections k A.toBase hx
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hψ := sectionsToFunctionField_injective (V : A.X.Opens) x hx
  have hgerm : ∀ z (hz : z ∈ (V : A.X.Opens)), Function.Injective (A.X.presheaf.germ _ z hz).hom :=
    fun z hz a b h => sectionsToFunctionField_injective _ z hz (by
      change algebraMap _ _ _ = algebraMap _ _ _
      rw [h])
  have hT : ∀ z (hz : z ∈ (V : A.X.Opens)) (c : n → Fin p), (A.X.presheaf.germ _ z hz).hom
      (taylorMonomial r fun l => (c l : ℕ)) =
        taylorMonomial (fun i => (A.X.presheaf.germ _ z hz).hom (r i)) fun l => (c l : ℕ) :=
    fun z hz c => by simp only [taylorMonomial, map_prod, map_pow]
  -- Step 1: a section `s` with `s^p R ⊆ R^p[r]` that is a unit at `x`.
  let : Algebra Γ(A.X, V) (A.X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨x, hx⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk x) (V.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    V.2.isLocalization_stalk ⟨x, hx⟩
  have hw : ∀ a : Γ(A.X, V), ∃ w ∈ (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      w ^ p * a ∈ frobeniusAdjoin p r := fun a => by
    obtain ⟨g, hg⟩ := hbasis ((A.X.presheaf.germ _ x hx).hom a)
    obtain ⟨⟨w, hw⟩, hwg⟩ := IsLocalization.exist_integer_multiples
      (V.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl univ g
    choose h hh using fun c => hwg c (mem_univ c)
    have hh' : ∀ c, (A.X.presheaf.germ _ x hx).hom (h c) =
        (A.X.presheaf.germ _ x hx).hom w * g c := fun c => (hh c).trans (Algebra.smul_def _ _)
    refine ⟨w, hw, h, hgerm x hx ?_⟩
    rw [map_mul, map_pow, hg, mul_sum, map_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_mul, map_pow, hT, hh', mul_pow, mul_assoc]
  choose w hwI hwM using hw
  have := finite_frobeniusPushforward_sections k hk A.toBase V.2 (p := p)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Γ(A.X, V)) (M := FrobeniusPushforward Γ(A.X, V) p)
  have hs : ∏ y ∈ S, w ((of _ p).symm y) ∈ frobeniusColon p (frobeniusAdjoin p r) := by
    refine mem_frobeniusColon.2 fun a => ?_
    suffices h : ∀ y ∈ Submodule.span Γ(A.X, V) (S : Set (FrobeniusPushforward Γ(A.X, V) p)),
        (∏ y ∈ S, w ((of _ p).symm y)) ^ p * (of _ p).symm y ∈ frobeniusAdjoin p r from
      h (of _ p a) (by rw [hS]; trivial)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rw [← mul_prod_erase S (fun y => w ((of _ p).symm y)) hy, mul_pow, mul_comm (w _ ^ p),
        mul_assoc]
      exact pow_mul_mem_frobeniusAdjoin p _ (hwM _)
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [map_add, mul_add]; exact add_mem h h'
    | smul c y _ h => rw [symm_smul, mul_left_comm]; exact pow_mul_mem_frobeniusAdjoin p c h
  have hxs : x ∈ A.X.basicOpen (∏ y ∈ S, w ((of _ p).symm y)) :=
    (Scheme.mem_basicOpen _ _ _ hx).2 (IsLocalization.map_units (A.X.presheaf.stalk x)
      ⟨_, Submonoid.prod_mem _ fun y _ => hwI _⟩)
  -- Step 2: a homogeneous such section.
  have hM := isGradedBy_frobeniusAdjoin A.isWeightFamily hψ hV hr (p := p)
  obtain ⟨t, htI, ht, hxt⟩ := exists_homogeneous_mem_basicOpen V hx
    (isGradedBy_frobeniusColon A.isWeightFamily hψ hV A.independent hM) hs hxs
  refine ⟨t, ht, hxt, fun z hz f => ?_⟩
  -- Step 3: a germ at a point of `D(t)`.
  have hzV : z ∈ (V : A.X.Opens) := A.X.basicOpen_le t hz
  let : Algebra Γ(A.X, V) (A.X.presheaf.stalk z) :=
    TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨z, hzV⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk z) (V.2.primeIdealOf ⟨z, hzV⟩).asIdeal :=
    V.2.isLocalization_stalk ⟨z, hzV⟩
  have : CharP (A.X.presheaf.stalk z) p := charP_of_injective_ringHom (hgerm z hzV) p
  set G := (A.X.presheaf.germ _ z hzV).hom
  obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective
    (V.2.primeIdealOf ⟨z, hzV⟩).asIdeal.primeCompl f
  obtain ⟨u, hu⟩ := (IsLocalization.map_units (A.X.presheaf.stalk z) v).mul
    ((Scheme.mem_basicOpen _ _ _ hzV).1 hz)
  have hm : IsLocalization.mk' (A.X.presheaf.stalk z) a v * G v = G a :=
    IsLocalization.mk'_spec _ _ _
  have he : (u : A.X.presheaf.stalk z) ^ p * IsLocalization.mk' (A.X.presheaf.stalk z) a v =
      G (t ^ p * (a * (v : Γ(A.X, V)) ^ (p - 1))) := by
    have hu' : (u : A.X.presheaf.stalk z) = G v * G t := hu
    rw [hu', mul_pow, ← mul_pow_sub_one (Fact.out : p.Prime).ne_zero (G v)]
    simp only [map_mul, map_pow]
    rw [← hm]
    ring
  have hf : IsLocalization.mk' (A.X.presheaf.stalk z) a v =
      (↑u⁻¹ : A.X.presheaf.stalk z) ^ p * G (t ^ p * (a * (v : Γ(A.X, V)) ^ (p - 1))) := by
    rw [← he, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  dsimp only
  rw [hf]
  exact mem_frobeniusAdjoin.1 (pow_mul_mem_frobeniusAdjoin p _
    (map_mem_frobeniusAdjoin p G (mem_frobeniusColon.1 htI _)))

/-- **A local `p`-basis on a torus stable basic open set** (item PC.9). Let `k` be F-finite, `W` a torus stable open set, `x ∈ W`, and `r` homogeneous sections on the chart of `W` at `x` whose germs at `x` are a `p`-basis of the stalk: every germ at `x` is `∑_c g_c^p r^c`. Then for a homogeneous section `t` on the chart that is a unit at `x`, the images of `r` in the function field are a local `p`-basis of the frame restricted to the torus stable open set `D(t)` (`StableOpen.basicOpen`). -/
theorem StableOpen.exists_isLocalPBasis_basicOpen (hk : IsFFiniteField k p) (W : A.StableOpen)
    {x : A.X} (hx : x ∈ W.U) {n : Type*} [Fintype n] [DecidableEq n]
    (r : n → Γ(A.X, W.chart x hx))
    (hr : ∀ i, ∃ m,
      sectionsToFunctionField (W.chart x hx : A.X.Opens) x (W.mem_chart x hx) (r i) ∈ A.weight m)
    (hbasis : ∀ f : A.X.presheaf.stalk x, ∃ g : (n → Fin p) → A.X.presheaf.stalk x,
      f = ∑ c, g c ^ p * taylorMonomial
        (fun i => (A.X.presheaf.germ _ x (W.mem_chart x hx)).hom (r i)) fun l => (c l : ℕ)) :
    ∃ t ht hxt, (A.restrictOpen (W.basicOpen hx t ht hxt)).IsLocalPBasis p fun i =>
      (W.basicOpen hx t ht hxt).fieldEquiv
        (sectionsToFunctionField (W.chart x hx : A.X.Opens) x (W.mem_chart x hx) (r i)) := by
  obtain ⟨t, ht, hxt, hloc⟩ := exists_basicOpen_frobeniusAdjoin_stalk hk (W.chart x hx)
    (W.mem_chart x hx) (W.graded x hx) r hr hbasis
  refine ⟨t, ht, hxt, fun (z : (W.basicOpen hx t ht hxt).U.toScheme) => ?_⟩
  have hz : (W.basicOpen hx t ht hxt).U.ι z ∈ A.X.basicOpen t := (W.basicOpen hx t ht hxt).ι_mem z
  have hzV := A.X.basicOpen_le t hz
  refine ⟨fun i => ((W.basicOpen hx t ht hxt).U.ι.stalkMap z).hom
    ((A.X.presheaf.germ _ _ hzV).hom (r i)), fun i => ?_, fun f => ?_⟩
  · refine ((W.basicOpen hx t ht hxt).fieldEquiv_algebraMap z _).symm.trans ?_
    rw [sectionsToFunctionField_eq_of_mem _ (W.mem_chart x hx) hzV]
    rfl
  · obtain ⟨f', rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso ((W.basicOpen hx t ht hxt).U.ι.stalkMap z)).2 f
    obtain ⟨g, hg⟩ := hloc _ hz f'
    refine ⟨fun c => ((W.basicOpen hx t ht hxt).U.ι.stalkMap z).hom (g c), ?_⟩
    rw [hg, map_sum]
    refine sum_congr rfl fun c _ => ?_
    simp only [map_mul, map_pow, taylorMonomial, map_prod]
    rfl

end LinkFrame

end Singularity
