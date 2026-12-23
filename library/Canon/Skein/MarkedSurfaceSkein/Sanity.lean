/-
Tests for the Kauffman bracket skein module of a marked surface.
-/
import Canon.Skein.MarkedSurfaceSkein
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.HalfPlaneEmptyLink
import Canon.Lemmas.Skein.HalfPlaneInclusion
import Canon.Lemmas.Skein.HalfPlaneMarkedSurface
import Canon.Lemmas.Skein.MarkedClosed
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Lemmas.Skein.MarkedLinkStack
import Canon.Lemmas.Skein.MarkedRetraction
import Canon.Models.HopfBand
import Canon.Skein.BoundaryEdgeSurface.Witnesses.DiscCharts
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the Kauffman bracket skein module of a marked surface

* Link with `Skein.MarkedSkeinModule`: the two have the same underlying type, the same classes
  of links and the same module structure.
* The bounded thickening: every class is that of a link in `F × (-1, 1)`, links there are
  isotopic in `F × ℝ` exactly when they are isotopic through links there, and they span.
* Presentation: isotopic links have the same class, the classes satisfy the two Kauffman bracket
  skein relations, they span the module, and a function on links with these three properties
  extends in exactly one way to a linear map (the universal property).
* Without marked points the module is the Kauffman bracket skein module of the thickened
  surface.
* The module is not zero: when `A + A⁻¹ = 1` there is a linear functional with value `1` on
  every link, so no class of a link is zero; when `A ^ 4 = -1` there is a linear functional
  giving the coefficient of the empty link, so the class of the empty link is not zero and is
  not the class of a non-empty link.
* Values in the thickened half-plane with the two marked points `(0, -1)` and `(0, 1)`: the
  class of a trivial framed knot is `-(A² + A⁻²)` times the class of the empty link, the class
  of an arc joining the two marked points together with a trivial framed knot is that multiple
  of the class of the arc, the class of the arc is not zero over the field with seven elements
  and is not the class of the empty link over the field with seventeen elements; for the kink,
  a framed knot with one crossing, the skein relation at its crossing and the framing relation:
  its class is `-A³` times the class of a trivial framed knot.
* Which smoothing carries `A`: at a primitive twelfth root of unity, for every skein triple of
  the half-plane without marked points, the class of `L₊` is not `A⁻¹` times the class of `L₀`
  plus `A` times the class of `L∞`.
* The empty link, isotopy and the direction of the relation of the trivial loop: over the field
  with seventeen elements the class of the empty link is not zero, and it is not `-(A² + A⁻²)`
  times the class of a trivial framed knot; in the half-plane without marked points the
  multiples of the class of the empty link form a copy of the scalars at every unit `A`, and
  over the rational numbers at `A = 2` the class of the kink is not the class of a trivial
  framed knot, although the band of the one can be deformed into the band of the other.
* Compact marked surfaces: the annulus with one marked point on each boundary circle; the closed
  unit disc with two marked points, where the class of an arc that joins them is not zero and is
  not the class of the empty link.
-/

namespace Skein.MarkedSurfaceSkeinSanity

open scoped Manifold ContDiff
open Set HalfPlaneBand

universe uF uR

section General

variable {F : Type uF} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}
  (M : MarkedSurface F B) (R : Type uR) [CommRing R] (A : Rˣ)

/-! ### The link with the skein algebra of the marked surface -/

/-- **Link with `Skein.MarkedSkeinModule`.**  The skein module of a marked surface and its
skein algebra have the same underlying type. -/
theorem coe_eq_markedSkeinModule :
    (markedSurfaceSkeinModule M R A : Type (max uF uR)) = MarkedSkeinModule M.orientation B R A :=
  rfl

/-- **Link with `Skein.MarkedSkeinModule`.**  The class of a link in the skein module is its
class in the skein algebra. -/
theorem mk_eq_markedSkeinModule_mk (L : MarkedLink (𝓡∂ 2) B) :
    markedSurfaceSkeinModule.mk M R A L = MarkedSkeinModule.mk M.orientation R A L :=
  rfl

/-- **Link with `Skein.MarkedSkeinModule`.**  The module structures agree: there is a linear
equivalence from the skein module to the skein algebra which sends the class of every link to
its class. -/
theorem exists_linearEquiv_markedSkeinModule :
    ∃ e : markedSurfaceSkeinModule M R A ≃ₗ[R] MarkedSkeinModule M.orientation B R A,
      ∀ L : MarkedLink (𝓡∂ 2) B,
        e (markedSurfaceSkeinModule.mk M R A L) = MarkedSkeinModule.mk M.orientation R A L :=
  ⟨LinearEquiv.refl R _, fun _ => rfl⟩

/-! ### The presentation -/

/-- Links that are isotopic through links of the marked surface have the same class. -/
theorem mk_eq_of_isotopic {L L' : MarkedLink (𝓡∂ 2) B} (h : L.IsotopicB L') :
    markedSurfaceSkeinModule.mk M R A L = markedSurfaceSkeinModule.mk M R A L' :=
  congrArg (fun q => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) :
    markedSurfaceSkeinModule M R A)) (Quot.sound h)

/-- The first relation: the class of a link `L` with a crossing is `A` times the class of its
`A`-smoothing `L₀` plus `A⁻¹` times the class of its `B`-smoothing `L∞`. -/
theorem mk_skein {Lp L0 Li : MarkedLink (𝓡∂ 2) B} (h : MarkedLink.IsSkeinTriple M.orientation Lp L0 Li) :
    markedSurfaceSkeinModule.mk M R A Lp =
      (A : R) • markedSurfaceSkeinModule.mk M R A L0 +
        ((A⁻¹ : Rˣ) : R) • markedSurfaceSkeinModule.mk M R A Li := by
  have hx : Finsupp.single (MarkedLinkClass.mk Lp) (1 : R) -
      (A : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk Li) 1 ∈
      Submodule.span R (markedSkeinRelators M.orientation B R A) :=
    Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The second relation: the class of the union of a link `L` and a trivial loop away from `L`
is `-(A² + A⁻²)` times the class of `L`. -/
theorem mk_trivialUnion {L L' : MarkedLink (𝓡∂ 2) B} (h : MarkedLink.IsTrivialUnion M.orientation L L') :
    markedSurfaceSkeinModule.mk M R A L' =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        markedSurfaceSkeinModule.mk M R A L := by
  have hx : Finsupp.single (MarkedLinkClass.mk L') (1 : R) +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Finsupp.single (MarkedLinkClass.mk L) 1 ∈
      Submodule.span R (markedSkeinRelators M.orientation B R A) :=
    Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg] at h0
  exact h0.trans (neg_smul _ _).symm

/-- The classes of the links span the skein module. -/
theorem span_range_mk :
    Submodule.span R (Set.range (markedSurfaceSkeinModule.mk M R A (B := B))) = ⊤ := by
  have h : Set.range (markedSurfaceSkeinModule.mk M R A (B := B)) =
      Set.range fun q : MarkedLinkClass (𝓡∂ 2) B => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) :
        (MarkedLinkClass (𝓡∂ 2) B →₀ R) ⧸ Submodule.span R (markedSkeinRelators M.orientation B R A)) := by
    ext x
    constructor
    · rintro ⟨L, rfl⟩
      exact ⟨MarkedLinkClass.mk L, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨L, rfl⟩ := MarkedLinkClass.mk_surjective q
      exact ⟨L, rfl⟩
  exact (congrArg (Submodule.span R) h).trans (RelatorAlgebra.span_range_mk_single _)

/-- **The universal property.**  A function on the links of the marked surface with values in
an `R`-module which takes the same value on isotopic links and satisfies the two Kauffman
bracket skein relations extends in exactly one way to an `R`-linear map on the skein module. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module R N]
    (f : MarkedLink (𝓡∂ 2) B → N)
    (hiso : ∀ L L' : MarkedLink (𝓡∂ 2) B, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : MarkedLink (𝓡∂ 2) B, MarkedLink.IsSkeinTriple M.orientation Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : MarkedLink (𝓡∂ 2) B, MarkedLink.IsTrivialUnion M.orientation L L' →
      f L' = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • f L) :
    ∃! φ : markedSurfaceSkeinModule M R A →ₗ[R] N,
      ∀ L, φ (markedSurfaceSkeinModule.mk M R A L) = f L := by
  obtain ⟨φ, hφ⟩ := MarkedSkeinModule.exists_lift M.orientation R A f hiso hskein htriv
  refine ⟨φ, hφ, fun ψ hψ => LinearMap.ext_on (span_range_mk M R A) ?_⟩
  rintro _ ⟨L, rfl⟩
  exact (hψ L).trans (hφ L).symm

/-- **Without marked points** the skein module of the marked surface `(F, ∅)` is the Kauffman
bracket skein module of the thickened surface: there is a linear equivalence which sends the
class of every link of `(F, ∅)` to the class of the framed link with the same points. -/
theorem exists_linearEquiv_skeinModule (M₀ : MarkedSurface F (∅ : Set F)) :
    ∃ e : markedSurfaceSkeinModule M₀ R A ≃ₗ[R]
        SkeinModule (thickenedOrientation M₀.orientation) R A,
      ∀ (L : MarkedLink (𝓡∂ 2) (∅ : Set F)) (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (K : Set (F × ℝ)) = L.1 →
          e (markedSurfaceSkeinModule.mk M₀ R A L) =
            SkeinModule.mk (thickenedOrientation M₀.orientation) R A K := by
  obtain ⟨e, he, -⟩ := Skein.exists_linearEquiv_skeinModule M₀.orientation R A
  exact ⟨e, he⟩

/-! ### The module is not zero -/

/-- When `A + A⁻¹ = 1` there is a linear functional on the skein module with value `1` on the
class of every link. -/
theorem exists_augmentation (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : markedSurfaceSkeinModule M R A →ₗ[R] R,
      ∀ L : MarkedLink (𝓡∂ 2) B, ε (markedSurfaceSkeinModule.mk M R A L) = 1 :=
  ⟨RelatorFunctional.lift _ _ (linearCombination_one_of_mem_markedSkeinRelators M.orientation B hA),
    fun _ => (RelatorFunctional.lift_mk_single _ _ _).trans (mul_one 1)⟩

/-- When `A + A⁻¹ = 1` and the ground ring is not trivial, the class of a link is not zero. -/
theorem mk_ne_zero [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (L : MarkedLink (𝓡∂ 2) B) :
    markedSurfaceSkeinModule.mk M R A L ≠ 0 := by
  obtain ⟨ε, hε⟩ := exists_augmentation M R A (B := B) hA
  intro h
  have h1 := hε L
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- When `A ^ 4 = -1` there is a linear functional on the skein module with value `1` on the
class of the empty link and `0` on the class of every non-empty link. -/
theorem exists_emptyCoefficient (hA : (A : R) ^ 4 = -1) :
    ∃ ε : markedSurfaceSkeinModule M R A →ₗ[R] R,
      ε (markedSurfaceSkeinModule.mk M R A (MarkedLink.empty (𝓡∂ 2) B)) = 1 ∧
        ∀ L : MarkedLink (𝓡∂ 2) B, L.1.Nonempty → ε (markedSurfaceSkeinModule.mk M R A L) = 0 := by
  refine ⟨(Submodule.span R (markedSkeinRelators M.orientation B R A)).liftQ (Finsupp.lapply 1)
    (Submodule.span_le.2 fun x hx => apply_one_of_mem_markedSkeinRelators M.orientation B hA x hx), ?_,
    fun L hL => ?_⟩
  · exact Finsupp.single_eq_same
  · have hne : (1 : MarkedLinkClass (𝓡∂ 2) B) ≠ MarkedLinkClass.mk L := fun h =>
      hL.ne_empty ((MarkedLinkClass.mk_eq_one_iff L).1 h.symm)
    exact Finsupp.single_eq_of_ne hne

/-- When `A ^ 4 = -1` and the ground ring is not trivial, the class of the empty link is not
zero, and the class of a non-empty link is not the class of the empty link. -/
theorem mk_empty_ne_zero_and_mk_ne_mk_empty [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    markedSurfaceSkeinModule.mk M R A (MarkedLink.empty (𝓡∂ 2) B) ≠ 0 ∧
      ∀ L : MarkedLink (𝓡∂ 2) B, L.1.Nonempty →
        markedSurfaceSkeinModule.mk M R A L ≠
          markedSurfaceSkeinModule.mk M R A (MarkedLink.empty (𝓡∂ 2) B) := by
  obtain ⟨ε, hε, hε'⟩ := exists_emptyCoefficient M R A (B := B) hA
  refine ⟨fun h => ?_, fun L hL h => ?_⟩
  · rw [h, map_zero] at hε
    exact zero_ne_one hε
  · have h1 := hε' L hL
    rw [h, hε] at h1
    exact one_ne_zero h1

/-! ### The slab `F × (-1, 1)`

The module is defined on `F × ℝ`; the following tests give back the reading in a bounded
thickening: every class is that of a link in the slab, links in the slab isotopic in `F × ℝ` are
isotopic through links in the slab, and the links in the slab span the module. -/

/-- The set of points of the slab `F × (-1, 1)`. -/
def slab : Set (F × ℝ) := Set.univ ×ˢ Set.Ioo (-1 : ℝ) 1

/-- An isotopy through links of the marked surface that stay in the slab. -/
def IsSlabIsotopy (L L' : MarkedLink (𝓡∂ 2) B) : Prop :=
  ∃ (n m : ℕ) (c : ℝ → Fin n → ℝ × ℝ → F × ℝ) (a : ℝ → Fin m → ℝ × ℝ → F × ℝ),
    IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsMarkedLinkParam (𝓡∂ 2) B (c u) (a u) ∧
      bandSystemSet (c u) (a u) ⊆ slab) ∧
    L.1 = bandSystemSet (c 0) (a 0) ∧ L'.1 = bandSystemSet (c 1) (a 1)

/-- The height change `t ↦ down (up t)`, onto heights between `-1` and `0`. -/
noncomputable def squeeze (t : ℝ) : ℝ := Height.down (Height.up t)

theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  Height.contDiff_down.comp Height.contDiff_up

theorem deriv_squeeze_pos (t : ℝ) : 0 < deriv squeeze t :=
  Height.deriv_down_comp_up_pos t

theorem mem_slab_squeeze (p : F × ℝ) : Prod.map id squeeze p ∈ slab (F := F) :=
  ⟨trivial, Height.neg_one_lt_down_up _, (Height.down_up_neg _).trans one_pos⟩

/-- The link squeezed into the slab. -/
def squeezeLink (L : MarkedLink (𝓡∂ 2) B) : MarkedLink (𝓡∂ 2) B :=
  ⟨Prod.map id squeeze '' L.1, L.2.prodMap_id contDiff_squeeze deriv_squeeze_pos⟩

/-- The straight family from the identity to the squeeze carries a link to the squeezed one; if
the link lies in the slab, so does the whole family. -/
theorem exists_squeeze_isotopy (L : MarkedLink (𝓡∂ 2) B) :
    L.IsotopicB (squeezeLink L) ∧ (L.1 ⊆ slab → IsSlabIsotopy L (squeezeLink L)) := by
  obtain ⟨n, m, c, a, hP, e⟩ := L.2
  have hs := TangleStack.isSmoothBandDeformation_push (TangleStack.isSmoothBandDeformation_const hP.1)
    (Hf := Height.mix id squeeze) (Height.contDiff_mix contDiff_id contDiff_squeeze)
  have hd : ∀ u t, 0 < deriv (Height.mix id squeeze u) t := fun u t =>
    Height.deriv_mix_pos differentiable_id (contDiff_squeeze.differentiable (by simp))
      Height.deriv_id_pos deriv_squeeze_pos u t
  have hu : ∀ u, IsMarkedLinkParam (𝓡∂ 2) B (fun i => Prod.map id (Height.mix id squeeze u) ∘ c i)
      (fun j => Prod.map id (Height.mix id squeeze u) ∘ a j) := fun u =>
    hP.prodMap_id (Height.contDiff_mix_apply contDiff_id contDiff_squeeze u) (hd u)
  have e0 : L.1 = bandSystemSet (fun i => Prod.map id (Height.mix id squeeze 0) ∘ c i)
      (fun j => Prod.map id (Height.mix id squeeze 0) ∘ a j) := by
    rw [TangleStack.bandSystemSet_comp, ← e,
      show Height.mix id squeeze 0 = id from funext (Height.mix_zero _ _), Prod.map_id, image_id]
  have e1 : (squeezeLink L).1 = bandSystemSet (fun i => Prod.map id (Height.mix id squeeze 1) ∘ c i)
      (fun j => Prod.map id (Height.mix id squeeze 1) ∘ a j) := by
    rw [TangleStack.bandSystemSet_comp, ← e,
      show Height.mix id squeeze 1 = squeeze from funext (Height.mix_one _ _)]
    rfl
  refine ⟨⟨n, m, _, _, hs, fun u _ => hu u, e0, e1⟩,
    fun hL => ⟨n, m, _, _, hs, fun u _ => ⟨hu u, ?_⟩, e0, e1⟩⟩
  rw [TangleStack.bandSystemSet_comp, ← e]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨-, h1, h2⟩ := hL hp
  refine ⟨trivial, ?_, ?_⟩
  · have h := Height.lt_mix (h₀ := id) (h₁ := squeeze) (t := p.2) h1 (Height.neg_one_lt_down_up _) u
    simp only [mul_neg, mul_one, neg_sub, Prod.map_snd] at h ⊢
    linarith
  · have h := Height.mix_lt (h₀ := id) (h₁ := squeeze) (t := p.2) h2
      ((Height.down_up_neg _).trans one_pos) u
    simp only [mul_one, Prod.map_snd] at h ⊢
    linarith

/-- Squeezed isotopic links are isotopic inside the slab. -/
theorem isSlabIsotopy_squeezeLink {L L' : MarkedLink (𝓡∂ 2) B} (h : L.IsotopicB L') :
    IsSlabIsotopy (squeezeLink L) (squeezeLink L') := by
  obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := h
  refine ⟨n, m, fun u i => Prod.map id squeeze ∘ c u i, fun u j => Prod.map id squeeze ∘ a u j,
    TangleStack.isSmoothBandDeformation_push hs (Hf := fun _ => squeeze)
      (contDiff_squeeze.comp contDiff_snd),
    fun u hu => ⟨(hP u hu).prodMap_id contDiff_squeeze deriv_squeeze_pos, ?_⟩, ?_, ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
    rintro _ ⟨p, -, rfl⟩
    exact mem_slab_squeeze p
  · rw [TangleStack.bandSystemSet_comp, ← e0]
    rfl
  · rw [TangleStack.bandSystemSet_comp, ← e1]
    rfl

/-- **Isotopy in the bounded thickening.**  Links in the slab have the same class in `F × ℝ`
exactly when they are isotopic through links in the slab. -/
theorem mk_eq_mk_iff_slab {L L' : MarkedLink (𝓡∂ 2) B} (hL : L.1 ⊆ slab) (hL' : L'.1 ⊆ slab) :
    MarkedLinkClass.mk L = MarkedLinkClass.mk L' ↔
      Relation.EqvGen (IsSlabIsotopy (F := F) (B := B)) L L' := by
  constructor
  · intro h
    have hg := Quot.eqvGen_exact h
    clear h
    have h' : Relation.EqvGen (IsSlabIsotopy (F := F) (B := B)) (squeezeLink L) (squeezeLink L') := by
      clear hL hL'
      induction hg with
      | rel x y hxy => exact .rel _ _ (isSlabIsotopy_squeezeLink hxy)
      | refl x => exact .refl _
      | symm x y _ ih => exact .symm _ _ ih
      | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    exact .trans _ _ _ (.rel _ _ ((exists_squeeze_isotopy L).2 hL))
      (.trans _ _ _ h' (.symm _ _ (.rel _ _ ((exists_squeeze_isotopy L').2 hL'))))
  · intro h
    clear hL hL'
    induction h with
    | rel x y hxy =>
      obtain ⟨n, m, c, a, hs, hP, e0, e1⟩ := hxy
      exact Quot.sound ⟨n, m, c, a, hs, fun u hu => (hP u hu).1, e0, e1⟩
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every link has the class of a link in the slab. -/
theorem exists_slab_representative (L : MarkedLink (𝓡∂ 2) B) :
    ∃ L' : MarkedLink (𝓡∂ 2) B, L'.1 ⊆ slab ∧
      markedSurfaceSkeinModule.mk M R A L' = markedSurfaceSkeinModule.mk M R A L := by
  refine ⟨squeezeLink L, ?_, (mk_eq_of_isotopic M R A (exists_squeeze_isotopy L).1).symm⟩
  rintro _ ⟨p, -, rfl⟩
  exact mem_slab_squeeze p

/-- **The bounded thickening spans.**  The classes of the links in `F × (-1, 1)` span the skein
module. -/
theorem span_range_mk_slab :
    Submodule.span R (markedSurfaceSkeinModule.mk M R A (B := B) '' {L | L.1 ⊆ slab}) = ⊤ := by
  refine eq_top_iff.2 ((span_range_mk M R A).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨L, rfl⟩
  obtain ⟨L', hL', e⟩ := exists_slab_representative M R A L
  exact ⟨L', hL', e⟩

end General

section HalfPlane

attribute [local instance] Manifold.HalfPlane.t2Space Manifold.HalfPlane.secondCountableTopology

/-! ### Values in the thickened half-plane -/

/-- The class of a trivial framed knot, the image of the standard flat annulus under the
coordinate ball of the thickened closed half-plane, is `-(A² + A⁻²)` times the class of the
empty link, whatever the marked points. -/
theorem mk_trivialKnot (R : Type*) [CommRing R] (A : Rˣ) {B : Set (EuclideanHalfSpace 2)}
    (hfin : B.Finite) (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A
        (⟨_, isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus⟩ :
          MarkedLink (𝓡∂ 2) B) =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A (MarkedLink.empty (𝓡∂ 2) B) :=
  mk_trivialUnion (halfPlaneMarkedSurface hfin hB) R A
    ⟨halfPlaneBall, isOrientedBall_halfPlaneBall, disjoint_empty _, (empty_union _).symm⟩

/-- The semicircular band at height `5` in the half-plane with the two marked points `(0, -1)`
and `(0, 1)`, an arc that joins the two marked points, together with a trivial framed knot away
from it, is a link of the marked surface. -/
theorem isMarkedLink_arc_union_trivialKnot :
    IsMarkedLink (𝓡∂ 2) markedPair
      ((arcBand 1 fun _ => 5) '' bandRect ∪ halfPlaneBall '' standardAnnulus) := by
  refine (isMarkedLink_arcBand_markedPair 5).union
    isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus ?_
  refine Disjoint.symm ((disjoint_image_standardBall fun q hq => ?_).mono_left
    (image_mono standardAnnulus_subset_standardBall))
  obtain ⟨p, -, rfl⟩ := hq
  rw [arcBand_snd]
  norm_num

/-- **An arc joining two marked points.**  In the half-plane with the two marked points
`(0, -1)` and `(0, 1)`, the semicircular band at height `5`, an arc that joins the two marked
points, together with a trivial framed knot away from it: the class of the union is
`-(A² + A⁻²)` times the class of the arc. -/
theorem mk_arc_union_trivialKnot (R : Type*) [CommRing R] (A : Rˣ) :
    markedSurfaceSkeinModule.mk pairMarkedHalfPlane R A
        (⟨_, isMarkedLink_arc_union_trivialKnot⟩ : MarkedLink (𝓡∂ 2) markedPair) =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        markedSurfaceSkeinModule.mk pairMarkedHalfPlane R A
          (⟨_, isMarkedLink_arcBand_markedPair 5⟩ : MarkedLink (𝓡∂ 2) markedPair) :=
  mk_trivialUnion pairMarkedHalfPlane R A
    ⟨halfPlaneBall, isOrientedBall_halfPlaneBall,
      disjoint_image_standardBall fun q hq => by
        obtain ⟨p, -, rfl⟩ := hq
        rw [arcBand_snd]
        norm_num, rfl⟩

/-- Over the field with seven elements, where the unit `3` satisfies `A + A⁻¹ = 1`, the class
of the arc joining the two marked points of the half-plane is not zero. -/
theorem mk_arc_ne_zero_zmod_seven (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) (z : ℝ) :
    markedSurfaceSkeinModule.mk pairMarkedHalfPlane (ZMod 7) A
      (⟨_, isMarkedLink_arcBand_markedPair z⟩ : MarkedLink (𝓡∂ 2) markedPair) ≠ 0 :=
  haveI : Fact (1 < 7) := ⟨by norm_num⟩
  mk_ne_zero pairMarkedHalfPlane (ZMod 7) A hA _

/-- The hypothesis of the previous test is met: the unit `3` of the field with seven elements
satisfies `A + A⁻¹ = 1`. -/
theorem exists_unit_zmod_seven :
    ∃ A : (ZMod 7)ˣ, (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 :=
  ⟨Units.mkOfMulEqOne 3 5 (by decide), by decide⟩

/-- Over the field with seventeen elements, where the unit `2` satisfies `A ^ 4 = -1`, the
class of the arc joining the two marked points of the half-plane is not the class of the empty
link. -/
theorem mk_arc_ne_mk_empty_zmod_seventeen (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1)
    (z : ℝ) :
    markedSurfaceSkeinModule.mk pairMarkedHalfPlane (ZMod 17) A
        (⟨_, isMarkedLink_arcBand_markedPair z⟩ : MarkedLink (𝓡∂ 2) markedPair) ≠
      markedSurfaceSkeinModule.mk pairMarkedHalfPlane (ZMod 17) A
        (MarkedLink.empty (𝓡∂ 2) markedPair) :=
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  (mk_empty_ne_zero_and_mk_ne_mk_empty pairMarkedHalfPlane (ZMod 17) A hA).2 _
    ((Set.nonempty_of_mem (mem_image_of_mem _
      (show ((0 : ℝ), (0 : ℝ)) ∈ bandRect from ⟨⟨le_refl 0, zero_le_one⟩, by norm_num⟩))))

/-- The hypothesis of the previous test is met: the unit `2` of the field with seventeen
elements satisfies `A ^ 4 = -1`. -/
theorem exists_unit_zmod_seventeen : ∃ A : (ZMod 17)ˣ, (A : ZMod 17) ^ 4 = -1 :=
  ⟨Units.mkOfMulEqOne 2 9 (by decide), by decide⟩

/-- **The empty link is a link.**  Over the field with seventeen elements, at a unit with
`A ^ 4 = -1`, the class of the empty link of the half-plane is not zero, whatever the marked
points: the empty link is one of the links of the marked surface, and its class is not divided
out. -/
theorem mk_empty_ne_zero_zmod_seventeen (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1)
    {B : Set (EuclideanHalfSpace 2)}
    (hfin : B.Finite) (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) (ZMod 17) A
      (MarkedLink.empty (𝓡∂ 2) B) ≠ 0 :=
  haveI : Fact (1 < 17) := ⟨by norm_num⟩
  (mk_empty_ne_zero_and_mk_ne_mk_empty (halfPlaneMarkedSurface hfin hB) (ZMod 17) A hA).1

/-- **The skein relation at an explicit crossing.**  The kink of the thickened half-plane, the
image under the coordinate ball of a framed knot of `ℝ³` with one crossing: its class is `A`
times the class of its `A`-smoothing, two unlinked trivial framed knots, plus `A⁻¹` times the
class of its `B`-smoothing, one trivial framed knot. -/
theorem mk_kink_eq_add (R : Type*) [CommRing R] (A : Rˣ) {B : Set (EuclideanHalfSpace 2)}
    (hfin : B.Finite) (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A
        (⟨_, isMarkedLink_image_halfPlaneBall B Kink.kink⟩ : MarkedLink (𝓡∂ 2) B) =
      (A : R) • markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A
          (⟨_, isMarkedLink_image_halfPlaneBall B Kink.kinkZero⟩ : MarkedLink (𝓡∂ 2) B) +
        ((A⁻¹ : Rˣ) : R) • markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A
          (⟨_, isMarkedLink_image_halfPlaneBall B Kink.kinkInfty⟩ : MarkedLink (𝓡∂ 2) B) :=
  mk_skein (halfPlaneMarkedSurface hfin hB) R A
    (isSkeinTriple_image_halfPlaneBall Kink.isSkeinTriple_kink rfl rfl rfl)

/-- **The framing relation.**  The class of the kink, a trivial framed knot with one more twist
of the framing, is `A³ (A² + A⁻²)` times the class of the empty link, that is `-A³` times the
class of a trivial framed knot, not `-A⁻³` times it. -/
theorem mk_kink (R : Type*) [CommRing R] (A : Rˣ) {B : Set (EuclideanHalfSpace 2)}
    (hfin : B.Finite) (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A
        (⟨_, isMarkedLink_image_halfPlaneBall B Kink.kink⟩ : MarkedLink (𝓡∂ 2) B) =
      ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) R A (MarkedLink.empty (𝓡∂ 2) B) :=
  mk_image_kink R A _ rfl

/-! ### The empty link, isotopy and the direction of the relation of the trivial loop -/

/-- **The direction of the relation of the trivial loop.**  Over the field with seventeen
elements, at a unit with `A ^ 4 = -1`, the class of the empty link of the half-plane is not
`-(A² + A⁻²)` times the class of a trivial framed knot, whatever the marked points: it is the
class of the knot that is `-(A² + A⁻²)` times the class of the empty link (`mk_trivialKnot`),
and here `(A² + A⁻²)² = 0`. -/
theorem mk_empty_ne_smul_mk_trivialKnot_zmod_seventeen (A : (ZMod 17)ˣ)
    (hA : (A : ZMod 17) ^ 4 = -1) {B : Set (EuclideanHalfSpace 2)}
    (hfin : B.Finite) (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) (ZMod 17) A (MarkedLink.empty (𝓡∂ 2) B) ≠
      (-((A : ZMod 17) * (A : ZMod 17) +
          ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17))) •
        markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) (ZMod 17) A
          (⟨_, isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus⟩ :
            MarkedLink (𝓡∂ 2) B) := by
  intro h
  have hab : (A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 1 := A.mul_inv
  have h0 : (-((A : ZMod 17) * (A : ZMod 17) +
        ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17))) *
      (-((A : ZMod 17) * (A : ZMod 17) +
        ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17))) = 0 := by
    linear_combination (1 + ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) ^ 4) * hA +
      (2 * ((A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) + 1) -
        (((A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 3 +
          ((A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17)) ^ 2 +
          (A : ZMod 17) * ((A⁻¹ : (ZMod 17)ˣ) : ZMod 17) + 1)) * hab
  rw [mk_trivialKnot, smul_smul, h0, zero_smul] at h
  exact mk_empty_ne_zero_zmod_seventeen A hA hfin hB h

/-- **The scalars embed.**  In the skein module of the closed half-plane without marked points
the multiples of the class of the empty link form a copy of the ring of scalars, over every
ring and at every unit `A`: the Kauffman bracket of a link, read in `ℝ³`, is a linear functional
with value `1` on the empty link. -/
theorem smul_mk_empty_injective_halfPlane (R : Type*) [CommRing R] (A : Rˣ) :
    Function.Injective fun r : R =>
      r • markedSurfaceSkeinModule.mk unmarkedHalfPlane R A
        (MarkedLink.empty (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_skeinModule R A unmarkedHalfPlane
  intro r s h
  have h' := congrArg e h
  simp only [map_smul] at h'
  rw [he (MarkedLink.empty (𝓡∂ 2) ∅) ∅ rfl] at h'
  exact smul_mk_empty_injective R A h'

/-- **Isotopy, not deformation.**  Over the rational numbers at `A = 2`, in the half-plane
without marked points, the class of the kink is not the class of a trivial framed knot: the
two are `34` and `-17/4` times the class of the empty link.  The band of the kink can be
deformed into the band of the trivial knot, but only by passing it through itself, so not
through links. -/
theorem mk_kink_ne_mk_trivialKnot_rat :
    markedSurfaceSkeinModule.mk unmarkedHalfPlane ℚ (Units.mk0 2 two_ne_zero)
        (⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kink⟩ : MarkedLink (𝓡∂ 2) ∅) ≠
      markedSurfaceSkeinModule.mk unmarkedHalfPlane ℚ (Units.mk0 2 two_ne_zero)
        (⟨_, isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus⟩ :
          MarkedLink (𝓡∂ 2) ∅) := by
  intro h
  rw [mk_kink, mk_trivialKnot] at h
  have h2 := smul_mk_empty_injective_halfPlane ℚ (Units.mk0 2 two_ne_zero) h
  rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h2
  norm_num at h2

/-! ### Which smoothing carries `A` -/

/-- **Which smoothing carries `A`.**  Let `A` be a primitive twelfth root of unity of the ring:
`A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  For every skein triple `(L₊, L₀, L∞)` of links of the closed
half-plane without marked points, the class of `L₊` in the skein module is not `A⁻¹` times the
class of `L₀` plus `A` times the class of `L∞`, whereas it is `A` times the class of `L₀` plus
`A⁻¹` times the class of `L∞` (`mk_skein`): the skein module at `A` is not the one at `A⁻¹`. -/
theorem mk_ne_swapped (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1)
    {Lp L0 Li : MarkedLink (𝓡∂ 2) (∅ : Set (EuclideanHalfSpace 2))}
    (h : MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li) :
    markedSurfaceSkeinModule.mk unmarkedHalfPlane R A Lp ≠
      ((A⁻¹ : Rˣ) : R) • markedSurfaceSkeinModule.mk unmarkedHalfPlane R A L0 +
        (A : R) • markedSurfaceSkeinModule.mk unmarkedHalfPlane R A Li := by
  intro heq
  refine swapped_skeinExpression_notMem_span R A hA h6 h
    ((Submodule.Quotient.mk_eq_zero _).1 ?_)
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero]
  exact heq

/-- The hypotheses of `mk_ne_swapped` are met: the unit `2` of the field with thirteen elements
is a primitive twelfth root of unity, and the kink of the half-plane without marked points
forms a skein triple with its two smoothings. -/
theorem exists_unit_zmod_thirteen_and_isSkeinTriple :
    (∃ A : (ZMod 13)ˣ, (A : ZMod 13) ^ 4 - (A : ZMod 13) ^ 2 + 1 = 0 ∧ (A : ZMod 13) ^ 6 ≠ 1) ∧
      MarkedLink.IsSkeinTriple halfPlaneOrientation
        (⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kink⟩ : MarkedLink (𝓡∂ 2) ∅)
        ⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kinkZero⟩
        ⟨_, isMarkedLink_image_halfPlaneBall ∅ Kink.kinkInfty⟩ :=
  ⟨⟨Units.mkOfMulEqOne 2 7 (by decide), by decide, by decide⟩,
    isSkeinTriple_image_halfPlaneBall Kink.isSkeinTriple_kink rfl rfl rfl⟩

/-- **The sign of the value of a trivial loop.**  Over the field with seven elements, at a unit
with `A + A⁻¹ = 1`, the class of a trivial framed knot of the half-plane is not `A² + A⁻²` times
the class of the empty link, whatever the marked points, whereas it is `-(A² + A⁻²)` times that
class (`mk_trivialKnot`): the functional with value `1` on every link separates the two, since
`A² + A⁻² = -1` and `1 ≠ -1` there. -/
theorem mk_trivialKnot_ne_zmod_seven (A : (ZMod 7)ˣ)
    (hA : (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1) {B : Set (EuclideanHalfSpace 2)}
    (hfin : B.Finite) (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) (ZMod 7) A
        (⟨_, isOrientedBall_halfPlaneBall.isMarkedLink_image_standardAnnulus⟩ :
          MarkedLink (𝓡∂ 2) B) ≠
      ((A : ZMod 7) * (A : ZMod 7) +
          ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) * ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7)) •
        markedSurfaceSkeinModule.mk (halfPlaneMarkedSurface hfin hB) (ZMod 7) A
          (MarkedLink.empty (𝓡∂ 2) B) := by
  intro h
  obtain ⟨ε, hε⟩ := exists_augmentation (halfPlaneMarkedSurface hfin hB) (ZMod 7) A (B := B) hA
  have h1 : (1 : ZMod 7) = (A : ZMod 7) * (A : ZMod 7) +
      ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) * ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) :=
    (hε _).symm.trans ((congrArg ε h).trans ((map_smul ε _ _).trans
      ((congrArg _ (hε _)).trans (mul_one _))))
  have h2 : (A : ZMod 7) * ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 := Units.mul_inv A
  have h3 : (2 : ZMod 7) = 0 := by
    linear_combination h1 + ((A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) + 1) * hA - 2 * h2
  exact absurd h3 (by decide)

end HalfPlane

section Annulus

open scoped Canon.Models.Annulus
open Canon.Models.Annulus

/-- **A compact example.**  The compact annulus `ℝ/ℤ × [0, 1]` with one marked point on each of
its two boundary circles is a marked surface, and over the field with seventeen elements at
`A ^ 4 = -1` the class of the empty link in its skein module is not zero and differs from the
class of every other link. -/
theorem exists_annulus_skeinModule (A : (ZMod 17)ˣ) (hA : (A : ZMod 17) ^ 4 = -1) :
    CompactSpace Ann ∧ incl (endpt false) 0 ≠ incl (endpt true) 0 ∧
      ∃ M : MarkedSurface Ann {incl (endpt false) 0, incl (endpt true) 0},
        markedSurfaceSkeinModule.mk M (ZMod 17) A (MarkedLink.empty (𝓡∂ 2) _) ≠ 0 ∧
          ∀ L : MarkedLink (𝓡∂ 2) _, L.1.Nonempty →
            markedSurfaceSkeinModule.mk M (ZMod 17) A L ≠
              markedSurfaceSkeinModule.mk M (ZMod 17) A (MarkedLink.empty (𝓡∂ 2) _) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  refine ⟨inferInstance, fun h => ?_, ⟨SeifertSurface.HopfBand.bandOrientation,
    (Set.finite_singleton _).insert _, ?_⟩, mk_empty_ne_zero_and_mk_ne_mk_empty _ _ A hA⟩
  · simpa [incl, endpt] using congrArg (fun p : Ann => (p.2 : ℝ)) h
  · rw [boundary_ann_eq]
    rintro _ (rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, rfl⟩

end Annulus

section Disc

open Manifold MarkedDisc

/-- **The disc.**  The compact closed unit disc with two marked points on its boundary circle, and
one arc that joins them, with no closed component.  Over the field with seven elements at a unit
with `A + A⁻¹ = 1` the class of the arc is not zero, and over the field with seventeen elements at a
unit with `A ^ 4 = -1` it is not the class of the empty link. -/
theorem exists_disc_arc :
    CompactSpace (ClosedBall 2) ∧ ∃ (B : Set (ClosedBall 2)) (D : MarkedSurface (ClosedBall 2) B)
      (L : MarkedLink (𝓡∂ 2) B) (a : ℝ × ℝ → ClosedBall 2 × ℝ), B.ncard = 2 ∧
        IsMarkedLinkParam (𝓡∂ 2) B (Fin.elim0 : Fin 0 → ℝ × ℝ → ClosedBall 2 × ℝ)
          (fun _ : Fin 1 => a) ∧
        L.1 = a '' bandRect ∧
        (∀ p ∈ B, ∃ q ∈ bandRect, (q.1 = 0 ∨ q.1 = 1) ∧ (a q).1 = p) ∧
        (∀ A : (ZMod 7)ˣ, (A : ZMod 7) + ((A⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 1 →
          markedSurfaceSkeinModule.mk D (ZMod 7) A L ≠ 0) ∧
        ∀ A : (ZMod 17)ˣ, (A : ZMod 17) ^ 4 = -1 →
          markedSurfaceSkeinModule.mk D (ZMod 17) A L ≠
            markedSurfaceSkeinModule.mk D (ZMod 17) A (MarkedLink.empty (𝓡∂ 2) B) := by
  let a₀ : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ := arcBand 1 fun _ => 5
  let a : ℝ × ℝ → ClosedBall 2 × ℝ := Prod.map moebius (id : ℝ → ℝ) ∘ a₀
  have hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) moebius x) := fun x v w h => by
    obtain ⟨A, hA, -⟩ := preserves_moebius x
    exact A.injective ((hA v).trans (h.trans (hA w).symm))
  have hparam : IsMarkedLinkParam (𝓡∂ 2) (moebius '' markedPair)
      (Fin.elim0 : Fin 0 → ℝ × ℝ → ClosedBall 2 × ℝ) (fun _ : Fin 1 => a) := by
    have h := IsMarkedLinkParam.map (B' := moebius '' markedPair) contMDiff_moebius
      injective_moebius hd moebius_mem_boundary_iff (fun x => injective_moebius.mem_set_image)
      (c := (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)) (a := fun _ : Fin 1 => a₀)
      ⟨isBandSystem_arcBand one_pos contDiffOn_const, fun _ _ _ _ _ _ _ => rfl,
        fun _ _ ht => existsUnique_arcBand_end_markedPair _ ht,
        fun _ => exists_flat_deformation_arcBand one_pos contDiffOn_const⟩
    rwa [show (fun i => Prod.map moebius (id : ℝ → ℝ) ∘
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) i) = Fin.elim0 from
      funext fun i => i.elim0] at h
  have hne : pt 0 (-1) ≠ pt 0 1 := fun h => by
    rw [pt_zero_eq_iff] at h
    norm_num at h
  have hcard : (moebius '' markedPair).ncard = 2 := by
    rw [ncard_image_of_injective _ injective_moebius]
    exact ncard_pair hne
  let D : MarkedSurface (ClosedBall 2) (moebius '' markedPair) :=
    ⟨ClosedBall.orientation 2, finite_of_ncard_ne_zero (by rw [hcard]; exact two_ne_zero), by
      rintro _ ⟨x, hx, rfl⟩
      exact (moebius_mem_boundary_iff x).2 (markedPair_subset_boundary hx)⟩
  let L : MarkedLink (𝓡∂ 2) (moebius '' markedPair) :=
    ⟨a '' bandRect, 0, 1, _, _, hparam, (bandSystemSet_single _).symm⟩
  have hhalf : ∀ t : ℝ, t = 0 ∨ t = 1 → (t, (1 / 2 : ℝ)) ∈ bandRect := fun t ht => by
    rcases ht with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  refine ⟨inferInstance, _, D, L, a, hcard, hparam, rfl, ?_, fun A hA => ?_, fun A hA => ?_⟩
  · rintro _ ⟨x, rfl | rfl, rfl⟩
    · refine ⟨(0, 1 / 2), hhalf 0 (Or.inl rfl), Or.inl rfl, congrArg moebius ?_⟩
      show (a₀ (0, 1 / 2)).1 = _
      rw [arcBand_zero_fst, rho_eq_one_iff.2 rfl, mul_one]
    · exact ⟨(1, 1 / 2), hhalf 1 (Or.inr rfl), Or.inr rfl,
        congrArg moebius (arcBand_one_fst_half fun _ => 5)⟩
  · have : Fact (1 < 7) := ⟨by norm_num⟩
    exact mk_ne_zero D (ZMod 7) A hA L
  · have : Fact (1 < 17) := ⟨by norm_num⟩
    exact (mk_empty_ne_zero_and_mk_ne_mk_empty D (ZMod 17) A hA).2 L
      ⟨_, mem_image_of_mem _ (hhalf 0 (Or.inl rfl))⟩

end Disc

end Skein.MarkedSurfaceSkeinSanity
