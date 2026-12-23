/-
Tests for the skein classes of multicurves.
-/
import Canon.Lemmas.SharedLemmasB.MulticurveClasses
import Canon.Lemmas.Supplements.SkeinClasses.HalfPlane
import Canon.Lemmas.MixedLemmas.Skein.DrawnClosed
import Canon.Lemmas.MixedLemmas.Skein.DrawnMulticurve
import Canon.Lemmas.MixedLemmas.Skein.MovedClass
import Canon.Lemmas.MixedLemmas.Skein.SkeinClass
import Canon.Lemmas.MixedLemmas.Skein.SlideEnds
import Canon.Lemmas.MixedLemmas.Skein.UpsideDown
import Canon.Skein.DiagramSkein.Statements.DrawnClass
import Canon.Skein.DiagramSkein.Statements.DrawnClass.Witnesses.EmptyDiagram
import Canon.Skein.DiagramSkein.Statements.DrawnLink.Sanity
import Canon.Skein.DiagramSkein.Witnesses.TwoArcs

/-!
# Tests for `MixedLemmas.Skein.IsSkeinClassOf`

Isotopic multicurves have the same skein classes, while curves with a crossing and circles that
bound discs have none.  With finitely many marked points a multicurve has at most one skein class,
and if the boundary components with marked points are circles, then it has one.  The skein class of
no curves is the unit, and the product of the skein classes of two disjoint multicurves is that of
their union, if the ends of the first come before those of the second; an example shows that the
order of the factors matters.

Without marked points the skein class of a multicurve is the class of the flat lifts, and it
corresponds to the class `Skein.curveClass` of the curves in the skein algebra.  It stays the same
if the thickened surface is turned upside down and `A` inverted.  On the half-plane, whose boundary
is a line, a multicurve has a skein class exactly if there is a marked point above each of its ends.
Arcs parallel to the boundary are not zero, as they are in the reduced skein module.
-/

namespace MixedLemmas.SkeinDrawnClassSanity

open MixedLemmas.Skein
open _root_.Skein
open scoped Manifold ContDiff

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R]
  {A : Rˣ}

/-- The curves of isotopic diagrams have the same skein classes. -/
theorem of_isotopic {x : MarkedSkeinModule o B R A} {D D' : SurfaceDiagram B}
    (h : IsSkeinClassOf x D.carrier) (hD : D.IsotopicB D') : IsSkeinClassOf x D'.carrier :=
  h.isotopicB hD

/-- **Multicurves have skein classes.**  If the boundary components with marked points are compact,
as on a compact surface, then every multicurve has a skein class. -/
theorem exists_of_isMulticurve [T2Space F] [SecondCountableTopology F] (hB : B.Finite)
    (hBb : B ⊆ (𝓡∂ 2).boundary F)
    (hc : ∀ b ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) b)) {D : SurfaceDiagram B}
    (hD : D.IsMulticurve) : ∃ x : MarkedSkeinModule o B R A, IsSkeinClassOf x D.carrier := by
  obtain ⟨r, κ, hκ⟩ := exists_isEndCharts o hB hBb
  obtain ⟨k, β, -, D', hDD', -, hP⟩ := hκ.exists_isotopicB_levelPoints hc hD.1
  have hD' := hD.of_isotopic hDD'
  obtain ⟨L, hL⟩ := hκ.exists_isFlatlyDrawnBy (hP ▸ isSmoothRelMulticurve_of_isMulticurveOf
    ⟨hD'.1, fun p hp h => hD'.2 p hp h.isContractibleCurve⟩)
  exact ⟨_, IsSkeinClassOf.isotopicB ⟨D', L, rfl, hD', hL.isDrawnBy, rfl⟩ hDD'.symm⟩

/-- **No curves.**  Their one skein class is the class of the empty link, the unit of the skein
algebra. -/
theorem iff_eq_one [T2Space F] (hB : B.Finite) (hBb : B ⊆ (𝓡∂ 2).boundary F)
    {x : MarkedSkeinModule o B R A} : IsSkeinClassOf x ∅ ↔ x = 1 := by
  constructor
  · rintro ⟨D, L, hD, -, hL, rfl⟩
    rw [(isDrawnBy_iff_eq_empty hB hBb hD L).1 hL]
    rfl
  · rintro rfl
    exact ⟨SurfaceDiagram.ofArcs B ∅ isCompact_empty fun p hp => hp.elim, MarkedLink.empty _ _, rfl,
      SurfaceDiagram.isMulticurve_of_carrier_eq_empty rfl,
      (isDrawnBy_iff_eq_empty hB hBb rfl _).2 rfl, rfl⟩

/-- **Crossings.**  The curves of a diagram with a crossing have no skein class. -/
theorem crossings_eq_empty {x : MarkedSkeinModule o B R A} {D : SurfaceDiagram B}
    (h : IsSkeinClassOf x D.carrier) : D.crossings = ∅ := by
  obtain ⟨D₀, -, hc, ⟨h0, -⟩, -⟩ := h
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  have hp' : SurfaceDiagram.IsCrossingAt D₀.carrier p (D.mark p) := hc ▸ hp
  rcases D₀.local_model p (hc ▸ D.crossings_subset hp) with h1 | h1 | h1
  · exact SurfaceDiagram.not_isCrossingAt_of_isArcAt h1 _ hp'
  · exact (h0 ▸ (show p ∈ D₀.crossings from h1) : p ∈ (∅ : Set F))
  · exact SurfaceDiagram.not_isCrossingAt_of_isEndAt h1 _ hp'

/-- **Trivial circles.**  A circle that bounds a disc is no multicurve, so it has no skein class. -/
theorem not_of_boundsDisk {C : Set F} (hC : Surface.BoundsDisk C) (x : MarkedSkeinModule o B R A) :
    ¬ IsSkeinClassOf x C := by
  rintro ⟨D, -, rfl, hD, -⟩
  obtain ⟨γ, hγ, hr, h0⟩ := hC.isContractibleCurve
  have hp : γ 1 ∈ D.carrier := hr ▸ Set.mem_range_self 1
  exact hD.2 _ hp ⟨γ, hγ, hr.trans ((hr ▸ isPreconnected_range γ.continuous :
    IsPreconnected D.carrier).connectedComponentIn hp).symm, h0⟩

/-- **Not the reduced skein module.**  If `A + A⁻¹ = 1`, then no skein class is zero, not even that
of a multicurve with an arc parallel to the boundary: the sum of the coefficients of a combination
of links depends only on its class. -/
theorem ne_zero [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    {x : MarkedSkeinModule o B R A} {C : Set F} (hx : IsSkeinClassOf x C) : x ≠ 0 := by
  obtain ⟨-, L, -, -, -, rfl⟩ := hx
  let f := Finsupp.linearCombination R fun _ : MarkedLinkClass (𝓡∂ 2) B => (1 : R)
  have hf : Submodule.span R (markedSkeinRelators o B R A) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ (⟨_, _, _, -, rfl⟩ | ⟨_, _, -, rfl⟩)
    · simp only [f, SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, smul_eq_mul, mul_one]
      linear_combination -hA
    · simp only [f, SetLike.mem_coe, LinearMap.mem_ker, map_add, map_smul,
        Finsupp.linearCombination_single, smul_eq_mul, mul_one]
      linear_combination ((A : R) + ((A⁻¹ : Rˣ) : R) + 1) * hA - 2 * A.mul_inv
  intro h
  have := hf ((Submodule.Quotient.mk_eq_zero _).1 h)
  simp [f] at this

end General

section Closed

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {R : Type*} [CommRing R] {A : Rˣ}

/-- **One class.**  On a surface without marked points a multicurve has at most one skein class. -/
theorem unique {x y : MarkedSkeinModule o ∅ R A} {C : Set F} (hx : IsSkeinClassOf x C)
    (hy : IsSkeinClassOf y C) : x = y := by
  obtain ⟨D, L, hD, h0, hL, rfl⟩ := hx
  obtain ⟨D', L', hD', h0', hL', rfl⟩ := hy
  obtain rfl := diagram_eq_of_carrier_eq (hD.trans hD'.symm) h0.1 h0'.1
  obtain ⟨e, he⟩ := exists_linearEquiv_isDrawnBy o R A
  exact e.injective ((he L D hL).trans (he L' D hL').symm)

/-- **Flat lifts.**  On a surface without marked points the skein class of a multicurve is the class
of a framed link with these curves, copied to one level, as centre lines and with its annuli in this
level. -/
theorem iff_isFlatLift {x : MarkedSkeinModule o ∅ R A} {C : Set F} : IsSkeinClassOf x C ↔
    Surface.IsSmoothMulticurve C ∧
      ∃ (K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h : ℝ), K.IsFlatLift C h ∧
        ∃ L : MarkedLink (𝓡∂ 2) (∅ : Set F), L.1 = (K : Set (F × ℝ)) ∧
          MarkedSkeinModule.mk o R A L = x := by
  have h : ∀ {K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {h : ℝ}, K.IsFlatLift C h →
      ∀ {L : MarkedLink (𝓡∂ 2) (∅ : Set F)}, L.1 = (K : Set (F × ℝ)) →
        Surface.IsSmoothMulticurve C → IsSkeinClassOf (MarkedSkeinModule.mk o R A L) C :=
    fun hK L hL hC => by
      obtain ⟨D, rfl, h0, hLD⟩ := (isFlatlyDrawnBy_of_isFlatLift o hK hL).exists_diagram
      exact ⟨D, L, rfl, SharedLemmasB.isMulticurve_iff_isSmoothMulticurve.2 ⟨h0, hC⟩, hLD, rfl⟩
  constructor
  · intro hx
    obtain ⟨D, L, rfl, hD, hL, rfl⟩ := id hx
    obtain ⟨K, hK⟩ := hL.exists_isFlatLift hD.1
    have hC := (SharedLemmasB.isMulticurve_iff_isSmoothMulticurve.1 hD).2
    exact ⟨hC, K, 0, hK, K.toMarkedLink ∅, rfl, unique (h hK rfl hC) hx⟩
  · rintro ⟨hC, K, t, hK, L, hL, rfl⟩
    exact h hK hL hC

/-- **Agreement with `Skein.curveClass`.**  On a surface without marked points the skein module is
the skein algebra, and the skein class of a smooth multicurve is the class of its curves. -/
theorem exists_linearEquiv (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₗ[R] SkeinAlgebra o R A, ∀ x C,
      IsSkeinClassOf x C ↔ Surface.IsSmoothMulticurve C ∧ e x = curveClass o R A C := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv_skeinModule o R A
  have h : ∀ {K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {h : ℝ} {C : Set F},
      K.IsFlatLift C h → ∀ {L : MarkedLink (𝓡∂ 2) (∅ : Set F)}, L.1 = (K : Set (F × ℝ)) →
        e (MarkedSkeinModule.mk o R A L) = curveClass o R A C := fun hK L hL =>
    (he L _ hL.symm).trans (Export.mk_eq_curveClass_of_flat o R A (Set.prod_singleton ▸ hK.1) hK.2)
  refine ⟨e, fun x C => iff_isFlatLift.trans (and_congr_right fun hC => ?_)⟩
  constructor
  · rintro ⟨K, t, hK, L, hL, rfl⟩
    exact h hK hL
  · intro hx
    obtain ⟨K, hK, hKC⟩ := Export.exists_flat_framedLink o hC 0
    have hK' : K.IsFlatLift C 0 := ⟨Set.prod_singleton ▸ hKC, hK⟩
    exact ⟨K, 0, hK', K.toMarkedLink ∅, rfl, e.injective ((h hK' rfl).trans hx.symm)⟩

end Closed

section Example

open SurfaceDiagram.Parabolas

/-- **An arc.**  On the half-plane with the marked point `(0, 5)` the arc of parabola with the ends
`(0, 1)` and `(0, -1)` has a skein class: the class of a link which lies over the marked point at
the heights `log 4` and `log 6`. -/
theorem exists_oneArc {R : Type*} [CommRing R] {A : Rˣ} : ∃ L : MarkedLink (𝓡∂ 2) B₀,
    {h | (b₀, h) ∈ L.1} = {Real.log 4, Real.log 6} ∧
      IsSkeinClassOf (MarkedSkeinModule.mk halfPlaneOrientation R A L) oneArc.carrier :=
  ⟨Loop.oneLoop, Set.ext fun _ => Loop.mem_oneLoop_iff, oneArc, Loop.oneLoop, rfl,
    isMulticurve_oneArc, Loop.isDrawnBy_oneArc, rfl⟩

/-- **An arc parallel to the boundary.**  The arc of parabola with the ends `(0, 1)` and `(0, -1)`
cuts a half-disc off the half-plane, and yet its skein class need not be zero. -/
theorem exists_ne_zero_oneArc {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) : ∃ x : MarkedSkeinModule halfPlaneOrientation B₀ R A,
      IsSkeinClassOf x oneArc.carrier ∧ x ≠ 0 :=
  have ⟨_, _, h⟩ := exists_oneArc (R := R) (A := A)
  ⟨_, h, ne_zero hA h⟩

/-- **A multicurve without skein class.**  On the half-plane with the marked point `(0, 5)` the arc
of parabola with the ends `(0, 9)` and `(0, 11)` is a multicurve, but it has no skein class: its
ends lie before the marked point, which is the only one on the boundary line. -/
theorem not_highArc {R : Type*} [CommRing R] {A : Rˣ} : highArc.IsMulticurve ∧
    ∀ x : MarkedSkeinModule halfPlaneOrientation B₀ R A, ¬ IsSkeinClassOf x highArc.carrier := by
  refine ⟨isMulticurve_highArc, fun _ ⟨D, L, hD, h0, hL, _⟩ => ?_⟩
  obtain rfl := diagram_eq_of_carrier_eq hD h0.1 isMulticurve_highArc.1
  exact SkeinDrawnLinkSanity.not_isDrawnBy_highArc L hL

end Example

end MixedLemmas.SkeinDrawnClassSanity

namespace Supplements.SkeinClass

open MixedLemmas.Skein
open _root_.Skein
open scoped Manifold ContDiff

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F} {R : Type*} [CommRing R] {A : Rˣ}

/-- **One class.**  On a surface with finitely many marked points a multicurve has at most one skein
class. -/
theorem unique {o : Manifold.Orientation (𝓡∂ 2) F} (hB : B.Finite) {x y : MarkedSkeinModule o B R A}
    {C : Set F} (hx : IsSkeinClassOf x C) (hy : IsSkeinClassOf y C) : x = y :=
  hx.unique hB hy

/-- **Upside down.**  On a surface without marked points the reflection `(x, h) ↦ (x, -h)` of links
gives a bijection of the skein algebra at `A` onto that at `A⁻¹`.  It reverses products and fixes
the skein classes of multicurves. -/
theorem upsideDown (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₗ[R] MarkedSkeinModule o (∅ : Set F) R A⁻¹,
      (∀ L L' : MarkedLink (𝓡∂ 2) (∅ : Set F), L'.1 = (fun p => (p.1, -p.2)) '' L.1 →
        e (MarkedSkeinModule.mk o R A L) = MarkedSkeinModule.mk o R A⁻¹ L') ∧
      (∀ x y, e (x * y) = e y * e x) ∧ ∀ x C, IsSkeinClassOf (e x) C ↔ IsSkeinClassOf x C :=
  exists_upsideDown o R A

variable [SecondCountableTopology F]

/-- **Products.**  The product of the skein classes `x` and `y` of two disjoint multicurves `C` and
`C'`, with the links of `y` on top of those of `x`, is the skein class of `C ∪ C'`, if on every
interval of the boundary without marked points the ends of `C` come before those of `C'`.  So among
the ends of a link over one marked point the lowest is the first in the direction of the boundary,
which is that of decreasing second coordinate on the half-plane. -/
theorem mul {o : Manifold.Orientation (𝓡∂ 2) F} (hB : B.Finite) {x y : MarkedSkeinModule o B R A}
    {C C' : Set F} (hx : IsSkeinClassOf x C) (hy : IsSkeinClassOf y C') (hd : Disjoint C C')
    (h : ∀ ψ : EuclideanHalfSpace 2 → F, IsOrientedHalfDisc o ψ →
      (∀ z ∈ standardHalfDisc, z.1 0 = 0 → ψ z ∉ B) →
      ∀ u ∈ standardHalfDisc, ∀ v ∈ standardHalfDisc, u.1 0 = 0 → v.1 0 = 0 →
        ψ u ∈ C → ψ v ∈ C' → v.1 1 < u.1 1) :
    IsSkeinClassOf (x * y) (C ∪ C') :=
  isSkeinClassOf_mul hB hx hy hd h

/-- **The order of the factors.**  The half-plane has the marked points `(0, 5)`, `(0, 3)` and
`(0, 0)`, and `C c` is the arc of parabola with the ends `(0, c + 1)` and `(0, c - 1)`.  The product
of the skein classes of `C 3` and `C 0` is the skein class of their union, but in characteristic two
at `A = 1` the product in the other order is not. -/
theorem exists_mul_not_comm (R : Type*) [CommRing R] [CharP R 2]
    {B : Set (EuclideanHalfSpace 2)} {C : ℝ → Set (EuclideanHalfSpace 2)}
    (hB : ∀ p, p ∈ B ↔ p.1 0 = 0 ∧ (p.1 1 = 5 ∨ p.1 1 = 3 ∨ p.1 1 = 0))
    (hC : ∀ c p, p ∈ C c ↔ p.1 0 = 1 - (p.1 1 - c) ^ 2) :
    ∃ x y : MarkedSkeinModule halfPlaneOrientation B R 1, Disjoint (C 3) (C 0) ∧
      IsSkeinClassOf x (C 3) ∧ IsSkeinClassOf y (C 0) ∧
        IsSkeinClassOf (x * y) (C 3 ∪ C 0) ∧ ¬ IsSkeinClassOf (y * x) (C 3 ∪ C 0) := by
  obtain rfl : C = SurfaceDiagram.Parabolas.arc := funext fun c => Set.ext (hC c)
  obtain rfl : B = {HalfPlaneBoundary.bpt 5, HalfPlaneBoundary.bpt 3, HalfPlaneBoundary.bpt 0} := by
    have h (p : EuclideanHalfSpace 2) (s : ℝ) :
        p = HalfPlaneBoundary.bpt s ↔ p.1 0 = 0 ∧ p.1 1 = s :=
      ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h => Subtype.ext (PiLp.ext (Fin.forall_fin_two.2 h))⟩
    ext p
    rw [hB, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff, h, h, h]
    tauto
  exact exists_isSkeinClassOf_mul_not_comm R

/-- **The half-plane.**  With finitely many marked points on the boundary line of the half-plane, a
multicurve has a skein class exactly if there is a marked point above each of its ends. -/
theorem exists_iff_halfPlane {B : Set (EuclideanHalfSpace 2)} (hB : B.Finite)
    (hBb : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) {D : SurfaceDiagram B}
    (hD : D.IsMulticurve) :
    (∃ x : MarkedSkeinModule halfPlaneOrientation B R A, IsSkeinClassOf x D.carrier) ↔
      ∀ e ∈ D.carrier ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2), ∃ b ∈ B, e.1 1 < b.1 1 :=
  exists_isSkeinClassOf_iff_halfPlane hB hBb hD

end Supplements.SkeinClass
