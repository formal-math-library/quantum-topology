/-
Tests for the skein space of diagrams of a surface.
-/
import Canon.Skein.DiagramSkeinSpace
import Canon.Skein.DiagramSkein.Witnesses.Circle
import Canon.Skein.DiagramSkein.Witnesses.FigureEight
import Canon.Skein.DiagramSkein.Witnesses.PuncturedPlane
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.Components
import Canon.Lemmas.Surface.Curve

/-!
# Tests for the skein space of diagrams

* Link with `Skein.DiagramSkeinModule`: the skein space of diagrams of `F` is the skein module in
  its diagram form of `F` without marked points, and the classes of the diagrams agree.
* The two relations hold for the classes of the diagrams, the second one also in the form of the
  page, for a trivial component that bounds a disc away from the rest of the diagram; isotopic
  diagrams have the same class, the classes span the space, and the space is universal with
  these properties: a function on the link diagrams with values in an `R`-module that is
  invariant under isotopy and satisfies the two relations extends in exactly one way to a linear
  map on the skein space of diagrams.
* Values on the closed half-plane: a round circle is `-(A² + A⁻²)` times the empty diagram, two
  distant circles are `(A² + A⁻²)²` times it, and the figure-eight curve with its two markings is
  `A⁻¹ + A⁻⁵` and `A + A⁵` times it.  At the crossing of the first of these the smoothing `D_A`
  is one trivial loop and the smoothing `D_B` two, which tells the two smoothings and the sign of
  `A` apart.
* The space is not zero and it is free: over a nontrivial ring the class of the empty diagram is
  not zero, the isotopy classes of the diagrams without crossings and without trivial components
  form a basis, and two such diagrams with the same class are isotopic.
* The second relation is imposed for every trivial component, also when its disc contains other
  components.  This does not change the module: a smaller submodule of relations modulo which
  the diagrams without crossings and without trivial components still span is the whole
  submodule of relations.
* What fails: a round circle of the half-plane is not a basis vector, for its class and the class
  of the empty diagram are linearly dependent; on the punctured half-plane the class of the
  circle about the puncture is not a multiple of the class of the empty diagram.
-/

namespace Skein.DiagramSkeinSpaceSanity

open scoped Manifold ContDiff Topology

open SurfaceDiagram

section General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (R : Type*) [CommRing R] (A : Rˣ)

/-! ### The link with the skein module of a marked surface -/

/-- **Link with the skein module of a marked surface.**  The skein space of diagrams of `F` is
the skein module, in its diagram form, of the surface `F` with the empty set of marked points. -/
theorem eq_diagramSkeinModule :
    diagramSkeinSpace R A F = DiagramSkeinModule R A (∅ : Set F) :=
  rfl

/-- **Link with the skein module of a marked surface.**  The class of a link diagram in the
skein space of diagrams is its class in the skein module. -/
theorem mk_eq_diagramSkeinModule_mk (D : SurfaceDiagram (∅ : Set F)) :
    diagramSkeinSpace.mk R A D = DiagramSkeinModule.mk R A D :=
  rfl

/-! ### The relations and the universal property -/

/-- Link diagrams that differ by an isotopy of the surface have the same class. -/
theorem mk_eq_of_isotopic {D D' : SurfaceDiagram (∅ : Set F)} (h : D.IsotopicB D') :
    diagramSkeinSpace.mk R A D = diagramSkeinSpace.mk R A D' :=
  DiagramSkeinModule.mk_eq_of_isotopic R A h

/-- The first relation: the class of a diagram is `A` times the class of its smoothing `D_A` at
a crossing plus `A⁻¹` times the class of its smoothing `D_B`. -/
theorem mk_eq_of_isKauffmanTriple {D DA DB : SurfaceDiagram (∅ : Set F)}
    (h : D.IsKauffmanTriple DA DB) :
    diagramSkeinSpace.mk R A D =
      (A : R) • diagramSkeinSpace.mk R A DA +
        ((A⁻¹ : Rˣ) : R) • diagramSkeinSpace.mk R A DB :=
  DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A h

/-- The second relation: a diagram with a trivial component is `-(A² + A⁻²)` times the diagram
without that component. -/
theorem mk_eq_of_isLoopRemoval {D D' : SurfaceDiagram (∅ : Set F)} (h : D.IsLoopRemoval D') :
    diagramSkeinSpace.mk R A D =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        diagramSkeinSpace.mk R A D' :=
  DiagramSkeinModule.mk_eq_of_isLoopRemoval R A h

/-- **The second relation in the form of the page.**  Let the link diagram `E` be the link
diagram `D` together with a disjoint trivial component `T`: a simple closed curve which carries
no crossing of `E` and which bounds a disc in `F` that does not meet `D`.  Then the class of `E`
is `-(A² + A⁻²)` times the class of `D`. -/
theorem mk_eq_of_boundsDisk [T2Space F] {D E : SurfaceDiagram (∅ : Set F)} {T : Set F}
    (f : Metric.closedBall (0 : ℂ) 1 → F) (hf : Topology.IsEmbedding f)
    (hT : f '' {z | ‖(z : ℂ)‖ = 1} = T) (hfD : Disjoint (Set.range f) D.carrier)
    (hE : E.carrier = T ∪ D.carrier) (hmark : E.mark = D.mark)
    (hcross : Disjoint T E.crossings) :
    diagramSkeinSpace.mk R A E =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        diagramSkeinSpace.mk R A D := by
  have hc : Surface.IsContractibleCurve T := Surface.BoundsDisk.isContractibleCurve ⟨f, hf, hT⟩
  obtain ⟨p, hp⟩ := hc.isSimpleClosedCurve.isConnected.nonempty
  have hTD : Disjoint T D.carrier := hfD.mono_left (hT ▸ Set.image_subset_range _ _)
  have hcomp : connectedComponentIn E.carrier p = T := by
    rw [hE]
    exact connectedComponentIn_union_left hc.isSimpleClosedCurve.isConnected.isPreconnected
      hc.isSimpleClosedCurve.isCompact.isClosed D.isCompact_carrier.isClosed hTD hp
  refine mk_eq_of_isLoopRemoval R A ⟨p, hE ▸ Or.inl hp, ?_, ?_, ?_, hmark.symm⟩
  · rw [hcomp]
    exact hc
  · rw [hcomp]
    exact hcross
  · rw [hcomp, hE, Set.union_sdiff_cancel_left hTD.le_bot]

/-- The classes of the link diagrams span the skein space of diagrams. -/
theorem span_range_mk :
    Submodule.span R (Set.range (diagramSkeinSpace.mk R A (F := F))) = ⊤ :=
  DiagramSkeinModule.span_range_mk R A

/-- **The universal property.**  A function on the link diagrams on `F` with values in an
`R`-module which takes the same value on isotopic diagrams and satisfies the two relations
extends in exactly one way to an `R`-linear map on the skein space of diagrams. -/
theorem existsUnique_linearMap {M : Type*} [AddCommGroup M] [Module R M]
    (f : SurfaceDiagram (∅ : Set F) → M)
    (hiso : ∀ D D' : SurfaceDiagram (∅ : Set F), D.IsotopicB D' → f D = f D')
    (htriple : ∀ D DA DB : SurfaceDiagram (∅ : Set F), D.IsKauffmanTriple DA DB →
      f D = (A : R) • f DA + ((A⁻¹ : Rˣ) : R) • f DB)
    (hloop : ∀ D D' : SurfaceDiagram (∅ : Set F), D.IsLoopRemoval D' →
      f D = (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) • f D') :
    ∃! g : diagramSkeinSpace R A F →ₗ[R] M, ∀ D, g (diagramSkeinSpace.mk R A D) = f D := by
  set φ : (DiagramClass (∅ : Set F) →₀ R) →ₗ[R] M :=
    Finsupp.lift M R (DiagramClass (∅ : Set F))
      (fun c : DiagramClass (∅ : Set F) => Quot.lift f (fun D D' h => hiso D D' h) c) with hφ
  have hsingle : ∀ D : SurfaceDiagram (∅ : Set F), φ (D.single R) = f D := fun D => by
    rw [hφ, SurfaceDiagram.single, Finsupp.lift_apply,
      Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
    rfl
  have hker : Submodule.span R (relators R A (∅ : Set F)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro x (⟨D, DA, DB, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · change φ (D.single R - (A : R) • DA.single R - ((A⁻¹ : Rˣ) : R) • DB.single R) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hsingle, hsingle, hsingle, htriple D DA DB h]
      abel
    · change φ (D.single R +
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • D'.single R) = 0
      rw [map_add, map_smul, hsingle, hsingle, hloop D D' h, neg_smul, neg_add_cancel]
  refine ⟨(Submodule.span R (relators R A (∅ : Set F))).liftQ φ hker, fun D => hsingle D,
    fun g hg => ?_⟩
  apply LinearMap.ext_on_range (span_range_mk R A)
  intro D
  rw [hg D]
  exact (hsingle D).symm

end General

/-! ### Values on the closed half-plane -/

section HalfPlane

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **Value.**  In the skein space of diagrams of the half-plane the class of a round circle is
`-(A² + A⁻²)` times the class of the empty diagram. -/
theorem mk_circleDiagram (a : ℝ) :
    diagramSkeinSpace.mk R A (Circle.circleDiagram ∅ a) =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        diagramSkeinSpace.mk R A (Circle.emptyDiagram ∅) :=
  mk_eq_of_isLoopRemoval R A (Circle.isLoopRemoval_circleDiagram ∅ a)

/-- **Value.**  Two distant round circles: `(A² + A⁻²)²` times the class of the empty
diagram. -/
theorem mk_twoCircles :
    diagramSkeinSpace.mk R A (Circle.twoCircles ∅) =
      (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          diagramSkeinSpace.mk R A (Circle.emptyDiagram ∅) := by
  rw [mk_eq_of_isLoopRemoval R A (Circle.isLoopRemoval_twoCircles ∅),
    mk_eq_of_isLoopRemoval R A (Circle.isLoopRemoval_circleDiagram ∅ 3), smul_smul, neg_mul_neg]

/-- **Value.**  The figure-eight curve whose crossing is marked inside the lobes: its class is
`A⁻¹ + A⁻⁵` times the class of the empty diagram.  Smoothing the crossing gives a kink factor
`-A⁻³` in front of a round circle. -/
theorem mk_figureEight_inner :
    diagramSkeinSpace.mk R A (FigureEight.inner ∅) =
      (((A⁻¹ : Rˣ) : R) + ((A⁻¹ : Rˣ) : R) ^ 5) •
        diagramSkeinSpace.mk R A (Circle.emptyDiagram ∅) := by
  have h : diagramSkeinSpace.mk R A (FigureEight.inner ∅) =
      (-(((A⁻¹ : Rˣ) : R) ^ 3)) • diagramSkeinSpace.mk R A (Circle.circleDiagram ∅ 0) :=
    FigureEight.mk_inner ∅ R A 0
  rw [h, mk_circleDiagram, smul_smul]
  congr 1
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  linear_combination (((A⁻¹ : Rˣ) : R) * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * hA

/-- **Value.**  The figure-eight curve whose crossing is marked outside the lobes: its class is
`A + A⁵` times the class of the empty diagram.  Smoothing the crossing gives the opposite kink
factor `-A³`. -/
theorem mk_figureEight_outer :
    diagramSkeinSpace.mk R A (FigureEight.outer ∅) =
      ((A : R) + (A : R) ^ 5) • diagramSkeinSpace.mk R A (Circle.emptyDiagram ∅) := by
  have h : diagramSkeinSpace.mk R A (FigureEight.outer ∅) =
      (-((A : R) ^ 3)) • diagramSkeinSpace.mk R A (Circle.circleDiagram ∅ 0) :=
    FigureEight.mk_outer ∅ R A 0
  rw [h, mk_circleDiagram, smul_smul]
  congr 1
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  linear_combination ((A : R) * ((A : R) * ((A⁻¹ : Rˣ) : R) + 1)) * hA

/-- **The two smoothings of a crossing are told apart.**  On the half-plane there is a link
diagram `D` with a crossing whose smoothing `D_A` is one trivial loop and whose smoothing `D_B`
consists of two trivial loops: their classes are `-(A² + A⁻²)` and `(A² + A⁻²)²` times the class
of an empty diagram `E`, and the class of `D` is `A⁻¹ + A⁻⁵` times it.  With the two smoothings
exchanged in the first relation the class of `D` would be `A + A⁵` times the class of `E`, and
with `-A` for `A` it would be `-(A⁻¹ + A⁻⁵)` times it. -/
theorem exists_isKauffmanTriple_mk (E : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)))
    (hE : E.carrier = ∅) :
    ∃ D DA DB : SurfaceDiagram (∅ : Set (EuclideanHalfSpace 2)), D.IsKauffmanTriple DA DB ∧
      diagramSkeinSpace.mk R A DA =
        (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
          diagramSkeinSpace.mk R A E ∧
      diagramSkeinSpace.mk R A DB =
        (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
            diagramSkeinSpace.mk R A E ∧
      diagramSkeinSpace.mk R A D =
        (((A⁻¹ : Rˣ) : R) + ((A⁻¹ : Rˣ) : R) ^ 5) • diagramSkeinSpace.mk R A E := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨DA, DB, ht, hcA, hcB, hcarA, hcarB⟩ :=
    FigureEight.exists_isKauffmanTriple_figureEight ∅ 1 (one_mul 1)
  have hA : DA.carrier = FigureEight.curveH := hcarA FigureEight.curveH (fun q hq => by
    rw [mem_smoothingA_iff_sq, (FigureEight.nodeChart_one q).1, (FigureEight.nodeChart_one q).2,
      FigureEight.mem_curveH_iff_of_lt hq]) fun q hq => FigureEight.mem_curveH_iff_of_le hq
  have hB : DB.carrier = FigureEight.curveV := hcarB FigureEight.curveV (fun q hq => by
    rw [mem_smoothingB_iff_sq, (FigureEight.nodeChart_one q).1, (FigureEight.nodeChart_one q).2,
      FigureEight.mem_curveV_iff_of_lt hq]) fun q hq => FigureEight.mem_curveV_iff_of_le hq
  have h1 : diagramSkeinSpace.mk R A DA =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        diagramSkeinSpace.mk R A E :=
    FigureEight.mk_eq_smul_of_isContractibleCurve R A hcA
      (hA ▸ FigureEight.isContractibleCurve_curveH) hE
  have h2 : diagramSkeinSpace.mk R A DB =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ 2 •
        diagramSkeinSpace.mk R A E :=
    FigureEight.mk_eq_smul_of_isContractibleCurve_union R A hcB (hB.trans FigureEight.curveV_eq)
      (FigureEight.isContractibleCurve_sideCurve 1 (Or.inl rfl))
      (FigureEight.isContractibleCurve_sideCurve (-1) (Or.inr rfl))
      FigureEight.disjoint_sideCurve hE
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  refine ⟨FigureEight.figureEight 1 (one_mul 1) ∅, DA, DB, ht, h1, ?_, ?_⟩
  · rw [h2, neg_sq, sq]
  · rw [mk_eq_of_isKauffmanTriple R A ht, h1, h2, smul_smul, smul_smul, ← add_smul]
    congr 1
    linear_combination
      ((A : R) * (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) +
        2 * (A : R) * ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * hab

end HalfPlane

/-! ### The space is free on the diagrams without crossings and without trivial components -/

section Free

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (R : Type*) [CommRing R] (A : Rˣ)

/-- Over a nontrivial ring the class of a link diagram without curves, the empty diagram, is not
zero: the skein space of diagrams is not the zero module. -/
theorem mk_ne_zero_of_carrier_eq_empty [Nontrivial R] (D : SurfaceDiagram (∅ : Set F))
    (hD : D.carrier = ∅) : diagramSkeinSpace.mk R A D ≠ 0 :=
  DiagramSkeinModule.mk_ne_zero R A (Set.empty_subset _)
    (SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD)

/-- The skein space of diagrams is a free module: the isotopy classes of the diagrams without
crossings and without trivial components form a basis, the basis vector of a class being the
class of any diagram in it. -/
theorem exists_basis :
    ∃ b : Module.Basis (MulticurveClass (∅ : Set F)) R (diagramSkeinSpace R A F),
      ∀ (c : MulticurveClass (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)), D ∈ c →
        b c = diagramSkeinSpace.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass (F := F) R A (Set.empty_subset _)
  refine ⟨b, fun c D hD => ?_⟩
  obtain ⟨hD', rfl⟩ := MulticurveClass.exists_of_eq_of_mem hD
  exact hb D hD'

/-- Over a nontrivial ring two diagrams without crossings and without trivial components that
have the same class in the skein space of diagrams are isotopic. -/
theorem isotopic_of_mk_eq [Nontrivial R] {D D' : SurfaceDiagram (∅ : Set F)}
    (hD : D.IsMulticurve) (hD' : D'.IsMulticurve)
    (h : diagramSkeinSpace.mk R A D = diagramSkeinSpace.mk R A D') : D.IsotopicB D' :=
  DiagramSkeinModule.isotopic_of_mk_eq R A (Set.empty_subset _) hD hD' h

/-- **The second relation may be imposed for fewer components.**  The skein space of diagrams
is divided by the second relation for every trivial component, also when the disc that the
component bounds contains other components of the diagram.  Nothing is lost by this: let `N` be
a submodule of the free module on the isotopy classes of diagrams that is contained in the
submodule of relations of the skein space of diagrams, and such that modulo `N` every element is
a combination of diagrams without crossings and without trivial components; then `N` is the
whole submodule of relations.  So relations that hold in the skein space of diagrams and still
reduce every diagram to such diagrams, as the two relations with the second one imposed only for
a component bounding a disc away from the rest of the diagram are meant to do, define the same
module. -/
theorem span_relators_eq_of_le (N : Submodule R (DiagramClass (∅ : Set F) →₀ R))
    (hN : N ≤ Submodule.span R (relators R A (∅ : Set F)))
    (hspan : N ⊔ Submodule.span R {x : DiagramClass (∅ : Set F) →₀ R |
      ∃ D : SurfaceDiagram (∅ : Set F), D.IsMulticurve ∧
        x = Finsupp.single (Quot.mk IsotopicB D) 1} = ⊤) :
    N = Submodule.span R (relators R A (∅ : Set F)) := by
  classical
  refine le_antisymm hN fun x hx => ?_
  obtain ⟨n, hn, m, hm, rfl⟩ := Submodule.mem_sup.1 (hspan ▸ Submodule.mem_top (x := x))
  have hmW : m ∈ Submodule.span R (relators R A (∅ : Set F)) := by
    simpa using Submodule.sub_mem _ hx (hN hn)
  -- the quotient map onto the skein space, and the coordinates in the basis of multicurves
  obtain ⟨π, hπ, hπD⟩ : ∃ π : (DiagramClass (∅ : Set F) →₀ R) →ₗ[R]
      DiagramSkeinModule R A (∅ : Set F),
      (∀ y ∈ Submodule.span R (relators R A (∅ : Set F)), π y = 0) ∧
        ∀ D : SurfaceDiagram (∅ : Set F), π (D.single R) = DiagramSkeinModule.mk R A D :=
    ⟨(Submodule.span R (relators R A (∅ : Set F))).mkQ,
      fun y hy => (Submodule.Quotient.mk_eq_zero _).2 hy, fun D => rfl⟩
  obtain ⟨b, hb⟩ := exists_basis_multicurveClass (F := F) R A (Set.empty_subset _)
  choose rep hrep hrep' using
    fun c : MulticurveClass (∅ : Set F) => MulticurveClass.exists_of_eq c
  -- a linear map back, which sends a class of multicurves to one of its members
  set θ : (MulticurveClass (∅ : Set F) →₀ R) →ₗ[R] (DiagramClass (∅ : Set F) →₀ R) :=
    Finsupp.lmapDomain R R fun c => DiagramClass.mk (rep c) with hθ
  have hgen : ∀ D : SurfaceDiagram (∅ : Set F), D.IsMulticurve →
      θ (b.repr (π (D.single R))) = D.single R := by
    intro D hD
    rw [hπD, ← hb D hD, b.repr_self, hθ, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact congrArg (fun c => Finsupp.single c (1 : R))
      (Quot.sound ((MulticurveClass.of_eq_of_iff (hrep _) hD).1 (hrep' _)))
  have hid : ∀ y ∈ Submodule.span R {x : DiagramClass (∅ : Set F) →₀ R |
      ∃ D : SurfaceDiagram (∅ : Set F), D.IsMulticurve ∧
        x = Finsupp.single (Quot.mk IsotopicB D) 1}, θ (b.repr (π y)) = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      exact hgen D hD
    | zero => rw [map_zero, map_zero, map_zero]
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, hy, hz]
    | smul r y _ hy => rw [map_smul, map_smul, map_smul, hy]
  have hm0 : m = 0 := by
    rw [← hid m hm, hπ m hmW, map_zero, map_zero]
  rw [hm0, add_zero]
  exact hn

end Free

/-! ### What fails -/

section Fails

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A trivial component is not a basis vector: in the skein space of diagrams of the half-plane
the classes of a round circle and of the empty diagram are linearly dependent. -/
theorem not_linearIndependent_circleDiagram_emptyDiagram [Nontrivial R] (a : ℝ) :
    ¬ LinearIndependent R
      ![diagramSkeinSpace.mk R A (Circle.circleDiagram ∅ a),
        diagramSkeinSpace.mk R A (Circle.emptyDiagram ∅)] := by
  intro h
  have h1 := LinearIndependent.pair_iff.1 h 1
    ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))
    (by rw [one_smul, mk_circleDiagram, neg_smul, neg_add_cancel])
  exact one_ne_zero h1.1

/-- An essential loop is a basis vector of its own: over a nontrivial ring the class of the
circle about the puncture, in the skein space of diagrams of the punctured half-plane, is not a
multiple of the class of the empty diagram. -/
theorem mk_core_ne_smul_mk [Nontrivial R]
    (D : SurfaceDiagram (∅ : Set PuncturedPlane.surface)) (hD : D.carrier = ∅) (r : R) :
    diagramSkeinSpace.mk R A PuncturedPlane.core ≠ r • diagramSkeinSpace.mk R A D := by
  obtain ⟨b, hb⟩ := exists_basis R A (F := PuncturedPlane.surface)
  have hE := SurfaceDiagram.isMulticurve_of_carrier_eq_empty hD
  have hcore := MulticurveClass.mem_of_iff (D' := PuncturedPlane.core)
    PuncturedPlane.isMulticurve_core
  intro h
  rw [← hb (MulticurveClass.of PuncturedPlane.core PuncturedPlane.isMulticurve_core) _
      (hcore.2 ⟨PuncturedPlane.isMulticurve_core, SurfaceDiagram.isotopic_equivalence.refl _⟩),
    ← hb (MulticurveClass.of D hE) D
      ((MulticurveClass.mem_of_iff hE).2 ⟨hE, SurfaceDiagram.isotopic_equivalence.refl _⟩)] at h
  have hne : MulticurveClass.of PuncturedPlane.core PuncturedPlane.isMulticurve_core ≠
      MulticurveClass.of D hE := fun hc =>
    PuncturedPlane.not_isotopic_core_empty D hD ((MulticurveClass.of_eq_of_iff _ _).1 hc)
  have h1 := congrArg (fun x => b.repr x
    (MulticurveClass.of PuncturedPlane.core PuncturedPlane.isMulticurve_core)) h
  simp only [Module.Basis.repr_self, map_smul, Finsupp.smul_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne hne, smul_zero] at h1
  exact one_ne_zero h1

end Fails

end Skein.DiagramSkeinSpaceSanity
