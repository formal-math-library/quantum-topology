/-
Tests for the maps of moves over the integers.
-/
import Canon.Lemmas.FurtherTheory.Naturality.Reversal
import Canon.Lemmas.FloerAnalysis.Naturality.InducedReduction
import Canon.Lemmas.StatementNotions.SignedStepMap.FingerVertex
import Canon.Lemmas.StatementNotions.SignedStepMap.Genus
import Canon.Lemmas.StatementNotions.StepMap.Genus
import Canon.Models.StatementNotions.SignedStepMap.SphereCircle
import Canon.Models.StatementNotions.SignedStepMap.TurnedSphereCircle
import Canon.Models.StatementNotions.SignedTriangleMap.LowerFinger
import Canon.Models.StatementNotions.SignedTriangleMap.UpperFinger
import Canon.StatementNotions.SignedPerturbation.Sanity
import Canon.StatementNotions.SignedStepMap
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Models.FurtherNotions.SignedEdges.SphereStabilisation

/-!
# Tests for the maps of moves over the integers

* The identity and its negative are the isomorphisms of steps, and a move made backwards has the
  inverse.
* Equivalent systems of orientations are joined by a step that is the identity modulo two, with
  signs that are determined up to a common one.  On `S² × S¹` a step joins two systems of
  orientations exactly when they are equivalent, and some are not.
* A diffeomorphism isotopic to the identity has a step, which modulo two is the map of the move.  On
  the torus of the three-sphere steps lead to another complex structure, and to another almost
  complex one of its symmetric product.
* A step keeps the genus, or it is a stabilisation with a long neck, or a destabilisation.  One that
  keeps it keeps the lower handlebody too, or comes from a diffeomorphism isotopic to the identity.
  On `S² × S¹` a diffeomorphism that inverts the circle gives no step.
* On the three-sphere the diagram of genus zero stabilises to one of genus one, and a step leads
  back.  Isotopies of both circles of a diagram of genus one are steps.
* Two moves one after the other need not be a move.
* Every step carries even classes and odd classes to such classes.  On `S² × S¹` an automorphism of
  `ℤ²` is the isomorphism of no step.
-/

noncomputable section

namespace StatementNotions

open FarFloer.ContactIndependence FurtherTheory.OrientationSystems FloerTheory
  FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer

open StabilisationExample (base basePath baseSphere stabilisedBase)
open FurtherNotions.SignedEdges (exists_equiv_isSignedStabilisationMap_iff)

open scoped Manifold ContDiff Polynomial

variable {X : BasedThreeManifold} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

section Reduction

variable {D D' : AnalyticDiagram X.orientation} {o : D.Orientations} {o' : D'.Orientations}
  {J : D.StructurePath} {J' : D'.StructurePath} {G : Set D.Generator} {G' : Set D'.Generator}

/-- A matching of generators with signs lifts the matching modulo two. -/
theorem isModTwoReduction_of_matching {r : D.SymProduct → D'.SymProduct → Prop}
    {ε : D.Generator → D'.Generator → ℤˣ}
    {e : D.integralHomology o J .hat G →ₗ[ℤ[X]] D'.integralHomology o' J' .hat G'}
    (he : IsInducedBySignedRelation r ε o o' .hat J J' G G' e)
    {m : D.homology J .hat G →ₗ[(ZMod 2)[X]] D'.homology J' .hat G'}
    (hm : InducesOnHomology (levelMap (pointCoefficient fun (x : G) (y : G') => r x.1.1 y.1.1)
      Flavour.hat.levels) m) {a : D.integralHomology o J .hat G} {b : D.homology J .hat G}
    (h : IsModTwoReduction a b) : IsModTwoReduction (e a) (m b) := by
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  refine isModTwoReduction_of_inducesOnHomology (fun x y => ?_) he hm h
  unfold signedPointCoefficient pointCoefficient
  rcases Int.units_eq_one_or (ε x.1 y.1) with h | h <;> split_ifs <;> simp [h]

/-- The matching of each tuple with itself is that of the identity of the surface. -/
theorem eq_eq_carries_refl (D : AnalyticDiagram X.orientation) :
    (fun x y : D.SymProduct => x = y) = Carries (Homeomorph.refl D.Surface) :=
  funext₂ fun x y => propext (eq_comm.trans (DiagramImageSanity.carries_id_iff x y).symm)

end Reduction

/-- The matching of each generator with itself, with one sign, induces a multiple of the
identity. -/
theorem isInducedBySignedRelation_eq (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (u : ℤˣ) : IsInducedBySignedRelation (fun x y => x = y) (fun _ _ => u) o o .hat n.path n.path
      (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) ((u : ℤ) • LinearMap.id) := by
  rw [eq_eq_carries_refl]
  exact isInducedBySignedRelation_refl o u

/-- Example: the identity is the isomorphism of a step, a change by no signs. -/
theorem isSignedStepMap_refl (n : FloerVertex X .hat s) (o : n.diagram.Orientations) :
    IsSignedStepMap n n o o (.refl ..) := by
  have h := isInducedBySignedRelation_eq n o 1
  rw [Units.val_one, one_smul] at h
  exact .signs 1 (fun _ _ _ _ _ _ _ _ _ _ _ => by simp) _ h

/-- Example: the negative of the identity is the isomorphism of a step, the change of all signs. -/
theorem isSignedStepMap_neg (n : FloerVertex X .hat s) (o : n.diagram.Orientations) :
    IsSignedStepMap n n o o (.neg _) := by
  have h := isInducedBySignedRelation_eq n o (-1)
  rw [Units.val_neg, Units.val_one, neg_one_smul] at h
  exact .signs (-1) (fun _ _ _ _ _ _ _ _ _ _ _ => by simp) _ h

/-- An isomorphism is that of a step exactly when its inverse is. -/
theorem isSignedStepMap_symm_iff (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') :
    IsSignedStepMap n' n o' o e.symm ↔ IsSignedStepMap n n' o o' e :=
  ⟨fun h => .symm e.symm h, .symm e⟩

/-- Equivalent systems differ by signs of the generators, when these are joined by discs, and the
signs are determined up to a common one, which is arbitrary. -/
theorem exists_differBySigns {D : AnalyticDiagram X.orientation} {o o₂ : D.Orientations}
    {G : Set D.Generator} (hg : 0 < D.genus)
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (DiskClass D x y)) (h : D.AreEquivalent o o₂ G) :
    ∃ ε, ∀ ε', DifferBySigns o o₂ G ε' ↔ Set.EqOn ε' ε G ∨ Set.EqOn ε' (-ε) G := by
  obtain ⟨ε, hε⟩ := (exists_differBySigns_iff hg hjoin).2 h
  refine ⟨ε, fun ε' => ⟨hε.eq_or_eq_neg hg hjoin, fun he x hx y hy => ?_⟩⟩
  have hxy : ε' x * ε' y = ε x * ε y := by
    rcases he with he | he <;> simp [he hx, he hy]
  exact hxy ▸ hε x hx y hy

/-- **Equivalent systems of orientations** of one diagram of positive genus are joined by a step
that is the identity modulo two, when the generators are joined by discs, as those of a `Spin^c`
structure are. -/
theorem exists_isSignedStepMap_of_areEquivalent {o₂ : n.diagram.Orientations}
    (hg : 0 < n.diagram.genus) (hjoin : ∀ x ∈ n.diagram.spinGenerators s,
      ∀ y ∈ n.diagram.spinGenerators s, Nonempty (DiskClass n.diagram x y))
    (h : n.diagram.AreEquivalent o o₂ (n.diagram.spinGenerators s)) :
    ∃ e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o₂, IsSignedStepMap n n o o₂ e ∧
      ∀ (a : integralGroup n o) (b : n.floerGroup),
        IsModTwoReduction a b → IsModTwoReduction (e a) b := by
  obtain ⟨ε, hε⟩ := exists_differBySigns hg hjoin h
  replace hε := (hε ε).2 (.inl fun _ _ => rfl)
  obtain ⟨e, he⟩ := hε.exists_equiv n.path .hat
  refine ⟨e, .signs ε hε e he, fun a b => ?_⟩
  rw [eq_eq_carries_refl] at he
  exact isModTwoReduction_of_matching he (inducesOnHomology_homologyCongr n.diagram n.path .hat rfl)

/-- A step keeps the genus, or one of the two diagrams is a stabilisation with a long neck of the
other, strongly admissible one. -/
theorem genus_of_isSignedStepMap {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsSignedStepMap n n' o o' e) :
    n'.diagram.genus = n.diagram.genus ∨
      (∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath),
        n.diagram.IsAdmissibleFor Flavour.minus s ∧ IsStretchedStabilisation K ε n'.diagram J' ∧
          IsLongNeck K ε s J') ∨
      ∃ (K : StabilisationDatum n'.diagram n'.path) (ε : ℝ) (J' : n.diagram.StructurePath),
        n'.diagram.IsAdmissibleFor Flavour.minus s ∧ IsStretchedStabilisation K ε n.diagram J' ∧
          IsLongNeck K ε s J' := by
  induction h with
  | signs => exact .inl rfl
  | diffeomorphism d hd h hh => exact .inl hh.1.1
  | perturbation e he => exact .inl (genus_eq_of_isSignedPerturbation he)
  | upper σ => exact .inl (genus_eq_of_upperStep σ)
  | lower σ => exact .inl (genus_eq_of_lowerStep σ)
  | stabilisation K hs hK ε J' hst hl => exact .inr (.inl ⟨K, ε, J', hs, hst, hl⟩)
  | symm e _ ih => exact ih.imp Eq.symm Or.symm

/-- Example: on the three-sphere the diagram of genus zero stabilises to one of genus one, for all
systems of orientations, and a step leads back with the inverse. -/
theorem exists_isSignedStepMap_stabilisation (s : baseSphere.SpinClass) (o : base.Orientations)
    (o' : stabilisedBase.Orientations) :
    ∃ e : integralGroup (sphereVertex .hat s) o ≃ₗ[ℤ[X]]
        integralGroup (StabilisedVertexValues.vertex .hat s) o',
      IsSignedStepMap (sphereVertex .hat s) (StabilisedVertexValues.vertex .hat s) o o' e ∧
        IsSignedStepMap (StabilisedVertexValues.vertex .hat s) (sphereVertex .hat s) o' o
          e.symm := by
  obtain ⟨e, he⟩ : ∃ e : integralGroup (sphereVertex .hat s) o ≃ₗ[ℤ[X]]
      integralGroup (StabilisedVertexValues.vertex .hat s) o',
        IsSignedStabilisationMap StabilisationTests.datum (StabilisationTests.eighth : ℝ)
          StabilisedVertex.path o o' e.toLinearMap :=
    let ⟨e, he, _⟩ := exists_equiv_isSignedStabilisationMap_iff .hat s o o'
    ⟨e, (he _).2 rfl⟩
  have h0 : IsSignedStripCount (s := s) (f := .hat) o' (StabilisedVertexValues.vertex .hat s).path
      (StabilisedVertexValues.vertex .hat s).path LinearMap.id :=
    ConstantStrips.isSignedStripCount_id (StabilisedVertexValues.vertex .hat s).mem_generic o' .hat
  have h := IsSignedStepMap.stabilisation (n := sphereVertex .hat s)
    (n' := StabilisedVertexValues.vertex .hat s) StabilisationTests.datum
    (sphereVertex .minus s).isAdmissible (StabilisationTests.isGeneralPosition_datum s)
    (StabilisationTests.eighth : ℝ) StabilisedVertex.path (SystemSanity.isLongNeck_example s).1
    (SystemSanity.isLongNeck_example s).2 e.toLinearMap he LinearMap.id h0 e rfl
  exact ⟨e, h, .symm e h⟩

section Isotopies

open FingerVertex FloerTheory.CliffordMoves FloerAnalysis.CliffordFinger

/-- Example: **an isotopy of the upper circles**.  On the torus of the three-sphere a step leads
from the longitude, with the first angle `π`, to its finger, with the first angle `π + Re u`, for
all systems of orientations.  It counts triangles with signs. -/
theorem exists_isSignedStepMap_longitude (s : (sphereAt point).SpinClass) :
    (∀ i u, (standardVertex point_away .hat s).diagram.upper i u = .mk (Circle.exp Real.pi) u) ∧
    (∀ i u, (longitudeVertex .hat s).diagram.upper i u =
      .mk (Circle.exp (Real.pi + (u : ℂ).re)) u) ∧
    ∀ o o', ∃ e,
      IsSignedStepMap (standardVertex point_away .hat s) (longitudeVertex .hat s) o o' e := by
  obtain ⟨σ, -, h⟩ := exists_isSignedUpperMap_finger s
  refine ⟨fun _ _ => rfl, fun i u => Prod.ext (Circle.exp_add ..).symm rfl, fun o o' => ?_⟩
  obtain ⟨e, he, hb, -⟩ := h o o'
  exact ⟨.ofBijective e hb, .upper (n := standardVertex point_away .hat s)
    (n' := longitudeVertex .hat s) { σ with } _ he⟩

/-- Example: **an isotopy of the lower circles**.  On the torus of the three-sphere a step leads
from the meridian, with the second angle `π`, to its finger, with the second angle `π + Re u`, for
all systems of orientations. -/
theorem exists_isSignedStepMap_meridian (s : (sphereAt (swap point)).SpinClass) :
    (∀ i u, (standardVertex swap_point_away .hat s).diagram.lower i u =
      .mk u (Circle.exp Real.pi)) ∧
    (∀ i u, (meridianVertex .hat s).diagram.lower i u =
      .mk u (Circle.exp (Real.pi + (u : ℂ).re))) ∧
    ∀ o o', ∃ e,
      IsSignedStepMap (standardVertex swap_point_away .hat s) (meridianVertex .hat s) o o' e := by
  obtain ⟨σ, -, h⟩ := exists_isSignedLowerMap_finger s
  refine ⟨fun _ _ => rfl, fun i u => Prod.ext rfl (Circle.exp_add ..).symm, fun o o' => ?_⟩
  obtain ⟨e, he, hb, -⟩ := h o o'
  exact ⟨.ofBijective e hb, .lower (n := standardVertex swap_point_away .hat s)
    (n' := meridianVertex .hat s) { σ with } _ he⟩

end Isotopies

/-- The matching of each generator with itself gives an isomorphism to the group of the same
generators. -/
theorem exists_isInducedBySignedRelation_refl (o : n.diagram.Orientations)
    {G : Set n.diagram.Generator} (hG : n.diagram.spinGenerators s = G) :
    ∃ e : integralGroup n o ≃ₗ[ℤ[X]] n.diagram.integralHomology o n.path .hat G,
      IsInducedBySignedRelation (Carries (Homeomorph.refl n.diagram.Surface)) 1 o o .hat n.path
        n.path (n.diagram.spinGenerators s) G e.toLinearMap := by
  subst hG
  have h := isInducedBySignedRelation_refl (J := n.path) (G := n.diagram.spinGenerators s)
    (f := .hat) o 1
  rw [Units.val_one, one_smul] at h
  exact ⟨.refl .., h⟩

/-- Example: a diffeomorphism isotopic to the identity has a step from every vertex to the one that
it carries it to, with the system of orientations carried along, and modulo two it is the map of the
move. -/
theorem exists_isSignedStepMap_push (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
    {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId) (hs : d.PushesForward s s) :
    ∃ e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup (n.push d hs) o,
      IsSignedStepMap n (n.push d hs) o o e ∧ ∀ (a : integralGroup n o) (b : n.floerGroup),
        IsModTwoReduction a b → IsModTwoReduction (e a) (n.pushEquiv hs b) := by
  obtain ⟨e, he⟩ := exists_isInducedBySignedRelation_refl o (n.spinGenerators_push hs)
  exact ⟨e, .diffeomorphism (n := n) (n' := n.push d hs) d hd (Homeomorph.refl n.diagram.Surface)
    (isTransport_carriedDiagram d n.diagram n.path) (.refl ..)
    (fun x => (DiagramImageSanity.carries_id_iff x x).2 rfl)
    (isImageOrientation_refl_of_sign_eq n.mem_generic.1 n.mem_generic.1 fun _ _ _ _ _ _ _ => rfl) e
    he,
    fun a b => isModTwoReduction_of_matching (D' := (n.push d hs).diagram) he
      (inducesOnHomology_homologyCongr n.diagram n.path .hat (n.spinGenerators_push hs))⟩

/-- A step that keeps the genus keeps the lower handlebody, or it is made by a diffeomorphism
isotopic to the identity. -/
theorem lowerBody_eq_or_isImage {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsSignedStepMap n n' o o' e) (hg : n'.diagram.genus = n.diagram.genus) :
    n'.diagram.lowerBody = n.diagram.lowerBody ∨
      ∃ d : BasedDiffeomorphism X X, d.IsIsotopicToId ∧ n.IsImage d n' := by
  induction h with
  | signs => exact .inl rfl
  | diffeomorphism d hd h hh => exact .inr ⟨d, hd, h, hh⟩
  | perturbation e he =>
    obtain ⟨h, -, hl, -⟩ := SignedPerturbationSanity.exists_isImageDiagram he
    exact .inl (hl.symm.trans (Set.image_id _))
  | upper σ => exact .inl σ.bodies_eq.1
  | lower σ => exact .inl σ.bodies_eq.1
  | stabilisation K hs hK ε J' hst => exact absurd (hst.1.symm.trans hg) (Nat.succ_ne_self _)
  | symm e _ ih =>
    exact (ih hg.symm).imp Eq.symm fun ⟨d, hd, h⟩ => ⟨d.inv,
      FurtherTheory.Naturality.isIsotopicToId_inv hd, FurtherTheory.Naturality.isImage_inv h⟩

/-- Non-example: **a diffeomorphism that is not isotopic to the identity** need not give a step,
also when the matching of generators is an isomorphism.  On `S² × S¹` one that inverts the circle
carries a vertex to one to which no step leads. -/
theorem exists_isTransport_not_isSignedStepMap : ∃ (X : BasedThreeManifold) (s : X.SpinClass)
    (n n' : FloerVertex X .hat s) (o : n.diagram.Orientations) (o' : n'.diagram.Orientations)
    (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') (d : BasedDiffeomorphism X X)
    (h : n.diagram.Surface ≃ₜ n'.diagram.Surface)
    (Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct),
    IsTransport d.toDiffeomorph n.diagram n.path n'.diagram n'.path h ∧
      (∀ x, Carries h x (Φ x)) ∧ IsImageOrientation Φ n.path n'.path o o' ∧
      IsInducedBySignedRelation (Carries h) 1 o o' .hat n.path n'.path
        (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap ∧
      ∀ k, ¬ IsSignedStepMap n n' o o' k := by
  obtain ⟨X, s, n, d, hs, hb, hd⟩ := TurnedSphereCircle.exists_forall_not_isImage
  obtain ⟨o⟩ := n.diagram.nonempty_orientations
  obtain ⟨e, he⟩ := exists_isInducedBySignedRelation_refl o (n.spinGenerators_push hs)
  have hJ := n.mem_generic.1
  refine ⟨X, s, n, n.push d hs, o, o, e, d, Homeomorph.refl _, .refl ..,
    isTransport_carriedDiagram d n.diagram n.path,
    fun x => (DiagramImageSanity.carries_id_iff x x).2 rfl,
    isImageOrientation_refl_of_sign_eq hJ hJ fun _ _ _ _ _ _ _ => rfl, he, fun k hk => ?_⟩
  rcases lowerBody_eq_or_isImage hk rfl with h | ⟨c, hc, h⟩
  exacts [hb h, hd c hc h]

open ConjugateTorus (cliffordSphere) in
/-- Example: **the complex structure moves**.  On the torus of the three-sphere steps lead to the
same embedded diagram with a complex structure for which its identity is not holomorphic. -/
theorem exists_isSignedStepMap_not_holomorphic (f : Flavour) (s : cliffordSphere.SpinClass) :
    ∃ n n' : FloerVertex cliffordSphere f s,
      (∀ h, IsImageDiagram (Diffeomorph.refl (𝓡 3) cliffordSphere.carrier ∞) n.diagram n'.diagram
        h → ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) ∧ ∀ o, ∃ o' e, IsSignedStepMap n n' o o' e :=
  let ⟨n, n', h, he⟩ := SignedPerturbationSanity.exists_isSignedPerturbation_not_holomorphic f s
  ⟨n, n', h, fun o => let ⟨o', e, he⟩ := he o; ⟨o', e, .perturbation e he⟩⟩

open StripExamples FingerVertex in
/-- Example: **the path of almost complex structures moves**.  On the torus of the three-sphere a
step leads from the complex structure to a sheared one, with the same diagram, for every system of
orientations. -/
theorem exists_isSignedStepMap_shear (s : (sphereAt shearPoint).SpinClass) :
    ∃ n n' : FloerVertex (sphereAt shearPoint) .hat s,
      (⟨_, n.path⟩ : (D : AnalyticDiagram (sphereAt shearPoint).orientation) × D.StructurePath) =
        ⟨shearDiagram, shearPath 0⟩ ∧
      (⟨_, n'.path⟩ : (D : AnalyticDiagram (sphereAt shearPoint).orientation) × D.StructurePath) =
        ⟨shearDiagram, shearPath 1⟩ ∧
      ∀ o, ∃ o' e, IsSignedStepMap n n' o o' e := by
  let D : AnalyticDiagram (sphereAt shearPoint).orientation := shearDiagram
  have hN : GenericPaths.IsNeighbourhoodFor D _ :=
    isNeighbourhood D.exists_isNearlySymmetric shearPoint
  let n (t : ℝ) : FloerVertex (sphereAt shearPoint) .hat s :=
    { diagram := D
      path := shearPath t
      inclusion_basepoint := rfl
      isAdmissible := ConjugateTorus.isAdmissibleFor_of_marked D rfl .hat s
      mem_generic := ⟨isNearlySymmetricPathFor_shearPath t, ⟨_, hN, fun _ hs =>
        ⟨hN.2.1.1, isNearlySymmetricPathFor_const (isNearlySymmetricPathFor_shearPath t) hs⟩⟩,
        isTransverse D Nat.one_pos subsingleton_generator subsingleton_class
          (isNearlySymmetricPathFor_shearPath t)⟩ }
  refine ⟨n 0, n 1, rfl, rfl, fun o => ?_⟩
  obtain ⟨m, hb, T, K, hK, hm⟩ := ConstantStrips.exists_bijective_isSignedStripCount_shear .hat s o
  exact ⟨o, .ofBijective m hb, .perturbation (n := n 0) (n' := n 1) _ (.count (n := n 0) hN _
    ⟨T, K, ⟨hK.1, fun r hr t => ⟨⟨(hK.2 r hr t).1.1, (hK.2 r hr t).1.1⟩, (hK.2 r hr t).2⟩⟩, hm⟩)⟩

/-- Non-example: two moves one after the other need not be a move.  On the three-sphere the standard
diagram of genus one destabilises, a half turn carries the result to another diagram of genus zero,
and no move leads there at once. -/
theorem exists_comp_not_isSignedStepMap :
    ∃ (n n' n'' : FloerVertex baseSphere .hat SphereVertices.frameClass)
      (o : n.diagram.Orientations) (o' : n'.diagram.Orientations) (o'' : n''.diagram.Orientations)
      (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o')
      (e' : integralGroup n' o' ≃ₗ[ℤ[X]] integralGroup n'' o''),
      IsSignedStepMap n n' o o' e ∧ IsSignedStepMap n' n'' o' o'' e' ∧
        ∀ k, ¬ IsSignedStepMap n n'' o o'' k := by
  obtain ⟨o'⟩ := base.nonempty_orientations
  obtain ⟨o⟩ := stabilisedBase.nonempty_orientations
  obtain ⟨e, -, he⟩ := exists_isSignedStepMap_stabilisation SphereVertices.frameClass o' o
  have hs := NaturalitySystem.pushesForward_of_isIsotopicToId
    SphereVertices.isIsotopicToId_turn SphereVertices.frameClass
  obtain ⟨e', he', -⟩ := exists_isSignedStepMap_push
    (sphereVertex .hat SphereVertices.frameClass) o' SphereVertices.isIsotopicToId_turn hs
  refine ⟨_, _, _, _, _, _, _, _, he, he', fun k hk => ?_⟩
  rcases genus_of_isSignedStepMap hk with g | ⟨K, ε, J', -, hst, -⟩ | ⟨K, ε, J', -, hst, -⟩
  · exact absurd (show (0 : ℕ) = 1 from g) zero_ne_one
  · exact absurd (show (0 : ℕ) = 1 + 1 from hst.1) (by norm_num)
  · obtain ⟨-, hε, h, hh⟩ := hst
    exact NaturalitySystem.not_isPlacedBy_turned StabilisationTests.datum
      StabilisationTests.isPlacedBy_example rfl SphereVertices.turn.map_basepoint K ⟨ε, hε⟩ J' h hh

open FurtherProofs.OpenBook StepParity

/-- **Every step keeps the parity**: for the intersection of the two tori at the generators a class
is even or odd exactly when its image is. -/
theorem isHomogeneousModulo_apply_iff {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : IsSignedStepMap n n' o o' e) (a : integralGroup n o) :
    IsHomogeneousModulo (fun x : n'.diagram.spinGenerators s => parity x.1) 2 (e a) ↔
      IsHomogeneousModulo (fun x : n.diagram.spinGenerators s => parity x.1) 2 a := by
  refine ⟨fun ha => ?_, (keepsParts_of_isSignedStepMap h).isHomogeneousModulo⟩
  rw [← e.symm_apply_apply a]
  exact (keepsParts_of_isSignedStepMap (.symm e h)).isHomogeneousModulo ha

/-- Non-example: an automorphism of the group of a vertex need not be the isomorphism of a step.  On
`S² × S¹` one is not. -/
theorem exists_not_isSignedStepMap : ∃ (X : BasedThreeManifold) (s : X.SpinClass)
    (n : FloerVertex X .hat s) (o : n.diagram.Orientations)
    (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o), ¬ IsSignedStepMap n n o o e := by
  obtain ⟨s, o, h, e, h₁, h₂⟩ := SphereCircle.exists_equiv_not_isHomogeneousModulo
  exact ⟨_, s, SphereCircle.vertex s, o, e, fun he =>
    h₂ ((isHomogeneousModulo_apply_iff he h).2 h₁)⟩

/-- **The systems that correspond**: on a diagram of genus one of `S² × S¹` a step joins two systems
of orientations exactly when they are equivalent, and some are not. -/
theorem exists_isSignedStepMap_iff_areEquivalent : ∃ (s : SphereCircleVertex.based.SpinClass)
    (n : FloerVertex SphereCircleVertex.based .hat s),
    (∀ o o' : n.diagram.Orientations, (∃ e, IsSignedStepMap n n o o' e) ↔
      n.diagram.AreEquivalent o o' (n.diagram.spinGenerators s)) ∧
    ∃ o o' : n.diagram.Orientations,
      ¬ n.diagram.AreEquivalent o o' (n.diagram.spinGenerators s) := by
  obtain ⟨s, h, ⟨o, ⟨f⟩⟩, o', ⟨f'⟩⟩ := SphereCircle.exists_spinClass
  refine ⟨s, SphereCircle.vertex s, fun o o' => ⟨fun ⟨e, _⟩ => (h o o').2 ⟨e.toAddEquiv⟩,
    fun h' => ?_⟩, o, o', fun ho => ?_⟩
  · obtain ⟨e, he, -⟩ := exists_isSignedStepMap_of_areEquivalent Nat.one_pos (fun x _ y _ =>
      (SphereCircle.nonempty_generator_and_diskClass SphereCircle.base).2 x y) h'
    exact ⟨e, he⟩
  · obtain ⟨e⟩ := (h o o').1 ho
    exact not_finite_iff_infinite.2 (inferInstanceAs (Infinite (ℤ × ℤ)))
      (Finite.of_equiv (ZMod 2) ((f.symm.trans e).trans f').symm.toEquiv)

end StatementNotions

end
