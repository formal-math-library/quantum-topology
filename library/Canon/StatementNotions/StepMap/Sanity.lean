/-
Tests for the maps of moves.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation.Sanity
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FurtherTheory.Naturality.Reversal
import Canon.Lemmas.StatementNotions.StepMap.Genus
import Canon.Lemmas.StatementNotions.StepMap.GenusZero
import Canon.Lemmas.StatementNotions.StepMap.MovingTorus
import Canon.Lemmas.StatementNotions.StepMap.RaisedGenus
import Canon.Models.StatementNotions.SignedStepMap.TurnedSphereCircle
import Canon.Models.StatementNotions.StepMap.SphereStabilisation
import Canon.StatementNotions.StepMap

/-!
# Tests for the maps of moves

* The identity is the map of a move, and a move made backwards has the inverse.
* The maps assigned to the edges of a based manifold are maps of moves, deformations aside.
* A move keeps the genus, or it is a stabilisation with a long neck, or a destabilisation.  One that
  keeps it keeps the lower handlebody too, or comes from a diffeomorphism isotopic to the identity.
  On `S² × S¹` a diffeomorphism that inverts the circle gives no move.
* Values: in genus zero the one generator keeps its level, so from a vertex of genus zero to itself
  the identity is the one map and multiplication by `U` is none.  On the three-sphere the diagram of
  genus zero stabilises to one of genus one, the generator keeping its level, and back; `U` times
  the map of this stabilisation is not that of a move.
* The complex structure of the torus in the three-sphere moves to one that is another structure of
  the embedded surface.
* Two moves one after the other need not be a move.
-/

namespace StatementNotions

open FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer

open StabilisationExample (base basePath baseSphere stabilisedBase)

open scoped Manifold ContDiff Polynomial

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- Example: the identity is the map of a move. -/
theorem isStepMap_id (n : FloerVertex X f s) : IsStepMap n n LinearMap.id :=
  .diffeomorphism _ (BasedDiffeomorphism.isIsotopicToId_refl X) _
    ((DiagramImageSanity.isTautologicalMap_id_iff f s n.diagram n.path _).2 rfl)

/-- The map assigned to an edge that is no deformation is the map of a move. -/
theorem isStepMap_of_isMap (μ : ElementaryMove n n') (hμ : ∀ h, μ ≠ .deformation n n' h)
    (hm : μ.IsMap m) : IsStepMap n n' m := by
  cases μ with
  | tautological _ _ d hd _ => exact .diffeomorphism d hd m hm
  | continuation _ J hJ => exact .continuation m hm
  | deformation _ _ h => exact (hμ h rfl).elim
  | upper _ _ σ => exact .upper σ m hm
  | lower _ _ σ => exact .lower σ m hm
  | stabilisation _ _ K hs hK ε J' hst hl => exact .stabilisation K hs hK ε J' hst hl m hm
  | destabilisation _ _ K hs hK ε J' hst hl =>
    obtain ⟨e, he, rfl⟩ := hm
    exact .symm e (.stabilisation K hs hK ε J' hst hl _ he)

/-- An isomorphism is the map of a move exactly when its inverse is. -/
theorem isStepMap_symm_iff (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) :
    IsStepMap n' n e.symm.toLinearMap ↔ IsStepMap n n' e.toLinearMap :=
  ⟨fun h => .symm e.symm h, .symm e⟩

/-- A move keeps the genus, or one of the two diagrams is a stabilisation of the other, strongly
admissible one, with a long neck at a point in general position. -/
theorem genus_of_isStepMap (h : IsStepMap n n' m) :
    n'.diagram.genus = n.diagram.genus ∨
      (∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath),
        n.diagram.IsAdmissibleFor Flavour.minus s ∧ K.IsGeneralPosition s ∧
          IsStretchedStabilisation K ε n'.diagram J' ∧ IsLongNeck K ε s J') ∨
      ∃ (K : StabilisationDatum n'.diagram n'.path) (ε : ℝ) (J' : n.diagram.StructurePath),
        n'.diagram.IsAdmissibleFor Flavour.minus s ∧ K.IsGeneralPosition s ∧
          IsStretchedStabilisation K ε n.diagram J' ∧ IsLongNeck K ε s J' := by
  induction h with
  | diffeomorphism d _ m hm =>
    obtain ⟨-, h, hh, -⟩ := hm
    exact Or.inl hh.1.1
  | continuation m hm => exact Or.inl rfl
  | perturbation _ _ hh => exact Or.inl hh.1
  | upper σ m hm => exact Or.inl (genus_eq_of_upperStep σ)
  | lower σ m hm => exact Or.inl (genus_eq_of_lowerStep σ)
  | stabilisation K hs hK ε J' hst hl => exact Or.inr (Or.inl ⟨K, ε, J', hs, hK, hst, hl⟩)
  | symm e _ ih => exact ih.imp Eq.symm Or.symm

/-- A move that keeps the genus keeps the lower handlebody, or it is made by a diffeomorphism
isotopic to the identity. -/
theorem lowerBody_eq_or_isImage (h : IsStepMap n n' m)
    (hg : n'.diagram.genus = n.diagram.genus) :
    n'.diagram.lowerBody = n.diagram.lowerBody ∨
      ∃ d : BasedDiffeomorphism X X, d.IsIsotopicToId ∧ n.IsImage d n' := by
  induction h with
  | diffeomorphism d hd m hm =>
    obtain ⟨-, k, hk, -⟩ := hm
    exact .inr ⟨d, hd, k, hk⟩
  | continuation m hm => exact .inl rfl
  | perturbation _ k hk => exact .inl (hk.2.1.symm.trans (Set.image_id _))
  | upper σ m hm => exact .inl σ.bodies_eq.1
  | lower σ m hm => exact .inl σ.bodies_eq.1
  | stabilisation K hs _ ε J' hst hl => exact absurd (hst.1.symm.trans hg) (by omega)
  | symm e _ ih =>
    exact (ih hg.symm).imp Eq.symm fun ⟨d, hd, h⟩ => ⟨d.inv,
      FurtherTheory.Naturality.isIsotopicToId_inv hd, FurtherTheory.Naturality.isImage_inv h⟩

/-- Non-example: a diffeomorphism that is not isotopic to the identity need not give a move,
although it has a tautological map.  On `S² × S¹` one carries a vertex to another to which no move
leads. -/
theorem exists_isTautologicalMap_not_isStepMap : ∃ (X : BasedThreeManifold) (s : X.SpinClass)
    (n n' : FloerVertex X .hat s) (d : BasedDiffeomorphism X X)
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup),
    IsTautologicalMap d .hat s s n.diagram n.path n'.diagram n'.path m ∧
      ∀ k, ¬ IsStepMap n n' k := by
  obtain ⟨X, s, n, d, hs, hb, hd⟩ := TurnedSphereCircle.exists_forall_not_isImage
  refine ⟨X, s, n, n.push d hs, d, _, n.isTautologicalMap_pushEquiv hs, fun k hk => ?_⟩
  rcases lowerBody_eq_or_isImage hk rfl with h | ⟨c, hc, h⟩
  exacts [hb h, hd c hc h]

/-- Value: from a vertex of genus zero to itself the identity is the one map of a move. -/
theorem isStepMap_self_iff (h0 : n.diagram.genus = 0)
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup) : IsStepMap n n m ↔ m = LinearMap.id :=
  ⟨fun h => eq_of_isStepMap_of_genus_eq_zero h (isStepMap_id n) h0 h0, fun h => h ▸ isStepMap_id n⟩

/-- Non-example: at the diagram of genus zero of the three-sphere neither zero nor multiplication by
`U`, which is an automorphism of `HF^∞`, is the map of a move. -/
theorem not_isStepMap_sphere (s : baseSphere.SpinClass) :
    ¬ IsStepMap (sphereVertex .infinity s) (sphereVertex .infinity s) 0 ∧
      ¬ IsStepMap (sphereVertex .infinity s) (sphereVertex .infinity s)
        ((Polynomial.X : (ZMod 2)[X]) • LinearMap.id) := by
  obtain ⟨⟨x⟩, -⟩ := nonempty_spinGenerators s
  have hc := fun (a b : base.spinGenerators s) => levelCount_base basePath a.1 b.1
  let j : Flavour.infinity.levels := ⟨0, Set.mem_univ _⟩
  refine ⟨fun h => singleClass_ne_zero hc x j ?_, fun h => ?_⟩
  · exact (LinearMap.congr_fun ((isStepMap_self_iff rfl _).1 h) (singleClass hc x j)).symm
  · have h1 := (X_smul_singleClass hc x (j := j) (Set.mem_univ _)).symm.trans
      (LinearMap.congr_fun ((isStepMap_self_iff rfl _).1 h) (singleClass hc x j))
    simpa [j] using congrArg Subtype.val ((singleClass_inj hc).1 h1).2

/-- Example and value: on the three-sphere the diagram of genus zero stabilises to one of genus one,
the one generator keeping its level, and a move leads back with the inverse. -/
theorem exists_isStepMap_stabilisation (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ e : (sphereVertex f s).floerGroup ≃ₗ[(ZMod 2)[X]]
        (StabilisedVertexValues.vertex f s).floerGroup,
      IsStepMap (sphereVertex f s) (StabilisedVertexValues.vertex f s) e.toLinearMap ∧
      IsStepMap (StabilisedVertexValues.vertex f s) (sphereVertex f s) e.symm.toLinearMap ∧
      ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j : f.levels),
        e (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
          singleClass (fun a b => levelCount_stabilisedBase StabilisedVertex.path a.1 b.1) y j :=
  let ⟨e, he, hv⟩ := exists_isStabilisationMap_sphere f s
  have h : IsStepMap (sphereVertex f s) (StabilisedVertexValues.vertex f s) e.toLinearMap :=
    .stabilisation (n := sphereVertex f s) (n' := StabilisedVertexValues.vertex f s)
      StabilisationTests.datum (sphereVertex .minus s).isAdmissible
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path
      (SystemSanity.isLongNeck_example s).1 (SystemSanity.isLongNeck_example s).2 _
      ⟨_, _, he, StabilisedVertexValues.isContinuationMap_id f s Set.univ trivial, rfl⟩
  ⟨e, h, .symm e h, hv⟩

/-- Non-example: `U` times the map of the stabilisation of the three-sphere is another isomorphism of
`HF^∞`, and not the map of a move. -/
theorem exists_isStepMap_not_isStepMap_smul (s : baseSphere.SpinClass) :
    ∃ m, IsStepMap (sphereVertex .infinity s) (StabilisedVertexValues.vertex .infinity s) m ∧
      ¬ IsStepMap (sphereVertex .infinity s) (StabilisedVertexValues.vertex .infinity s)
        ((Polynomial.X : (ZMod 2)[X]) • m) := by
  obtain ⟨e, he, -, hv⟩ := exists_isStepMap_stabilisation .infinity s
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := nonempty_spinGenerators s
  have hc := fun (a b : stabilisedBase.spinGenerators s) =>
    levelCount_stabilisedBase StabilisedVertex.path a.1 b.1
  have := StabilisedVertex.subsingleton_spinGenerators s
  let j : Flavour.infinity.levels := ⟨0, Set.mem_univ _⟩
  refine ⟨_, he, fun h => ?_⟩
  have hb := FlavourLevels.X_smul_bijective_infinity (R := ZMod 2)
    (fun a b => by simp [hc a b]) fun a b k _ => hc a b k
  have h1 := ((LinearMap.congr_fun
    (eq_of_isStepMap_torus rfl h he (hb.comp e.bijective) e.bijective) _).trans (hv x y j)).symm.trans
      ((congrArg ((Polynomial.X : (ZMod 2)[X]) • ·) (hv x y j)).trans
        (X_smul_singleClass hc y (j := j) (Set.mem_univ _)))
  simpa [j] using congrArg Subtype.val ((singleClass_inj hc).1 h1).2

/-- Example: the complex structure of the torus of the three-sphere moves.  The two vertices have
one embedded diagram, the identity of the surface is not holomorphic, and the map of the move is an
isomorphism that keeps the level of the generator. -/
theorem exists_isStepMap_torus (f : Flavour) (s : ConjugateTorus.cliffordSphere.SpinClass) :
    ∃ m, IsStepMap (movingVertex f s 0) (movingVertex f s 1) m ∧ Function.Bijective m ∧
      ∀ h, IsImageDiagram (Diffeomorph.refl (𝓡 3) _ ∞) (movingVertex f s 0).diagram
        (movingVertex f s 1).diagram h → ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  obtain ⟨k, m, hk, hm, hb, -⟩ := SmallPerturbationSanity.exists_inducesOnHomology_torus f s 1
  refine ⟨m, .perturbation (n := movingVertex f s 0) (n' := movingVertex f s 1)
    (FurtherTheory.MovingTorus.areJoinedByRegularChoices_record s 1) k hk m hm, hb,
    fun h hh => ?_⟩
  rw [SmallPerturbationSanity.homeomorph_unique (X := baseSphere) hh
    (FurtherTheory.MovingTorus.agreeUpToStructure_record 1).1]
  exact TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)

/-- Non-example: two moves one after the other need not be a move.  On the three-sphere the standard
diagram of genus one destabilises, a half turn carries the result to another diagram of genus zero,
and no move leads there at once. -/
theorem exists_comp_not_isStepMap :
    ∃ (n n' n'' : FloerVertex baseSphere .minus SphereVertices.frameClass)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)
      (m' : n'.floerGroup →ₗ[(ZMod 2)[X]] n''.floerGroup),
      IsStepMap n n' m ∧ IsStepMap n' n'' m' ∧ ∀ k, ¬ IsStepMap n n'' k := by
  obtain ⟨e, -, he, -⟩ := exists_isStepMap_stabilisation .minus SphereVertices.frameClass
  have hs := NaturalitySystem.pushesForward_of_isIsotopicToId
    SphereVertices.isIsotopicToId_turn SphereVertices.frameClass
  refine ⟨_, sphereVertex .minus _, (sphereVertex .minus _).push _ hs, _, _, he,
    .diffeomorphism _ SphereVertices.isIsotopicToId_turn _
      ((sphereVertex .minus _).isTautologicalMap_pushEquiv hs), fun k hk => ?_⟩
  rcases genus_of_isStepMap hk with g | ⟨K, ε, J', -, -, hst, -⟩ | ⟨K, ε, J', -, -, hst, -⟩
  · exact absurd (show (0 : ℕ) = 1 from g) zero_ne_one
  · exact absurd (show (0 : ℕ) = 1 + 1 from hst.1) (by norm_num)
  · obtain ⟨-, hε, h, hh⟩ := hst
    exact NaturalitySystem.not_isPlacedBy_turned StabilisationTests.datum
      StabilisationTests.isPlacedBy_example rfl SphereVertices.turn.map_basepoint K ⟨ε, hε⟩ J' h hh

end StatementNotions
