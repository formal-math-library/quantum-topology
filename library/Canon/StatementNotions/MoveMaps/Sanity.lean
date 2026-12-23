/-
Tests for the maps of moves.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem.Sanity
import Canon.FloerAnalysis.Naturality.SmallPerturbation.Sanity
import Canon.FloerAnalysis.Naturality.System.Sanity
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.FloerAnalysis.Naturality.StepBasepoint
import Canon.Lemmas.Supplements.StripFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators
import Canon.Lemmas.StatementNotions.MoveMaps.StepMap
import Canon.Lemmas.StatementNotions.StepMap.Genus
import Canon.Lemmas.StatementNotions.StepMap.MovingTorus
import Canon.Models.FurtherNotions.GenusOneTriangles.StepValues
import Canon.Models.FurtherNotions.GenusOneTriangles.Vertices
import Canon.Models.StatementNotions.MoveMaps.GenusZero
import Canon.Models.StatementNotions.StepMap.SphereStabilisation
import Canon.StatementNotions.MoveMaps

/-!
# Tests for the maps of moves

* The identity of the manifold is a move with one map, the identity; a move made backwards has the
  inverse; the maps assigned to the edges of a based manifold are maps of moves, deformations aside.
* The chain maps assigned to these edges induce maps of moves on homology.
* A move keeps the genus, or it is a stabilisation with a long neck, or a destabilisation.
* Values: in genus zero a move has exactly one map, which keeps the level of the generator.  So from
  a vertex of genus zero to itself the set of the maps is that of the identity, not the empty set,
  nor the set of multiplication by `U`, nor that of all maps.  On the three-sphere the diagram of
  genus zero stabilises to one of genus one, the generator keeping its level, and back.
* The complex structure of the torus in the three-sphere moves to one that is another structure of
  the embedded surface, and this move has exactly one map, an isomorphism.
* Either circle of the standard diagram of genus one moves by an isotopy to another curve, its
  finger, and this move has exactly one map, an isomorphism: its triangle map.
* Two moves one after the other need not be a move.
-/

namespace StatementNotions

open FloerTheory FloerTheory.StabilisationValue FloerAnalysis HeegaardFloer

open StabilisationExample (base basePath baseSphere stabilisedBase)

open scoped Manifold ContDiff Polynomial

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)}

/-- Example: the identity of the manifold is a move, and its one map is the identity. -/
theorem isMoveMaps_id (n : FloerVertex X f s) : IsMoveMaps n n {LinearMap.id} := by
  have key := DiagramImageSanity.isTautologicalMap_id_iff f s n.diagram n.path
  convert IsMoveMaps.diffeomorphism (n := n) (n' := n) _ (BasedDiffeomorphism.isIsotopicToId_refl X)
    (((key _).2 rfl).2.imp fun _ h => h.1)
  exact Set.ext fun m => (key m).symm

/-- The map of a move is in the set of the maps of one. -/
theorem exists_isMoveMaps_of_isStepMap {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (h : IsStepMap n n' m) : ∃ M, IsMoveMaps n n' M ∧ m ∈ M :=
  h.exists_isMoveMaps

/-- Between diagrams of one genus the elements of the sets of the maps of moves are the maps of
moves, one at a time. -/
theorem exists_isMoveMaps_mem_iff (hg : n'.diagram.genus = n.diagram.genus)
    (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) :
    (∃ M, IsMoveMaps n n' M ∧ m ∈ M) ↔ IsStepMap n n' m :=
  ⟨fun ⟨_, hM, hm⟩ => hM.isStepMap_of_genus_eq hg m hm, exists_isMoveMaps_of_isStepMap⟩

/-- A map assigned to an edge that is no deformation is one of the maps of a move. -/
theorem exists_isMoveMaps_of_isMap (μ : ElementaryMove n n') (hμ : ∀ h, μ ≠ .deformation n n' h)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : μ.IsMap m) :
    ∃ M, IsMoveMaps n n' M ∧ m ∈ M := by
  cases μ with
  | tautological _ _ d hd h => exact ⟨_, .diffeomorphism d hd h, hm⟩
  | continuation _ J hJ => exact ⟨_, .continuation hJ, hm⟩
  | deformation _ _ h => exact (hμ h rfl).elim
  | upper _ _ σ => exact ⟨_, .upper σ, hm⟩
  | lower _ _ σ => exact ⟨_, .lower σ, hm⟩
  | stabilisation _ _ K hs hK ε J' hst hl =>
    obtain ⟨φ, hφ, hi⟩ := exists_inducesOnHomology_of_isStabilisationEdgeMap hm
    exact ⟨_, .stabilisation K hs hK ε J' hst hl φ hφ, hi⟩
  | destabilisation _ _ K hs hK ε J' hst hl =>
    obtain ⟨e, he, rfl⟩ := hm
    obtain ⟨φ, hφ, hi⟩ := exists_inducesOnHomology_of_isStabilisationEdgeMap he
    exact ⟨_, .symm (.stabilisation K hs hK ε J' hst hl φ hφ), e, hi, rfl⟩

/-- What a chain map assigned to an edge that is no deformation induces on homology is one of the
maps of a move. -/
theorem exists_isMoveMaps_of_isChainMap (μ : ElementaryMove n n')
    (hμ : ∀ h, μ ≠ .deformation n n' h) {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : μ.IsChainMap φ)
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : InducesOnHomology φ m) :
    ∃ M, IsMoveMaps n n' M ∧ m ∈ M := by
  cases μ with
  | tautological _ _ d hd h =>
    exact ⟨_, .diffeomorphism d hd h, ChainSystemSanity.isMap_of_isChainMap_tautological hd
      (NaturalitySystem.pushesForward_of_isIsotopicToId hd s) h hφ hm⟩
  | continuation _ J hJ =>
    obtain ⟨_, -, T, K, hK, hr, hi⟩ :=
      ChainSystemSanity.isContinuationMap_of_isContinuationChainMap n J hJ hφ hm
    exact ⟨_, .continuation hJ, T, K, Supplements.isStripFamily_univ hK, hr, hi⟩
  | deformation _ _ h => exact (hμ h rfl).elim
  | upper _ _ σ => exact ⟨_, .upper σ, ChainSystemSanity.isMap_of_isUpperChainMap hφ hm⟩
  | lower _ _ σ => exact ⟨_, .lower σ, ChainSystemSanity.isMap_of_isLowerChainMap hφ hm⟩
  | stabilisation _ _ K hs hK ε J' hst hl =>
    exact ⟨_, .stabilisation K hs hK ε J' hst hl φ hφ, hm⟩
  | destabilisation _ _ K hs hK ε J' hst hl =>
    obtain ⟨ψ, hψ, hc, -, h₁, h₂⟩ := hφ
    obtain ⟨k, hk⟩ := exists_inducesOnHomology hc.2 hc.1
    exact ⟨_, .symm (.stabilisation K hs hK ε J' hst hl ψ hψ), .ofLinearMap k m
      ((hk.comp hm).unique (ChainSystemSanity.inducesOnHomology_of_homotopic h₂ .id))
      ((hm.comp hk).unique (ChainSystemSanity.inducesOnHomology_of_homotopic h₁ .id)), hk, rfl⟩

/-- A move with one map, an isomorphism, has the inverse as its one map when it is made
backwards. -/
theorem isMoveMaps_symm_iff (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) :
    IsMoveMaps n' n {e.symm.toLinearMap} ↔ IsMoveMaps n n' {e.toLinearMap} := by
  have key : ∀ {n n' : FloerVertex X f s} (e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup),
      IsMoveMaps n n' {e.toLinearMap} → IsMoveMaps n' n {e.symm.toLinearMap} := fun e h => by
    convert h.symm
    refine Set.ext fun m => ⟨fun hm => ⟨e, rfl, hm⟩, ?_⟩
    rintro ⟨e', he', rfl⟩
    rw [LinearEquiv.toLinearMap_injective he']
    rfl
  exact ⟨key e.symm, key e⟩

/-- A move keeps the genus, or one of the two diagrams is a stabilisation with a long neck of the
other, strongly admissible one at a point in general position. -/
theorem genus_of_isMoveMaps (h : IsMoveMaps n n' M) :
    n'.diagram.genus = n.diagram.genus ∨
      (∃ (K : StabilisationDatum n.diagram n.path) (ε : ℝ) (J' : n'.diagram.StructurePath),
        n.diagram.IsAdmissibleFor Flavour.minus s ∧ K.IsGeneralPosition s ∧
          IsStretchedStabilisation K ε n'.diagram J' ∧ IsLongNeck K ε s J') ∨
      ∃ (K : StabilisationDatum n'.diagram n'.path) (ε : ℝ) (J' : n.diagram.StructurePath),
        n'.diagram.IsAdmissibleFor Flavour.minus s ∧ K.IsGeneralPosition s ∧
          IsStretchedStabilisation K ε n.diagram J' ∧ IsLongNeck K ε s J' := by
  induction h with
  | diffeomorphism d _ h => exact Or.inl h.choose_spec.1.1
  | continuation => exact Or.inl rfl
  | perturbation _ _ hh => exact Or.inl hh.1
  | upper σ => exact Or.inl (genus_eq_of_upperStep σ)
  | lower σ => exact Or.inl (genus_eq_of_lowerStep σ)
  | stabilisation K hs hK ε J' hst hl => exact Or.inr (Or.inl ⟨K, ε, J', hs, hK, hst, hl⟩)
  | symm _ ih => exact ih.imp Eq.symm Or.symm

/-- Value: a move between two diagrams of genus zero, which both have one generator or both have
none, has exactly one map, an isomorphism that keeps the level of the generator. -/
theorem eq_singleton_of_isMoveMaps (h : IsMoveMaps n n' M) (h0 : n.diagram.genus = 0)
    (h1 : n'.diagram.genus = 0)
    (hs : Nonempty (n.diagram.spinGenerators s) ↔ Nonempty (n'.diagram.spinGenerators s)) :
    ∃ e : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup, M = {e.toLinearMap} ∧
      ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (j : f.levels),
        e (singleClass (fun x y => levelCount_eq_zero_of_genus_eq_zero h0 n.path x.1 y.1) x j) =
          singleClass (fun x y => levelCount_eq_zero_of_genus_eq_zero h1 n'.path x.1 y.1) y j :=
  exists_eq_singleton_of_genus_eq_zero h h0 h1 hs

/-- Value: from a vertex of genus zero to itself the identity is the one map of every move. -/
theorem isMoveMaps_self_iff (h0 : n.diagram.genus = 0)
    (M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup)) :
    IsMoveMaps n n M ↔ M = {LinearMap.id} := by
  refine ⟨fun h => ?_, fun h => h ▸ isMoveMaps_id n⟩
  obtain ⟨e, rfl, he⟩ := eq_singleton_of_isMoveMaps h h0 h0 Iff.rfl
  exact congrArg _ (linearMap_ext_singleClass _ fun x j => he x x j)

/-- Non-examples: at the diagram of genus zero of the three-sphere neither no map, nor
multiplication by `U`, which is an automorphism of `HF^∞`, nor all maps together are the maps of a
move. -/
theorem not_isMoveMaps_sphere (s : baseSphere.SpinClass) :
    ¬ IsMoveMaps (sphereVertex .infinity s) (sphereVertex .infinity s) ∅ ∧
      ¬ IsMoveMaps (sphereVertex .infinity s) (sphereVertex .infinity s)
        {(Polynomial.X : (ZMod 2)[X]) • LinearMap.id} ∧
      ¬ IsMoveMaps (sphereVertex .infinity s) (sphereVertex .infinity s) Set.univ := by
  obtain ⟨⟨x⟩, -⟩ := nonempty_spinGenerators s
  have hc := fun (a b : base.spinGenerators s) => levelCount_base basePath a.1 b.1
  let j : Flavour.infinity.levels := ⟨0, Set.mem_univ _⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact Set.singleton_ne_empty _ ((isMoveMaps_self_iff rfl _).1 h).symm
  · have h1 := (X_smul_singleClass hc x (j := j) (Set.mem_univ _)).symm.trans
      (LinearMap.congr_fun (Set.singleton_injective ((isMoveMaps_self_iff rfl _).1 h))
        (singleClass hc x j))
    simpa [j] using congrArg Subtype.val ((singleClass_inj hc).1 h1).2
  · have h0 := ((isMoveMaps_self_iff rfl _).1 h).le (Set.mem_univ 0)
    exact singleClass_ne_zero hc x j (LinearMap.congr_fun h0 (singleClass hc x j)).symm

/-- Example and value: on the three-sphere the diagram of genus zero stabilises to one of genus one.
The move has exactly one map, which keeps the level of the generator, and a move leads back with the
inverse. -/
theorem exists_isMoveMaps_stabilisation (f : Flavour) (s : baseSphere.SpinClass) :
    ∃ e : (sphereVertex f s).floerGroup ≃ₗ[(ZMod 2)[X]]
        (StabilisedVertexValues.vertex f s).floerGroup,
      IsMoveMaps (sphereVertex f s) (StabilisedVertexValues.vertex f s) {e.toLinearMap} ∧
      IsMoveMaps (StabilisedVertexValues.vertex f s) (sphereVertex f s) {e.symm.toLinearMap} ∧
      ∀ (x : base.spinGenerators s) (y : stabilisedBase.spinGenerators s) (j : f.levels),
        e (singleClass (fun a b => levelCount_base basePath a.1 b.1) x j) =
          singleClass (fun a b => levelCount_stabilisedBase StabilisedVertex.path a.1 b.1) y j := by
  obtain ⟨e, he, hv⟩ := exists_isStabilisationMap_sphere f s
  obtain ⟨φ, hφ, hi⟩ := exists_inducesOnHomology_of_isStabilisationEdgeMap
    (n := sphereVertex f s) (n' := StabilisedVertexValues.vertex f s) (m := e.toLinearMap)
    ⟨_, _, he, StabilisedVertexValues.isContinuationMap_id f s Set.univ trivial, rfl⟩
  have hM : {m | InducesOnHomology φ m} = {e.toLinearMap} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hi, fun _ h => InducesOnHomology.unique h hi⟩
  have h' : IsMoveMaps (sphereVertex f s) (StabilisedVertexValues.vertex f s) {e.toLinearMap} :=
    hM ▸ .stabilisation (n := sphereVertex f s) (n' := StabilisedVertexValues.vertex f s)
      StabilisationTests.datum (sphereVertex .minus s).isAdmissible
      (StabilisationTests.isGeneralPosition_datum s) (1 / 8) StabilisedVertex.path
      (SystemSanity.isLongNeck_example s).1 (SystemSanity.isLongNeck_example s).2 φ hφ
  exact ⟨e, h', (isMoveMaps_symm_iff e).2 h', hv⟩

/-- Example: the complex structure of the torus of the three-sphere moves.  The two vertices have
one embedded diagram, the identity of the surface is not holomorphic, and the move has exactly one
map, an isomorphism. -/
theorem exists_isMoveMaps_torus (f : Flavour) (s : ConjugateTorus.cliffordSphere.SpinClass) :
    ∃ m, IsMoveMaps (movingVertex f s 0) (movingVertex f s 1) {m} ∧ Function.Bijective m ∧
      ∀ h, IsImageDiagram (Diffeomorph.refl (𝓡 3) _ ∞) (movingVertex f s 0).diagram
        (movingVertex f s 1).diagram h → ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h := by
  obtain ⟨k, m, hk, hm, hb, -⟩ := SmallPerturbationSanity.exists_inducesOnHomology_torus f s 1
  refine ⟨m, ?_, hb, fun h hh => ?_⟩
  · have e : {l : (movingVertex f s 0).floerGroup →ₗ[(ZMod 2)[X]] (movingVertex f s 1).floerGroup |
        InducesOnHomology (sameGenerators f s k) l} = {m} :=
      Set.eq_singleton_iff_unique_mem.2 ⟨hm, fun _ h => h.unique hm⟩
    exact e ▸ .perturbation (n := movingVertex f s 0) (n' := movingVertex f s 1)
      (FurtherTheory.MovingTorus.areJoinedByRegularChoices_record s 1) k hk
  · rw [SmallPerturbationSanity.homeomorph_unique (X := baseSphere) hh
      (FurtherTheory.MovingTorus.agreeUpToStructure_record 1).1]
    exact TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)

/-- Non-example: two moves one after the other need not be a move.  On the three-sphere the standard
diagram of genus one destabilises, a half turn carries the result to another diagram of genus zero,
and no move leads there at once. -/
theorem exists_comp_not_isMoveMaps :
    ∃ n n' n'' : FloerVertex baseSphere .minus SphereVertices.frameClass,
      (∃ M, IsMoveMaps n n' M) ∧ (∃ M, IsMoveMaps n' n'' M) ∧ ∀ M, ¬ IsMoveMaps n n'' M := by
  obtain ⟨_, -, he, -⟩ := exists_isMoveMaps_stabilisation .minus SphereVertices.frameClass
  have hs := NaturalitySystem.pushesForward_of_isIsotopicToId
    SphereVertices.isIsotopicToId_turn SphereVertices.frameClass
  refine ⟨_, sphereVertex .minus _, (sphereVertex .minus _).push _ hs, ⟨_, he⟩,
    ⟨_, .diffeomorphism _ SphereVertices.isIsotopicToId_turn
      (((sphereVertex .minus _).isTautologicalMap_pushEquiv hs).2.imp fun _ h => h.1)⟩,
    fun k hk => ?_⟩
  rcases genus_of_isMoveMaps hk with g | ⟨K, ε, J', -, -, hst, -⟩ | ⟨K, ε, J', -, -, hst, -⟩
  · exact absurd (show (0 : ℕ) = 1 from g) zero_ne_one
  · exact absurd (show (0 : ℕ) = 1 + 1 from hst.1) (by norm_num)
  · obtain ⟨-, hε, h, hh⟩ := hst
    exact NaturalitySystem.not_isPlacedBy_turned StabilisationTests.datum
      StabilisationTests.isPlacedBy_example rfl SphereVertices.turn.map_basepoint K ⟨ε, hε⟩ J' h hh

end StatementNotions

namespace Supplements.MoveMapsSanity

open StatementNotions FloerAnalysis HeegaardFloer FurtherNotions.GenusOneTriangles

open StabilisationExample (torusEmbed)

open scoped Manifold ContDiff Polynomial

/-- Example: **an isotopy of an upper circle is a move.**  On the standard torus in the three-sphere
the upper circle is isotoped to a finger, so that the two vertices are not one embedded diagram with
two complex structures.  The move has exactly one map, an isomorphism. -/
theorem exists_isMoveMaps_isotopy_upper (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup),
      n.diagram.genus = 1 ∧ IsMoveMaps n n' {m} ∧ Function.Bijective m ∧
        ∀ h, ¬ IsImageDiagram (Diffeomorph.refl (𝓡 3) _ ∞) n.diagram n'.diagram h := by
  -- the basepoint stays a variable, so that no coordinates are compared
  obtain ⟨b, hb⟩ : ∃ b, torusEmbed CliffordFinger.point = b := ⟨_, rfl⟩
  let s : (sphereAt b).SpinClass := SphereVertices.frameClass
  obtain ⟨m, hm, h⟩ := exists_bijective_isMap_upperStep_iff f s
  refine ⟨sphereAt b, s, upperVertex hb f s, upperImageVertex hb f s, m, rfl, ?_, hm,
    fun h hh => ?_⟩
  · refine (congrArg (IsMoveMaps _ _) (Set.ext fun m' => ?_)).mpr
      (.upper (n := upperVertex hb f s) (n' := upperImageVertex hb f s) ((FingerSteps.upperStep f s
        isNearlySymmetricPathFor_upper isNearlySymmetricPathFor_upper).withBasepoint b))
    exact (h m').symm.trans ((isMap_withBasepoint_iff b).1 _).symm
  · obtain ⟨y, hy⟩ := FurtherProofs.FloerNaturality.exists_carries hh
      (FingerSteps.upperSource s).1
    have hys := FurtherProofs.FloerNaturality.mem_spinGenerators_of_carries hh hy
      (FingerSteps.upperSource s).2
    obtain rfl : h = Homeomorph.refl _ := Homeomorph.ext fun p =>
      (upperVertex hb f s).diagram.isDiagram.complexStructure.isEmbedding.injective
        (congrFun hh.2.2.2.1 p)
    obtain rfl : y = (FingerSteps.upperTarget s).1 := congrArg Subtype.val
      ((subsingleton_upper f s hb).2.elim ⟨y, hys⟩ (FingerSteps.upperTarget s))
    exact not_carries.1 hy

/-- Example: so is an isotopy of a lower circle. -/
theorem exists_isMoveMaps_isotopy_lower (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup),
      n.diagram.genus = 1 ∧ IsMoveMaps n n' {m} ∧ Function.Bijective m ∧
        ∀ h, ¬ IsImageDiagram (Diffeomorph.refl (𝓡 3) _ ∞) n.diagram n'.diagram h := by
  obtain ⟨b, hb⟩ : ∃ b, torusEmbed (CliffordFinger.swap CliffordFinger.point) = b := ⟨_, rfl⟩
  let s : (sphereAt b).SpinClass := SphereVertices.frameClass
  obtain ⟨m, hm, h⟩ := exists_bijective_isMap_lowerStep_iff f s
  refine ⟨sphereAt b, s, lowerVertex hb f s, lowerImageVertex hb f s, m, rfl, ?_, hm,
    fun h hh => ?_⟩
  · refine (congrArg (IsMoveMaps _ _) (Set.ext fun m' => ?_)).mpr
      (.lower (n := lowerVertex hb f s) (n' := lowerImageVertex hb f s) ((FingerSteps.lowerStep f s
        isNearlySymmetricPathFor_lower isNearlySymmetricPathFor_lower).withBasepoint b))
    exact (h m').symm.trans ((isMap_withBasepoint_iff b).2 _).symm
  · obtain ⟨y, hy⟩ := FurtherProofs.FloerNaturality.exists_carries hh
      (FingerSteps.lowerSource s).1
    have hys := FurtherProofs.FloerNaturality.mem_spinGenerators_of_carries hh hy
      (FingerSteps.lowerSource s).2
    obtain rfl : h = Homeomorph.refl _ := Homeomorph.ext fun p =>
      (lowerVertex hb f s).diagram.isDiagram.complexStructure.isEmbedding.injective
        (congrFun hh.2.2.2.1 p)
    obtain rfl : y = (FingerSteps.lowerTarget s).1 := congrArg Subtype.val
      ((subsingleton_lower f s hb).2.elim ⟨y, hys⟩ (FingerSteps.lowerTarget s))
    exact not_carries.2 hy

end Supplements.MoveMapsSanity
