/-
Vertices of the three-sphere that differ in the complex structure of their surface.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem.Sanity
import Canon.FloerAnalysis.Naturality.SmallPerturbation.Sanity
import Canon.FloerAnalysis.Naturality.Stabilisation.Sanity

/-!
# A moving complex structure on the torus, with its vertices

The records of the standard diagram of genus one of the three-sphere with a moving complex
structure, `FurtherTheory.MovingTorus.record`, are vertices at the path that stays at the complex
structure.  The map `[x, i] ↦ [x, i]` between their complexes is a chain map.

## Main results

* `StatementNotions.MovedTorus.recordPath_mem_genericPaths`: the constant path is generic.
* `StatementNotions.MovedTorus.sameGenerators_single`: the values of `[x, i] ↦ [x, i]`.
* `StatementNotions.MovedTorus.exists_vertices`: two vertices with different complex structures.
-/

open scoped Manifold ContDiff Polynomial Real

open Set HeegaardFloer FloerAnalysis FurtherTheory.MovingTorus

noncomputable section

namespace StatementNotions.MovedTorus

open StabilisationExample (baseSphere cliffordBase)

/-- The path that stays at the complex structure of a record is generic. -/
theorem recordPath_mem_genericPaths (a : ℝ) : recordPath a ∈ GenericPaths (record a) := by
  obtain ⟨J₀, hd, hJ₀⟩ := (record a).exists_isNearlySymmetric
  have hp : IsNearlySymmetricPathFor SymmetricProductSpace.mk (record a).nearDiagonal
      (record a).metric (recordPath a) :=
    ConjugateTorus.isNearlySymmetric_complexPath (record a) rfl
  have h0 : IsNearlySymmetric (range ∘ (record a).lower) (range ∘ (record a).upper)
      (record a).marked (record a).nearDiagonal (record a).metric
      (complexStructure (record a).SymProduct) := ⟨hd, hp⟩
  refine ⟨hp, ⟨{F | IsNearlySymmetric (range ∘ (record a).lower) (range ∘ (record a).upper)
      (record a).marked (record a).nearDiagonal (record a).metric F},
      ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_, TorusSpheres.isSphereFree _ _ _ _⟩,
      fun _ _ => h0⟩, StabilisedVertex.isTransverse⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin ((record a).genus + 1 - 1) → ℂ) (record a).SymProduct |
      IsNearlySymmetric (range ∘ (record a).lower) (range ∘ (record a).upper) (record a).marked
        (record a).nearDiagonal (record a).metric F} =
      NearlySymmetricContractible.structures (record a).nearDiagonal
        (record a).metric)).contractibleSpace

/-- The map `[x, i] ↦ [x, i]` between two records carries the crossing at each level to the crossing
at that level. -/
theorem sameGenerators_single (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) (a : ℝ)
    (x : (record 0).spinGenerators s) (y : (record a).spinGenerators s) (i : f.levels) :
    sameGenerators (X := baseSphere) (D := record 0) (D' := record a) f s
        (FloerTheory.TorusTwist.twistDiffeo a).symm.toHomeomorph (Finsupp.single (x, i) 1) =
      Finsupp.single (y, i) (1 : ZMod 2) := by
  have hc : ∀ (b : ℝ) (x : (record b).spinGenerators s),
      (x.1.1 : SymmetricProductSpace AngleTorus 1) = StabilisedVertex.crossing :=
    fun b x => StabilisedVertex.coe_generator ⟨x.1.1, x.1.2⟩
  have : Subsingleton ((record a).spinGenerators s) :=
    ⟨fun u v => Subtype.ext (Subtype.ext ((hc a u).trans (hc a v).symm))⟩
  have : Fintype ((record a).spinGenerators s) := Fintype.ofSubsingleton y
  refine (StabilisationTests.levelMap_pointCoefficient_single _ x i).trans ?_
  rw [Fintype.sum_subsingleton _ y]
  exact congrArg _ (if_pos ⟨rfl, fun _ => AngleTorus.mk (Circle.exp π) (Circle.exp π),
    Equiv.refl _, (hc 0 x).symm, (congrArg SymmetricProductSpace.mk (funext fun _ =>
      FloerTheory.TorusTwist.twist_eq_self_of_snd (-a) rfl)).trans (hc a y).symm⟩)

/-- Two records of one embedded diagram at generic paths are vertices of the manifold based at the
common basepoint, joined by regular choices, with the same chain map and generators. -/
theorem exists_vertices_of_records {X : BasedThreeManifold} {f : Flavour}
    {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {D D' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {J' : D'.StructurePath}
    (hb : D'.inclusion D'.basepoint = D.inclusion D.basepoint) (ha : D.IsAdmissibleFor f s)
    (ha' : D'.IsAdmissibleFor f s) (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D')
    {h : D.Surface ≃ₜ D'.Surface} (hs : AreJoinedByRegularChoices s D J D' J')
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h)
    (hd : ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h)
    {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)} (hm : InducesOnHomology (sameGenerators f s h) m)
    (hx : Nonempty (D.spinGenerators s)) (hy : Nonempty (D'.spinGenerators s))
    (hv : ∀ x y (i : f.levels),
      sameGenerators f s h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2)) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface),
      AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path ∧
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
      n.AreHomotopic n' (sameGenerators f s h) (sameGenerators f s h) ∧
      Nonempty (n.diagram.spinGenerators s) ∧ Nonempty (n'.diagram.spinGenerators s) ∧
      ∀ x y (i : f.levels),
        sameGenerators f s h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) :=
  ⟨{ X with basepoint := D.inclusion D.basepoint }, s, ⟨D, J, rfl, ha, hJ⟩, ⟨D', J', hb, ha', hJ'⟩,
    h, hs, hh, hd, ChainSystemSanity.homotopic_refl ⟨hm.2.1, hm.1⟩, hx, hy, hv⟩

/-- **Two vertices with different complex structures**: on the three-sphere, for every flavour,
regular choices join two vertices at one embedded diagram, the identity of the
embedded surface is not holomorphic, and `[x, i] ↦ [x, i]` is a chain map of their complexes that
carries the one generator at each level to the one generator at that level. -/
theorem exists_vertices (f : Flavour) :
    ∃ (X : BasedThreeManifold) (s : X.SpinClass) (n n' : FloerVertex X f s)
      (h : n.diagram.Surface ≃ₜ n'.diagram.Surface),
      AreJoinedByRegularChoices s n.diagram n.path n'.diagram n'.path ∧
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h ∧
      ¬ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧
      n.AreHomotopic n' (sameGenerators f s h) (sameGenerators f s h) ∧
      Nonempty (n.diagram.spinGenerators s) ∧ Nonempty (n'.diagram.spinGenerators s) ∧
      ∀ x y (i : f.levels),
        sameGenerators f s h (Finsupp.single (x, i) 1) = Finsupp.single (y, i) (1 : ZMod 2) := by
  obtain ⟨hu⟩ := SmoothEulerStructure.nonempty_unique_sphereThree
  obtain ⟨h, m, hh, hm, -⟩ :=
    SmallPerturbationSanity.exists_inducesOnHomology_torus f hu.default 1
  obtain rfl := SmallPerturbationSanity.homeomorph_unique (X := baseSphere) hh
    (agreeUpToStructure_record 1).1
  have hb : (record 1).inclusion (record 1).basepoint = (record 0).inclusion (record 0).basepoint :=
    (congrArg cliffordBase.inclusion (isTwist 1).basepoint).trans
      (congrArg cliffordBase.inclusion (isTwist 0).basepoint).symm
  exact exists_vertices_of_records (X := baseSphere) hb
    (ConjugateTorus.isAdmissibleFor_of_marked (record 0) rfl f hu.default)
    (ConjugateTorus.isAdmissibleFor_of_marked (record 1) rfl f hu.default)
    (recordPath_mem_genericPaths 0) (recordPath_mem_genericPaths 1)
    (areJoinedByRegularChoices_record hu.default 1) hh
    (FloerTheory.TorusTwist.not_mdifferentiable_twist (neg_ne_zero.2 one_ne_zero)) hm
    (SmallPerturbationSanity.nonempty_spinGenerators_record hu.default 0)
    (SmallPerturbationSanity.nonempty_spinGenerators_record hu.default 1)
    (sameGenerators_single f hu.default 1)

end StatementNotions.MovedTorus
