/-
Tests of the triples made of a closed 3-manifold, a coloured ribbon graph and a cohomology class.
-/
import Canon.CGP.AdmissibleTriple
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.CGP.RoundCompatible
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Published3.CGP.ColouredTriple

/-!
# The triples `(M, T, ω)`, tested

* The unknot of the 3-sphere coloured by `V_α`, with the class that takes the value `a` on a loop
  around it, is a triple; it is compatible exactly when `a` is the degree `α + r - 1` of `V_α`, and
  it has an edge with a projective colour exactly when `V_α` is projective.
* A triple need not be compatible: the class of the unknot may take any value on its meridian. So it
  is a class of the complement of the graph, and not one of the 3-sphere.
* On a connected manifold a triple is admissible exactly when it is compatible and its class is
  not integral or it has an edge with a projective colour.
-/

noncomputable section

namespace Published3.ColouredTripleSanity

open CategoryTheory AlgebraicTopology BordismB RibbonGraphB CGP
open QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff

/-! ### Edges with a projective colour -/

section Edge

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The graph of a drawing has an edge with a projective colour exactly when the drawing has a
ribbon coloured by a projective object. -/
theorem hasProjectiveEdge_graph_iff (P : InManifold.Drawing C o) :
    HasProjectiveEdge P.graph ↔
      ∃ ρ : Fin P.diagram.graph.ribbons, Projective (P.diagram.colouring.ribbon ρ) := by
  constructor
  · rintro ⟨e, X, he, hX⟩
    obtain ⟨ρ, rfl⟩ := he.exists_ribbon
    exact ⟨ρ, hX⟩
  · rintro ⟨ρ, hρ⟩
    exact ⟨_, _, P.isEdge ρ, hρ⟩

/-- On a connected manifold a triple is admissible exactly when it is compatible and either its
class takes a value outside `ℤ/2ℤ` on a closed curve or its graph has an edge with a projective
colour. -/
theorem isAdmissible_iff [ConnectedSpace M] (r : ℕ) [NeZero r] (T : InManifold (WeightModuleB r) o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    IsAdmissible r T w ↔ IsCompatible r T w ∧
      ((∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ n : ℤ,
        singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
          ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨ HasProjectiveEdge T) := by
  have h : HasProjectiveEdge T ↔ ∃ z ∈ T.strands, Projective z.2.2.2 := by
    constructor
    · rintro ⟨e, X, he, hX⟩
      obtain ⟨z, hz, -, rfl⟩ := he.exists_mem_strands he.nonempty.some_mem
      exact ⟨z, hz, hX⟩
    · rintro ⟨z, hz, hX⟩
      obtain ⟨e, -, he⟩ := T.exists_isEdge_of_mem_strands hz
      exact ⟨e, _, he, hX⟩
  rw [h]
  simp only [IsAdmissible, PreconnectedSpace.connectedComponent_eq_univ, Set.mem_univ, true_and,
    forall_const]

end Edge

/-- The empty graph of the 3-sphere has no edge, and so none with a projective colour. -/
theorem not_hasProjectiveEdge_void (r : ℕ) [NeZero r] :
    ¬ HasProjectiveEdge (InManifold.void (Manifold.sphereOrientation 3) :
      InManifold (WeightModuleB r) (Manifold.sphereOrientation 3)) :=
  fun ⟨e, X, he, _⟩ => InManifold.not_isEdge_of_strands_eq_empty rfl e X he

/-- The unknot of the 3-sphere coloured by `X` has an edge with a projective colour exactly when
`X` is projective. -/
theorem hasProjectiveEdge_roundGraph_iff (r : ℕ) [NeZero r] (X : WeightModuleB r) (d : Bool) :
    HasProjectiveEdge (roundGraph X d) ↔ Projective X := by
  constructor
  · rintro ⟨e, Y, he, hY⟩
    obtain ⟨-, rfl⟩ := (isEdge_roundGraph_iff X d).1 he
    exact hY
  · exact fun h => ⟨_, _, isEdge_roundGraph X d, h⟩

/-! ### The unknot of the 3-sphere -/

section Unknot

variable (r : ℕ) [NeZero r] (α : ℂ) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))

/-- The triple of the 3-sphere, the unknot coloured by the module `V_α`, and the class that takes
the value `a` on a loop that winds once around the unknot by the right-hand rule. -/
def unknot : ColouredTriple r where
  manifold := ClosedOrientedManifold.sphere 3
  graph := roundGraph (typicalModule r α) true
  cohomologyClass := roundClass (typicalModule r α) true _ a

/-- The triple of the unknot coloured by `V_α` is compatible exactly when its class takes on the
meridian of the unknot the degree `α + r - 1` of `V_α`. -/
theorem isCompatible_unknot_iff :
    IsCompatible r (unknot r α a).graph (unknot r α a).cohomologyClass ↔
      a = ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :=
  (isCompatible_roundGraph_typicalModule_iff r α true a).trans <| by
    rw [show roundSign true = 1 from rfl, one_zsmul]

/-- For `α` not an integer the module `V_α` is projective, and the unknot coloured by it has an
edge with a projective colour. -/
theorem hasProjectiveEdge_unknot (hα : ∀ n : ℤ, α ≠ n) : HasProjectiveEdge (unknot r α a).graph :=
  (hasProjectiveEdge_roundGraph_iff r _ true).2 (WeightModuleB.projective_typicalModule (Or.inl hα))

/-- For an integer `n` not divisible by `r` the module `V_n` is not projective, and the unknot
coloured by it has no edge with a projective colour. -/
theorem not_hasProjectiveEdge_unknot (n : ℤ) (hn : ¬ (r : ℤ) ∣ n) :
    ¬ HasProjectiveEdge (unknot r n a).graph :=
  fun h => not_isProjective_typicalModule hn ((hasProjectiveEdge_roundGraph_iff r _ true).1 h)

/-- On the 3-sphere there is a triple with a graph that has points and a class that is not zero. The
class lives on the complement of the graph: every class of the 3-sphere itself is zero. -/
theorem exists_cohomologyClass_ne_zero :
    ∃ X : ColouredTriple r, X.manifold = ClosedOrientedManifold.sphere 3 ∧
      X.graph.support.Nonempty ∧ X.cohomologyClass ≠ 0 := by
  refine ⟨unknot r 0 ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)), rfl, ?_, fun h => ?_⟩
  · have he := isEdge_roundGraph (typicalModule r 0) true
    exact he.nonempty.mono he.subset_support
  · obtain ⟨μ, hμ⟩ := exists_isMeridian_roundGraph (typicalModule r 0) true
    have h1 := evalLoop_roundClass_of_isMeridian (typicalModule r 0) true
      ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ μ hμ
    have h2 : roundClass (typicalModule r 0) true (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := h
    rw [h2, map_zero, show roundSign true = 1 from rfl, one_zsmul, eq_comm,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    rw [zsmul_eq_mul] at hk
    have h3 : ((k * 2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
      push_cast
      exact hk
    have h4 : k * 2 = 1 := by exact_mod_cast h3
    omega

end Unknot

end Published3.ColouredTripleSanity

end
