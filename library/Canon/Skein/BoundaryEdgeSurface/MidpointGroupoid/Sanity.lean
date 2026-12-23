/-
Tests for the fundamental groupoid of a marked surface at the middle points of its edges.
-/
import Canon.Skein.BoundaryEdgeSurface.MidpointGroupoid
import Canon.Skein.BoundaryEdgeSurface.Sanity
import Canon.AlgebraicTopology.FundamentalGroupoid.Vertices.Sanity
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Skein.PuncturedBigon.Surface
import Canon.Manifold.Models.ClosedBallSignature

/-!
# Tests for `Skein.BoundaryEdgeSurface.midpointGroupoid`

* The objects correspond to the boundary edges; every object is a point of the boundary, on
  exactly one edge, and it is the value of the parametrisation of this edge at `1/2`, not one of
  the two end points.
* Morphisms are classes of paths of the surface with fixed end points, composed by concatenation;
  the constant paths give the identities and reversed paths the inverses; the functor to the
  fundamental groupoid of the surface is full and faithful.
* A marked surface without boundary edge has the empty groupoid.
* On the bigon, a disc, there are two objects and exactly one morphism between any two of them.
* On the annulus with one edge at the angles from `0` to `1`, the object is the point at the
  angle `1/2`, and the endomorphisms contain infinitely many different classes of loops: the
  groupoid is not the trivial groupoid on `V`, and morphisms are not mere pairs of objects.
-/

namespace Skein.MidpointGroupoidSanity

open CategoryTheory Set BoundaryEdgeSurface BoundaryEdgeSurface.IsPuncturedBigon
open scoped Manifold ContDiff unitInterval

universe u

section General

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {A : Set (Set S)}
  (M : BoundaryEdgeSurface S A)

/-- The middle point of an edge is on this edge and on no other one. -/
theorem midpoint_mem_iff (a b : A) : edgeMidpoint M a ∈ (b : Set S) ↔ a = b := by
  have ha : edgeMidpoint M a ∈ (a : Set S) := BoundaryEdgeSurfaceSanity.param_mem M a _
  refine ⟨fun hb => ?_, fun h => h ▸ ha⟩
  by_contra hne
  exact disjoint_left.1 (M.pairwiseDisjoint a.2 b.2 fun h => hne (Subtype.ext h)) ha hb

/-- The objects are in bijection with the boundary edges, the edge `a` giving the value of its
parametrisation at `1/2`. -/
theorem exists_equiv_obj :
    ∃ e : A ≃ midpointGroupoid M,
      ∀ a, Subtype.val (e a) = M.param a (⟨1 / 2, by norm_num, by norm_num⟩ : I) :=
  ⟨Equiv.ofInjective _ fun a b h => (midpoint_mem_iff M a b).1
      (h ▸ BoundaryEdgeSurfaceSanity.param_mem M b _),
    fun _ => rfl⟩

/-- There are as many objects as boundary edges. -/
theorem card_obj : Nat.card (midpointGroupoid M) = A.ncard := by
  obtain ⟨e, -⟩ := exists_equiv_obj M
  rw [← Nat.card_congr e, Nat.card_coe_set_eq]

/-- An object is a boundary point of the surface. -/
theorem obj_mem_boundary (v : midpointGroupoid M) :
    (Subtype.val v : S) ∈ (𝓡∂ 2).boundary S := by
  obtain ⟨_, a, rfl⟩ := v
  exact BoundaryEdgeSurfaceSanity.param_mem_boundary M a _

/-- Every morphism is the class of a path of the surface, and two paths give the same morphism
exactly when they are homotopic with fixed end points. -/
theorem homOfPath_surjective_and_eq_iff (v w : range (edgeMidpoint M)) :
    Function.Surjective (fun f : Path (v : S) (w : S) =>
      (Topology.fundamentalGroupoidOn.homOfPath f :
        @Quiver.Hom (midpointGroupoid M) _ v w)) ∧
    ∀ f g : Path (v : S) (w : S),
      (Topology.fundamentalGroupoidOn.homOfPath f : @Quiver.Hom (midpointGroupoid M) _ v w) =
        Topology.fundamentalGroupoidOn.homOfPath g ↔ f.Homotopic g :=
  ⟨fun p => (Topology.fundamentalGroupoidOn_hom_exists_homOfPath p).imp fun _ h => h.symm,
    fun f g => Topology.fundamentalGroupoidOn_homOfPath_eq_iff f g⟩

/-- Composition is concatenation, first path first. -/
theorem homOfPath_trans {u v w : range (edgeMidpoint M)} (f : Path (u : S) (v : S))
    (g : Path (v : S) (w : S)) :
    (Topology.fundamentalGroupoidOn.homOfPath (f.trans g) :
        @Quiver.Hom (midpointGroupoid M) _ u w) =
      @CategoryStruct.comp (midpointGroupoid M) _ u v w
        (Topology.fundamentalGroupoidOn.homOfPath f)
        (Topology.fundamentalGroupoidOn.homOfPath g) :=
  rfl

/-- The identity at an object is the class of the constant path. -/
theorem homOfPath_refl (v : range (edgeMidpoint M)) :
    (Topology.fundamentalGroupoidOn.homOfPath (Path.refl (v : S)) :
      @Quiver.Hom (midpointGroupoid M) _ v v) = @CategoryStruct.id (midpointGroupoid M) _ v :=
  rfl

/-- Without boundary edges there is no object. -/
theorem isEmpty_of_eq_empty (h : A = ∅) : IsEmpty (midpointGroupoid M) := by
  obtain ⟨e, -⟩ := exists_equiv_obj M
  exact ⟨fun v => (h ▸ (e.symm v).2 : ((e.symm v) : Set S) ∈ (∅ : Set (Set S)))⟩

end General

section Disc

open MarkedDisc Manifold

/-- On a disc there is exactly one morphism between any two middle points. -/
theorem unique_hom_disc {A : Set (Set (ClosedBall 2))} (M : BoundaryEdgeSurface (ClosedBall 2) A)
    (v w : midpointGroupoid M) : Nonempty (v ⟶ w) ∧ Subsingleton (v ⟶ w) := by
  have : SimplyConnectedSpace (ClosedBall 2) := inferInstance
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  refine ⟨⟨Topology.fundamentalGroupoidOn.homOfPath
    (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) (PathConnectedSpace.somePath v w)⟩, ⟨fun p q => ?_⟩⟩
  obtain ⟨f, rfl⟩ := (homOfPath_surjective_and_eq_iff M ⟨v, hv⟩ ⟨w, hw⟩).1 p
  obtain ⟨g, rfl⟩ := (homOfPath_surjective_and_eq_iff M ⟨v, hv⟩ ⟨w, hw⟩).1 q
  exact ((homOfPath_surjective_and_eq_iff M ⟨v, hv⟩ ⟨w, hw⟩).2 f g).2
    (SimplyConnectedSpace.paths_homotopic f g)

/-- The bigon: its groupoid has two objects and is connected and simply connected. -/
theorem exists_bigon :
    ∃ M : BoundaryEdgeSurface (ClosedBall 2) ({discEdge 0, discEdge 1} : Set (Set (ClosedBall 2))),
      Nat.card (midpointGroupoid M) = 2 ∧
        ∀ v w : midpointGroupoid M, Nat.card (v ⟶ w) = 1 := by
  obtain ⟨M⟩ := BoundaryEdgeSurfaceSanity.nonempty_bigon
  obtain ⟨e, -⟩ := exists_equiv_obj M
  refine ⟨M, ?_, fun v w => Nat.card_eq_one_iff_unique.2
    ⟨(unique_hom_disc M v w).2, (unique_hom_disc M v w).1⟩⟩
  rw [← Nat.card_congr e, Nat.card_coe_set_eq, ncard_pair]
  exact fun h => absurd (injective_discEdge h) (by norm_num)

end Disc

section Annulus

open Surface.CutExamples

/-- The annulus with one boundary edge, at the angles from `0` to `1`, run by increasing angle. -/
noncomputable def oneEdge : BoundaryEdgeSurface Annulus {annulusEdge 0 1} where
  orientation := annulusOrientation
  finite := finite_singleton _
  param _ := annulusEdgeParam 0 1
  range_param a := (range_annulusEdgeParam zero_lt_one).trans a.2.symm
  isOrientedEmbedding_param _ :=
    exists_isOrientedHalfDisc_annulusEdgeParam zero_lt_one (by norm_num)
  pairwiseDisjoint := pairwiseDisjoint_singleton _ _

/-- The one object of the annulus with one edge is the point at the angle `1/2`. -/
theorem oneEdge_obj (v : midpointGroupoid oneEdge) :
    (Subtype.val v : Annulus) = annulusPt (1 / 2) := by
  obtain ⟨_, a, rfl⟩ := v
  show annulusEdgeParam 0 1 (⟨1 / 2, by norm_num, by norm_num⟩ : I) = _
  rw [annulusEdgeParam]
  norm_num

/-- It is not an end point of the edge. -/
theorem oneEdge_obj_ne (v : midpointGroupoid oneEdge) :
    (Subtype.val v : Annulus) ≠ annulusPt 0 ∧
      (Subtype.val v : Annulus) ≠ annulusPt 1 := by
  rw [oneEdge_obj]
  have h : ∀ t : ℝ, annulusPt (1 / 2) = annulusPt t → Circle.exp (1 / 2) = Circle.exp t :=
    fun t ht => congrArg Prod.fst ((Manifold.ModelChange.equiv _ _ _).injective ht)
  exact ⟨fun e => absurd (eq_of_circleExp_eq (h 0 e) (by norm_num)) (by norm_num),
    fun e => absurd (eq_of_circleExp_eq (h 1 e) (by norm_num [abs_le])) (by norm_num)⟩

/-- The loop that runs `k` times round the boundary circle from the angle `1/2`. -/
noncomputable def boundaryLoop (k : ℤ) : Path (annulusPt (1 / 2)) (annulusPt (1 / 2)) :=
  (Circle.loop (1 / 2) k).map (f := fun z => Manifold.ModelChange.equiv _
      (Circle × Set.Icc (0 : ℝ) 1) _ (z, (⊥ : Set.Icc (0 : ℝ) 1)))
    ((Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).continuous.comp
      (continuous_id.prodMk continuous_const))

/-- Loops with different winding numbers are different morphisms: the endomorphisms of the
object of the annulus with one edge are infinitely many. -/
theorem infinite_end_oneEdge (v : midpointGroupoid oneEdge) : Infinite (v ⟶ v) := by
  have hv := oneEdge_obj v
  obtain ⟨x, hx⟩ := v
  obtain rfl : x = annulusPt (1 / 2) := hv
  refine Infinite.of_injective
    (fun k : ℤ => Topology.fundamentalGroupoidOn.homOfPath (v := ⟨_, hx⟩) (w := ⟨_, hx⟩)
      (boundaryLoop k)) fun k l hkl => ?_
  have h := ((homOfPath_surjective_and_eq_iff oneEdge ⟨_, hx⟩ ⟨_, hx⟩).2 _ _).1 hkl
  let p : C(Annulus, Circle) :=
    ⟨fun z => ((Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm z).1,
      continuous_fst.comp
        (Manifold.ModelChange.homeomorph _ (Circle × Set.Icc (0 : ℝ) 1) _).symm.continuous⟩
  have h' : (Circle.loop (1 / 2) k).Homotopic (Circle.loop (1 / 2) l) := h.map p
  have e := congrArg (Circle.fundamentalGroupEquiv _)
    (congrArg FundamentalGroup.fromPath (Quotient.sound h'))
  simpa [Circle.fundamentalGroupEquiv_loop] using e

/-- In the annulus with two edges the two middle points are joined by paths that leave the set
of the middle points. -/
theorem nonempty_hom_puncturedBigon (v w : midpointGroupoid PuncturedBigonModel.surface) :
    Nonempty (v ⟶ w) := by
  have key : ∀ x : range (edgeMidpoint PuncturedBigonModel.surface),
      ∃ t : ℝ, (x : Annulus) = annulusPt t := by
    rintro ⟨_, a, rfl⟩
    rcases PuncturedBigonModel.eq_edgeL_or_edgeR a with rfl | rfl
    exacts [⟨_, PuncturedBigonModel.param_edgeL _⟩, ⟨_, PuncturedBigonModel.param_edgeR _⟩]
  obtain ⟨s, hs⟩ := key v
  obtain ⟨t, ht⟩ := key w
  exact ⟨Topology.fundamentalGroupoidOn.homOfPath
    (((PathConnectedSpace.somePath s t).map continuous_annulusPt).cast hs ht)⟩

end Annulus

end Skein.MidpointGroupoidSanity
