/-
Tests of the incoming and the outgoing boundary of a bordism.
-/
import Canon.Bordism.Bend
import Canon.Bordism.Glue
import Canon.Bordism.TwoDim
import Canon.Bordism.Unoriented.Bend
import Canon.Bordism.Unoriented.Forget
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.Unoriented.Collar
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Manifold.OrientedBoundary
import Canon.Published2.Bordism.Boundary

/-!
# Tests of `Canon.Published2.Bordism.Boundary`

The in-boundary and the out-boundary are disjoint closed sets which fill the boundary, so each is
a union of connected components of it.  With the rule "outward normal first" the boundary
orientation is that of `N` on the out-boundary and the opposite of that of `M` on the in-boundary.

Examples: the two ends of a cylinder; the disc, whose in-boundary is empty; the cylinder with both
ends incoming, whose out-boundary is empty.  Reversing a bordism exchanges the two parts, and
gluing keeps the free ones.  The same sets are the incoming and the outgoing boundary of the
bordism without orientation.
-/

namespace Published2.BordismBoundarySanity

open Set Module
open scoped Manifold ContDiff

variable {m : ℕ}

section Oriented

open Published2.Bordism

variable {M N P : BordismB.ClosedOrientedManifold m} (W : BordismB M N)

/-- The in-boundary and the out-boundary fill the boundary. -/
theorem inBoundary_union_outBoundary :
    inBoundary W ∪ outBoundary W = (𝓡∂ (m + 1)).boundary W.carrier := by
  rw [← W.range_sumElim_ends, Set.Sum.elim_range]
  rfl

/-- The in-boundary and the out-boundary do not meet. -/
theorem disjoint_inBoundary_outBoundary : Disjoint (inBoundary W) (outBoundary W) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  exact W.inCollar_ne_outCollar _ _ h.symm

/-- The in-boundary and the out-boundary are closed. -/
theorem isClosed_inBoundary_and_isClosed_outBoundary :
    IsClosed (inBoundary W) ∧ IsClosed (outBoundary W) :=
  ⟨W.isClosedEmbedding_inCollar_zero.isClosed_range,
    W.isClosedEmbedding_outCollar_zero.isClosed_range⟩

/-- The in-boundary is a union of connected components of the boundary. -/
theorem connectedComponentIn_subset_inBoundary {w : W.carrier} (hw : w ∈ inBoundary W) :
    connectedComponentIn ((𝓡∂ (m + 1)).boundary W.carrier) w ⊆ inBoundary W := by
  have hb : w ∈ (𝓡∂ (m + 1)).boundary W.carrier :=
    inBoundary_union_outBoundary W ▸ Or.inl hw
  have hd := disjoint_inBoundary_outBoundary W
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn
    (inBoundary W) (outBoundary W) (isClosed_inBoundary_and_isClosed_outBoundary W).1
    (isClosed_inBoundary_and_isClosed_outBoundary W).2 ?_ ?_).resolve_right fun h =>
      Set.disjoint_left.1 hd hw (h (mem_connectedComponentIn hb))
  · rw [inBoundary_union_outBoundary]
    exact connectedComponentIn_subset _ _
  · rw [hd.inter_eq, inter_empty]

/-- At a point of the out-boundary, an outward vector followed by a positive frame of `N` is a
positive frame of the bordism. -/
theorem exists_basis_outEnd (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (y : N.carrier)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡 m) y))
    (hb : b.orientation = N.orientation.toFun y) :
    ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
        (TangentSpace (𝓡∂ (m + 1)) (W.outEnd y)),
      c.orientation = W.orientation.toFun (W.outEnd y) ∧
        Manifold.IsOutwardPointing (𝓡∂ (m + 1)) (W.outEnd y) (c (Fin.cast h 0)) ∧
          ∀ i, c (Fin.cast h i.succ) = mfderiv (𝓡 m) (𝓡∂ (m + 1)) W.outEnd y (b i) := by
  obtain ⟨C, hC, hC0, hCi⟩ := W.exists_basis_outCollarDeriv y h b hb
  refine ⟨C, hC, ?_, fun i => (hCi i).trans (W.mfderiv_outEnd_apply y (b i)).symm⟩
  rw [hC0, Manifold.isOutwardPointing_iff_apply_zero_neg]
  refine ⟨W.isBoundaryPoint_outEnd y, ?_⟩
  have h1 := W.outCollarDeriv_apply_zero_pos y
  have h2 : ((-(EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), 0) :
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
        -(EuclideanSpace.single 0 1, 0) := by simp
  rw [h2, map_neg, PiLp.neg_apply]
  exact neg_lt_zero.2 h1

/-- The boundary orientation of a bordism from `M` to `N`, outward normal first, is the opposite
of the orientation of `M` on the in-boundary and the orientation of `N` on the out-boundary. -/
theorem isBoundary_ends [NeZero m] :
    (M.reverse.sum N).orientation.IsBoundary (Sum.elim W.inEnd W.outEnd) W.orientation := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  refine Manifold.Orientation.IsBoundary.of_forall_exists_basis
    (W.contMDiff_sumElim_ends.of_le (by simp)) W.isClosedEmbedding_sumElim_ends.isEmbedding
    W.range_sumElim_ends h ?_ (fun h0 => absurd h0 (by simp [NeZero.ne m]))
  rintro (x | y) b hb
  · obtain ⟨c, hc, hc0, hci⟩ := exists_basis_outEnd W.mate h x b hb
    exact ⟨c, hc, hc0, fun i => (hci i).trans (DFunLike.congr_fun
      (Manifold.mfderiv_comp_inl (I := 𝓡 m) (Sum.elim W.inEnd W.outEnd) x) (b i))⟩
  · obtain ⟨c, hc, hc0, hci⟩ := exists_basis_outEnd W h y b hb
    exact ⟨c, hc, hc0, fun i => (hci i).trans (DFunLike.congr_fun
      (Manifold.mfderiv_comp_inr (I := 𝓡 m) (Sum.elim W.inEnd W.outEnd) y) (b i))⟩

/-- The in-boundary of the cylinder `[0, 1] × M` is `{0} × M`. -/
theorem inBoundary_cylinder (M : BordismB.ClosedOrientedManifold m) :
    BordismB.cylinderDiffeomorph M '' inBoundary (BordismB.cylinder M) =
      {p | (p.1 : ℝ) = 0} := by
  ext p
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact congrArg (fun q : Icc (0 : ℝ) 1 × M.carrier => (q.1 : ℝ))
      (BordismB.inEnd_cylinder_apply M x)
  · intro hp
    exact ⟨_, ⟨p.2, rfl⟩, (BordismB.inEnd_cylinder_apply M p.2).trans
      (Prod.ext (Subtype.ext hp.symm) rfl)⟩

/-- The out-boundary of the cylinder `[0, 1] × M` is `{1} × M`. -/
theorem outBoundary_cylinder (M : BordismB.ClosedOrientedManifold m) :
    BordismB.cylinderDiffeomorph M '' outBoundary (BordismB.cylinder M) =
      {p | (p.1 : ℝ) = 1} := by
  ext p
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact congrArg (fun q : Icc (0 : ℝ) 1 × M.carrier => (q.1 : ℝ))
      (BordismB.outEnd_cylinder_apply M x)
  · intro hp
    exact ⟨_, ⟨p.2, rfl⟩, (BordismB.outEnd_cylinder_apply M p.2).trans
      (Prod.ext (Subtype.ext hp.symm) rfl)⟩

/-- Reversing a bordism exchanges its in-boundary and its out-boundary. -/
theorem inBoundary_reverse_and_outBoundary_reverse :
    inBoundary W.reverse = outBoundary W ∧ outBoundary W.reverse = inBoundary W :=
  ⟨rfl, rfl⟩

/-- The in-boundary of a gluing is that of the first piece, and its out-boundary is that of the
second. -/
theorem inBoundary_glue_and_outBoundary_glue (W' : BordismB N P) :
    inBoundary (BordismB.glue W W') = BordismB.glueInl W W' '' inBoundary W ∧
      outBoundary (BordismB.glue W W') = BordismB.glueInr W W' '' outBoundary W' :=
  ⟨Set.range_comp (BordismB.glueInl W W') W.inEnd,
    Set.range_comp (BordismB.glueInr W W') W'.outEnd⟩

/-- The disc, a bordism from the empty manifold to the circle, has empty in-boundary, and its
out-boundary is its whole boundary and is not empty. -/
theorem inBoundary_disc_and_outBoundary_disc :
    inBoundary BordismB.disc = ∅ ∧ (outBoundary BordismB.disc).Nonempty ∧
      outBoundary BordismB.disc = (𝓡∂ 2).boundary BordismB.disc.carrier := by
  have h : inBoundary BordismB.disc = ∅ := Set.range_eq_empty _
  refine ⟨h, ⟨_, (1 : Circle), rfl⟩, ?_⟩
  rw [← inBoundary_union_outBoundary, h, empty_union]

/-- A bordism with its outgoing end bent to the incoming side has its whole boundary as
in-boundary, and its out-boundary is empty. -/
theorem inBoundary_bendOut_and_outBoundary_bendOut :
    inBoundary W.bendOut = (𝓡∂ (m + 1)).boundary W.carrier ∧ outBoundary W.bendOut = ∅ := by
  have h : outBoundary W.bendOut = ∅ := Set.range_eq_empty _
  refine ⟨?_, h⟩
  have := inBoundary_union_outBoundary W.bendOut
  rwa [h, union_empty] at this

end Oriented

section Unoriented

open Published2.UnorientedBordism

/-- Forgetting the orientation of a bordism changes neither its incoming nor its outgoing
boundary. -/
theorem inBoundary_forget_and_outBoundary_forget {M N : BordismB.ClosedOrientedManifold m}
    (W : BordismB M N) :
    inBoundary W.forget = Published2.Bordism.inBoundary W ∧
      outBoundary W.forget = Published2.Bordism.outBoundary W :=
  ⟨rfl, rfl⟩

variable {M N : Unoriented.BordismB.ClosedManifold m} (W : Unoriented.BordismB M N)

/-- The incoming and the outgoing boundary fill the boundary and do not meet. -/
theorem isCompl_inBoundary_outBoundary :
    inBoundary W ∪ outBoundary W = (𝓡∂ (m + 1)).boundary W.carrier ∧
      Disjoint (inBoundary W) (outBoundary W) := by
  constructor
  · rw [W.boundary_eq, W.image_inCollar_zero, W.image_outCollar_zero]
    rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact W.inCollar_ne_outCollar _ _ h.symm

/-- Reading a bordism backwards exchanges its incoming and its outgoing boundary. -/
theorem inBoundary_mate_and_outBoundary_mate :
    inBoundary W.mate = outBoundary W ∧ outBoundary W.mate = inBoundary W :=
  ⟨rfl, rfl⟩

end Unoriented

end Published2.BordismBoundarySanity
