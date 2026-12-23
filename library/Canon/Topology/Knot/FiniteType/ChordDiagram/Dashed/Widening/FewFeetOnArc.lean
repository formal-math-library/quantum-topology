import Canon.Topology.Knot.FiniteType.ChordDiagram.Dashed


noncomputable section

open JacobiDiagram (HalfEdge)

namespace WideningFewFeet

open JacobiDiagram CircledJacobiSpace

def circleArc : TangleSkeleton where
  circles := 1
  arcs := 1
  top := 1
  bottom := 1
  ends := (Equiv.prodComm _ _).trans (Equiv.boolProdEquivSum _)

def theArc : Fin circleArc.circles ⊕ Fin circleArc.arcs := .inr ⟨0, Nat.one_pos⟩

def theCircle : Fin circleArc.circles := ⟨0, Nat.one_pos⟩

def arcChord : JacobiDiagram circleArc Empty where
  ends := {.foot theArc 0, .foot theArc 1}
  pair := Equiv.swap (.foot theArc 0) (.foot theArc 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    rw [← not_iff_not, not_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
    simp
  inner_mem _ _ _ h := by simp at h

def emptyDiagram (X : TangleSkeleton) : JacobiDiagram X Empty where
  ends := ∅
  pair := id
  pair_pair _ := rfl
  pair_eq_self _ := by simp
  inner_mem _ _ _ h := by simp at h

theorem circleFeet_arcChord : (arcChord.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl theCircle))
    fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = ∅ := by
  ext t
  simp [arcChord, theArc]

variable (R : Type*) [CommRing R]

theorem instance_circleArc : diagram R arcChord 0 ∈ fewFeetRelation R circleArc Empty 1 := by
  refine Submodule.subset_span ⟨arcChord, 0, theCircle, ?_, rfl⟩
  rw [circleFeet_arcChord, Finset.card_empty]
  omega

theorem arcChord_feet :
    HalfEdge.foot theArc 0 ∈ arcChord.ends ∧ HalfEdge.foot theArc 1 ∈ arcChord.ends := by
  simp [arcChord]

theorem circleArc_ne_ofLink (l : ℕ) : circleArc ≠ TangleSkeleton.ofLink l :=
  fun h => Nat.one_ne_zero (congrArg TangleSkeleton.arcs h)

theorem printed_case :
    diagram R (emptyDiagram (.ofLink 1)) 0 ∈ fewFeetRelation R (.ofLink 1) Empty 1 := by
  refine Submodule.subset_span ⟨_, 0, ⟨0, Nat.one_pos⟩, ?_, rfl⟩
  have h : ((emptyDiagram (.ofLink 1)).ends.preimage (JacobiDiagram.HalfEdge.foot (.inl ⟨0, Nat.one_pos⟩))
      fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2) = ∅ := by
    ext t
    simp [emptyDiagram]
  rw [h, Finset.card_empty]
  omega

end WideningFewFeet
