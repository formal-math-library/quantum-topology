/-
Tests for Kirby tangles whose dots are erased.
-/
import Canon.Lemmas.StatementNotions.DiskFraming
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnErased
import Canon.StatementNotions.ErasedDots

/-!
# Tests for erased dots

The dotted unknots get the framing `0`, and the undotted components, closed or arcs, keep their
framing.  A dotted unknot round vertical strands becomes an undotted circle round these strands.
-/

namespace StatementNotions.ErasedDotsSanity

open Metric Set TangleB

variable {a c m : ℕ}

/-- **A dotted unknot gets the framing `0`.** -/
theorem selfLinking_natAdd (K : KirbyTangle a c m) (i : Fin m) :
    K.eraseDots.selfLinking (Fin.natAdd c i) = 0 := by
  refine selfLinking_eq_zero_of_disk (f := K.disk i) (K.areSpanningDisks.1 i)
    (fun w hw w' hw' e => (K.areSpanningDisks.2.1 i i w hw w' hw' e).2)
    (fun v hv => (K.areSpanningDisks.2.2.1 i v (sphere_subset_closedBall hv)).1) (fun t => ?_)
    fun t => ?_ <;> simp [KirbyTangle.eraseDots, withBoundaries]

/-- The undotted closed components keep their framing. -/
theorem selfLinking_castAdd (K : KirbyTangle a c m) (j : Fin c) :
    K.eraseDots.selfLinking (Fin.castAdd m j) = K.selfLinking j := by
  have e : K.eraseDots.pushOffLinking (Fin.castAdd m j) = K.toFramedTangleB.pushOffLinking j := by
    funext ε
    simp [FramedTangleB.pushOffLinking, KirbyTangle.eraseDots, withBoundaries]
  rw [FramedTangleB.selfLinking, e, FramedTangleB.selfLinking]

/-- The arcs keep their framing. -/
theorem framingNumber_eraseDots (K : KirbyTangle a c m) (i : Fin a) :
    K.eraseDots.framingNumber i = K.framingNumber i :=
  rfl

/-- The points of the dotted unknots are added to the tangle. -/
theorem carrier_eraseDots (K : KirbyTangle a c m) :
    K.eraseDots.carrier = K.carrier ∪ ⋃ i, K.disk i '' sphere 0 1 := by
  have h (i : Fin m) : K.disk i '' sphere 0 1 = range (K.eraseDots.circle (Fin.natAdd c i)) := by
    have e : K.eraseDots.circle (Fin.natAdd c i) =
        K.disk i ∘ circleMap 0 1 ∘ fun t : ℝ => 2 * Real.pi * t := by
      funext t
      simp [KirbyTangle.eraseDots, withBoundaries]
    rw [e, range_comp, (mul_left_surjective₀ Real.two_pi_pos.ne').range_comp, range_circleMap,
      abs_one]
  have h' (j : Fin c) : range (K.circle j) = range (K.eraseDots.circle (Fin.castAdd m j)) := by
    simp [KirbyTangle.eraseDots, withBoundaries]
  simp only [h, TangleB.carrier, h', union_assoc]
  refine congrArg _ (subset_antisymm (iUnion_subset fun j => ?_) (union_subset ?_ ?_))
  · induction j using Fin.addCases with
    | left j => exact fun p hp => Or.inl (mem_iUnion_of_mem j hp)
    | right j => exact fun p hp => Or.inr (mem_iUnion_of_mem j hp)
  · exact iUnion_subset fun j => subset_iUnion_of_subset (Fin.castAdd m j) subset_rfl
  · exact iUnion_subset fun j => subset_iUnion_of_subset (Fin.natAdd c j) subset_rfl

/-- Nothing changes if there is no dotted unknot. -/
theorem isReparam_eraseDots (K : KirbyTangle a c 0) : K.toFramedTangleB.IsReparam K.eraseDots :=
  K.isReparam_eraseDots

/-- **Strands through the disk of a dotted unknot become strands in an undotted circle** of framing
`0`. -/
theorem isMember_encircledStrands (v : List Bool) :
    FT.IsMember (encircledStrands v) (KirbyTangle.ring v true).eraseDots :=
  isMember_eraseDots_ring v

end StatementNotions.ErasedDotsSanity
