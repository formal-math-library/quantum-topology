import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TwistScalar
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Degrees
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Word
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.NetworkColours

/-!
# The colours of the model of a bounding pair

The legs through the points of a decorated surface, read upwards, run against the signs. The loops
get colours `V_j`, the two edges through the discs of the pair `V_{-(a+2s)}` and `V_a`, so that the
rows of the model graph are those of the network.

## Main definitions

* `Canon.DecoratedSurface.pointEnds`: the ends of the strands through the points, read upwards.
* `Canon.JohnsonModel.networkColouring`: the colouring of the model.

## Main results

* `Canon.JohnsonModel.lowerEnds_networkColouring`, `Canon.JohnsonModel.upperEnds_networkColouring`
* `Canon.DecoratedSurface.weightDegree_pointEnds`
* `Canon.UnrolledWeightModule.twistScalar_div_pow_ne_one`: the shift changes the twist of the second
  edge by
  a factor of infinite order.
-/

noncomputable section

open CategoryTheory

namespace Canon

open UnrolledWeightModule SlicedTangle

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

/-- The ends of the strands through the points, read from the state to the test: a positive point
has a downward strand. -/
def pointEnds (S : DecoratedSurface r) : List (TangleEnd (UnrolledWeightModule r)) :=
  List.ofFn fun i => (S.colour i, !S.sign i)

variable {S : DecoratedSurface r}

lemma not_isZero_of_mem_pointEnds (h : ∀ i, ¬ Limits.IsZero (S.colour i)) :
    ∀ p ∈ S.pointEnds, ¬ Limits.IsZero p.1 := by
  intro p hp
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
  exact h i

/-- The strands through the points have total degree zero in either direction. -/
theorem weightDegree_pointEnds [ConnectedSpace S.surface.carrier] :
    weightDegree (r := r) 0 (endsObject id S.pointEnds) := by
  obtain ⟨d, hd, hsum, -⟩ := S.exists_pointDegrees
  have h := weightDegree_endsObject (F := S.colour) (g := fun i => if S.sign i then d i else -d i)
    ((List.finRange S.numPoints).map fun i => (i, !S.sign i)) fun p _ => hd p.1
  rw [List.map_map, List.map_congr_left (g := fun i => -d i) fun i _ => ?_, ← List.ofFn_eq_map,
    List.sum_ofFn, Finset.sum_neg_distrib, hsum, neg_zero] at h
  · have e : ∀ s : List (TangleEnd (Fin S.numPoints)),
        endsObject S.colour s = endsObject id (s.map fun p => (S.colour p.1, p.2)) := by
      intro s
      induction s with
      | nil => rfl
      | cons p s ih => exact congrArg (MonoidalCategory.tensorObj (endObject S.colour p)) ih
    rwa [e, List.map_map, ← List.ofFn_eq_map] at h
  · cases hs : S.sign i <;> simp [hs]

/-- The points of a union with a sphere of degree `k` give those of the surface followed by those
of the sphere. -/
theorem pointEnds_disjointUnion (k : ℤ) :
    (S.disjointUnion (gradingSphere r k)).pointEnds = S.pointEnds ++ gradingEnds r k := by
  show List.ofFn (fun i : Fin (S.numPoints + (gradingSlots k).length) =>
      (((S.disjointUnion (gradingSphere r k)).colour i,
        !(S.disjointUnion (gradingSphere r k)).sign i) : TangleEnd (UnrolledWeightModule r))) = _
  rw [List.ofFn_add]
  congr 1
  · refine congrArg List.ofFn (funext fun i => ?_)
    show (Sum.elim S.colour _ (finSumFinEquiv.symm (Fin.castAdd _ i)),
      !Sum.elim S.sign _ (finSumFinEquiv.symm (Fin.castAdd _ i))) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  · refine List.ext_getElem (by simp [gradingEnds]) fun i h₁ h₂ => ?_
    have e : ∀ j : Fin 3, (!(![true, true, false] j)) = ![false, false, true] j := by decide
    simp [disjointUnion, gradingSphere, gradingEnds, finSumFinEquiv_symm_apply_natAdd, e]

end DecoratedSurface

namespace JohnsonModel

variable (l : Layout) (a : ℂ) (s : ℤ) (j : Fin l.genus → ℂ)
  (pts : Fin l.points → TangleEnd (UnrolledWeightModule r))
  (circle : Fin l.genus → UnrolledWeightModule r)

/-- The colouring of the model: loops of colours `V_j`, the left edge of the pair `V_{-(a+2s)}`
and the right edge `V_a`, both upwards. -/
def networkColouring : Colouring l (UnrolledWeightModule r) where
  left i := if i.1 = l.pair then (highestWeightModule r (-(a + 2 * s)), true)
    else (highestWeightModule r (j i), false)
  right := (highestWeightModule r a, true)
  point := pts
  circle := circle

variable {l a s j pts circle}

lemma legPairs_networkColouring (t : List (Fin l.genus)) (ht : ∀ i ∈ t, i.1 ≠ l.pair) :
    (networkColouring l a s j pts circle).legPairs t = loopEnds r (t.map j) := by
  rw [Colouring.legPairs, loopEnds, List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  simp [Colouring.legEnd, networkColouring, ht i hi, TangleEnd.flip]

/-- The top of the lower coupon is the row of the side with the points. -/
theorem lowerEnds_networkColouring :
    (networkColouring l a s j pts circle).lowerEnds =
      (highestWeightModule r (-(a + 2 * s)), true) :: (highestWeightModule r a, true) ::
        (loopEnds r ((holes l 0 l.pair).map j) ++ List.ofFn pts) := by
  rw [Colouring.lowerEnds_eq, Colouring.pointRow, List.take_of_length_le (by simp)]
  have e : holes l 0 (l.pair + 1) = ⟨l.pair, l.pair_lt⟩ :: holes l 0 l.pair := by
    refine (eq_holes (List.pairwise_cons.2 ⟨fun i hi => Fin.lt_def.2 (mem_holes.1 hi).2,
      pairwise_holes⟩) fun i => ?_).symm
    simp only [List.mem_cons, mem_holes, Fin.ext_iff]
    omega
  rw [e, ← legPairs_networkColouring (a := a) (s := s) (pts := pts) (circle := circle)
    (holes l 0 l.pair) fun i hi => (mem_holes.1 hi).2.ne]
  simp [Colouring.legPairs, Colouring.legEnd, networkColouring]

/-- The bottom of the upper coupon is the pair. -/
theorem middleEnds_networkColouring :
    (networkColouring l a s j pts circle).middleEnds =
      [(highestWeightModule r (-(a + 2 * s)), true), (highestWeightModule r a, true)] := by
  simp [Colouring.middleEnds, Colouring.legEnd, networkColouring]

/-- The top of the upper coupon is the row of the loops above the pair. -/
theorem upperEnds_networkColouring :
    (networkColouring l a s j pts circle).upperEnds =
      loopEnds r ((holes l (l.pair + 1) l.genus).map j) := by
  rw [Colouring.upperEnds_eq]
  exact legPairs_networkColouring _ fun i hi => (Nat.lt_of_succ_le (mem_holes.1 hi).1).ne'

end JohnsonModel

namespace UnrolledWeightModule

/-- The twist scalars of `V_a` and of its shift by two differ by a factor of infinite order. -/
theorem twistScalar_div_pow_ne_one {a : ℂ} (ha : ∀ t : ℚ, a ≠ t) (n : ℕ) (hn : n ≠ 0) :
    (qPow r ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2) /
      qPow r (((a + 2) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)) ^ n ≠ 1 := by
  intro h
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (qPow_ne_zero _ _)), ← qPow_nat_mul,
    ← qPow_nat_mul] at h
  have h' := congrArg (· * qPow r (-(n * ((a ^ 2 - (r - 1 : ℂ) ^ 2) / 2)))) h
  simp only [← qPow_add, add_neg_cancel, qPow_zero] at h'
  obtain ⟨m, hm⟩ := (qPow_eq_one_iff (NeZero.ne r)).1 h'.symm
  refine ha (((r * m : ℤ) : ℚ) / n - 1) ?_
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  push_cast
  field_simp
  linear_combination hm / 2

end UnrolledWeightModule

end Canon

end
