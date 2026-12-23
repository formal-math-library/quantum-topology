import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate

/-!
# Ordered tetrahedra in a certified gluing

The value of the Chern–Simons class from a gluing needs the vertices of each tetrahedron ordered
so that every pairing respects the orders on the faces, pairings that take vectors to vectors up to
sign, and the signs of the ordered tetrahedra.  All three are tested on the data.

## Main definitions

* `VolumeConjecture.Expansion.GluingData.rankPerm`: ranks of vertices as a permutation.
* `VolumeConjecture.Expansion.GluingData.orderTest`: the test of orders and signs.

## Main results

* `VolumeConjecture.Expansion.GluingData.IsValid.mulVec_vertex`
* `VolumeConjecture.Expansion.GluingData.rankPerm_lt_iff`
* `VolumeConjecture.Expansion.GluingData.im_crossRatio_ordered`
-/

noncomputable section

open Matrix

namespace VolumeConjecture.Expansion

open Canon Canon.IdealTetrahedron

namespace GluingData

variable {n : ℕ} (D : GluingData n)

/-- The ranks of the vertices of each tetrahedron as a permutation. -/
def rankPerm (rank : Fin n → Fin 4 → Fin 4) (i : Fin n) : Equiv.Perm (Fin 4) :=
  permOf (rank i)

/-- The test that the orders agree on glued faces and that the ordered tetrahedra have the signs
given, positive where `positive` holds. -/
def orderTest (rank : Fin n → Fin 4 → Fin 4) (positive : Fin n → Bool) : Bool :=
  decide (∀ i a b c, b = a ∨ c = a ∨
    (rankPerm rank i b < rankPerm rank i c ↔
      rankPerm rank (D.neighbour i a) (D.perm i a b) <
        rankPerm rank (D.neighbour i a) (D.perm i a c))) &&
  decide (∀ i,
    if positive i then (D.flagBall (i, (rankPerm rank i).symm)).imPos = true
    else (D.flagBall (i, (rankPerm rank i).symm)).imNeg = true)

variable {D} {u : ℂ} {rank : Fin n → Fin 4 → Fin 4} {positive : Fin n → Bool}

/-- The orders agree on glued faces. -/
theorem rankPerm_lt_iff (h : D.orderTest rank positive = true) (i : Fin n) (a b c : Fin 4)
    (hb : b ≠ a) (hc : c ≠ a) :
    rankPerm rank i b < rankPerm rank i c ↔
      rankPerm rank (D.neighbour i a) (D.perm i a b) <
        rankPerm rank (D.neighbour i a) (D.perm i a c) :=
  ((of_decide_eq_true (Bool.and_eq_true_iff.1 h).1 i a b c).resolve_left hb).resolve_left hc

/-- The pairings take the vectors of a face to those of the partner up to sign. -/
theorem IsValid.mulVec_vertex (hV : D.IsValid) (hu : D.root.IsRoot u) (i : Fin n) (a b : Fin 4)
    (hb : b ≠ a) :
    ((D.gluing u).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (D.gluing u).vertex i b =
        (D.gluing u).vertex (D.neighbour i a) (D.perm i a b) ∨
      ((D.gluing u).pairing i a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ (D.gluing u).vertex i b =
        -(D.gluing u).vertex (D.neighbour i a) (D.perm i a b) := by
  obtain ⟨s, hs, h1, h2⟩ := (of_decide_eq_true hV.vertex i a b).resolve_left hb
  have hne := (hV.coe_pairing hu i a).1
  have h1' := RootData.coeffValue_eq_of_eqElt (u := u) h1
  have h2' := RootData.coeffValue_eq_of_eqElt (u := u) h2
  rw [coeffValue_smulCoeffs] at h1' h2'
  rw [hV.vectorValue_image hu]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  refine hs.imp (fun e => ?_) fun e => ?_ <;> funext r <;> fin_cases r <;>
    simp [gluing, vectorValue, h1', h2', e, hne]

/-- The sign of the cross ratio of an ordered tetrahedron. -/
theorem im_crossRatio_ordered (hu : D.root.IsRoot u)
    (h : D.orderTest rank positive = true) (i : Fin n) :
    let v := (D.gluing u).vertex i ∘ (rankPerm rank i).symm
    if positive i then 0 < (crossRatio (v 0) (v 1) (v 2) (v 3)).im
    else (crossRatio (v 0) (v 1) (v 2) (v 3)).im < 0 := by
  have hs := of_decide_eq_true (Bool.and_eq_true_iff.1 h).2 i
  have e := crossRatio_flag hu (i, (rankPerm rank i).symm)
  simp only [Function.comp_apply] at e ⊢
  rw [e]
  split_ifs at hs ⊢ with hp
  · exact (hu.im_fracValue _).1 hs
  · exact (hu.im_fracValue _).2 hs

end GluingData

end VolumeConjecture.Expansion
