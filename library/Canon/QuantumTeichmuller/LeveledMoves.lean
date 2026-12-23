import Canon.QuantumTeichmuller.OrderedTriangulation
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Sum

/-!
# Operations and moves on leveled shaped triangulations

A leveled shaped triangulation is a shaped triangulation with a real number, its level.

## Main definitions

* `OrderedTriangulation.reverse`, `OrderedTriangulation.disjointUnion`: the opposite orientation
  and the disjoint union, with their shapes.
* `OrderedTriangulation.Shape.IsGluing`: one shaped triangulation is glued from another along
  triangles of its boundary.
* `OrderedTriangulation.Shape.IsBasedGaugeEquivalent`: based gauge equivalence of leveled shapes.
* `OrderedTriangulation.Shape.IsThreeTwoMove`: leveled shaped 3-2 moves.
-/

noncomputable section

open TuraevViro

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation}

/-- The triangulation `X*`: the same tetrahedra and gluings, with the opposite orientation.

See more: andersen-kashaev-tqft-quantum-teichmuller p.10 -/
def reverse (X : OrderedTriangulation) : OrderedTriangulation where
  Tet := X.Tet
  sign t := -X.sign t
  partner := X.partner
  partner_involutive := X.partner_involutive
  sign_partner s hs := by rw [mul_neg, mul_neg, neg_inj, X.sign_partner s hs]

/-- A shape of a triangulation as a shape of the opposite one: the same angles.

See more: andersen-kashaev-tqft-quantum-teichmuller p.10 -/
def Shape.reverse (α : X.Shape) : X.reverse.Shape :=
  ⟨α.angle, α.angle_pos, α.sum_angle⟩

/-- The disjoint union of two triangulations.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
def disjointUnion (X Y : OrderedTriangulation) : OrderedTriangulation where
  Tet := X.Tet ⊕ Y.Tet
  sign := Sum.elim X.sign Y.sign
  partner s := match s with
    | (.inl t, i) => (.inl (X.partner (t, i)).1, (X.partner (t, i)).2)
    | (.inr t, i) => (.inr (Y.partner (t, i)).1, (Y.partner (t, i)).2)
  partner_involutive := by
    rintro ⟨t | t, i⟩
    · simp [X.partner_involutive (t, i)]
    · simp [Y.partner_involutive (t, i)]
  sign_partner := by
    rintro ⟨t | t, i⟩ h
    · exact X.sign_partner (t, i) fun e => h (by simp [e])
    · exact Y.sign_partner (t, i) fun e => h (by simp [e])

/-- Two shapes as a shape of the disjoint union: the angles of each summand.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
def Shape.disjointUnion (α : X.Shape) (β : Y.Shape) : (X.disjointUnion Y).Shape where
  angle := Sum.elim α.angle β.angle
  angle_pos := by rintro (t | t) j; exacts [α.angle_pos t j, β.angle_pos t j]
  sum_angle := by rintro (t | t); exacts [α.sum_angle t, β.sum_angle t]

/-- The boundary faces of a disjoint union are those of the two summands.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
def boundaryFaceSum (X Y : OrderedTriangulation) :
    X.BoundaryFace ⊕ Y.BoundaryFace ≃ (X.disjointUnion Y).BoundaryFace where
  toFun := Sum.elim
    (fun s => ⟨(.inl s.1.1, s.1.2),
      (congrArg (fun x => ((Sum.inl x.1 : X.Tet ⊕ Y.Tet), x.2)) s.2 :)⟩)
    (fun s => ⟨(.inr s.1.1, s.1.2),
      (congrArg (fun x => ((Sum.inr x.1 : X.Tet ⊕ Y.Tet), x.2)) s.2 :)⟩)
  invFun s := match s with
    | ⟨(.inl t, i), h⟩ => .inl ⟨(t, i),
        Prod.ext (Sum.inl.inj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)⟩
    | ⟨(.inr t, i), h⟩ => .inr ⟨(t, i),
        Prod.ext (Sum.inr.inj (congrArg Prod.fst h :)) (congrArg Prod.snd h :)⟩
  left_inv := by rintro (s | s) <;> rfl
  right_inv := by rintro ⟨⟨t | t, i⟩, h⟩ <;> rfl

/-- The shaped triangulation `β` is obtained from `α` by **gluing along a set of triangles in its
boundary**: along the bijection `e` of tetrahedra the signs and angles agree and every two sides
glued in the first are glued in the second, which may glue some of the boundary sides of the
first in pairs, outgoing to incoming.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9
See more: andersen-kashaev-tqft-quantum-teichmuller p.23
See more: andersen-kashaev-tqft-quantum-teichmuller p.4
Convention: any set of boundary faces, possibly empty; sides of one component may be glued together (p.23); outgoing meets incoming, as gluings reverse orientations; p.9's composition glues a disjoint union, levels adding; gluing keeps the level: values compose so (`leveledPartitionFunction_composition`). -/
def Shape.IsGluing (α : X.Shape) (β : Y.Shape) (e : X.Tet ≃ Y.Tet) : Prop :=
  (∀ t, Y.sign (e t) = X.sign t ∧ β.angle (e t) = α.angle t) ∧
    ∀ s : X.Tet × Fin 4, X.partner s ≠ s →
      Y.partner (e s.1, s.2) = (e (X.partner s).1, (X.partner s).2)

/-- The boundary faces of a gluing as faces of the boundary of what is glued: the side `s` comes
from the side `(e⁻¹ t, i)`, where `s = (t, i)`, which lies in the boundary too.

See more: andersen-kashaev-tqft-quantum-teichmuller p.23 -/
def Shape.IsGluing.boundaryFace {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet}
    (h : α.IsGluing β e) (s : Y.BoundaryFace) : X.BoundaryFace :=
  ⟨(e.symm s.1.1, s.1.2), by
    by_contra hne
    have h' := h.2 _ hne
    simp only [Equiv.apply_symm_apply, Prod.mk.eta, s.2] at h'
    refine hne (Prod.ext ?_ ?_)
    · exact e.eq_symm_apply.2 (congrArg Prod.fst h').symm
    · exact (congrArg Prod.snd h').symm⟩

/-- The difference of the values at the next and at the previous of the three pairs of opposite
edges of a tetrahedron, in the cyclic order induced by the orientation: `0, 1, 2` if the order of
the vertices agrees with the orientation and the opposite order otherwise. -/
def cyclicDiff (X : OrderedTriangulation) (t : X.Tet) (v : Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  ((X.sign t : ℤ) : ℝ) * (v (j + 1) - v (j - 1))

/-- The sum of the values of a function of the edges of the triangulation over the two edges of
the pair `j` of opposite edges of a tetrahedron. -/
def pairSum (X : OrderedTriangulation) (g : X.Edge → ℝ) (t : X.Tet) (j : Fin 3) : ℝ :=
  ∑ s : TetEdge, if s.parameterIndex = j then g (X.edge t s) else 0

/-- The leveled shapes `(α, ℓ)` and `(β, ℓ')` of one triangulation are **based gauge equivalent**:
gauge equivalent by the identity, so that there is a function `g` of the edges, zero on those in
the boundary, such that the angle at each pair of opposite edges changes by `π` times the values
of `g` at the following pair less those at the preceding one, and the level by the sum over the
edges of tetrahedra of `g` of its edge times `1/3 - α/π`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.6
Convention: the cyclic order of the pairs of a positively ordered tetrahedron is `01, 02, 03`; the transformation of p.21 fixes this choice. -/
def Shape.IsBasedGaugeEquivalent (α β : X.Shape) (ℓ ℓ' : ℝ) : Prop :=
  ∃ g : X.Edge → ℝ,
    (∀ d, ¬ X.IsInternalEdge d → g d = 0) ∧
    (∀ t j, β.angle t j = α.angle t j + Real.pi * X.cyclicDiff t (X.pairSum g t) j) ∧
    ℓ' = ℓ + ∑ x : X.Tet × TetEdge,
      g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / Real.pi)

/-- The bijection `e` of tetrahedra is an isomorphism of shaped triangulations that induces the
bijection `B` of boundary faces: it keeps signs, angles and gluings. -/
def Shape.IsIsomorphism (α : X.Shape) (β : Y.Shape) (e : X.Tet ≃ Y.Tet)
    (B : X.BoundaryFace ≃ Y.BoundaryFace) : Prop :=
  (∀ t, Y.sign (e t) = X.sign t ∧ β.angle (e t) = α.angle t) ∧
    (∀ s : X.Tet × Fin 4, Y.partner (e s.1, s.2) = (e (X.partner s).1, (X.partner s).2)) ∧
    ∀ s : X.BoundaryFace, (B s).1 = (e s.1.1, s.1.2)

/-- The sum of the angles of a tetrahedron at its edge `{i, j}`, when its vertices are the points
of `Fin 5` other than `a`, in increasing order; it is `0` if there is no such edge. -/
def fiveAngle (a i j : Fin 5) (v : Fin 3 → ℝ) : ℝ :=
  ∑ s : TetEdge, if s.1.image a.succAbove = {i, j} then v s.parameterIndex else 0

/-- The leveled shaped triangulation `(β, ℓ')` is obtained from `(α, ℓ)` by a **leveled shaped
3-2 move**, with the bijection `B` of boundary faces.  The five tetrahedra of the move have as
vertices all but one point of an ordered set of five points: in `α` three of them, omitting the
points other than `p` and `q`, surround the edge `pq`; in `β` the two omitting `p`, `q` share a
face.  The other tetrahedra correspond with their signs, angles and gluings, and so do the sides
on the boundary of the bipyramid.  The angles at the edge `pq` sum to `2π`, those at each of the
nine other edges of the bipyramid have equal sums, and the level drops by `1/(6π)` times the sum,
over the three tetrahedra, of the angle following less the angle preceding that at `pq`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.7
See more: andersen-kashaev-tqft-quantum-teichmuller p.8
See more: andersen-kashaev-tqft-quantum-teichmuller p.17
Convention: the term is subtracted: the plus printed on p.8, as we read and formalise it, fails in Lean. By p.6 a gauge `g` adds `π ∑_b ε_ab g(b)` to `α(a)` and `∑_a g(a) (1/3 - α(a)/π)` to `ℓ`. If `g` is `t` at the balanced edge only, `ℓ` changes by `t - 2t`, the term by `t/12 ∑∑ ε_ab ε_ba = -t`: their difference is invariant, not the sum. So with the printed sign gauge equivalent shapes would go to different levels, against the theorem there. The charged pentagon identity of p.17 requires the same, as its phase is a drop of the level by `P/3` (so it is, on the bipyramid of that identity, for every shape). One order of five points orders all vertices. -/
def Shape.IsThreeTwoMove (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ)
    (B : X.BoundaryFace ≃ Y.BoundaryFace) : Prop :=
  ∃ (Rest : Type) (p q : Fin 5) (σ : ℤˣ)
    (u : {a : Fin 5 // a ≠ p ∧ a ≠ q} ⊕ Rest ≃ X.Tet)
    (v : {a : Fin 5 // a = p ∨ a = q} ⊕ Rest ≃ Y.Tet),
    let Corr : X.Tet × Fin 4 → Y.Tet × Fin 4 → Prop := fun s s' =>
      (∃ (r : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (a : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4),
        r.1.succAbove k = a.1 ∧ a.1.succAbove l = r.1 ∧
          s = (u (.inl r), k) ∧ s' = (v (.inl a), l)) ∨
      ∃ (o : Rest) (i : Fin 4), s = (u (.inr o), i) ∧ s' = (v (.inr o), i)
    p < q ∧
    (∀ r, X.sign (u (.inl r)) = -σ * (-1) ^ (r.1 : ℕ)) ∧
    (∀ a, Y.sign (v (.inl a)) = σ * (-1) ^ (a.1 : ℕ)) ∧
    (∀ o, Y.sign (v (.inr o)) = X.sign (u (.inr o)) ∧
      β.angle (v (.inr o)) = α.angle (u (.inr o))) ∧
    (∀ (r r' : {a : Fin 5 // a ≠ p ∧ a ≠ q}) (k l : Fin 4),
      r.1.succAbove k = r'.1 → r'.1.succAbove l = r.1 →
        X.partner (u (.inl r), k) = (u (.inl r'), l)) ∧
    (∀ (a a' : {a : Fin 5 // a = p ∨ a = q}) (k l : Fin 4),
      a.1.succAbove k = a'.1 → a'.1.succAbove l = a.1 →
        Y.partner (v (.inl a), k) = (v (.inl a'), l)) ∧
    (∀ s s', Corr s s' →
      (X.partner s = s → Y.partner s' = s') ∧
      (X.partner s ≠ s → Y.partner s' ≠ s' ∧ Corr (X.partner s) (Y.partner s'))) ∧
    (∀ s : X.BoundaryFace, Corr s.1 (B s).1) ∧
    ∑ r, fiveAngle r.1 p q (α.angle (u (.inl r))) = 2 * Real.pi ∧
    (∀ i j : Fin 5, i ≠ j → ({i, j} : Finset (Fin 5)) ≠ {p, q} →
      ∑ r, fiveAngle r.1 i j (α.angle (u (.inl r))) =
        ∑ a, fiveAngle a.1 i j (β.angle (v (.inl a)))) ∧
    ℓ' = ℓ - (6 * Real.pi)⁻¹ * ∑ r,
      fiveAngle r.1 p q (X.cyclicDiff (u (.inl r)) (α.angle (u (.inl r))))

end OrderedTriangulation

end QuantumTeichmuller

end
