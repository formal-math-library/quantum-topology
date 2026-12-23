/-
The right-angled Coxeter group of a family of planes and its action on hyperbolic 3-space.
-/
import Canon.Lemmas.GroupTheory.RFRS.Coxeter
import Canon.Lemmas.Hyperbolic.Reflection.Wall
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# The right-angled Coxeter group of a family of planes

The reflections in two orthogonal planes of hyperbolic 3-space commute.  So a family of planes gives
a graph, whose edges are the pairs of orthogonal planes, and the right-angled Coxeter group of this
graph acts on hyperbolic space by reflections.

## Main definitions

* `Published3.Hyperbolic.OrientedPlane.orthogonalityGraph`: the graph.
* `Published3.Hyperbolic.OrientedPlane.coxeterHom`: the action of its Coxeter group.
-/

noncomputable section

namespace Published3.Hyperbolic.OrientedPlane

/-- A reflection is its own inverse. -/
theorem reflection_mul_self (u : OrientedPlane) : u.reflection * u.reflection = 1 :=
  Hyperbolic.Wall.refl_mul_refl ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩

/-- The reflections in orthogonal planes commute. -/
theorem commute_reflection {u v : OrientedPlane} (h : u.lorentzProduct v = 0) :
    Commute u.reflection v.reflection :=
  Hyperbolic.Wall.refl_comm (u := ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩)
    (v := ⟨v.a, v.b, v.d, v.normSq_sub_mul⟩) h

variable {ι : Type*} (u : ι → OrientedPlane)

/-- The **orthogonality graph** of a family of planes of hyperbolic 3-space: the vertices are the
planes of the family, and two of them are joined by an edge when they are orthogonal.  For the faces
of a right-angled polyhedron it is the defining graph of the right-angled Coxeter group of the
polyhedron, whose generators commute when they are joined by an edge.

See more: standard notion (Lee and Marquis, Discrete Coxeter groups, arXiv:2109.06758, Theorem 3.1; Egorov and
Vesnin, The minimal covolume right-angled Coxeter group in hyperbolic 3-space, arXiv:2509.09261
(after Vinberg, 1985))
Convention: the edges are the pairs of commuting reflections; a Coxeter diagram has the other pairs as its edges. -/
def orthogonalityGraph : SimpleGraph ι where
  Adj i j := (u i).lorentzProduct (u j) = 0
  symm := ⟨fun i j h => by
    rw [← h]
    simp only [lorentzProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring⟩
  loopless := ⟨fun i h => by
    have hn := (u i).normSq_sub_mul
    simp only [lorentzProduct, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
    rw [Complex.normSq_apply] at hn
    linarith⟩

/-- The **reflection representation** of the right-angled Coxeter group of a family of planes: the
homomorphism to the isometries of hyperbolic 3-space that takes each generator to the reflection in
its plane.  The generators of two orthogonal planes commute, and there are no other relations
between different generators.

See more: standard notion (Lee and Marquis, Discrete Coxeter groups, arXiv:2109.06758, Theorem 3.1; Egorov and
Vesnin, The minimal covolume right-angled Coxeter group in hyperbolic 3-space, arXiv:2509.09261
(after Vinberg, 1985)) -/
def coxeterHom : (orthogonalityGraph u).coxeterMatrix.Group →*
    (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :=
  (orthogonalityGraph u).coxeterLift (fun i => (u i).reflection)
    (fun i => (u i).reflection_mul_self) fun _ _ => commute_reflection

end Published3.Hyperbolic.OrientedPlane
