import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# Connected Jacobi diagrams

* `JacobiDiagram.IsConnected`: the uni-trivalent graph of a Jacobi diagram is connected.
* `JacobiDiagram.theta`: the theta graph.
* `JacobiDiagram.mapLegs`: the legs of a Jacobi diagram get other labels.

Vogel's algebra, and the insertion of its elements at a trivalent vertex, are `Jacobi.Lambda` and
`Jacobi.Diagram.insertAt`.
-/

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The uni-trivalent graph of the Jacobi diagram `D` is connected: it is not empty, and any two of
its half-edges are joined by a chain in which each half-edge is followed by the other half of its
edge or by a half-edge at the same trivalent vertex. The skeleton joins nothing. -/
def IsConnected (D : JacobiDiagram X Y) : Prop :=
  D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends, Relation.ReflTransGen
    (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'

/-- The **theta graph**, without skeleton and without legs: the trivalent vertices `0` and `1`,
joined by three edges.  The cyclic orders at the vertices are those of the plane picture of the
letter `θ`: both are counterclockwise, so the three edges follow each other in opposite orders at
the two vertices.  The slot `k` of the one vertex is joined to the slot `-k` of the other, slots
being counted modulo three.  This is `Published2.JacobiDiagram.theta` in the other encoding of
Jacobi diagrams. -/
def theta : JacobiDiagram (.twist 0) Empty where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2}
  pair | .inner 0 k => .inner 1 (-k) | .inner 1 k => .inner 0 (-k) | e => e
  pair_pair := by
    rintro (⟨_ | _ | v, k⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩) <;> (try fin_cases k) <;> rfl
  pair_eq_self := by
    rintro (⟨_ | _ | v, k⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩) <;> (try fin_cases k) <;>
      simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, zero_add,
      Nat.add_eq_zero_iff, Nat.add_eq_right, Finset.mem_insert, Finset.mem_singleton,
      HalfEdge.inner.injEq, reduceCtorEq, one_ne_zero, zero_ne_one, and_true, and_false, false_and,
      and_self, or_self, or_false, or_true, not_true_eq_false, not_false_eq_true]
  inner_mem := by
    rintro (_ | _ | v) k k' h <;> fin_cases k' <;>
      simp_all only [Fin.isValue, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Fin.reduceEq, zero_add,
      Nat.add_eq_zero_iff, Nat.add_eq_right, Finset.mem_insert, Finset.mem_singleton,
      HalfEdge.inner.injEq, one_ne_zero, zero_ne_one, and_true, and_false, and_self,
      true_and, false_and, or_self, or_false, or_true, false_or]

/-- The half-edges of a diagram with legs labelled by `Y`, with the labels renamed along a bijection
`τ` from `Y` to `Y'`. -/
def HalfEdge.mapLegs {Y' : Type*} (τ : Y ≃ Y') : HalfEdge X Y ≃ HalfEdge X Y' where
  toFun | .inner v k => .inner v k | .leg y n => .leg (τ y) n | .foot j t => .foot j t
  invFun | .inner v k => .inner v k | .leg y n => .leg (τ.symm y) n | .foot j t => .foot j t
  left_inv := by rintro (_ | _ | _) <;> simp only [Equiv.symm_apply_apply]
  right_inv := by rintro (_ | _ | _) <;> simp only [Equiv.apply_symm_apply]

/-- The Jacobi diagram `D` with the labels of its legs renamed along the bijection `τ`. -/
def mapLegs {Y' : Type*} (τ : Y ≃ Y') (D : JacobiDiagram X Y) : JacobiDiagram X Y' where
  ends := D.ends.map (HalfEdge.mapLegs τ).toEmbedding
  pair e := HalfEdge.mapLegs τ (D.pair ((HalfEdge.mapLegs τ).symm e))
  pair_pair e := by
    simp only [Equiv.symm_apply_apply, D.pair_pair, Equiv.apply_symm_apply]
  pair_eq_self e := by rw [← Equiv.eq_symm_apply, D.pair_eq_self, Finset.mem_map_equiv]
  inner_mem v k k' h := Finset.mem_map_equiv.2 (D.inner_mem v k k' (Finset.mem_map_equiv.1 h))

end JacobiDiagram
