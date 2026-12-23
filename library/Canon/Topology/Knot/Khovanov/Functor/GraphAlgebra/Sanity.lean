import Canon.Topology.Knot.Khovanov.Functor.GraphAlgebra

noncomputable section

namespace SimpleGraph

open ZigzagPath

variable {V : Type*} [DecidableEq V] [Finite V] (G : SimpleGraph V) (k : Type*) [CommRing k]

/-- Right multiplication by the zigzag path `q` on the free module on the zigzag paths
(the right regular action of `A(Γ)` on itself). -/
def zigzagRightMul (q : G.ZigzagPath) : Module.End k (G.ZigzagPath →₀ k) :=
  Finsupp.linearCombination k fun c => (c.mul q).elim 0 fun r => Finsupp.single r 1

/-- `e_i (i|j) = (i|j)`: the idempotent at the start of an arrow is a left unit for it.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagElem_vertex_mul_edge {i j : V} (h : G.Adj i j) :
    G.zigzagElem k (vertex i) * G.zigzagElem k (edge i j h) = G.zigzagElem k (edge i j h) := by
  apply Subtype.ext
  refine Finsupp.lhom_ext fun c r => ?_
  rcases c with l | ⟨l, m, hlm⟩ | l <;>
    simp [zigzagElem, zigzagLeftMul, ZigzagPath.mul, Module.End.mul_apply] <;>
    (try split_ifs) <;> simp_all

/-- `(i|j)(j|i) = X_i`: going along an edge and back is the loop at the start vertex.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagElem_edge_mul_edge_symm {i j : V} (h : G.Adj i j) :
    G.zigzagElem k (edge i j h) * G.zigzagElem k (edge j i h.symm) = G.zigzagElem k (loop i) := by
  apply Subtype.ext
  refine Finsupp.lhom_ext fun c r => ?_
  rcases c with l | ⟨l, m, hlm⟩ | l <;>
    simp [zigzagElem, zigzagLeftMul, ZigzagPath.mul, Module.End.mul_apply] <;>
    (try split_ifs) <;> simp_all

/-- `(i|j)(j|l) = 0` for `l ≠ i`: a path of length two that is not closed vanishes.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagElem_edge_mul_edge_of_ne {i j l : V} (h : G.Adj i j) (h' : G.Adj j l) (hl : l ≠ i) :
    G.zigzagElem k (edge i j h) * G.zigzagElem k (edge j l h') = 0 := by
  apply Subtype.ext
  refine Finsupp.lhom_ext fun c r => ?_
  rcases c with a | ⟨a, b, hab⟩ | a <;>
    simp [zigzagElem, zigzagLeftMul, ZigzagPath.mul, Module.End.mul_apply] <;>
    (try split_ifs) <;> simp_all

/-- `e_i e_j = 0` for `i ≠ j`: the vertex idempotents are orthogonal.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagElem_vertex_mul_vertex_of_ne {i j : V} (hij : i ≠ j) :
    G.zigzagElem k (vertex i) * G.zigzagElem k (vertex j) = 0 := by
  apply Subtype.ext
  refine Finsupp.lhom_ext fun c r => ?_
  rcases c with a | ⟨a, b, hab⟩ | a <;>
    simp [zigzagElem, zigzagLeftMul, ZigzagPath.mul, Module.End.mul_apply] <;>
    (try split_ifs) <;> simp_all

/-- `∑ᵢ e_i = 1`: the vertex idempotents sum to the unit of `A(Γ)`.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagElem_sum_vertex [Fintype V] : ∑ i, G.zigzagElem k (vertex i) = 1 := by
  apply Subtype.ext
  refine Finsupp.lhom_ext fun c r => ?_
  obtain ⟨a, ha⟩ : ∃ a : V, ∀ i,
      (vertex i : G.ZigzagPath).mul c = if i = a then some c else none := by
    rcases c with a | ⟨a, b, hab⟩ | a <;>
      exact ⟨a, fun i => by by_cases hi : i = a <;> simp [ZigzagPath.mul, hi]⟩
  simp only [AddSubmonoidClass.coe_finsetSum, zigzagElem, LinearMap.sum_apply, zigzagLeftMul,
    Finsupp.linearCombination_single, ha]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- Every element of `A(Γ)` commutes with the right multiplications by zigzag paths: `A(Γ)` acts
on itself by left multiplication, and the multiplication table is associative.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagAlgebra_commute_rightMul (a : G.zigzagAlgebra k) (q : G.ZigzagPath) :
    Commute (a : Module.End k (G.ZigzagPath →₀ k)) (G.zigzagRightMul k q) := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (s := Set.range (G.zigzagLeftMul k)) a.2 ?_).symm
  rintro _ ⟨p, rfl⟩
  show _ * _ = _ * _
  refine Finsupp.lhom_ext fun c r => ?_
  rcases p with i | ⟨i, j, h⟩ | i <;> rcases q with i' | ⟨i', j', h'⟩ | i' <;>
    rcases c with a | ⟨a, b, hab⟩ | a <;>
    simp [zigzagLeftMul, zigzagRightMul, ZigzagPath.mul, Module.End.mul_apply] <;>
    (try split_ifs) <;> (try simp_all) <;> (try split_ifs) <;> simp_all

/-- For the one-vertex graph, `A(point) = k[X]/(X²)`: the loop `X` is nonzero and `X² = 0`.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagElem_bot_unit_loop [Nontrivial k] :
    (⊥ : SimpleGraph Unit).zigzagElem k (loop ()) ≠ 0 ∧
      (⊥ : SimpleGraph Unit).zigzagElem k (loop ()) *
        (⊥ : SimpleGraph Unit).zigzagElem k (loop ()) = 0 := by
  refine ⟨fun h0 => ?_, ?_⟩
  · have := congrArg (fun a : (⊥ : SimpleGraph Unit).zigzagAlgebra k =>
      (a : Module.End k ((⊥ : SimpleGraph Unit).ZigzagPath →₀ k))
        (Finsupp.single (vertex ()) 1)) h0
    simp [zigzagElem, zigzagLeftMul, ZigzagPath.mul] at this
  · apply Subtype.ext
    refine Finsupp.lhom_ext fun c r => ?_
    rcases c with a | ⟨a, b, hab⟩ | a <;>
      simp_all [zigzagElem, zigzagLeftMul, ZigzagPath.mul, Module.End.mul_apply]

/-- For the one-vertex graph, `A(point) = k[X]/(X²)` is commutative.
Catalogue: qt-con-the-algebra-a-of-a-finite-graph. -/
theorem zigzagAlgebra_bot_unit_mul_comm (a b : (⊥ : SimpleGraph Unit).zigzagAlgebra k) :
    a * b = b * a := by
  have hs : ∀ p q : (⊥ : SimpleGraph Unit).ZigzagPath,
      Commute ((⊥ : SimpleGraph Unit).zigzagLeftMul k p)
        ((⊥ : SimpleGraph Unit).zigzagLeftMul k q) := by
    intro p q
    show _ * _ = _ * _
    refine Finsupp.lhom_ext fun c r => ?_
    rcases p with i | ⟨i, j, h⟩ | i <;> rcases q with i' | ⟨i', j', h'⟩ | i' <;>
      rcases c with a | ⟨a, b, hab⟩ | a <;>
      simp_all [zigzagLeftMul, ZigzagPath.mul, Module.End.mul_apply]
  apply Subtype.ext
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (s := Set.range ((⊥ : SimpleGraph Unit).zigzagLeftMul k)) b.2 ?_).eq
  rintro _ ⟨q, rfl⟩
  exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute
    (s := Set.range ((⊥ : SimpleGraph Unit).zigzagLeftMul k)) a.2
    (by rintro _ ⟨p, rfl⟩; exact hs q p)).symm

end SimpleGraph

end
