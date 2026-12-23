/-
Tests of the weights for state sums.
-/
import Canon.Published3.StateSum.Weights
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.AddSub
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.Tactic.FinCases

/-!
# Tests of the weights for state sums

* The weight of a triangle is any function of the multiset of the colours of its edges, and the
  weight of a tetrahedron any function of the colours of its edges that does not change when the
  vertices are renumbered.
-/

namespace Published3.StateSumWeightsSanity

variable {K J : Type*}

/-- The weight of a triangle depends only on the multiset of the colours of its edges. -/
theorem triangle_congr (W : StateSumWeights K J) {i j k i' j' k' : J}
    (h : ({i, j, k} : Multiset J) = {i', j', k'}) : W.triangle i j k = W.triangle i' j' k' := by
  have h1 : [i', j', k'] ∈ [i, j, k].permutations' :=
    List.mem_permutations'.2 (Multiset.coe_eq_coe.1 h.symm)
  have s := W.triangle_swap
  have s' := W.triangle_swap'
  simp only [List.permutations', List.permutations'Aux, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
    List.mem_cons, List.cons.injEq, and_true, List.not_mem_nil, or_false] at h1
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rfl
  · exact s _ _ _
  · exact (s _ _ _).trans (s' _ _ _)
  · exact s' _ _ _
  · exact (s' _ _ _).trans (s _ _ _)
  · exact ((s _ _ _).trans (s' _ _ _)).trans (s _ _ _)

/-- The weight of a tetrahedron does not change when its vertices are renumbered.  Here `e a b` is
the colour of the edge between the vertices `a` and `b`. -/
theorem tetrahedron_perm (W : StateSumWeights K J) {e : Fin 4 → Fin 4 → J}
    (he : ∀ a b, e a b = e b a) (π : Equiv.Perm (Fin 4)) :
    W.tetrahedron (e (π 0) (π 1)) (e (π 0) (π 2)) (e (π 1) (π 2)) (e (π 2) (π 3)) (e (π 1) (π 3))
      (e (π 0) (π 3)) = W.tetrahedron (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top π
  induction hπ using Submonoid.closure_induction generalizing e with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    fin_cases i
    · simp [Equiv.swap_apply_def]
      rw [he 1 0, W.tetrahedron_swap']
    · simp [Equiv.swap_apply_def]
      rw [he 2 1, W.tetrahedron_swap]
    · simp [Equiv.swap_apply_def]
      rw [he 3 2, ← W.tetrahedron_flip, W.tetrahedron_swap']
  | one => rfl
  | mul g h _ _ ihg ihh =>
    exact (ihh (e := fun a b => e (g a) (g b)) fun a b => he _ _).trans (ihg he)

/-- Three functions are the weights of edges, triangles and tetrahedra exactly if the second depends
only on the multiset of the colours and the third does not change when the vertices of the
tetrahedron are renumbered. -/
theorem exists_iff {f : J → K} {g : J → J → J → K} {h : J → J → J → J → J → J → K} :
    (∃ W : StateSumWeights K J, W.edge = f ∧ W.triangle = g ∧ W.tetrahedron = h) ↔
      (∀ i j k i' j' k', ({i, j, k} : Multiset J) = {i', j', k'} → g i j k = g i' j' k') ∧
      ∀ (e : Fin 4 → Fin 4 → J) (π : Equiv.Perm (Fin 4)), (∀ a b, e a b = e b a) →
        h (e (π 0) (π 1)) (e (π 0) (π 2)) (e (π 1) (π 2)) (e (π 2) (π 3)) (e (π 1) (π 3))
          (e (π 0) (π 3)) = h (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3) := by
  constructor
  · rintro ⟨W, rfl, rfl, rfl⟩
    exact ⟨fun _ _ _ _ _ _ => triangle_congr W, fun e π he => tetrahedron_perm W he π⟩
  · rintro ⟨hg, hh⟩
    have key (i j k l m n : J) (π : Equiv.Perm (Fin 4)) :=
      hh ![![i, i, j, n], ![i, i, k, m], ![j, k, i, l], ![n, m, l, i]] π
        (by intro a b; fin_cases a <;> fin_cases b <;> rfl)
    exact ⟨⟨f, g, h, fun i j k => hg _ _ _ _ _ _ (Multiset.cons_swap j i {k}),
      fun i j k => hg _ _ _ _ _ _ (congrArg (i ::ₘ ·) (Multiset.pair_comm k j)),
      fun i j k l m n => key i j k l m n (Equiv.swap 1 2),
      fun i j k l m n => key i j k l m n (Equiv.swap 0 1),
      fun i j k l m n => (key i n m l k j (Equiv.swap 0 1)).trans
        (key i j k l m n (Equiv.swap 2 3))⟩, rfl, rfl, rfl⟩

end Published3.StateSumWeightsSanity
