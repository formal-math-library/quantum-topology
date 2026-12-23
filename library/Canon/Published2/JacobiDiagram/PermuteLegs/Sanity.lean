import Canon.Published2.JacobiDiagram.PermuteLegs
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.Vogel

/-!
# Tests for the permutation action on connected diagrams with fixed points

The action moves the legs of a graph, gives back the definition of Vogel's `Λ`, multiplies the
tripod by the sign of the permutation, fixes the chord between two points, and is not given by
signs on the tree with four legs.
-/

namespace Published2.JacobiDiagram.PermuteLegsSanity

open Jacobi Equiv

variable {R : Type*} [CommRing R] {L : Type*} [DecidableEq L]

/-- The class of a connected graph, as an element of the connected part. -/
noncomputable def cls (R : Type*) [CommRing R] {V : Type*} [Fintype V] [DecidableEq V] (D : Diagram V L)
    (hD : D.Connected) : connSubmodule R L :=
  ⟨D.cls R, hD.cls_mem⟩

/-- The permutation `σ` sends the class of a connected graph to the class of the graph in which
the leg `l` has become the leg `σ l`. -/
theorem permuteLegs_cls {V : Type*} [Fintype V] [DecidableEq V] (D : Diagram V L)
    (hD : D.Connected) (σ : Perm L) :
    permuteLegs R L σ (cls R D hD) = cls R (D.relabelLegs σ) (hD.relabelLegs σ) :=
  Subtype.ext (D.cls_relabelLegs σ).symm

/-- A half-edge at a trivalent vertex that carries the leg `l` carries the leg `σ l` in the image
graph. -/
theorem relabelLegs_pair {L V : Type*} (D : Diagram V L) (σ : Perm L) {p : V × Fin 3} {l : L}
    (h : D.pair (Sum.inl p) = Sum.inr l) :
    (D.relabelLegs σ).pair (Sum.inl p) = Sum.inr (σ l) := by
  rw [Diagram.relabelLegs_pair_inl, h]
  rfl

/-- A product of permutations acts as the composite. -/
theorem permuteLegs_mul_apply (σ τ : Perm L) (x : connSubmodule R L) :
    permuteLegs R L (σ * τ) x = permuteLegs R L σ (permuteLegs R L τ x) := by
  rw [map_mul]
  rfl

/-- A permutation of the three legs multiplies the tripod by its sign. -/
theorem permuteLegs_tripod (σ : Perm (Fin 3)) :
    permuteLegs ℚ (Fin 3) σ (cls ℚ Diagram.tripod Diagram.tripod_connected) =
      Perm.sign σ • cls ℚ Diagram.tripod Diagram.tripod_connected :=
  Subtype.ext (Diagram.tripod_cls_mem_lambda.2 σ)

/-- The action is not trivial: exchanging two legs of the tripod gives another element. -/
theorem permuteLegs_swap_tripod_ne :
    permuteLegs ℚ (Fin 3) (swap 0 1) (cls ℚ Diagram.tripod Diagram.tripod_connected) ≠
      cls ℚ Diagram.tripod Diagram.tripod_connected := by
  rw [permuteLegs_tripod, Perm.sign_swap (by decide), Units.neg_smul, one_smul]
  intro h
  have h1 := congrArg (fun x : connSubmodule ℚ (Fin 3) =>
    Space.epsilonWeight ℚ (fun i : Fin 3 => i) x.1) h
  simp only [cls, NegMemClass.coe_neg, map_neg, Space.epsilonWeight_cls,
    stateSum_epsilonInt_tripod, epsilonInt_zero_one_two] at h1
  norm_num at h1

/-- Vogel's `Λ` consists of the elements that every permutation of the three points multiplies by
its sign. -/
theorem mem_lambda_iff (x : connSubmodule ℚ (Fin 3)) :
    (x : Space ℚ (Fin 3)) ∈ Lambda ↔
      ∀ σ : Perm (Fin 3), permuteLegs ℚ (Fin 3) σ x = Perm.sign σ • x :=
  ⟨fun h σ => Subtype.ext (h.2 σ), fun h => ⟨x.2, fun σ => congrArg Subtype.val (h σ)⟩⟩

/-! ### The chord between two points -/

/-- The chord: two points joined by an edge, without trivalent vertices. -/
def chord : Diagram (Fin 0) (Fin 2) where
  pair := swap (Sum.inr 0) (Sum.inr 1)
  pair_pair := by decide
  pair_ne := by decide

/-- The chord is connected. -/
theorem chord_connected : chord.Connected := by
  have h : chord.Linked (Sum.inr 0) (Sum.inr 1) :=
    Relation.ReflTransGen.single ⟨Sum.inr 0, rfl, by decide⟩
  refine ⟨⟨Sum.inr 0⟩, ?_⟩
  have key : ∀ a : Fin 0 ⊕ Fin 2, chord.Linked (Sum.inr 0) a := by
    rintro (v | l)
    · exact v.elim0
    · fin_cases l
      · exact Diagram.Linked.refl _ _
      · exact h
  exact fun a b => (key a).symm.trans (key b)

/-- The permutations of the two points fix the chord. -/
theorem permuteLegs_chord (σ : Perm (Fin 2)) :
    permuteLegs R (Fin 2) σ (cls R chord chord_connected) = cls R chord chord_connected := by
  have h : ∀ σ : Perm (Fin 2), ∀ x, (chord.relabelLegs σ).pair x = chord.pair x := by decide
  have h' : chord.relabelLegs σ = chord := Diagram.ext (h σ)
  exact Subtype.ext ((chord.cls_relabelLegs σ).symm.trans (by rw [h']; rfl))

/-! ### The tree with four legs -/

/-- The pairing of the tree with two trivalent vertices, joined by an edge, and four legs: the
legs `0`, `1` at the first vertex and the legs `2`, `3` at the second. -/
def treeFun : HalfEdge (Fin 2) (Fin 4) → HalfEdge (Fin 2) (Fin 4)
  | Sum.inl (v, 0) => Sum.inl (v + 1, 0)
  | Sum.inl (v, 1) => Sum.inr (![0, 2] v)
  | Sum.inl (v, 2) => Sum.inr (![1, 3] v)
  | Sum.inr l => Sum.inl (![(0, 1), (0, 2), (1, 1), (1, 2)] l)

/-- The pairing of the tree exchanges the two halves of every edge. -/
theorem treeFun_involutive : Function.Involutive treeFun := by
  intro x; revert x; decide

/-- The tree with two trivalent vertices and four legs. -/
def tree : Diagram (Fin 2) (Fin 4) where
  pair := treeFun_involutive.toPerm
  pair_pair := treeFun_involutive
  pair_ne := by decide

/-- The tree is connected. -/
theorem tree_connected : tree.Connected := by
  have h : ∀ v l, (∃ i, treeFun (Sum.inl (v, i)) = Sum.inr l) →
      tree.Linked (Sum.inl v) (Sum.inr l) := fun v l ⟨i, hi⟩ =>
    Relation.ReflTransGen.single ⟨Sum.inl (v, i), rfl, congrArg Diagram.vertexOf hi⟩
  have h01 : tree.Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have key : ∀ a : Fin 2 ⊕ Fin 4, tree.Linked (Sum.inl 0) a := by
    rintro (v | l)
    · fin_cases v
      · exact Diagram.Linked.refl _ _
      · exact h01
    · fin_cases l
      · exact h 0 0 (by decide)
      · exact h 0 1 (by decide)
      · exact h01.trans (h 1 2 (by decide))
      · exact h01.trans (h 1 3 (by decide))
  exact fun a b => (key a).symm.trans (key b)

/-- The edge to which a half-edge of the tree belongs, for given edges of the legs. -/
def treeEdge (leg : Fin 4 → Fin 5) : HalfEdge (Fin 2) (Fin 4) → Fin 5
  | Sum.inl (v, i) => ![![0, 1, 2], ![0, 3, 4]] v i
  | Sum.inr l => leg l

/-- The state sum of the alternating tensor on the tree, for the colours `0, 1, 0, 1` of the
legs. -/
theorem stateSum_tree : tree.stateSum epsilonInt ![0, 1, 0, 1] = 1 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt tree _ (treeEdge ![1, 2, 3, 4]) (by decide)
    (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- The state sum of the alternating tensor on the tree with the legs `1` and `2` exchanged, for
the colours `0, 1, 0, 1` of the legs. -/
theorem stateSum_tree_swap :
    (tree.relabelLegs (swap 1 2)).stateSum epsilonInt ![0, 1, 0, 1] = 0 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt _ _ (treeEdge ![1, 3, 2, 4]) (by decide)
    (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide

/-- With four legs the action is not given by signs: exchanging a leg at one vertex of the tree
with a leg at the other vertex gives an element that is not a multiple of the tree. -/
theorem permuteLegs_tree_ne (c : ℚ) (hc : c ≠ 0) :
    permuteLegs ℚ (Fin 4) (swap 1 2) (cls ℚ tree tree_connected) ≠
      c • cls ℚ tree tree_connected := by
  rw [permuteLegs_cls]
  intro h
  have h1 := congrArg (fun x : connSubmodule ℚ (Fin 4) =>
    Space.epsilonWeight ℚ ![0, 1, 0, 1] x.1) h
  simp only [cls, SetLike.val_smul, map_smul, Space.epsilonWeight_cls, stateSum_tree,
    stateSum_tree_swap] at h1
  exact hc (by simpa using h1.symm)

end Published2.JacobiDiagram.PermuteLegsSanity
