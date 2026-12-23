import Canon.Topology.Knot.FiniteType.JacobiDiagram.Symmetrization.BoundaryConnected

noncomputable section

namespace JacobiDiagram.SymmetrizationBCSanity

open JacobiDiagram (HalfEdge)

open JacobiDiagram

/-- Two univalent half-edges `a ≠ b` joined by an edge. -/
def edge {X : TangleSkeleton} {Y : Type*} [DecidableEq Y] (a b : HalfEdge X Y) (hab : a ≠ b)
    (ha : a.isInner = false) (hb : b.isInner = false) : JacobiDiagram X Y where
  ends := {a, b}
  pair := Equiv.swap a b
  pair_pair e := Equiv.swap_apply_self a b e
  pair_eq_self e := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    by_cases h1 : e = a
    · subst h1; simp only [Equiv.swap_apply_left, Ne.symm hab, not_true_eq_false, false_and]
    · by_cases h2 : e = b
      · subst h2; simp only [Equiv.swap_apply_right, hab, not_true_eq_false, and_false]
      · simp only [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, not_false_eq_true, h2, and_self]
  inner_mem v k k' h := by
    rw [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · rw [← h] at ha; simp only [HalfEdge.isInner, Bool.true_eq_false] at ha
    · rw [← h] at hb; simp only [HalfEdge.isInner, Bool.true_eq_false] at hb

/-- The strut: the legs `0` and `1` joined. -/
def strut : JacobiDiagram (.twist 0) Unit :=
  edge (.leg () 0) (.leg () 1) (by simp only [ne_eq, HalfEdge.leg.injEq, zero_ne_one, and_false,
    not_false_eq_true]) rfl rfl

/-- The component of the one circle. -/
abbrev circ : Fin ((TangleSkeleton.twist 0).withCircles 1).circles ⊕
    Fin ((TangleSkeleton.twist 0).withCircles 1).arcs :=
  .inl ⟨0, Nat.one_pos⟩

/-- The chord on the circle: the feet at positions `0` and `1` joined. -/
def chord : JacobiDiagram ((TangleSkeleton.twist 0).withCircles 1) Empty :=
  edge (.foot circ 0) (.foot circ 1) (by simp only [ne_eq, HalfEdge.foot.injEq, zero_ne_one,
    and_false, not_false_eq_true]) rfl rfl

/-- The pairing of the theta: slot `k` of the vertex `0` with slot `k` of the vertex `1`. -/
def thetaPair : HalfEdge (.twist 0) Unit → HalfEdge (.twist 0) Unit
  | .inner 0 k => .inner 1 k
  | .inner 1 k => .inner 0 k
  | e => e

theorem thetaPair_isInner (e : HalfEdge (.twist 0) Unit) :
    (thetaPair e).isInner = e.isInner := by
  rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl

/-- The theta: two trivalent vertices, slot `k` of one joined to slot `k` of the other. -/
def theta : JacobiDiagram (.twist 0) Unit where
  ends := {.inner 0 0, .inner 0 1, .inner 0 2, .inner 1 0, .inner 1 1, .inner 1 2}
  pair := thetaPair
  pair_pair e := by
    rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩ <;> rfl
  pair_eq_self e := by
    rcases e with ⟨_ | _ | v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
    · fin_cases k <;> decide
    · fin_cases k <;> decide
    · refine iff_of_true rfl ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq]
      omega
    all_goals exact iff_of_true rfl (by simp only [Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_self, not_false_eq_true])
  inner_mem v k k' h := by
    simp only [Finset.mem_insert, Finset.mem_singleton, HalfEdge.inner.injEq] at h ⊢
    fin_cases k' <;> omega

theorem theta_externalCount : theta.externalCount = 0 := by
  decide

/-- The theta is not boundary connected: from a slot of a vertex, edges and vertices reach only
slots of vertices. -/
theorem theta_not_isBoundaryConnected : ¬ theta.IsBoundaryConnected := by
  intro h
  obtain ⟨e', he', hr⟩ := h (.inner 0 0) (by decide)
  have key : ∀ b, Relation.ReflTransGen (fun a b => b = theta.pair a ∨
      ∃ v k k', a = .inner v k ∧ b = .inner v k') (.inner 0 0) b → b.isInner = true := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hbc ih =>
      rcases hbc with hbc | ⟨v, k, k', -, rfl⟩
      · rw [hbc]; exact (thetaPair_isInner _).trans ih
      · rfl
  rw [key e' hr] at he'
  exact Bool.true_eq_false.mp he'

/-- Every half-edge of an edge between univalent ends is univalent: the edge is boundary
connected. -/
theorem edge_isBoundaryConnected {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]
    (a b : HalfEdge X Y) (hab : a ≠ b) (ha : a.isInner = false) (hb : b.isInner = false) :
    (edge a b hab ha hb).IsBoundaryConnected := by
  intro e he
  refine ⟨e, ?_, Relation.ReflTransGen.refl⟩
  rcases Finset.mem_insert.1 he with rfl | he
  · exact ha
  · rw [Finset.mem_singleton.1 he]; exact hb

theorem strut_externalCount : strut.externalCount = 2 := by
  decide

theorem chord_externalCount : chord.externalCount = 2 := by
  decide

/-- The strut (two legs, boundary connected) is in `C_2`. -/
theorem strut_mem_externalFiltrationBC_two :
    Finsupp.single strut (1 : ℚ) ∈ externalFiltrationBC ℚ (.twist 0) Unit 2 :=
  Finsupp.single_mem_supported ℚ 1
    ⟨edge_isBoundaryConnected _ _ _ _ _, by rw [strut_externalCount]⟩

/-- The strut has two external vertices, so it is not in `C_1`. -/
theorem strut_not_mem_externalFiltrationBC_one :
    Finsupp.single strut (1 : ℚ) ∉ externalFiltrationBC ℚ (.twist 0) Unit 1 := by
  rw [externalFiltrationBC, Finsupp.mem_supported]
  intro h
  have := h (show strut ∈ ((Finsupp.single strut (1 : ℚ)).support : Set _) by
    simp only [ne_eq, one_ne_zero, not_false_eq_true, Finsupp.support_single,
      Finset.coe_singleton, Set.mem_singleton_iff])
  rw [Set.mem_ofPred_eq, strut_externalCount] at this
  exact absurd this.2 (by decide)

/-- On one circle without legs: the chord (two feet) is in `D_2`. -/
theorem chord_mem_externalFiltrationBC_two :
    Finsupp.single chord (1 : ℚ) ∈
      externalFiltrationBC ℚ ((TangleSkeleton.twist 0).withCircles 1) Empty 2 :=
  Finsupp.single_mem_supported ℚ 1
    ⟨edge_isBoundaryConnected _ _ _ _ _, by rw [chord_externalCount]⟩

end JacobiDiagram.SymmetrizationBCSanity
