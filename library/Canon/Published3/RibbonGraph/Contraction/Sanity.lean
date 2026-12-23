import Canon.Published3.RibbonGraph.Contraction
import Canon.Combinatorics.RibbonGraph.BollobasRiordan
import Mathlib.GroupTheory.Perm.List
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Published3.RibbonGraph.Sanity

open Combinatorics

section Induced

variable {H : Type*} [DecidableEq H] {σ τ : Equiv.Perm H} {a b : H}

/-- The permutations induced on the points other than `a` and `b` by two permutations agree at `x`
and at `y` if the permutations have equal values there and at `a` and `b`. -/
theorem induced_eq (x y : {x // x ≠ a ∧ x ≠ b}) (hx : σ x = τ y) (ha : σ a = τ a)
    (hb : σ b = τ b) : induced σ a b x = induced τ a b y := by
  have h1 : takeOut σ a x = takeOut τ a y := by
    rw [takeOut_apply x.2.1, takeOut_apply y.2.1, hx, ha]
  have h2 : takeOut σ a b = takeOut τ a b := by
    by_cases hab : b = a
    · rw [hab, takeOut_self, takeOut_self]
    · rw [takeOut_apply hab, takeOut_apply hab, hb, ha]
  refine Subtype.ext ?_
  change takeOut (takeOut σ a) b x = takeOut (takeOut τ a) b y
  rw [takeOut_apply x.2.2, takeOut_apply y.2.2, h1, h2]

/-- Two points lie on one cycle of the permutation that is induced on the points other than `a` and
`b` exactly when they lie on one cycle of the permutation itself. -/
theorem sameCycle_induced [Finite H] (x y : {x // x ≠ a ∧ x ≠ b}) :
    (induced σ a b).SameCycle x y ↔ σ.SameCycle x y := by
  have key : ∀ (τ : Equiv.Perm H) (c z : H), τ.SameCycle z (takeOut τ c z) := by
    intro τ c z
    by_cases hz : z = c
    · rw [hz, takeOut_self]
    · rw [takeOut_apply hz]
      split_ifs with h
      · rw [← h]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _))
      · exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
  have key' : ∀ (τ : Equiv.Perm H) (c z w : H), (takeOut τ c).SameCycle z w → τ.SameCycle z w := by
    intro τ c z w e
    obtain ⟨n, rfl⟩ := e.exists_nat_pow_eq
    clear e
    induction n with
    | zero => exact .refl _ _
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (key _ _ _)
  constructor
  · intro e
    obtain ⟨n, hn⟩ := e.exists_nat_pow_eq
    refine key' σ a _ _ (key' _ b _ _ ⟨n, ?_⟩)
    rw [zpow_natCast, ← hn, induced, Equiv.Perm.subtypePerm_pow]
    rfl
  · intro e
    obtain ⟨n, hn⟩ := exists_pow_induced x y e.exists_nat_pow_eq
    exact ⟨n, by rw [zpow_natCast]; exact hn⟩

/-- The order in which two points are taken out does not matter. -/
theorem takeOut_comm (σ : Equiv.Perm H) (a b : H) :
    takeOut (takeOut σ a) b = takeOut (takeOut σ b) a := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  have hab' := hab.symm
  refine Equiv.ext fun x => ?_
  rcases eq_or_ne x a with rfl | ha
  · rw [takeOut_self, takeOut_apply hab, takeOut_self, if_neg hab]
  rcases eq_or_ne x b with rfl | hb
  · rw [takeOut_self, takeOut_apply hab', takeOut_self, if_neg hab']
  have h1 : ∀ y z, σ y = σ z ↔ y = z := fun y z => σ.injective.eq_iff
  rw [takeOut_apply hb, takeOut_apply ha, takeOut_apply ha, takeOut_apply hb, takeOut_apply hab,
    takeOut_apply hab']
  by_cases h2 : σ x = a
  · have h3 : σ b ≠ a := fun h => hb (σ.injective (h2.trans h.symm))
    simp [h2, h3, hab]
  · by_cases h3 : σ x = b
    · have h4 : σ a ≠ b := fun h => ha (σ.injective (h3.trans h.symm))
      simp [h3, h4, hab']
    · simp [h2, h3]

end Induced

section Faces

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H)

/-- The walk along the boundary of the surface of a ribbon graph: along an edge, and on to the next
half-edge at its other end. -/
noncomputable def faceWalk : Equiv.Perm H :=
  G.next * G.flipOn Set.univ

theorem faceWalk_apply (x : H) : faceWalk G x = G.next (G.flip x) := by
  simp [faceWalk, RibbonGraph.flipOn]

open Classical in
theorem flipOn_apply (F : Set G.Edge) (x : H) :
    G.flipOn F x = if G.edgeOf x ∈ F then G.flip x else x := rfl

theorem edgeOf_eq_iff (x h : H) : G.edgeOf x = G.edgeOf h ↔ x = h ∨ x = G.flip h := by
  constructor
  · intro e
    rcases (Quotient.exact e : h = x ∨ h = G.flip x) with e | e
    · exact Or.inl e.symm
    · exact Or.inr (by rw [e, G.flip_flip])
  · rintro (rfl | rfl)
    exacts [rfl, G.edgeOf_flip h]

variable [DecidableEq H] {h : H}

/-- Contraction of an edge does not change the surface: two half-edges of `G / e` lie on one
boundary circle of the surface of `G / e` exactly when they lie on one boundary circle of the
surface of `G`. -/
theorem sameCycle_faceWalk_contract [DecidableEq V] (hh : G.vert h ≠ G.vert (G.flip h))
    (x y : {x // x ≠ h ∧ x ≠ G.flip h}) :
    (faceWalk (contract G h hh)).SameCycle x y ↔ (faceWalk G).SameCycle x y := by
  have e : faceWalk (contract G h hh) = induced (faceWalk G) h (G.flip h) := by
    refine Equiv.ext fun z => ?_
    have hz := flip_ne_and_ne G z.2
    rw [faceWalk_apply]
    refine induced_eq ⟨G.flip z, hz⟩ z ?_ ?_ ?_
    · rw [faceWalk_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz.1 hz.2]
    · rw [faceWalk_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    · rw [faceWalk_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_right, G.flip_flip]
  rw [e, sameCycle_induced]

/-- The boundary circles of the surface of `G - e` are those of the spanning subgraph of `G` with
all edges except `e`. -/
theorem sameCycle_faceWalk_delete (x y : {x // x ≠ h ∧ x ≠ G.flip h}) :
    (faceWalk (delete G h)).SameCycle x y ↔
      (G.next * G.flipOn {G.edgeOf h}ᶜ).SameCycle x y := by
  have e : faceWalk (delete G h) = induced (G.next * G.flipOn {G.edgeOf h}ᶜ) h (G.flip h) := by
    refine Equiv.ext fun z => ?_
    have hz : G.edgeOf z ∈ ({G.edgeOf h}ᶜ : Set G.Edge) := fun e => by
      rcases (edgeOf_eq_iff G z h).1 e with e | e
      exacts [z.2.1 e, z.2.2 e]
    rw [faceWalk_apply]
    refine induced_eq ⟨G.flip z, flip_ne_and_ne G z.2⟩ z ?_ ?_ ?_
    · rw [Equiv.Perm.mul_apply, flipOn_apply, if_pos hz]
    · rw [Equiv.Perm.mul_apply, flipOn_apply, if_neg (by simp)]
    · rw [Equiv.Perm.mul_apply, flipOn_apply, if_neg (by simp [G.edgeOf_flip])]
  rw [e, sameCycle_induced]

/-- The deletion of an edge does not depend on which of its half-edges names it. -/
theorem delete_next_flip (x : H) (hx : x ≠ h ∧ x ≠ G.flip h)
    (hx' : x ≠ G.flip h ∧ x ≠ G.flip (G.flip h)) :
    ((delete G h).next ⟨x, hx⟩ : H) = (delete G (G.flip h)).next ⟨x, hx'⟩ := by
  change takeOut (takeOut G.next h) (G.flip h) x =
    takeOut (takeOut G.next (G.flip h)) (G.flip (G.flip h)) x
  rw [G.flip_flip, takeOut_comm]

/-- Nor does the cyclic order at the vertex to which an edge is contracted. -/
theorem contract_next_flip [DecidableEq V] (hh : G.vert h ≠ G.vert (G.flip h))
    (hh' : G.vert (G.flip h) ≠ G.vert (G.flip (G.flip h))) (x : H) (hx : x ≠ h ∧ x ≠ G.flip h)
    (hx' : x ≠ G.flip h ∧ x ≠ G.flip (G.flip h)) :
    ((contract G h hh).next ⟨x, hx⟩ : H) = (contract G (G.flip h) hh').next ⟨x, hx'⟩ := by
  change takeOut (takeOut (G.next * Equiv.swap h (G.flip h)) h) (G.flip h) x =
    takeOut (takeOut (G.next * Equiv.swap (G.flip h) (G.flip (G.flip h))) (G.flip h))
      (G.flip (G.flip h)) x
  rw [G.flip_flip, takeOut_comm, Equiv.swap_comm]

/-- The half-edges at the two ends of the contracted edge meet at one vertex, and half-edges at
other vertices stay apart. -/
theorem contract_vert_eq_iff [DecidableEq V] (hh : G.vert h ≠ G.vert (G.flip h))
    (x y : {x // x ≠ h ∧ x ≠ G.flip h}) :
    (contract G h hh).vert x = (contract G h hh).vert y ↔
      G.vert x = G.vert y ∨ (G.vert x = G.vert h ∨ G.vert x = G.vert (G.flip h)) ∧
        (G.vert y = G.vert h ∨ G.vert y = G.vert (G.flip h)) := by
  refine ⟨eq_or_of_contractVert_eq G hh, fun e => ?_⟩
  change contractVert G hh _ = contractVert G hh _
  have := contractVert_vert_flip G hh
  rcases e with e | ⟨e | e, e' | e'⟩ <;> rw [e] <;> simp [e', this]

end Faces

section Theta

/-- The theta graph in the plane: two vertices joined by three edges, with the half-edges `(i, 0)`,
`(i, 1)`, `(i, 2)` at the vertex `i`, in this order at the vertex `0` and in the opposite order at
the vertex `1`. -/
def planarTheta : RibbonGraph (Fin 2) (Fin 2 × Fin 3) where
  vert := Prod.fst
  flip p := (p.1 + 1, p.2)
  flip_flip := by decide
  flip_ne := by decide
  next := ⟨fun p => (p.1, if p.1 = 0 then p.2 + 1 else p.2 - 1),
    fun p => (p.1, if p.1 = 0 then p.2 - 1 else p.2 + 1), by decide, by decide⟩
  vert_next := by decide
  exists_pow_next_eq h h' e := by
    have key : ∀ h h' : Fin 2 × Fin 3, h.1 = h'.1 → ∃ n, n < 3 ∧
        (fun p : Fin 2 × Fin 3 => (p.1, if p.1 = 0 then p.2 + 1 else p.2 - 1))^[n] h = h' := by
      decide
    obtain ⟨n, -, hn⟩ := key h h' e
    exact ⟨n, by rw [← Equiv.Perm.iterate_eq_pow]; exact hn⟩

/-- The theta graph on the torus: the same graph with the order `(i, 0)`, `(i, 1)`, `(i, 2)` at both
vertices. -/
def torusTheta : RibbonGraph (Fin 2) (Fin 2 × Fin 3) where
  vert := Prod.fst
  flip p := (p.1 + 1, p.2)
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.prodCongr (Equiv.refl _) (finRotate 3)
  vert_next := by decide
  exists_pow_next_eq h h' e := ⟨(h'.2 - h.2).val, by revert h h'; decide⟩

/-- The planar theta graph with the edge `0` contracted: one vertex with two loops, whose half-edges
follow each other in the order `(0, 1)`, `(0, 2)`, `(1, 2)`, `(1, 1)`.  The ends of each loop are
neighbours, as in the plane. -/
theorem contract_planarTheta
    (hh : planarTheta.vert (0, 0) ≠ planarTheta.vert (planarTheta.flip (0, 0))) :
    ∀ x, ((contract planarTheta (0, 0) hh).vert x).1 = 0 ∧
      ((contract planarTheta (0, 0) hh).next x).1 =
        List.formPerm [(0, 1), (0, 2), (1, 2), (1, 1)] x.1 := by
  decide +revert

/-- The theta graph on the torus with the edge `0` contracted: one vertex with two loops, whose
half-edges follow each other in the order `(0, 1)`, `(0, 2)`, `(1, 1)`, `(1, 2)`.  The ends of the
two loops alternate, as on the torus. -/
theorem contract_torusTheta
    (hh : torusTheta.vert (0, 0) ≠ torusTheta.vert (torusTheta.flip (0, 0))) :
    ∀ x, ((contract torusTheta (0, 0) hh).vert x).1 = 0 ∧
      ((contract torusTheta (0, 0) hh).next x).1 =
        List.formPerm [(0, 1), (0, 2), (1, 1), (1, 2)] x.1 := by
  decide +revert

/-- Two vertices joined by four edges, with the half-edges `(i, 0)`, `(i, 1)`, `(i, 2)`, `(i, 3)` at
the vertex `i` in this order. -/
def dipole : RibbonGraph (Fin 2) (Fin 2 × Fin 4) where
  vert := Prod.fst
  flip p := (p.1 + 1, p.2)
  flip_flip := by decide
  flip_ne := by decide
  next := Equiv.prodCongr (Equiv.refl _) (finRotate 4)
  vert_next := by decide
  exists_pow_next_eq h h' e := ⟨(h'.2 - h.2).val, by revert h h'; decide⟩

/-- The graph with two vertices and four edges with the edge `0` deleted: the vertices stay apart,
and at the vertex `i` the half-edges `(i, 1)`, `(i, 2)`, `(i, 3)` follow each other in this order.
-/
theorem delete_dipole : ∀ x, (delete dipole (0, 0)).vert x = x.1.1 ∧
    ((delete dipole (0, 0)).next x).1 =
      List.formPerm [(x.1.1, 1), (x.1.1, 2), (x.1.1, 3)] x.1 := by
  decide

/-- One vertex with one loop: after the deletion of the loop no half-edge is left, and the vertex is
isolated. -/
theorem isEmpty_delete_loop (G : RibbonGraph Unit (Fin 2)) (h : Fin 2) :
    IsEmpty {x // x ≠ h ∧ x ≠ G.flip h} := by
  refine ⟨fun x => ?_⟩
  have h1 := G.flip_ne h
  have h2 := x.2
  omega

end Theta

end Published3.RibbonGraph.Sanity
