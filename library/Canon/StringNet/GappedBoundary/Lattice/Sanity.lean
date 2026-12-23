import Canon.Lemmas.Combinatorics.InvolutionColouring
import Canon.Lemmas.FurtherTheory.BoundaryLattice.Bridge
import Canon.StringNet.GappedBoundary.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for lattices with boundary

* Examples: a disc cut by one edge between two boundary vertices, with two plaquettes; a disc
  with one bulk vertex joined to three boundary vertices, with three plaquettes; the theta graph
  in the sphere, with three plaquettes; a polygon inside a disc; the honeycomb in an annulus, of
  every size, with its boundary; the honeycomb in a torus; a region cut off by a single edge; the
  theta graph with all edges leaving one vertex, after one reversal.
* Non-examples: the theta graph with the cyclic order at one vertex reversed, whose ribbon has a
  plaquette on both sides of an edge; the tripod with the boundary run backwards; a bulk edge
  that leaves two vertices.
* Finiteness: a lattice has finitely many vertices, edges and plaquettes, so none has infinitely
  many vertices.
* Edge directions: every trivalent map, given without directions by its half-edges, their pairing
  into edges, their cyclic order at the vertices and the boundary successor, and with no face on
  both sides of an edge, is a lattice for some choice of directions, with the same plaquettes.
* Regularity: that no face is on both sides of an edge says that every plaquette turns at most
  one corner at every vertex; in a sphere with holes it says that no bulk edge is a bridge, so
  every connected planar map without a bridge is a lattice.
* Properties: at a vertex the plaquettes are those of the corners in the drawn order, and a
  plaquette next to a boundary edge is on its left.
-/

namespace StringNet.BoundaryLatticeSanity

open BoundaryLattice

variable {V W E : Type*}

/-- Two sides on one plaquette have the same value under a function that is constant at
corners. -/
theorem eq_of_eqvGen {leg : V → Fin 3 → E} {bs : W → Bool} {bl : W → E}
    {next : Equiv.Perm W} {α : Type*} (f : Side W E → α)
    (hf : ∀ c, f (cornerSidesOf leg bs bl next c).1 = f (cornerSidesOf leg bs bl next c).2)
    {s t : Side W E} (h : Relation.EqvGen (SidesMeetOf leg bs bl next) s t) : f s = f t := by
  induction h with
  | rel s t h => obtain ⟨c, hc⟩ := h; simpa [hc] using hf c
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

section Properties

variable (L : BoundaryLattice V W E)

/-- The left and the single edge at a vertex have one plaquette on their left. -/
theorem plaquetteAt_left_leg (v : V) :
    L.plaquetteAt (.inl (L.leg v 0, true)) = L.plaquetteAt (.inl (L.leg v 1, true)) :=
  Quot.sound ⟨.inl (v, 2), rfl⟩

/-- The single and the right edge at a vertex have one plaquette on their right. -/
theorem plaquetteAt_right_leg (v : V) :
    L.plaquetteAt (.inl (L.leg v 0, false)) = L.plaquetteAt (.inl (L.leg v 2, false)) :=
  Quot.sound ⟨.inl (v, 1), rfl⟩

/-- The plaquette between the left and the right edge is right of the former and left of the
latter. -/
theorem plaquetteAt_between_legs (v : V) :
    L.plaquetteAt (.inl (L.leg v 1, false)) = L.plaquetteAt (.inl (L.leg v 2, true)) :=
  Quot.sound ⟨.inl (v, 0), rfl⟩

/-- An edge that leaves the boundary has on its left the boundary edge that comes in. -/
theorem plaquetteAt_boundaryLeg_of_leaves {w : W} (h : L.boundarySplit w = true) :
    L.plaquetteAt (.inl (L.boundaryLeg w, true)) = L.plaquetteAt (.inr (L.next.symm w)) :=
  Quot.sound ⟨.inr (w, true), by simp [cornerSidesOf, h]⟩

/-- An edge that comes into the boundary has on its left the boundary edge that goes out. -/
theorem plaquetteAt_boundaryLeg_of_comes {w : W} (h : L.boundarySplit w = false) :
    L.plaquetteAt (.inl (L.boundaryLeg w, true)) = L.plaquetteAt (.inr w) :=
  Quot.sound ⟨.inr (w, true), by simp [cornerSidesOf, h]⟩

/-- A plaquette is on the left, on the right or away, and not both. -/
theorem edgePos_values (e : E) :
    L.edgePos (L.plaquetteAt (.inl (e, true))) e = .left ∧
      L.edgePos (L.plaquetteAt (.inl (e, false))) e = .right := by
  have h : L.plaquetteAt (.inl (e, true)) ≠ L.plaquetteAt (.inl (e, false)) :=
    fun h => L.left_ne_right e (Quot.eqvGen_exact h)
  simp [edgePos, h]

/-- A plaquette next to a boundary edge is on its left. -/
theorem boundaryEdgePos_self (w : W) :
    L.boundaryEdgePos (L.plaquetteAt (.inr w)) w = .left := by
  simp [boundaryEdgePos]

/-- The sides are the sides of plaquettes. -/
theorem plaquetteAt_surjective : Function.Surjective L.plaquetteAt :=
  Quot.mk_surjective

/-- Three ends at every bulk vertex and one at every boundary vertex make two at every edge. -/
theorem three_mul_card_vertex_add (L : BoundaryLattice V W E) :
    3 * Nat.card V + Nat.card W = 2 * Nat.card E := by
  have := L.finite_vertex
  have := L.finite_boundaryVertex
  have := L.finite_edge
  have e : V × Fin 3 ⊕ W ≃ E × Bool :=
    Equiv.ofBijective
      (fun x => (endEdgeOf L.leg L.boundaryLeg x, leavesOf L.split L.boundarySplit x))
      ⟨fun x y h =>
          (L.existsUnique_end _ _).unique ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩ ⟨rfl, rfl⟩,
        fun p => by
          obtain ⟨x, ⟨h₁, h₂⟩, -⟩ := L.existsUnique_end p.1 p.2
          exact ⟨x, Prod.ext h₁ h₂⟩⟩
  have := Nat.card_congr e
  simp at this
  omega

/-- A plaquette turns at most one corner at a bulk vertex. -/
theorem corner_plaquette_injective (v : V) :
    Function.Injective fun i : Fin 3 => L.plaquetteAt (L.cornerSides (.inl (v, i))).1 := by
  have h0 := fun h => L.left_ne_right (L.leg v 0) (Quot.eqvGen_exact h)
  have h1 := fun h => L.left_ne_right (L.leg v 1) (Quot.eqvGen_exact h)
  have h2 := fun h => L.left_ne_right (L.leg v 2) (Quot.eqvGen_exact h)
  have a : L.plaquetteAt (.inl (L.leg v 1, false)) ≠ L.plaquetteAt (.inl (L.leg v 0, false)) :=
    fun e => h2 ((plaquetteAt_between_legs L v).symm.trans (e.trans (plaquetteAt_right_leg L v)))
  have b : L.plaquetteAt (.inl (L.leg v 1, false)) ≠ L.plaquetteAt (.inl (L.leg v 0, true)) :=
    fun e => h1 ((plaquetteAt_left_leg L v).symm.trans e.symm)
  have c : L.plaquetteAt (.inl (L.leg v 0, false)) ≠ L.plaquetteAt (.inl (L.leg v 0, true)) :=
    fun e => h0 e.symm
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
      | rfl
      | exact absurd h a
      | exact absurd h.symm a
      | exact absurd h b
      | exact absurd h.symm b
      | exact absurd h c
      | exact absurd h.symm c

/-- Two boundary edges that follow each other are on different plaquettes. -/
theorem plaquetteAt_next_ne (w : W) :
    L.plaquetteAt (.inr (L.next.symm w)) ≠ L.plaquetteAt (.inr w) := by
  intro h
  apply L.left_ne_right (L.boundaryLeg w)
  cases hs : L.boundarySplit w
  · refine Quot.eqvGen_exact ((plaquetteAt_boundaryLeg_of_comes L hs).trans (h.symm.trans ?_))
    exact (Quot.sound ⟨.inr (w, false), by simp [cornerSidesOf, hs]⟩).symm
  · refine Quot.eqvGen_exact ((plaquetteAt_boundaryLeg_of_leaves L hs).trans (h.trans ?_))
    exact (Quot.sound ⟨.inr (w, false), by simp [cornerSidesOf, hs]⟩).symm

/-- A boundary edge never ends where it starts. -/
theorem next_ne_self (w : W) : L.next w ≠ w := fun h =>
  plaquetteAt_next_ne L w (by rw [(Equiv.symm_apply_eq L.next).2 h.symm])

end Properties

section Directions

/-- The sides of a map without directions: one for each half-edge, on the left when looking away
from its vertex, and one for each boundary edge, named by its starting vertex. -/
abbrev MapSide (V W : Type*) := (V × Fin 3 ⊕ W) ⊕ W

/-- The corners of a map without directions, with the three half-edges at a bulk vertex numbered
clockwise, `σ` pairing the half-edges into edges and the bulk on the left of the boundary: the
right of a half-edge and the left of the next one face the same way, and so do the two sides of
the half-edge at a boundary vertex and the boundary edges that come in and go out. -/
def MapMeet (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (next : Equiv.Perm W)
    (s t : MapSide V W) : Prop :=
  (∃ v i, s = .inl (σ (.inl (v, i))) ∧ t = .inl (.inl (v, i + 1))) ∨
    (∃ w, s = .inl (.inr w) ∧ t = .inr (next.symm w)) ∨
    ∃ w, s = .inl (σ (.inr w)) ∧ t = .inr w

/-- **The directions are no restriction.** For every finite trivalent map without directions and
with no face on both sides of an edge there are directions, without source or sink at a bulk
vertex, making it a lattice: the edges and their ends, the boundary and the division of the sides
into plaquettes are those of the map. -/
theorem exists_lattice_of_map.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (hσ : Function.Involutive σ)
    (hσ' : ∀ x, σ x ≠ x) (next : Equiv.Perm W)
    (h : ∀ x, ¬ Relation.EqvGen (MapMeet σ next) (.inl x) (.inl (σ x))) :
    ∃ (E : Type (max u v)) (L : BoundaryLattice V W E) (φ : Side W E ≃ MapSide V W),
      L.next = next ∧
      (∀ e, ∃ x, φ (.inl (e, true)) = .inl x ∧ φ (.inl (e, false)) = .inl (σ x)) ∧
      (∀ w, φ (.inr w) = .inr w) ∧
      (∀ v, ∃ π : Equiv.Perm (Fin 3), ∀ k,
        φ (.inl (L.leg v k, if k = 0 then !L.split v else L.split v)) = .inl (.inl (v, π k))) ∧
      (∀ w, φ (.inl (L.boundaryLeg w, L.boundarySplit w)) = .inl (.inr w)) ∧
      ∀ s t, L.plaquetteAt s = L.plaquetteAt t ↔
        Relation.EqvGen (MapMeet σ next) (φ s) (φ t) := by
  classical
  let τ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W :=
    Sum.map (Prod.map id (Equiv.swap 0 1)) id
  have hτ : Function.Involutive τ := by rintro (⟨v, i⟩ | w) <;> simp [τ]
  obtain ⟨out, hoσ, hoτ⟩ := exists_colouring_involution_partial σ τ hσ hσ' hτ
  have h01 : ∀ v, out (.inl (v, 1)) = !out (.inl (v, 0)) := fun v => by
    simpa [τ] using hoτ (.inl (v, 0)) (by simp [τ])
  let j : V → Fin 3 := fun v => if out (.inl (v, 2)) = out (.inl (v, 1)) then 0 else 1
  let split : V → Bool := fun v => !out (.inl (v, j v))
  let π : V → Equiv.Perm (Fin 3) := fun v =>
    if split v then Equiv.addLeft (j v) else Equiv.subLeft (j v)
  have hπ : ∀ v k, out (.inl (v, π v k)) = if k = 0 then !split v else split v := fun v k => by
    have e := h01 v
    have n1 : (-1 : Fin 3) = 2 := by decide
    have n2 : (-2 : Fin 3) = 1 := by decide
    obtain rfl | rfl | rfl := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) k
    all_goals by_cases h2 : out (.inl (v, 2)) = out (.inl (v, 1))
    all_goals cases h0 : out (.inl (v, 0))
    all_goals simp_all [π, split, j, sub_eq_add_neg]
  let E := {x // out x = true}
  let edge : V × Fin 3 ⊕ W → E := fun x =>
    if hx : out x = true then ⟨x, hx⟩ else ⟨σ x, by simp [hoσ, hx]⟩
  let φ₀ : E × Bool ≃ V × Fin 3 ⊕ W :=
    { toFun := fun p => if p.2 then p.1.1 else σ p.1.1
      invFun := fun x => (edge x, out x)
      left_inv := fun ⟨⟨x, hx⟩, b⟩ => by cases b <;> simp [edge, hoσ, hx, hσ x]
      right_inv := fun x => by by_cases hx : out x = true <;> simp [edge, hx, hσ x] }
  have hφ₀ : ∀ x, φ₀ (edge x, out x) = x := φ₀.apply_symm_apply
  have hφ₀' : ∀ x, φ₀ (edge x, !out x) = σ x := fun x => by
    by_cases hx : out x = true <;> simp [φ₀, edge, hx]
  let φ : Side W E ≃ MapSide V W := φ₀.sumCongr (Equiv.refl W)
  let ρ : V × Fin 3 ⊕ W ≃ V × Fin 3 ⊕ W :=
    (Equiv.prodShear (Equiv.refl V) π).sumCongr (Equiv.refl W)
  let leg : V → Fin 3 → E := fun v k => edge (.inl (v, π v k))
  let bleg : W → E := fun w => edge (.inr w)
  let bs : W → Bool := fun w => out (.inr w)
  have hend : ∀ y, endEdgeOf leg bleg y = edge (ρ y) := by rintro (⟨v, k⟩ | w) <;> rfl
  have hleave : ∀ y, leavesOf split bs y = out (ρ y) := by
    rintro (⟨v, k⟩ | w)
    · exact (hπ v k).symm
    · rfl
  have hk : ∀ v, ∀ b : Bool, split v = b → ∀ k : Fin 3, π v k = if b then j v + k else j v - k :=
    fun v b hb k => by cases b <;> simp [π, hb]
  have hright : ∀ v k b, (if k = 0 then !split v else split v) = !b →
      φ (.inl (leg v k, b)) = .inl (σ (.inl (v, π v k))) := fun v k b hb => by
    have : b = !out (.inl (v, π v k)) := by rw [hπ, hb, Bool.not_not]
    subst this
    exact congrArg Sum.inl (hφ₀' _)
  have hleft : ∀ v k b, (if k = 0 then !split v else split v) = b →
      φ (.inl (leg v k, b)) = .inl (.inl (v, π v k)) := fun v k b hb => by
    subst hb
    rw [← hπ]
    exact congrArg Sum.inl (hφ₀ _)
  let R : MapSide V W → MapSide V W → Prop := fun a b => MapMeet σ next a b ∨ MapMeet σ next b a
  have hbulk : ∀ v i, ∃ c : Fin 3, ∀ p,
      cornerSidesOf leg bs bleg next (.inl (v, c)) = p →
        (φ p.1, φ p.2) = (.inl (σ (.inl (v, i))), .inl (.inl (v, i + 1))) ∨
          (φ p.2, φ p.1) = (.inl (σ (.inl (v, i))), .inl (.inl (v, i + 1))) := by
    intro v i
    have arith : ∀ a i : Fin 3, i = a ∨ i = a + 1 ∨ i = a + 2 := by decide
    rcases Bool.eq_false_or_eq_true (split v) with hs | hs <;>
      rcases arith (j v) i with rfl | rfl | rfl
    · refine ⟨2, fun p hp => ?_⟩
      subst hp
      simp [cornerSidesOf, hright v 0 true (by simp [hs]), hleft v 1 true (by simp [hs]),
        hk v _ hs]
    · refine ⟨0, fun p hp => ?_⟩
      subst hp
      simp [cornerSidesOf, hright v 1 false (by simp [hs]), hleft v 2 true (by simp [hs]),
        hk v _ hs, add_assoc]
    · refine ⟨1, fun p hp => ?_⟩
      subst hp
      simp [cornerSidesOf, hleft v 0 false (by simp [hs]), hright v 2 false (by simp [hs]),
        hk v _ hs, add_assoc]
    · refine ⟨1, fun p hp => ?_⟩
      subst hp
      have e : ∀ a : Fin 3, a - 2 = a + 1 := by decide
      simp [cornerSidesOf, hright v 0 false (by simp [hs]), hleft v 2 false (by simp [hs]),
        hk v _ hs, e]
    · refine ⟨0, fun p hp => ?_⟩
      subst hp
      have e : ∀ a : Fin 3, a - 2 = a + 1 ∧ a - 1 = a + 1 + 1 := by decide
      simp [cornerSidesOf, hleft v 1 false (by simp [hs]), hright v 2 true (by simp [hs]),
        hk v _ hs, e]
    · refine ⟨2, fun p hp => ?_⟩
      subst hp
      have e : ∀ a : Fin 3, a - 1 = a + 2 ∧ a + 2 + 1 = a := by decide
      simp [cornerSidesOf, hleft v 0 true (by simp [hs]), hright v 1 true (by simp [hs]),
        hk v _ hs, e]
  have hbdry : ∀ w, ∀ b : Bool,
      φ (.inl (bleg w, b)) = .inl (if bs w = b then .inr w else σ (.inr w)) := fun w b => by
    by_cases hb : bs w = b
    · subst hb
      simp only [if_true]
      exact congrArg Sum.inl (hφ₀ _)
    · have : b = !bs w := by cases b <;> simp_all
      subst this
      simp only [hb, if_false]
      exact congrArg Sum.inl (hφ₀' _)
  have hfwd : ∀ s t, SidesMeetOf leg bs bleg next s t → R (φ s) (φ t) := by
    rintro s t ⟨⟨v, c⟩ | ⟨w, b⟩, hc⟩
    · have hsurj : ∀ c : Fin 3, ∀ p, cornerSidesOf leg bs bleg next (.inl (v, c)) = p →
          R (φ p.1) (φ p.2) := by
        choose f hf using hbulk v
        have hinj : Function.Injective f := fun i i' e => by
          have key : σ (.inl (v, i)) = .inl (v, i' + 1) → σ (.inl (v, i')) = .inl (v, i + 1) →
              i = i' := fun hA hB => by
            obtain rfl | h' | h' :=
              (by decide : ∀ a b : Fin 3, a = b ∨ b + 1 = a ∨ a + 1 = b) i i'
            · rfl
            · exact absurd (h' ▸ hA) (hσ' _)
            · exact absurd (h' ▸ hB) (hσ' _)
          have g₁ := hf i _ rfl
          have g₂ := hf i' (cornerSidesOf leg bs bleg next (.inl (v, f i))) (by rw [e])
          rcases g₁ with h₁ | h₁ <;> rcases g₂ with h₂ | h₂ <;> rw [Prod.mk.injEq] at h₁ h₂
          · simpa using h₁.2.symm.trans h₂.2
          · exact key (Sum.inl.inj (h₁.1.symm.trans h₂.2))
              (Sum.inl.inj (h₂.1.symm.trans h₁.2))
          · exact key (Sum.inl.inj (h₁.1.symm.trans h₂.2))
              (Sum.inl.inj (h₂.1.symm.trans h₁.2))
          · simpa using h₁.2.symm.trans h₂.2
        intro c
        obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hinj c
        exact fun p hp => (hf i p hp).imp
          (fun e => .inl ⟨v, i, congrArg Prod.fst e, congrArg Prod.snd e⟩)
          fun e => .inl ⟨v, i, congrArg Prod.fst e, congrArg Prod.snd e⟩
      exact hsurj c _ hc
    · simp only [cornerSidesOf, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [hbdry]
      by_cases hb : bs w = b
      · exact .inl (.inr (.inl ⟨w, by simp [hb], by simp [hb, φ]⟩))
      · exact .inl (.inr (.inr ⟨w, by simp [hb], by simp [hb, φ]⟩))
  have hfwd' : ∀ s t, Relation.EqvGen (SidesMeetOf leg bs bleg next) s t →
      Relation.EqvGen (MapMeet σ next) (φ s) (φ t) := fun s t hst => by
    induction hst with
    | rel s t h => exact (hfwd s t h).elim (.rel _ _) fun h => .symm _ _ (.rel _ _ h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  let L : BoundaryLattice V W E :=
    { split := split, leg := leg, boundarySplit := bs, boundaryLeg := bleg, next := next
      existsUnique_end := fun e b => by
        refine ⟨ρ.symm (φ₀ (e, b)), ?_, fun y hy => ?_⟩
        · dsimp only
          rw [hend, hleave, ρ.apply_symm_apply]
          exact Prod.ext_iff.1 (φ₀.symm_apply_apply (e, b))
        · dsimp only at hy
          rw [hend, hleave] at hy
          rw [Equiv.eq_symm_apply, ← hy.1, ← hy.2, hφ₀]
      left_ne_right := fun e he => h e.1 (by simpa [φ, φ₀] using hfwd' _ _ he) }
  have hbwd : ∀ a b, MapMeet σ next a b →
      L.plaquetteAt (φ.symm a) = L.plaquetteAt (φ.symm b) := by
    rintro a b (⟨v, i, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩)
    · obtain ⟨c, hc⟩ := hbulk v i
      have hq : L.plaquetteAt (cornerSidesOf leg bs bleg next (.inl (v, c))).1 =
          L.plaquetteAt (cornerSidesOf leg bs bleg next (.inl (v, c))).2 :=
        Quot.sound ⟨.inl (v, c), rfl⟩
      rcases hc _ rfl with e | e <;> rw [Prod.mk.injEq] at e <;>
        rw [← e.1, ← e.2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exacts [hq, hq.symm]
    · refine Quot.sound ⟨.inr (w, bs w), Prod.ext ?_ ?_⟩ <;> rw [Equiv.eq_symm_apply]
      · simpa [cornerSidesOf] using hbdry w (bs w)
      · simp [cornerSidesOf, φ, L]
    · refine Quot.sound ⟨.inr (w, !bs w), Prod.ext ?_ ?_⟩ <;> rw [Equiv.eq_symm_apply]
      · simpa [cornerSidesOf] using hbdry w (!bs w)
      · simp [cornerSidesOf, φ, L]
  refine ⟨E, L, φ, rfl, fun e => ⟨e.1, rfl, rfl⟩, fun w => rfl, fun v => ⟨π v, fun k => ?_⟩,
    fun w => ?_, fun s t => ⟨fun he => hfwd' s t (Quot.eqvGen_exact he), fun he => ?_⟩⟩
  · exact hleft v k _ rfl
  · exact congrArg Sum.inl (hφ₀ _)
  · have key : ∀ a b, Relation.EqvGen (MapMeet σ next) a b →
        L.plaquetteAt (φ.symm a) = L.plaquetteAt (φ.symm b) := fun a b hab => by
      induction hab with
      | rel a b h => exact hbwd a b h
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    simpa using key _ _ he

/-- **The regularity.** In a map without directions no plaquette is on both sides of a bulk edge
exactly when every plaquette turns at most one corner at every vertex. -/
theorem regular_iff_turns_once (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W)
    (next : Equiv.Perm W) :
    (∀ x, ¬ Relation.EqvGen (MapMeet σ next) (.inl x) (.inl (σ x))) ↔
      (∀ v, Function.Injective fun i : Fin 3 => Quot.mk (MapMeet σ next) (.inl (.inl (v, i)))) ∧
        ∀ w, Quot.mk (MapMeet σ next) (.inr (next.symm w)) ≠ Quot.mk _ (.inr w) := by
  have hv : ∀ v i, Quot.mk (MapMeet σ next) (.inl (σ (.inl (v, i)))) =
      Quot.mk _ (.inl (.inl (v, i + 1))) := fun v i => Quot.sound (.inl ⟨v, i, rfl, rfl⟩)
  have hw : ∀ w, Quot.mk (MapMeet σ next) (.inl (.inr w)) = Quot.mk _ (.inr (next.symm w)) :=
    fun w => Quot.sound (.inr (.inl ⟨w, rfl, rfl⟩))
  have hw' : ∀ w, Quot.mk (MapMeet σ next) (.inl (σ (.inr w))) = Quot.mk _ (.inr w) :=
    fun w => Quot.sound (.inr (.inr ⟨w, rfl, rfl⟩))
  constructor
  · refine fun h => ⟨fun v i j hij => ?_, fun w hw₁ => h (.inr w) ?_⟩
    · obtain rfl | rfl | rfl := (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ a = b + 1) i j
      · rfl
      · exact absurd (Quot.eqvGen_exact (hij.trans (hv v i).symm)) (h _)
      · exact absurd (Quot.eqvGen_exact (hij.symm.trans (hv v j).symm)) (h _)
    · exact Quot.eqvGen_exact ((hw w).trans (hw₁.trans (hw' w).symm))
  · rintro ⟨hi, hn⟩ (⟨v, i⟩ | w) h
    · have := hi v ((Quot.eqvGen_sound h).trans (hv v i))
      exact (by decide : ∀ a : Fin 3, a ≠ a + 1) i this
    · exact hn w ((hw w).symm.trans ((Quot.eqvGen_sound h).trans (hw' w)))

end Directions

section Planar

open Equiv Equiv.Perm

/-- The vertex at which a half-edge of a map starts. -/
def vertexOf : V × Fin 3 ⊕ W → V ⊕ W :=
  Sum.map Prod.fst id

/-- Two vertices of a map are next to each other by a boundary edge or by a bulk edge whose two
halves satisfy `p`. -/
def MapAdj (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (next : Equiv.Perm W)
    (p : V × Fin 3 ⊕ W → Prop) (a b : V ⊕ W) : Prop :=
  (∃ y, p y ∧ p (σ y) ∧ vertexOf y = a ∧ vertexOf (σ y) = b) ∨
    ∃ w, a = .inr w ∧ b = .inr (next w)

/-- A half-edge among all the half-edges of the map with the holes capped: three at every vertex,
those at a boundary vertex being the bulk one, the outgoing and the incoming boundary one. -/
def capHalf : V × Fin 3 ⊕ W → (V ⊕ W) × Fin 3 :=
  Sum.elim (fun y => (.inl y.1, y.2)) fun w => (.inr w, 0)

/-- The pairing of the half-edges of the map with the holes capped. -/
def capPair (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (next : Equiv.Perm W) :
    (V ⊕ W) × Fin 3 → (V ⊕ W) × Fin 3
  | (.inl v, i) => capHalf (σ (.inl (v, i)))
  | (.inr w, 0) => capHalf (σ (.inr w))
  | (.inr w, 1) => (.inr (next w), 2)
  | (.inr w, 2) => (.inr (next.symm w), 1)

/-- On a half-edge of the given map, the capped pairing is the given one. -/
theorem capPair_capHalf (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (next : Equiv.Perm W)
    (y : V × Fin 3 ⊕ W) : capPair σ next (capHalf y) = capHalf (σ y) := by
  rcases y with ⟨v, i⟩ | w <;> simp [capHalf, capPair]

/-- The half-edges of the given map embed in those of the capped map. -/
theorem capHalf_injective : Function.Injective (capHalf (V := V) (W := W)) := by
  rintro (⟨v, i⟩ | w) (⟨v', i'⟩ | w') h <;> simp_all [capHalf]

/-- The side on the left of a half-edge of the capped map, or the hole on its left. -/
def capSide : (V ⊕ W) × Fin 3 → MapSide V W ⊕ W
  | (.inl v, i) => .inl (.inl (.inl (v, i)))
  | (.inr w, 0) => .inl (.inl (.inr w))
  | (.inr w, 1) => .inl (.inr w)
  | (.inr w, 2) => .inr w

/-- The half-edge of the capped map with a side on its left. -/
def capOfSide : MapSide V W → (V ⊕ W) × Fin 3 :=
  Sum.elim capHalf fun w => (.inr w, 1)

/-- The left side of a half-edge of the given map is its own side. -/
theorem capSide_capHalf (y : V × Fin 3 ⊕ W) : capSide (capHalf y) = .inl (.inl y) := by
  rcases y with ⟨v, i⟩ | w <;> rfl

variable [Finite V] [Finite W] (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W)

/-- **Only bridges are excluded.** In a connected map in a sphere with holes, one with
`V - E + F + H = 2` where `H` counts the holes and where `2 E` counts the half-edges, a plaquette
is on both sides of a bulk edge exactly when the edge is a bridge. -/
theorem sameFace_iff_bridge (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W)
    (hconn : ∀ a b, Relation.EqvGen (MapAdj σ next fun _ => True) a b)
    (hplanar : 2 * (Nat.card V + Nat.card (Quot (MapMeet σ next)) +
        Nat.card (Quotient (Perm.SameCycle.setoid next))) =
      3 * Nat.card V + Nat.card W + 4)
    (x : V × Fin 3 ⊕ W) :
    Relation.EqvGen (MapMeet σ next) (.inl x) (.inl (σ x)) ↔
      ¬ Relation.EqvGen (MapAdj σ next fun y => y ≠ x) (vertexOf x) (vertexOf (σ x)) := by
  classical
  have hinv : Function.Involutive (capPair σ next) := by
    rintro ⟨v | w, i⟩
    · exact (capPair_capHalf σ next (σ (.inl (v, i)))).trans (congrArg capHalf (hσ _))
    · match i with
      | 0 => exact (capPair_capHalf σ next (σ (.inr w))).trans (congrArg capHalf (hσ _))
      | 1 => simp [capPair]
      | 2 => simp [capPair]
  have hfix : ∀ d, capPair σ next d ≠ d := by
    rintro ⟨v | w, i⟩ h
    · exact hσ' (.inl (v, i)) (capHalf_injective h)
    · match i with
      | 0 => exact hσ' (.inr w) (capHalf_injective h)
      | 1 => simp [capPair] at h
      | 2 => simp [capPair] at h
  let f : Perm ((V ⊕ W) × Fin 3) := hinv.toPerm _
  let ρ : Perm ((V ⊕ W) × Fin 3) := (Equiv.refl _).prodCongr (Equiv.addRight 1)
  -- the left of a half-edge and the next one in its face
  have hs : ∀ a b, MapMeet σ next a b →
      (ρ * f).SameCycle (capOfSide a) (capOfSide b) := by
    rintro a b (⟨v, i, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ | ⟨w, rfl, rfl⟩)
    · have : (ρ * f) (capOfSide (.inl (σ (.inl (v, i))))) =
          capOfSide (.inl (.inl (v, i + 1))) := by
        simp [f, ρ, capOfSide, capPair_capHalf, hσ (.inl (v, i))]; rfl
      exact this ▸ sameCycle_apply_right.2 (.refl _ _)
    · have : (ρ * f) (capOfSide (.inr (next.symm w))) = capOfSide (.inl (.inr w)) := by
        simp [f, ρ, capOfSide, capPair, capHalf]
      exact this ▸ sameCycle_apply_left.2 (.refl _ _)
    · have : (ρ * f) (capOfSide (.inl (σ (.inr w)))) = capOfSide (.inr w) := by
        simp [f, ρ, capOfSide, capPair_capHalf, hσ (.inr w)]; rfl
      exact this ▸ sameCycle_apply_right.2 (.refl _ _)
  have hh : ∀ w, (ρ * f) (.inr w, 2) = (.inr (next.symm w), 2) := fun w => by
    simp [f, ρ, capPair]
  let q : (V ⊕ W) × Fin 3 → Quot (MapMeet σ next) ⊕ Quotient (Perm.SameCycle.setoid next) :=
    fun d => (capSide d).map (Quot.mk _) (Quotient.mk _)
  have hq : ∀ d, q ((ρ * f) d) = q d := by
    have hy : ∀ y, q (ρ (capHalf y)) = q (capHalf (σ y)) := by
      rintro (⟨v, i⟩ | w)
      · have : Quot.mk (MapMeet σ next) (.inl (σ (.inl (v, i)))) =
            Quot.mk _ (.inl (.inl (v, i + 1))) := Quot.sound (.inl ⟨v, i, rfl, rfl⟩)
        simp only [q, capSide_capHalf]
        exact congrArg Sum.inl this.symm
      · have : Quot.mk (MapMeet σ next) (.inl (σ (.inr w))) = Quot.mk _ (.inr w) :=
          Quot.sound (.inr (.inr ⟨w, rfl, rfl⟩))
        simp only [q, capSide_capHalf]
        exact congrArg Sum.inl this.symm
    rintro ⟨v | w, i⟩
    · change q (ρ (capHalf (σ (.inl (v, i))))) = _
      rw [hy, hσ]; rfl
    · match i with
      | 0 =>
        change q (ρ (capHalf (σ (.inr w)))) = _
        rw [hy, hσ]; rfl
      | 1 =>
        exact congrArg Sum.inl (Quot.sound (r := MapMeet σ next)
          (.inr (.inl ⟨next w, rfl, by simp⟩)))
      | 2 =>
        rw [hh]
        exact congrArg Sum.inr (Quotient.sound
          (⟨1, by simp⟩ : next.SameCycle (next.symm w) w))
  have hqcycle : ∀ d d', (ρ * f).SameCycle d d' → q d = q d' :=
    fun d d' h => sameCycle_setoid_le (s := Setoid.ker q) (fun d => (hq d).symm) h
  have hface : ∀ s t, Relation.EqvGen (MapMeet σ next) s t ↔
      (ρ * f).SameCycle (capOfSide s) (capOfSide t) := by
    intro s t
    constructor
    · intro h
      induction h with
      | rel a b h => exact hs a b h
      | refl => exact .refl _ _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · intro h
      have key : ∀ s, q (capOfSide s) = .inl (Quot.mk _ s) := by
        rintro ((⟨v, i⟩ | w) | w) <;> rfl
      have := hqcycle _ _ h
      rw [key, key] at this
      exact Quot.eqvGen_exact (Sum.inl.inj this)
  have hfaces : (ρ * f).numCycles =
      Nat.card (Quot (MapMeet σ next)) + Nat.card (Quotient (Perm.SameCycle.setoid next)) := by
    have : Finite (Quot (MapMeet σ next)) := Finite.of_surjective _ Quot.mk_surjective
    rw [← Nat.card_sum]
    refine Nat.card_congr
      { toFun := Quotient.lift q hqcycle
        invFun := Sum.elim
          (Quot.lift (fun s => Quotient.mk _ (capOfSide s))
            fun s t h => Quotient.sound (hs s t h))
          (Quotient.lift (fun w => Quotient.mk _ ((.inr w, 2) : (V ⊕ W) × Fin 3)) fun w w' h => ?_)
        left_inv := Quotient.ind ?_
        right_inv := ?_ }
    · exact sameCycle_setoid_le (s := Setoid.comap (fun w => ((.inr w, 2) : (V ⊕ W) × Fin 3))
        (Perm.SameCycle.setoid (ρ * f))) (fun w => by
          show (ρ * f).SameCycle (.inr w, 2) (.inr (next w), 2)
          have := hh (next w)
          rw [Equiv.symm_apply_apply] at this
          exact this ▸ sameCycle_apply_left.2 (.refl _ _)) h |> Quotient.sound
    · rintro ⟨v | w, i⟩
      · rfl
      · match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
    · rintro (s | s)
      · refine Quot.inductionOn s fun s => ?_
        rcases s with (⟨v, i⟩ | w) | w <;> rfl
      · exact Quotient.inductionOn s fun w => rfl
  have hρ01 : ∀ (a : V ⊕ W) (i : Fin 3), ρ.SameCycle (a, 0) (a, i) := fun a i =>
    ⟨(i : ℕ), by
      rw [zpow_natCast]
      match i with
      | 0 => simp
      | 1 => simp [ρ]
      | 2 => simp [ρ, pow_two]⟩
  have hvertices : ρ.numCycles = Nat.card (V ⊕ W) :=
    Nat.card_congr
      { toFun := Quotient.lift Prod.fst fun d d' h =>
          sameCycle_setoid_le (s := Setoid.ker Prod.fst) (fun d => rfl) h
        invFun := fun a => Quotient.mk _ (a, 0)
        left_inv := Quotient.ind fun d => Quotient.sound (hρ01 d.1 d.2)
        right_inv := fun a => rfl }
  have hx : capPair σ next (capHalf x) = capHalf (σ x) := capPair_capHalf σ next x
  rw [hface]
  change (ρ * f).SameCycle (capHalf x) (capHalf (σ x)) ↔ _
  constructor
  · intro h hjoin
    have hconn' : ∀ r : Setoid ((V ⊕ W) × Fin 3), (∀ d, r d (ρ d)) → (∀ d, r d (f d)) →
        ∀ d d', r d d' := by
      intro r hrρ hrf d d'
      have hv : ∀ y, r (capHalf y) (vertexOf y, 0) := by
        rintro (⟨v, i⟩ | w)
        · exact r.symm (sameCycle_setoid_le hrρ (hρ01 (.inl v) i))
        · exact r.refl _
      have hadj : ∀ a b, r (a, 0) (b, 0) := fun a b => by
        have := hconn a b
        induction this with
        | rel a b h =>
          obtain ⟨y, -, -, rfl, rfl⟩ | ⟨w, rfl, rfl⟩ := h
          · have := hrf (capHalf y)
            rw [Function.Involutive.coe_toPerm, capPair_capHalf] at this
            exact r.trans (r.symm (hv y)) (r.trans this (hv (σ y)))
          · exact r.trans (hrρ _) (r.trans (hrf (.inr w, 1)) (hrρ (.inr (next w), 2)))
        | refl => exact r.refl _
        | symm _ _ _ ih => exact r.symm ih
        | trans _ _ _ _ _ ih ih' => exact r.trans ih ih'
      exact r.trans (r.symm (sameCycle_setoid_le hrρ (hρ01 d.1 d.2)))
        (r.trans (hadj d.1 d'.1) (sameCycle_setoid_le hrρ (hρ01 d'.1 d'.2)))
    obtain ⟨r, hrρ, hre, hr⟩ := FurtherTheory.exists_setoid_not_rel_of_sameCycle_mul
      (ρ := ρ) (f := f) hinv hfix hconn'
      (by rw [hfaces, hvertices, Nat.card_prod, Nat.card_sum, Nat.card_fin]; omega)
      (a := capHalf x) (by rwa [Function.Involutive.coe_toPerm, hx])
    have hv : ∀ y, r (capHalf y) (vertexOf y, 0) := by
      rintro (⟨v, i⟩ | w)
      · exact r.symm (sameCycle_setoid_le hrρ (hρ01 (.inl v) i))
      · exact r.refl _
    have hadj : ∀ a b, Relation.EqvGen (MapAdj σ next fun y => y ≠ x) a b → r (a, 0) (b, 0) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        obtain ⟨y, hy, hy', rfl, rfl⟩ | ⟨w, rfl, rfl⟩ := h
        · refine r.trans (r.symm (hv y)) (r.trans ?_ (hv (σ y)))
          have := hre (capHalf y) (fun e => hy (capHalf_injective e)) fun e => hy' (by
            rw [Function.Involutive.coe_toPerm, hx] at e
            rw [capHalf_injective e, hσ])
          rwa [Function.Involutive.coe_toPerm, capPair_capHalf] at this
        · refine r.trans (hrρ _) (r.trans ?_ (hrρ (.inr (next w), 2)))
          refine hre (.inr w, 1) ?_ ?_
          · rcases x with ⟨v, i⟩ | w' <;> simp [capHalf]
          · rw [Function.Involutive.coe_toPerm, hx]
            rcases σ x with ⟨v, i⟩ | w' <;> simp [capHalf]
      | refl => exact r.refl _
      | symm _ _ _ ih => exact r.symm ih
      | trans _ _ _ _ _ ih ih' => exact r.trans ih ih'
    apply hr
    rw [Function.Involutive.coe_toPerm, hx]
    exact r.trans (hv x) (r.trans (hadj _ _ hjoin) (r.symm (hv (σ x))))
  · intro hsep
    have := FurtherTheory.sameCycle_mul_of_bridge (ρ := ρ) (f := f) hinv (a := capHalf x)
      (Setoid.comap Prod.fst (Relation.EqvGen.setoid (MapAdj σ next fun y => y ≠ x)))
      (fun d => Relation.EqvGen.refl _) ?_ ?_
    · rwa [Function.Involutive.coe_toPerm, hx] at this
    · have hhalf : ∀ y : V × Fin 3 ⊕ W, (capHalf y).1 = vertexOf y := by rintro (⟨v, i⟩ | w) <;> rfl
      have hedge : ∀ y, y ≠ x → σ y ≠ x →
          Relation.EqvGen (MapAdj σ next fun y => y ≠ x) (vertexOf y) (capHalf (σ y)).1 :=
        fun y h h' => .rel _ _ (.inl ⟨y, h, h', rfl, (hhalf _).symm⟩)
      intro d hd hd'
      rw [Function.Involutive.coe_toPerm, hx] at hd'
      change Relation.EqvGen _ d.1 (capPair σ next d).1
      have hne : ∀ y, capHalf y = d → y ≠ x ∧ σ y ≠ x := fun y h =>
        ⟨fun e => hd (by rw [← h, e]), fun e => hd' (by rw [← h, ← e, hσ])⟩
      rcases d with ⟨v | w, i⟩
      · exact hedge _ (hne (.inl (v, i)) rfl).1 (hne (.inl (v, i)) rfl).2
      · match i with
        | 0 => exact hedge _ (hne (.inr w) rfl).1 (hne (.inr w) rfl).2
        | 1 => exact .rel _ _ (.inr ⟨w, rfl, rfl⟩)
        | 2 => exact .symm _ _ (.rel _ _ (.inr ⟨next.symm w, rfl, by simp⟩))
    · have hhalf : ∀ y : V × Fin 3 ⊕ W, (capHalf y).1 = vertexOf y := by rintro (⟨v, i⟩ | w) <;> rfl
      show ¬ Relation.EqvGen _ (capHalf x).1 (f (capHalf x)).1
      rwa [Function.Involutive.coe_toPerm, hx, hhalf, hhalf]

/-- **Every planar bridgeless map is a lattice.** A connected trivalent map in a sphere with
holes, bulk on the left of every hole, in which no bulk edge is a bridge, is a lattice for some
directions, with the same boundary and as many plaquettes. -/
theorem exists_lattice_of_bridgeless.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W)
    (hconn : ∀ a b, Relation.EqvGen (MapAdj σ next fun _ => True) a b)
    (hplanar : 2 * (Nat.card V + Nat.card (Quot (MapMeet σ next)) +
        Nat.card (Quotient (Perm.SameCycle.setoid next))) =
      3 * Nat.card V + Nat.card W + 4)
    (h : ∀ x, Relation.EqvGen (MapAdj σ next fun y => y ≠ x) (vertexOf x) (vertexOf (σ x))) :
    ∃ (E : Type (max u v)) (L : BoundaryLattice V W E), L.next = next ∧
      Nat.card L.Plaquette = Nat.card (Quot (MapMeet σ next)) := by
  obtain ⟨E, L, φ, hn, -, -, -, -, hp⟩ := exists_lattice_of_map σ hσ hσ' next fun x hx =>
    (sameFace_iff_bridge σ hσ hσ' next hconn hplanar x).1 hx (h x)
  refine ⟨E, L, hn, Nat.card_congr (Equiv.ofBijective
    (Quot.lift (fun s => Quot.mk _ (φ s)) fun s t hst =>
      Quot.eqvGen_sound ((hp s t).1 (Quot.sound hst))) ⟨fun p p' => ?_, fun p => ?_⟩)⟩
  · refine Quot.induction_on₂ p p' fun s t hst => ?_
    exact (hp s t).2 (Quot.eqvGen_exact hst)
  · exact Quot.inductionOn p fun s => ⟨L.plaquetteAt (φ.symm s), by simp [plaquetteAt]⟩

/-- The plaquette of a side of the theta graph without directions: at the second vertex the three
edges come in the opposite order. -/
def thetaMapSide : MapSide Bool Empty → Fin 3
  | .inl (.inl (v, i)) => if v then ![1, 0, 2] i else i
  | .inl (.inr w) => w.elim
  | .inr w => w.elim

/-- Example: the theta graph without directions is a connected map in the sphere without a
bridge. -/
theorem bridgeless_theta :
    let σ : Bool × Fin 3 ⊕ Empty → Bool × Fin 3 ⊕ Empty :=
      Sum.map (Prod.map not ![0, 2, 1]) id
    Function.Involutive σ ∧ (∀ x, σ x ≠ x) ∧
      (∀ a b, Relation.EqvGen (MapAdj σ 1 fun _ => True) a b) ∧
      2 * (Nat.card Bool + Nat.card (Quot (MapMeet σ 1)) +
          Nat.card (Quotient (Perm.SameCycle.setoid (1 : Equiv.Perm Empty)))) =
        3 * Nat.card Bool + Nat.card Empty + 4 ∧
      ∀ x, Relation.EqvGen (MapAdj σ 1 fun y => y ≠ x) (vertexOf x) (vertexOf (σ x)) := by
  intro σ
  have hσ : Function.Involutive σ := by
    rintro (⟨v, i⟩ | w)
    · revert v i; decide
    · exact w.elim
  have hedge : ∀ (v : Bool) (i : Fin 3) (p : Bool × Fin 3 ⊕ Empty → Prop), p (.inl (v, i)) →
      p (σ (.inl (v, i))) → Relation.EqvGen (MapAdj σ 1 p) (.inl v) (.inl (!v)) :=
    fun v i p h h' => .rel _ _ (.inl ⟨.inl (v, i), h, h', rfl, rfl⟩)
  refine ⟨hσ, ?_, ?_, ?_, ?_⟩
  · rintro (⟨v, i⟩ | w)
    · revert v i; decide
    · exact w.elim
  · rintro (a | w) (b | w')
    · by_cases h : a = b
      · rw [h]; exact .refl _
      · rw [Bool.eq_not_of_ne (Ne.symm h)]; exact hedge a 0 _ trivial trivial
    all_goals exact Empty.elim ‹_›
  · have hF : Nat.card (Quot (MapMeet σ 1)) = 3 := by
      rw [show 3 = Nat.card (Fin 3) from (Nat.card_fin 3).symm]
      refine Nat.card_eq_of_bijective (Quot.lift thetaMapSide ?_) ⟨?_, fun j => ?_⟩
      · rintro s t (⟨v, i, rfl, rfl⟩ | ⟨w, -⟩ | ⟨w, -⟩)
        · revert v i; decide
        all_goals exact w.elim
      · have hc : ∀ s, Quot.mk (MapMeet σ 1) s =
            Quot.mk _ (.inl (.inl (false, thetaMapSide s))) := by
          rintro ((⟨_ | _, i⟩ | w) | w)
          · rfl
          · fin_cases i
            · exact (Quot.sound (r := MapMeet σ 1) (.inl ⟨false, 0, rfl, rfl⟩)).trans rfl
            · exact (Quot.sound (r := MapMeet σ 1) (.inl ⟨false, 2, by decide, rfl⟩)).trans rfl
            · exact (Quot.sound (r := MapMeet σ 1) (.inl ⟨false, 1, by decide, rfl⟩)).trans rfl
          all_goals exact w.elim
        exact fun p q => Quot.induction_on₂ p q fun s t h =>
          (hc s).trans ((congrArg (fun j => Quot.mk (MapMeet σ 1) (.inl (.inl (false, j)))) h).trans
            (hc t).symm)
      · exact ⟨Quot.mk _ (.inl (.inl (false, j))), rfl⟩
    simp [hF]
  · rintro (⟨v, i⟩ | w)
    · refine hedge v (i + 1) _ ?_ ?_ <;> (revert v i; decide)
    · exact w.elim

end Planar

section Exactness

universe u v

/-- A map without directions is drawn by a lattice: some lattice has the vertices, the edges and
the boundary of the map, a half-edge at every leg, and the same division of the sides into
plaquettes. -/
def DrawnByLattice {V : Type u} {W : Type v} (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W)
    (next : Equiv.Perm W) : Prop :=
  ∃ (E : Type (max u v)) (L : BoundaryLattice V W E) (φ : Side W E ≃ MapSide V W),
    L.next = next ∧ (∀ w, φ (.inr w) = .inr w) ∧
    (∀ e, ∃ x, φ (.inl (e, true)) = .inl x ∧ φ (.inl (e, false)) = .inl (σ x)) ∧
    (∀ v, ∃ π : Equiv.Perm (Fin 3), ∀ k,
      φ (.inl (L.leg v k, if k = 0 then !L.split v else L.split v)) = .inl (.inl (v, π k))) ∧
    (∀ w, φ (.inl (L.boundaryLeg w, L.boundarySplit w)) = .inl (.inr w)) ∧
    ∀ s t, L.plaquetteAt s = L.plaquetteAt t ↔
      Relation.EqvGen (MapMeet σ next) (φ s) (φ t)

variable {V : Type u} {W : Type v} [Finite V] [Finite W] (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W)

/-- A map is drawn by a lattice exactly when no face is on both sides of a bulk edge. -/
theorem drawnByLattice_iff (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W) :
    DrawnByLattice σ next ↔
      ∀ x, ¬ Relation.EqvGen (MapMeet σ next) (.inl x) (.inl (σ x)) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨E, L, φ, -, hw, he, -, -, hp⟩ x hx
    match hs : φ.symm (.inl x) with
    | .inr w =>
      have := (φ.symm_apply_eq.1 hs).trans (hw w)
      simp at this
    | .inl (e, b) =>
      obtain ⟨y, h₁, h₂⟩ := he e
      have h := φ.symm_apply_eq.1 hs
      apply L.left_ne_right e
      refine Quot.eqvGen_exact ((hp _ _).2 ?_)
      cases b
      · rw [h₁, h₂]
        obtain rfl : x = σ y := Sum.inl.inj (h.trans h₂)
        rw [hσ] at hx
        exact .symm _ _ hx
      · rw [h₁, h₂]
        obtain rfl : x = y := Sum.inl.inj (h.trans h₁)
        exact hx
  · obtain ⟨E, L, φ, hn, he, hw, hv, hb, hp⟩ := exists_lattice_of_map σ hσ hσ' next h
    exact ⟨E, L, φ, hn, hw, he, hv, hb, hp⟩

/-- **Regular.** A map is drawn by a lattice exactly when every plaquette turns at most one corner
at every vertex. -/
theorem drawnByLattice_iff_turns_once (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W) :
    DrawnByLattice σ next ↔
      (∀ v, Function.Injective fun i : Fin 3 => Quot.mk (MapMeet σ next) (.inl (.inl (v, i)))) ∧
        ∀ w, Quot.mk (MapMeet σ next) (.inr (next.symm w)) ≠ Quot.mk _ (.inr w) :=
  (drawnByLattice_iff σ hσ hσ' next).trans (regular_iff_turns_once σ next)

/-- **Only bridges are left out.** A connected map in a sphere with holes is drawn by a lattice
exactly when none of its bulk edges is a bridge. -/
theorem drawnByLattice_iff_bridgeless (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W)
    (hconn : ∀ a b, Relation.EqvGen (MapAdj σ next fun _ => True) a b)
    (hplanar : 2 * (Nat.card V + Nat.card (Quot (MapMeet σ next)) +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid next))) =
      3 * Nat.card V + Nat.card W + 4) :
    DrawnByLattice σ next ↔
      ∀ x, Relation.EqvGen (MapAdj σ next fun y => y ≠ x) (vertexOf x) (vertexOf (σ x)) :=
  (drawnByLattice_iff σ hσ hσ' next).trans (forall_congr' fun x =>
    (not_congr (sameFace_iff_bridge σ hσ hσ' next hconn hplanar x)).trans not_not)

/-- **Any directions.** For a map with arbitrary directions of its edges, sources and sinks
allowed, `out` marking the half-edges that leave their vertices, and with no face on both sides of
an edge, some set `reversed` of edges can be reversed so that a lattice draws the map with the
new directions. -/
theorem exists_lattice_of_directions {V : Type u} {W : Type v} [Finite V] [Finite W]
    (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W) (out : V × Fin 3 ⊕ W → Bool) (hout : ∀ x, out (σ x) = !out x)
    (h : ∀ x, ¬ Relation.EqvGen (MapMeet σ next) (.inl x) (.inl (σ x))) :
    ∃ (E : Type (max u v)) (L : BoundaryLattice V W E) (reversed : V × Fin 3 ⊕ W → Bool),
      L.next = next ∧ (∀ x, reversed (σ x) = reversed x) ∧
      (∀ v, ∃ π : Equiv.Perm (Fin 3), ∀ k, leavesOf L.split L.boundarySplit (.inl (v, k)) =
        (out (.inl (v, π k)) != reversed (.inl (v, π k)))) ∧
      (∀ w, L.boundarySplit w = (out (.inr w) != reversed (.inr w))) ∧
      Nat.card L.Plaquette = Nat.card (Quot (MapMeet σ next)) := by
  classical
  obtain ⟨E, L, φ, hn, he, hw, hv, hb, hp⟩ := exists_lattice_of_map σ hσ hσ' next h
  let dir : V × Fin 3 ⊕ W → Bool := fun y =>
    Sum.elim (fun p => p.2) (fun _ => false) (φ.symm (.inl y))
  have hdir : ∀ e b y, φ (.inl (e, b)) = .inl y → dir y = b := fun e b y hy => by
    simp [dir, φ.symm_apply_eq.2 hy.symm]
  have hdir' : ∀ y, dir (σ y) = !dir y := fun y => by
    match hs : φ.symm (.inl y) with
    | .inr w =>
      have := (φ.symm_apply_eq.1 hs).trans (hw w)
      simp at this
    | .inl (e, b) =>
      obtain ⟨x, h₁, h₂⟩ := he e
      have hy := (φ.symm_apply_eq.1 hs).symm
      rw [hdir e b y hy]
      cases b
      · obtain rfl : σ x = y := Sum.inl.inj (h₂.symm.trans hy)
        rw [hσ x, hdir e true x h₁]; rfl
      · obtain rfl : x = y := Sum.inl.inj (h₁.symm.trans hy)
        rw [hdir e false (σ x) h₂]; rfl
  refine ⟨E, L, fun y => out y != dir y, hn, fun x => ?_, fun v => ?_, fun w => ?_,
    Nat.card_congr (Equiv.ofBijective
      (Quot.lift (fun s => Quot.mk _ (φ s)) fun s t hst =>
        Quot.eqvGen_sound ((hp s t).1 (Quot.sound hst))) ⟨fun p p' => ?_, fun p => ?_⟩)⟩
  · cases h₁ : out x <;> cases h₂ : dir x <;> simp [hout, hdir', h₁, h₂]
  · obtain ⟨π, hπ⟩ := hv v
    refine ⟨π, fun k => ?_⟩
    have := hdir _ _ _ (hπ k)
    cases h₁ : out (.inl (v, π k)) <;> simp [leavesOf, h₁, this]
  · have := hdir _ _ _ (hb w)
    cases h₁ : out (.inr w) <;> simp [h₁, this]
  · refine Quot.induction_on₂ p p' fun s t hst => ?_
    exact (hp s t).2 (Quot.eqvGen_exact hst)
  · exact Quot.inductionOn p fun s => ⟨L.plaquetteAt (φ.symm s), by simp [plaquetteAt]⟩

/-- Example: the theta graph without directions meets the hypotheses of
`drawnByLattice_iff_bridgeless` and is drawn by a lattice. -/
theorem drawnByLattice_theta :
    DrawnByLattice (V := Bool) (W := Empty) (Sum.map (Prod.map not ![0, 2, 1]) id) 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := bridgeless_theta
  exact (drawnByLattice_iff_bridgeless _ h₁ h₂ 1 h₃ h₄).2 h₅

end Exactness

section Finiteness

/-- A lattice has finitely many vertices, edges and plaquettes. -/
theorem finite_cells (L : BoundaryLattice V W E) :
    Finite V ∧ Finite W ∧ Finite E ∧ Finite L.Plaquette :=
  ⟨L.finite_vertex, L.finite_boundaryVertex, L.finite_edge, inferInstance⟩

/-- Non-example: infinitely many discs, each cut by one edge, are no lattice. -/
theorem isEmpty_lattice_of_infinite [Infinite E] : IsEmpty (BoundaryLattice V W E) :=
  ⟨fun L => not_finite_iff_infinite.2 ‹_› L.finite_edge⟩

end Finiteness

section Disc

/-- The side of the disc cut by one edge. -/
def discSide : Side (Fin 2) Unit → Bool
  | .inl (_, b) => b
  | .inr w => w == 1

/-- A disc cut by one edge from the boundary vertex `0` to the boundary vertex `1`. -/
def disc : BoundaryLattice Empty (Fin 2) Unit where
  split := Empty.elim
  leg := Empty.elim
  boundarySplit := ![true, false]
  boundaryLeg _ := ()
  next := Equiv.swap 0 1
  existsUnique_end := by unfold ExistsUnique; decide
  left_ne_right _ h := by
    simpa [discSide] using eq_of_eqvGen discSide (by decide) h

/-- The two plaquettes of the disc. -/
def discEquiv : disc.Plaquette ≃ Bool where
  toFun := Quot.lift discSide fun s t ⟨c, hc⟩ => by
    have h : ∀ c, discSide (disc.cornerSides c).1 = discSide (disc.cornerSides c).2 := by decide
    simpa [show disc.cornerSides c = (s, t) from hc] using h c
  invFun b := disc.plaquetteAt (.inl ((), b))
  left_inv := Quot.ind fun s => by
    match s with
    | .inl ((), b) => rfl
    | .inr 0 => exact Quot.sound ⟨.inr (0, false), by decide⟩
    | .inr 1 => exact Quot.sound ⟨.inr (1, true), by decide⟩
  right_inv _ := rfl

/-- The cut disc has two plaquettes. -/
theorem card_disc : Nat.card disc.Plaquette = 2 := by
  rw [Nat.card_congr discEquiv]; simp

/-- The plaquette on the left of the cut is next to the boundary edge from `1` to `0`. -/
theorem disc_left : disc.plaquetteAt (.inl ((), true)) = disc.plaquetteAt (.inr 1) :=
  (discEquiv.injective rfl)

end Disc

section Tripod

/-- The plaquette of a side of the tripod. -/
def tripodSide : Side (Fin 3) (Fin 3) → Fin 3
  | .inl (e, b) => if b then ![2, 2, 1] e else ![0, 1, 0] e
  | .inr w => w

/-- A disc with one bulk vertex: the edge from the boundary vertex `0` splits into one to `2` on
the left and one to `1` on the right. -/
def tripod : BoundaryLattice Unit (Fin 3) (Fin 3) where
  split _ := true
  leg _ := id
  boundarySplit := ![true, false, false]
  boundaryLeg := ![0, 2, 1]
  next := finRotate 3
  existsUnique_end := by unfold ExistsUnique; decide
  left_ne_right e h := by
    have := eq_of_eqvGen tripodSide (by decide) h
    clear h; revert e; decide

/-- Example: the tripod with the boundary run with the bulk on its left is a lattice. -/
theorem exists_tripod :
    ∃ L : BoundaryLattice Unit (Fin 3) (Fin 3), L.split = (fun _ => true) ∧
      L.leg = (fun _ => id) ∧ L.boundarySplit = ![true, false, false] ∧
      L.boundaryLeg = ![0, 2, 1] ∧ L.next = finRotate 3 :=
  ⟨tripod, rfl, rfl, rfl, rfl, rfl⟩

/-- The three plaquettes of the tripod. -/
def tripodEquiv : tripod.Plaquette ≃ Fin 3 where
  toFun := Quot.lift tripodSide fun s t ⟨c, hc⟩ => by
    have h : ∀ c, tripodSide (tripod.cornerSides c).1 = tripodSide (tripod.cornerSides c).2 := by
      decide
    simpa [show tripod.cornerSides c = (s, t) from hc] using h c
  invFun w := tripod.plaquetteAt (.inr w)
  left_inv := Quot.ind fun s => by
    match s with
    | .inr w => rfl
    | .inl (0, false) => exact (Quot.sound ⟨.inr (0, false), by decide⟩).symm
    | .inl (0, true) => exact (Quot.sound ⟨.inr (0, true), by decide⟩).symm
    | .inl (1, false) => exact (Quot.sound ⟨.inr (2, false), by decide⟩).symm
    | .inl (1, true) => exact (Quot.sound ⟨.inr (2, true), by decide⟩).symm
    | .inl (2, false) => exact (Quot.sound ⟨.inr (1, false), by decide⟩).symm
    | .inl (2, true) => exact (Quot.sound ⟨.inr (1, true), by decide⟩).symm
  right_inv _ := rfl

/-- The tripod has three plaquettes, one at every boundary edge. -/
theorem card_tripod : Nat.card tripod.Plaquette = 3 := by
  rw [Nat.card_congr tripodEquiv]; simp

/-- The tripod is a cell structure of the disc: its vertices less its bulk and boundary edges
plus its plaquettes make one. -/
theorem euler_tripod : ((1 : ℤ) + 3) - (3 + 3) + Nat.card tripod.Plaquette = 1 := by
  rw [card_tripod]; rfl

/-- A plaquette of the tripod is away from the edge that it does not touch. -/
theorem tripod_edgePos : tripod.edgePos (tripod.plaquetteAt (.inr 1)) 0 = .away := by
  have h : ∀ s, tripodSide s ≠ 1 → tripod.plaquetteAt s ≠ tripod.plaquetteAt (.inr 1) :=
    fun s hs h => hs (congrArg tripodEquiv h)
  simp [edgePos, h, tripodSide]

/-- A plaquette of the tripod is away from the other boundary edges. -/
theorem tripod_boundaryEdgePos :
    tripod.boundaryEdgePos (tripod.plaquetteAt (.inr 1)) 0 = .away := by
  have h : tripod.plaquetteAt (.inr 0) ≠ tripod.plaquetteAt (.inr 1) :=
    fun h => absurd (congrArg tripodEquiv h) (by decide)
  simp [boundaryEdgePos, h]

/-- Non-example: with the boundary run backwards the tripod is no lattice with the bulk on the
left. -/
theorem not_exists_reversed_boundary :
    ¬ ∃ L : BoundaryLattice Unit (Fin 3) (Fin 3), L.leg = (fun _ => id) ∧
      L.boundarySplit = ![true, false, false] ∧ L.boundaryLeg = ![0, 2, 1] ∧
      L.next = (finRotate 3).symm := by
  rintro ⟨L, hleg, hs, hl, hn⟩
  apply L.left_ne_right 0
  have H : ∀ c s t, cornerSidesOf (fun _ : Unit => id) ![true, false, false] ![0, 2, 1]
      (finRotate 3).symm c = (s, t) →
      Relation.EqvGen (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next) s t :=
    fun c s t h => .rel _ _ ⟨c, by rw [hleg, hs, hl, hn]; exact h⟩
  refine .trans _ (.inr 1) _ (H (.inr (0, true)) _ _ (by decide)) ?_
  refine .trans _ (.inl (2, true)) _ (.symm _ _ (H (.inr (1, true)) _ _ (by decide))) ?_
  refine .trans _ (.inl (1, false)) _ (.symm _ _ (H (.inl ((), 0)) _ _ (by decide))) ?_
  refine .trans _ (.inr 0) _ (H (.inr (2, false)) _ _ (by decide)) ?_
  exact .symm _ _ (H (.inr (0, false)) _ _ (by decide))

end Tripod

section Theta

/-- The plaquette of a side of the theta graph. -/
def thetaSide : Side Empty (Fin 3) → Fin 3
  | .inl (e, b) => if b then ![2, 2, 1] e else ![0, 1, 0] e
  | .inr w => w.elim

/-- The theta graph in the sphere: two edges from a vertex that splits to one that merges and one
edge back. -/
def theta : BoundaryLattice Bool Empty (Fin 3) where
  split := id
  leg _ := id
  boundarySplit := Empty.elim
  boundaryLeg := Empty.elim
  next := 1
  existsUnique_end := by unfold ExistsUnique; decide
  left_ne_right e h := by
    have := eq_of_eqvGen thetaSide (by decide) h
    clear h; revert e; decide

/-- The three plaquettes of the theta graph. -/
def thetaEquiv : theta.Plaquette ≃ Fin 3 where
  toFun := Quot.lift thetaSide fun s t ⟨c, hc⟩ => by
    have h : ∀ c, thetaSide (theta.cornerSides c).1 = thetaSide (theta.cornerSides c).2 := by
      decide
    simpa [show theta.cornerSides c = (s, t) from hc] using h c
  invFun := ![theta.plaquetteAt (.inl (0, false)), theta.plaquetteAt (.inl (1, false)),
    theta.plaquetteAt (.inl (0, true))]
  left_inv := Quot.ind fun s => by
    match s with
    | .inl (0, false) => rfl
    | .inl (0, true) => rfl
    | .inl (1, false) => rfl
    | .inl (1, true) => exact Quot.sound ⟨.inl (true, 2), by decide⟩
    | .inl (2, false) => exact Quot.sound ⟨.inl (true, 1), by decide⟩
    | .inl (2, true) => exact Quot.sound ⟨.inl (true, 0), by decide⟩
  right_inv := Fin.forall_fin_succ.2 ⟨rfl, Fin.forall_fin_succ.2 ⟨rfl, fun i => by
    match i with | 0 => rfl⟩⟩

/-- The theta graph has three plaquettes, as the Euler characteristic of the sphere asks. -/
theorem card_theta : (2 : ℤ) - 3 + Nat.card theta.Plaquette = 2 := by
  rw [Nat.card_congr thetaEquiv]; simp

/-- Non-example: with the order of the edges at one vertex reversed a plaquette is on both sides
of an edge. -/
theorem not_exists_reversed_vertex :
    ¬ ∃ L : BoundaryLattice Bool Empty (Fin 3), L.leg true = id ∧ L.leg false = ![0, 2, 1] := by
  rintro ⟨L, ht, hf⟩
  apply L.left_ne_right 0
  have H : ∀ c : Bool × Fin 3, ∀ s t, cornerSidesOf
      (fun v => if v then id else ![0, 2, 1]) L.boundarySplit L.boundaryLeg L.next (.inl c) =
        (s, t) → Relation.EqvGen (SidesMeetOf L.leg L.boundarySplit L.boundaryLeg L.next) s t :=
    fun c s t h => .rel _ _ ⟨.inl c, by
      have e : L.leg = fun v => if v then id else ![0, 2, 1] :=
        funext fun v => by cases v <;> simp [ht, hf]
      rwa [e]⟩
  refine .trans _ (.inl (1, true)) _ (H (true, 2) _ _ rfl) ?_
  refine .trans _ (.inl (2, false)) _ (.symm _ _ (H (false, 0) _ _ rfl)) ?_
  exact .symm _ _ (H (true, 1) _ _ rfl)

end Theta

section Honeycomb

/-- The hexagon, or half hexagon at the boundary, on a side of the honeycomb annulus; `(i, j)` is
on the right of the vertical edge `(i, j)`. -/
def annulusSide (m k : ℕ) :
    Side (ZMod m × Bool) (ZMod m × Fin (k + 1) ⊕ (ZMod m × Fin k) × Bool) →
      ZMod m × Fin (k + 1)
  | .inl (.inl (i, j), b) => if b then (i - 1, j) else (i, j)
  | .inl (.inr ((i, j), true), b) => if b then (i, j.succ) else (i, j.castSucc)
  | .inl (.inr ((i, j), false), b) => if b then (i - 1, j.castSucc) else (i, j.succ)
  | .inr (i, true) => (i, 0)
  | .inr (i, false) => (i - 1, Fin.last k)

/-- The boundary of the honeycomb annulus: eastwards at the bottom, westwards at the top. -/
def annulusNext (m : ℕ) : Equiv.Perm (ZMod m × Bool) where
  toFun w := (if w.2 then w.1 + 1 else w.1 - 1, w.2)
  invFun w := (if w.2 then w.1 - 1 else w.1 + 1, w.2)
  left_inv := by rintro ⟨i, b⟩; cases b <;> simp
  right_inv := by rintro ⟨i, b⟩; cases b <;> simp

/-- The honeycomb in an annulus with `k` rows of vertices and `m` columns. The vertex
`((i, j), true)` takes the vertical edge `(i, j)` and gives the slanted edges `((i, j), false)` to
the left and `((i, j), true)` to the right; the vertex `((i, j), false)` takes
`((i - 1, j), true)` and `((i, j), false)` and gives the vertical edge `(i, j + 1)`. The bottom
boundary vertex `(i, true)` gives the vertical edge `(i, 0)`, the top one `(i, false)` takes the
vertical edge `(i, k)`. -/
def annulus (m k : ℕ) [NeZero m] (hm : 1 < m) :
    BoundaryLattice ((ZMod m × Fin k) × Bool) (ZMod m × Bool)
      (ZMod m × Fin (k + 1) ⊕ (ZMod m × Fin k) × Bool) where
  split v := v.2
  leg v := match v with
    | ((i, j), true) => ![.inl (i, j.castSucc), .inr ((i, j), false), .inr ((i, j), true)]
    | ((i, j), false) => ![.inl (i, j.succ), .inr ((i - 1, j), true), .inr ((i, j), false)]
  boundarySplit w := w.2
  boundaryLeg w := .inl (w.1, if w.2 then 0 else Fin.last k)
  next := annulusNext m
  existsUnique_end := by
    rintro (⟨i, j⟩ | ⟨⟨i, j⟩, b⟩) c
    · cases c
      · induction j using Fin.lastCases with
        | last =>
          refine ⟨.inr (i, false), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
            (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
        | cast j =>
          refine ⟨.inl (((i, j), true), 0), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
            (try fin_cases l) <;> simp [endEdgeOf, leavesOf, (Fin.castSucc_lt_last j).ne']
      · induction j using Fin.cases with
        | zero =>
          refine ⟨.inr (i, true), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
            (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
        | succ j =>
          refine ⟨.inl (((i, j), false), 0), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
            (try fin_cases l) <;> simp [endEdgeOf, leavesOf, (Fin.succ_ne_zero j).symm]
    · cases b <;> cases c
      · refine ⟨.inl (((i, j), false), 2), by simp [endEdgeOf, leavesOf], ?_⟩
        rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
          (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
      · refine ⟨.inl (((i, j), true), 1), by simp [endEdgeOf, leavesOf], ?_⟩
        rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
          (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
      · refine ⟨.inl (((i + 1, j), false), 1), by simp [endEdgeOf, leavesOf], ?_⟩
        rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
          (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
        intro h h'; simp [← h, h']
      · refine ⟨.inl (((i, j), true), 2), by simp [endEdgeOf, leavesOf], ?_⟩
        rintro (⟨⟨⟨i', j'⟩, _ | _⟩, l⟩ | ⟨i', _ | _⟩) <;>
          (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
  left_ne_right e h := by
    have : Fact (1 < m) := ⟨hm⟩
    have := eq_of_eqvGen (annulusSide m k) ?_ h
    · rcases e with ⟨i, j⟩ | ⟨⟨i, j⟩, _ | _⟩ <;>
        simp [annulusSide, Prod.ext_iff, (Fin.castSucc_lt_succ (i := j)).ne'] at this
    · rintro (⟨⟨⟨i, j⟩, _ | _⟩, l⟩ | ⟨⟨i, _ | _⟩, _ | _⟩) <;> (try fin_cases l) <;>
        simp [cornerSidesOf, annulusSide, annulusNext]

variable {m k : ℕ} [NeZero m] (hm : 1 < m)

/-- The hexagons and half hexagons are the plaquettes of the honeycomb annulus. -/
def annulusEquiv : (annulus m k hm).Plaquette ≃ ZMod m × Fin (k + 1) where
  toFun := Quot.lift (annulusSide m k) fun s t ⟨c, hc⟩ => by
    have h : ∀ c, annulusSide m k ((annulus m k hm).cornerSides c).1 =
        annulusSide m k ((annulus m k hm).cornerSides c).2 := by
      rintro (⟨⟨⟨i, j⟩, _ | _⟩, l⟩ | ⟨⟨i, _ | _⟩, _ | _⟩) <;> (try fin_cases l) <;>
        simp [cornerSides, cornerSidesOf, annulus, annulusSide, annulusNext]
    simpa [show (annulus m k hm).cornerSides c = (s, t) from hc] using h c
  invFun p := (annulus m k hm).plaquetteAt (.inl (.inl p, false))
  left_inv := Quot.ind fun s => by
    let L := annulus m k hm
    have a0 : ∀ i j, L.plaquetteAt (.inl (.inr ((i, j), false), false)) =
        L.plaquetteAt (.inl (.inr ((i, j), true), true)) :=
      fun i j => plaquetteAt_between_legs L ((i, j), true)
    have b0 : ∀ i j, L.plaquetteAt (.inl (.inr ((i - 1, j), true), false)) =
        L.plaquetteAt (.inl (.inr ((i, j), false), true)) :=
      fun i j => plaquetteAt_between_legs L ((i, j), false)
    have a1 : ∀ i (j : Fin k), L.plaquetteAt (.inl (.inl (i, j.castSucc), false)) =
        L.plaquetteAt (.inl (.inr ((i, j), true), false)) :=
      fun i j => plaquetteAt_right_leg L ((i, j), true)
    have b1 : ∀ i (j : Fin k), L.plaquetteAt (.inl (.inl (i, j.succ), false)) =
        L.plaquetteAt (.inl (.inr ((i, j), false), false)) :=
      fun i j => plaquetteAt_right_leg L ((i, j), false)
    have a2 : ∀ i (j : Fin k), L.plaquetteAt (.inl (.inl (i, j.castSucc), true)) =
        L.plaquetteAt (.inl (.inr ((i, j), false), true)) :=
      fun i j => plaquetteAt_left_leg L ((i, j), true)
    have bottom : ∀ i, L.plaquetteAt (.inl (.inl (i, 0), false)) = L.plaquetteAt (.inr (i, true)) :=
      fun i => Quot.sound ⟨.inr ((i, true), false), by simp [cornerSidesOf, L, annulus]⟩
    have topL : ∀ i, L.plaquetteAt (.inl (.inl (i, Fin.last k), true)) =
        L.plaquetteAt (.inr (i, false)) :=
      fun i => plaquetteAt_boundaryLeg_of_comes L (w := (i, false)) rfl
    have topR : ∀ i, L.plaquetteAt (.inl (.inl (i, Fin.last k), false)) =
        L.plaquetteAt (.inr (i + 1, false)) :=
      fun i => Quot.sound ⟨.inr ((i, false), false), by
        simp [cornerSidesOf, L, annulus, annulusNext]⟩
    match s with
    | .inl (.inl (i, j), false) => rfl
    | .inl (.inl (i, j), true) =>
      show L.plaquetteAt (.inl (.inl (i - 1, j), false)) = _
      induction j using Fin.lastCases with
      | last => rw [topR, sub_add_cancel]; exact (topL i).symm
      | cast j => exact (a1 _ j).trans ((b0 i j).trans (a2 i j).symm)
    | .inl (.inr ((i, j), true), false) => exact a1 i j
    | .inl (.inr ((i, j), true), true) => exact (b1 i j).trans (a0 i j)
    | .inl (.inr ((i, j), false), false) => exact b1 i j
    | .inl (.inr ((i, j), false), true) => exact (a1 _ j).trans (b0 i j)
    | .inr (i, true) => exact bottom i
    | .inr (i, false) =>
      show L.plaquetteAt (.inl (.inl (i - 1, Fin.last k), false)) = _
      rw [topR, sub_add_cancel]; rfl
  right_inv _ := rfl

/-- **Example: the honeycomb with a boundary.** For every number `k` of rows and every number
`m > 1` of columns the honeycomb in an annulus, with the bulk edges leaving the bottom circle and
coming into the top one, is a lattice with `m (k + 1)` plaquettes: the Euler characteristic of
`2mk + 2m` vertices, `3mk + m` bulk and `2m` boundary edges and these plaquettes is `0`, as for
the annulus. -/
theorem exists_honeycomb_annulus (m k : ℕ) (hm : 1 < m) :
    ∃ L : BoundaryLattice ((ZMod m × Fin k) × Bool) (ZMod m × Bool)
        (ZMod m × Fin (k + 1) ⊕ (ZMod m × Fin k) × Bool),
      (∀ i j, L.leg ((i, j), true) =
        ![.inl (i, j.castSucc), .inr ((i, j), false), .inr ((i, j), true)]) ∧
      (∀ i j, L.leg ((i, j), false) =
        ![.inl (i, j.succ), .inr ((i - 1, j), true), .inr ((i, j), false)]) ∧
      (∀ i, L.boundaryLeg (i, true) = .inl (i, 0) ∧ L.next (i, true) = (i + 1, true)) ∧
      (∀ i, L.boundaryLeg (i, false) = .inl (i, Fin.last k) ∧ L.next (i, false) = (i - 1, false)) ∧
      Nat.card L.Plaquette = m * (k + 1) ∧
      (Nat.card ((ZMod m × Fin k) × Bool) + Nat.card (ZMod m × Bool) : ℤ) -
        (Nat.card (ZMod m × Fin (k + 1) ⊕ (ZMod m × Fin k) × Bool) + Nat.card (ZMod m × Bool)) +
        Nat.card L.Plaquette = 0 := by
  have : NeZero m := ⟨by omega⟩
  have hp : Nat.card (annulus m k hm).Plaquette = m * (k + 1) := by
    simp [Nat.card_congr (annulusEquiv hm)]
  refine ⟨annulus m k hm, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl⟩, hp, ?_⟩
  rw [hp]
  simp

/-- In the honeycomb annulus the hexagon `(i, j + 1)` is next to its six edges, three with it on
the left and three with it on the right. -/
theorem honeycomb_hexagon (i : ZMod m) (j : Fin k) (hj : j.val + 1 < k) :
    let L := annulus m k hm
    let j' : Fin k := ⟨j + 1, hj⟩
    let p := L.plaquetteAt (.inl (.inr ((i, j), true), true))
    L.edgePos p (.inl (i + 1, j.succ)) = .left ∧ L.edgePos p (.inr ((i, j), true)) = .left ∧
      L.edgePos p (.inr ((i + 1, j'), false)) = .left ∧ L.edgePos p (.inl (i, j.succ)) = .right ∧
      L.edgePos p (.inr ((i, j'), true)) = .right ∧
      L.edgePos p (.inr ((i, j), false)) = .right := by
  intro L j' p
  have hc : (⟨j + 1, hj⟩ : Fin k).castSucc = j.succ := Fin.ext (by simp)
  have key : ∀ e b, annulusSide m k (.inl (e, b)) = (i, j.succ) →
      L.edgePos p e = if b then .left else .right := by
    intro e b h
    have : L.plaquetteAt (.inl (e, b)) = p :=
      (annulusEquiv hm).injective (h.trans rfl)
    have hne := fun h => L.left_ne_right e (Quot.eqvGen_exact h)
    cases b
    · have h' : L.plaquetteAt (.inl (e, true)) ≠ p := fun e' => hne (e'.trans this.symm)
      simp [edgePos, this, h']
    · simp [edgePos, this]
  exact ⟨key _ true (by simp [annulusSide]), key _ true (by simp [annulusSide]),
    key _ true (by simp [annulusSide, j', hc]), key _ false (by simp [annulusSide]),
    key _ false (by simp [annulusSide, j', hc]), key _ false (by simp [annulusSide])⟩

/-- The hexagon on a side of the honeycomb in a torus, named by the vertex at its bottom. -/
def torusSide (m n : ℕ) : Side Empty ((ZMod m × ZMod n) × Fin 3) → ZMod m × ZMod n
  | .inl ((x, e), b) =>
    if b then ![x - (1, 1), x - (1, 1), x] e else ![x - (0, 1), x, x - (0, 1)] e
  | .inr w => w.elim

/-- **Example: the honeycomb in a torus**, with `m, n > 1`: its vertices are `(x, true)` and
`(x, false)` for `x` in `ZMod m × ZMod n`, and its `mn` plaquettes make the Euler characteristic
`0`. -/
theorem exists_honeycomb_torus (m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    ∃ L : BoundaryLattice ((ZMod m × ZMod n) × Bool) Empty ((ZMod m × ZMod n) × Fin 3),
      (∀ x, L.leg (x, true) = ![(x, 0), (x, 1), (x, 2)]) ∧
      (∀ x, L.leg (x, false) = ![(x + (0, 1), 0), (x - (1, 0), 2), (x, 1)]) ∧
      Nat.card L.Plaquette = m * n ∧
      (Nat.card ((ZMod m × ZMod n) × Bool) : ℤ) - Nat.card ((ZMod m × ZMod n) × Fin 3) +
        Nat.card L.Plaquette = 0 := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  have : Fact (1 < n) := ⟨hn⟩
  let L : BoundaryLattice ((ZMod m × ZMod n) × Bool) Empty ((ZMod m × ZMod n) × Fin 3) :=
    { split := fun v => v.2
      leg := fun v => match v with
        | (x, true) => ![(x, 0), (x, 1), (x, 2)]
        | (x, false) => ![(x + (0, 1), 0), (x - (1, 0), 2), (x, 1)]
      boundarySplit := Empty.elim
      boundaryLeg := Empty.elim
      next := 1
      existsUnique_end := by
        rintro ⟨⟨a, b⟩, e⟩ c
        fin_cases e <;> cases c
        · refine ⟨.inl (((a, b), true), 0), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨x, _ | _⟩, l⟩ | w) <;> (try fin_cases l) <;> (try exact w.elim) <;>
            simp [endEdgeOf, leavesOf]
        · refine ⟨.inl (((a, b - 1), false), 0), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨x, _ | _⟩, l⟩ | w) <;> (try fin_cases l) <;> (try exact w.elim) <;>
            simp [endEdgeOf, leavesOf]
          intro h; rw [eq_sub_iff_add_eq.2 h]; simp
        · refine ⟨.inl (((a, b), false), 2), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨x, _ | _⟩, l⟩ | w) <;> (try fin_cases l) <;> (try exact w.elim) <;>
            simp [endEdgeOf, leavesOf]
        · refine ⟨.inl (((a, b), true), 1), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨x, _ | _⟩, l⟩ | w) <;> (try fin_cases l) <;> (try exact w.elim) <;>
            simp [endEdgeOf, leavesOf]
        · refine ⟨.inl (((a + 1, b), false), 1), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨x, _ | _⟩, l⟩ | w) <;> (try fin_cases l) <;> (try exact w.elim) <;>
            simp [endEdgeOf, leavesOf]
          intro h; rw [sub_eq_iff_eq_add.1 h]; simp
        · refine ⟨.inl (((a, b), true), 2), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨⟨x, _ | _⟩, l⟩ | w) <;> (try fin_cases l) <;> (try exact w.elim) <;>
            simp [endEdgeOf, leavesOf]
      left_ne_right := fun ⟨⟨a, b⟩, e⟩ h => by
        have := eq_of_eqvGen (torusSide m n) ?_ h
        · fin_cases e <;> simp [torusSide, Prod.ext_iff, eq_sub_iff_add_eq] at this
        · rintro (⟨⟨⟨a, b⟩, _ | _⟩, l⟩ | ⟨w, _⟩)
          · fin_cases l <;> simp [cornerSidesOf, torusSide]
          · fin_cases l <;> simp [cornerSidesOf, torusSide]
          · exact w.elim }
  have hE : ∀ c, torusSide m n (L.cornerSides c).1 = torusSide m n (L.cornerSides c).2 := by
    rintro (⟨⟨⟨a, b⟩, _ | _⟩, l⟩ | ⟨w, _⟩)
    · fin_cases l <;> simp [cornerSides, cornerSidesOf, torusSide, L]
    · fin_cases l <;> simp [cornerSides, cornerSidesOf, torusSide, L]
    · exact w.elim
  have hp : Nat.card L.Plaquette = m * n := by
    let e : L.Plaquette ≃ ZMod m × ZMod n :=
      { toFun := Quot.lift (torusSide m n) fun s t ⟨c, hc⟩ => by
          simpa [show L.cornerSides c = (s, t) from hc] using hE c
        invFun := fun x => L.plaquetteAt (.inl ((x, 2), true))
        left_inv := Quot.ind fun s => by
          have a0 : ∀ x, L.plaquetteAt (.inl ((x, 1), false)) =
              L.plaquetteAt (.inl ((x, 2), true)) := fun x => plaquetteAt_between_legs L (x, true)
          have a1 : ∀ x, L.plaquetteAt (.inl ((x, 0), false)) =
              L.plaquetteAt (.inl ((x, 2), false)) := fun x => plaquetteAt_right_leg L (x, true)
          have a2 : ∀ x, L.plaquetteAt (.inl ((x, 0), true)) =
              L.plaquetteAt (.inl ((x, 1), true)) := fun x => plaquetteAt_left_leg L (x, true)
          have b1 : ∀ x, L.plaquetteAt (.inl ((x + (0, 1), 0), false)) =
              L.plaquetteAt (.inl ((x, 1), false)) := fun x => plaquetteAt_right_leg L (x, false)
          have b2 : ∀ x, L.plaquetteAt (.inl ((x + (0, 1), 0), true)) =
              L.plaquetteAt (.inl ((x - (1, 0), 2), true)) :=
            fun x => plaquetteAt_left_leg L (x, false)
          have hR : ∀ x, L.plaquetteAt (.inl ((x - (0, 1), 2), true)) =
              L.plaquetteAt (.inl ((x, 0), false)) := fun x => by
            rw [← a0, ← b1, sub_add_cancel]
          have hL : ∀ x, L.plaquetteAt (.inl ((x - (1, 1), 2), true)) =
              L.plaquetteAt (.inl ((x, 0), true)) := fun x => by
            have := b2 (x - (0, 1))
            rw [sub_add_cancel] at this
            rw [this]
            congr 4
            ext <;> simp
          match s with
          | .inl ((x, 0), false) => exact hR x
          | .inl ((x, 0), true) => exact hL x
          | .inl ((x, 1), false) => exact (a0 x).symm
          | .inl ((x, 1), true) => exact (hL x).trans (a2 x)
          | .inl ((x, 2), false) => exact (hR x).trans (a1 x)
          | .inl ((x, 2), true) => rfl
        right_inv := fun x => rfl }
    simp [Nat.card_congr e]
  refine ⟨L, fun _ => rfl, fun _ => rfl, hp, ?_⟩
  rw [hp]
  simp
  ring

end Honeycomb

section Wheel

/-- The plaquette on a side of the wheel, `none` for the interior one: a ring edge `(i, false)`,
a spoke `(i, true)` or a boundary edge. -/
def wheelSide (n : ℕ) : Side (ZMod n) (ZMod n × Bool) → Option (ZMod n)
  | .inl ((i, false), b) => if b then none else some i
  | .inl ((i, true), b) => if b then some (i - 1) else some i
  | .inr i => some i

/-- **Example: a plaquette inside a disc.** For every `n > 1` the `n`-gon with a spoke from each
of its vertices to the circle around it is a lattice in the disc, with `n + 1` plaquettes, the
interior one to the left of all `n` ring edges, which run counterclockwise: the Euler
characteristic is `1`, as for the disc. -/
theorem exists_wheel (n : ℕ) (hn : 1 < n) :
    ∃ L : BoundaryLattice (ZMod n) (ZMod n) (ZMod n × Bool),
      (∀ i, L.leg i = ![(i, false), (i - 1, false), (i, true)]) ∧
      (∀ i, L.boundaryLeg i = (i, true) ∧ L.next i = i + 1) ∧
      Nat.card L.Plaquette = n + 1 ∧
      (∃ p, ∀ i, L.edgePos p (i, false) = .left ∧ L.edgePos p (i, true) = .away ∧
        L.boundaryEdgePos p i = .away) ∧
      (Nat.card (ZMod n) + Nat.card (ZMod n) : ℤ) -
        (Nat.card (ZMod n × Bool) + Nat.card (ZMod n)) + Nat.card L.Plaquette = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  let L : BoundaryLattice (ZMod n) (ZMod n) (ZMod n × Bool) :=
    { split := fun _ => false
      leg := fun i => ![(i, false), (i - 1, false), (i, true)]
      boundarySplit := fun _ => true
      boundaryLeg := fun i => (i, true)
      next := Equiv.addRight 1
      existsUnique_end := by
        rintro ⟨i, _ | _⟩ (_ | _)
        · refine ⟨.inl (i + 1, 1), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨j, l⟩ | j) <;> (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
          intro h; simp [← h]
        · refine ⟨.inl (i, 0), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨j, l⟩ | j) <;> (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
        · refine ⟨.inl (i, 2), by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨j, l⟩ | j) <;> (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
        · refine ⟨.inr i, by simp [endEdgeOf, leavesOf], ?_⟩
          rintro (⟨j, l⟩ | j) <;> (try fin_cases l) <;> simp [endEdgeOf, leavesOf]
      left_ne_right := fun ⟨i, t⟩ h => by
        have := eq_of_eqvGen (wheelSide n) ?_ h
        · cases t <;> simp [wheelSide] at this
        · rintro (⟨j, l⟩ | ⟨j, _ | _⟩) <;> (try fin_cases l) <;>
            simp [cornerSidesOf, wheelSide, sub_eq_add_neg] }
  have hC : ∀ c, wheelSide n (L.cornerSides c).1 = wheelSide n (L.cornerSides c).2 := by
    rintro (⟨j, l⟩ | ⟨j, _ | _⟩) <;> (try fin_cases l) <;>
      simp [cornerSides, cornerSidesOf, wheelSide, L, sub_eq_add_neg]
  let e : L.Plaquette ≃ Option (ZMod n) :=
    { toFun := Quot.lift (wheelSide n) fun s t ⟨c, hc⟩ => by
        simpa [show L.cornerSides c = (s, t) from hc] using hC c
      invFun := fun o => o.elim (L.plaquetteAt (.inl ((0, false), true)))
        fun i => L.plaquetteAt (.inr i)
      left_inv := Quot.ind fun s => by
        have hs : ∀ i, L.plaquetteAt (.inl ((i, true), false)) = L.plaquetteAt (.inr i) :=
          fun i => Quot.sound ⟨.inr (i, false), by simp [cornerSidesOf, L]⟩
        have hs' : ∀ i, L.plaquetteAt (.inl ((i, true), true)) = L.plaquetteAt (.inr (i - 1)) :=
          fun i => Quot.sound ⟨.inr (i, true), by simp [cornerSidesOf, L, sub_eq_add_neg]⟩
        have hin : ∀ k : ℕ, L.plaquetteAt (.inl ((0, false), true)) =
            L.plaquetteAt (.inl (((k : ZMod n), false), true)) := fun k => by
          induction k with
          | zero => simp
          | succ k ih =>
            refine ih.trans ?_
            have h := plaquetteAt_left_leg L ((k + 1 : ℕ) : ZMod n)
            simpa [L] using h.symm
        match s with
        | .inr i => rfl
        | .inl ((i, false), true) => simpa using! hin i.val
        | .inl ((i, false), false) =>
          exact (hs i).symm.trans (plaquetteAt_right_leg L i).symm
        | .inl ((i, true), false) => exact (hs i).symm
        | .inl ((i, true), true) => exact (hs' i).symm
      right_inv := fun o => by cases o <;> rfl }
  have hp : Nat.card L.Plaquette = n + 1 := by simp [Nat.card_congr e]
  refine ⟨L, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, hp,
    ⟨e.symm none, fun i => ?_⟩, ?_⟩
  · have key : ∀ s, L.plaquetteAt s = e.symm none ↔ wheelSide n s = none :=
      fun s => e.eq_symm_apply
    simp [edgePos, boundaryEdgePos, key, wheelSide]
  · rw [hp]
    simp
    ring

end Wheel

section SeparatingEdge

/-- The plaquette on a side of the disc with a region cut off by one edge; `3` is the one outside
the region. -/
def cutOffSide : Side (Fin 5) (Fin 4) → Fin 4
  | .inl (e, b) => if b then ![0, 0, 2, 0] e else ![1, 2, 1, 3] e
  | .inr w => ![0, 1, 2, 0, 3] w

/-- **Example: a region cut off by a single edge**, as at a boundary excitation. On a circle with
the boundary vertices `0, 1, 2, 3, 4` the edge `3` runs from `4` to `0` and cuts off a region with
one bulk vertex, joined to `1`, `2`, `3` by the edges `0`, `2`, `1`. The disc has four plaquettes
and Euler characteristic `1`; the plaquette outside the region is on the right of the separating
edge, away from every other bulk edge, and the one inside next to it is on its left. -/
theorem exists_separatingEdge :
    ∃ L : BoundaryLattice Unit (Fin 5) (Fin 4), L.leg () = ![0, 1, 2] ∧
      L.boundaryLeg = ![3, 0, 2, 1, 3] ∧ L.boundarySplit = ![false, true, false, false, true] ∧
      L.next = finRotate 5 ∧
      Nat.card L.Plaquette = 4 ∧ ((1 : ℤ) + 5) - (4 + 5) + Nat.card L.Plaquette = 1 ∧
      L.edgePos (L.plaquetteAt (.inr 4)) 3 = .right ∧
      L.edgePos (L.plaquetteAt (.inr 0)) 3 = .left ∧
      ∀ e, e ≠ 3 → L.edgePos (L.plaquetteAt (.inr 4)) e = .away := by
  let L : BoundaryLattice Unit (Fin 5) (Fin 4) :=
    { split := fun _ => true
      leg := fun _ => ![0, 1, 2]
      boundarySplit := ![false, true, false, false, true]
      boundaryLeg := ![3, 0, 2, 1, 3]
      next := finRotate 5
      existsUnique_end := by unfold ExistsUnique; decide
      left_ne_right := fun e h => by
        have := eq_of_eqvGen cutOffSide (by decide) h
        clear h; revert e; decide }
  have hC : ∀ c, cutOffSide (L.cornerSides c).1 = cutOffSide (L.cornerSides c).2 := by decide
  let e : L.Plaquette ≃ Fin 4 :=
    { toFun := Quot.lift cutOffSide fun s t ⟨c, hc⟩ => by
        simpa [show L.cornerSides c = (s, t) from hc] using hC c
      invFun := fun i => L.plaquetteAt (.inr (![0, 1, 2, 4] i))
      left_inv := Quot.ind fun s => by
        have c : ∀ x : Fin 5 × Bool, L.plaquetteAt (L.cornerSides (.inr x)).1 =
            L.plaquetteAt (L.cornerSides (.inr x)).2 := fun x => Quot.sound ⟨.inr x, rfl⟩
        have h0 : L.plaquetteAt (.inl (0, true)) = L.plaquetteAt (.inr 0) :=
          c (1, true)
        have h1 : L.plaquetteAt (.inl (1, true)) = L.plaquetteAt (.inr 3) :=
          c (3, true)
        have h30 : L.plaquetteAt (.inr 3) = L.plaquetteAt (.inr 0) :=
          h1.symm.trans ((plaquetteAt_left_leg L ()).symm.trans h0)
        match s with
        | .inr 0 => rfl
        | .inr 1 => rfl
        | .inr 2 => rfl
        | .inr 3 => exact h30.symm
        | .inr 4 => rfl
        | .inl (0, true) => exact h0.symm
        | .inl (1, true) => exact h30.symm.trans h1.symm
        | .inl (2, true) => exact (c (2, true)).symm
        | .inl (3, true) => exact (c (0, true)).symm
        | .inl (0, false) => exact (c (1, false)).symm
        | .inl (1, false) => exact (c (3, false)).symm
        | .inl (2, false) => exact (c (2, false)).symm
        | .inl (3, false) => exact (c (4, false)).symm
      right_inv := by intro i; fin_cases i <;> rfl }
  have hp : Nat.card L.Plaquette = 4 := by simp [Nat.card_congr e]
  have key : ∀ s t, L.plaquetteAt s = L.plaquetteAt t ↔ cutOffSide s = cutOffSide t :=
    fun s t => e.injective.eq_iff.symm
  refine ⟨L, rfl, rfl, rfl, rfl, hp, by rw [hp]; rfl, ?_, ?_, fun i hi => ?_⟩
  · simp [edgePos, key, cutOffSide]
  · simp [edgePos, key, cutOffSide]
  · fin_cases i <;> simp_all [edgePos, cutOffSide]

end SeparatingEdge

section SourceSink

/-- **A source and a sink.** The theta graph with its three edges all leaving one vertex and
coming into the other is a lattice after one edge is reversed: the ends are the same and
`reversed` marks the edge whose direction is changed. -/
theorem exists_theta_of_outward :
    ∃ (L : BoundaryLattice Bool Empty (Fin 3)) (reversed : Fin 3 → Bool),
      (∀ v i, L.leg v i = i) ∧ (∀ i, reversed i = true ↔ i = 0) ∧
      ∀ v i, leavesOf L.split L.boundarySplit (.inl (v, i)) = (v != reversed i) :=
  ⟨theta, fun i => i == 0, fun _ _ => rfl, by decide, by decide⟩

end SourceSink

/-- Non-example: a bulk edge with four ends, two of which it leaves, is in no lattice. -/
theorem not_exists_shared_edge :
    ¬ ∃ L : BoundaryLattice Empty (Fin 4) Unit,
      L.boundarySplit = ![true, true, false, false] := by
  rintro ⟨L, hs⟩
  have h := (L.existsUnique_end () true).unique (y₁ := Sum.inr 0) (y₂ := Sum.inr 1)
    ⟨Subsingleton.elim _ _, by simp [leavesOf, hs]⟩ ⟨Subsingleton.elim _ _, by simp [leavesOf, hs]⟩
  exact absurd h (by decide)

end StringNet.BoundaryLatticeSanity
