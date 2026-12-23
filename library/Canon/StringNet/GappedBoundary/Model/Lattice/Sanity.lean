import Canon.Lemmas.Combinatorics.InvolutionColouring
import Canon.StringNet.GappedBoundary.Lattice.Sanity
import Canon.StringNet.GappedBoundary.Model.Lattice

/-!
# Tests for trivalent lattices in surfaces

* Every map: every finite trivalent map, given without directions by its half-edges, their pairing
  into edges, their cyclic order at the vertices and the boundary successor, is a lattice for some
  directions, with the same plaquettes. In a sphere with holes a plaquette is on both sides of an
  edge exactly when the edge is a bridge.
* Regular lattices: those of `StringNet.BoundaryLattice` are the lattices in which no plaquette is
  on both sides of an edge, with the same plaquettes at the same places.
* Examples with a plaquette on both sides of an edge: a loop joined to the boundary circle of a disc
  by a single edge; an annulus cut by one edge; the honeycomb in a torus, of every size, down to a
  single hexagon.
* Non-examples: a bulk edge that leaves two vertices; infinitely many edges.
* Orientation: the tripod with the boundary run backwards and the theta graph with the order at one
  vertex reversed have one plaquette instead of three.
* Properties: at a vertex the plaquettes are those of the corners in the drawn order.
-/

namespace StringNet.SurfaceLatticeSanity

open BoundaryLattice (endEdgeOf leavesOf cornerSidesOf SidesMeetOf)
open BoundaryLatticeSanity (MapSide MapMeet MapAdj vertexOf)

variable {V W E : Type*}

section Properties

variable (L : SurfaceLattice V W E)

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

/-- An edge that leaves the boundary has the boundary edge that comes in on its left and the one
that goes out on its right. -/
theorem plaquetteAt_boundaryLeg_of_leaves {w : W} (h : L.boundarySplit w = true) :
    L.plaquetteAt (.inl (L.boundaryLeg w, true)) = L.plaquetteAt (.inr (L.next.symm w)) ∧
      L.plaquetteAt (.inl (L.boundaryLeg w, false)) = L.plaquetteAt (.inr w) :=
  ⟨Quot.sound ⟨.inr (w, true), by simp [cornerSidesOf, h]⟩,
    Quot.sound ⟨.inr (w, false), by simp [cornerSidesOf, h]⟩⟩

/-- An edge that comes into the boundary has the boundary edge that goes out on its left and the
one that comes in on its right. -/
theorem plaquetteAt_boundaryLeg_of_comes {w : W} (h : L.boundarySplit w = false) :
    L.plaquetteAt (.inl (L.boundaryLeg w, true)) = L.plaquetteAt (.inr w) ∧
      L.plaquetteAt (.inl (L.boundaryLeg w, false)) = L.plaquetteAt (.inr (L.next.symm w)) :=
  ⟨Quot.sound ⟨.inr (w, true), by simp [cornerSidesOf, h]⟩,
    Quot.sound ⟨.inr (w, false), by simp [cornerSidesOf, h]⟩⟩

/-- The position of a plaquette tells on which sides of the edge it is. -/
theorem edgePos_eq (p : L.Plaquette) (e : E) :
    (L.edgePos p e = .left ↔
      L.plaquetteAt (.inl (e, true)) = p ∧ L.plaquetteAt (.inl (e, false)) ≠ p) ∧
    (L.edgePos p e = .right ↔
      L.plaquetteAt (.inl (e, true)) ≠ p ∧ L.plaquetteAt (.inl (e, false)) = p) ∧
    (L.edgePos p e = .both ↔
      L.plaquetteAt (.inl (e, true)) = p ∧ L.plaquetteAt (.inl (e, false)) = p) := by
  simp [SurfaceLattice.edgePos]

/-- The plaquettes are counted by a function of the sides that is constant at corners and a side for
each of its values, on the plaquette of all the sides with this value. -/
theorem plaquettes_of_code {ι : Type*} (f : Side W E → ι) (g : ι → Side W E)
    (hf : ∀ c, f (L.cornerSides c).1 = f (L.cornerSides c).2) (hfg : ∀ i, f (g i) = i)
    (hg : ∀ s, L.plaquetteAt s = L.plaquetteAt (g (f s))) :
    Nat.card L.Plaquette = Nat.card ι ∧
      ∀ s t, L.plaquetteAt s = L.plaquetteAt t ↔ f s = f t := by
  let F : L.Plaquette → ι := Quot.lift f fun s t ⟨c, hc⟩ => by
    simpa [show L.cornerSides c = (s, t) from hc] using hf c
  have hF : ∀ s t, L.plaquetteAt s = L.plaquetteAt t ↔ f s = f t := fun s t =>
    ⟨fun h => congrArg F h, fun h => by rw [hg s, hg t, h]⟩
  exact ⟨Nat.card_eq_of_bijective F ⟨fun p q => Quot.induction_on₂ p q fun s t h => (hF s t).2 h,
    fun i => ⟨L.plaquetteAt (g i), hfg i⟩⟩, hF⟩

include L in
/-- Three ends at every bulk vertex and one at every boundary vertex make two at every edge. -/
theorem three_mul_card_vertex_add :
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

/-- A lattice has finitely many vertices, edges and plaquettes. -/
theorem finite_cells : Finite V ∧ Finite W ∧ Finite E ∧ Finite L.Plaquette :=
  ⟨L.finite_vertex, L.finite_boundaryVertex, L.finite_edge, inferInstance⟩

/-- Non-example: infinitely many discs, each cut by one edge, are no lattice. -/
theorem isEmpty_lattice_of_infinite [Infinite E] : IsEmpty (SurfaceLattice V W E) :=
  ⟨fun L => not_finite_iff_infinite.2 ‹_› L.finite_edge⟩

/-- Non-example: a bulk edge with four ends, two of which it leaves, is in no lattice. -/
theorem not_exists_shared_edge :
    ¬ ∃ L : SurfaceLattice Empty (Fin 4) Unit, L.boundarySplit = ![true, true, false, false] := by
  rintro ⟨L, hs⟩
  have h := (L.existsUnique_end () true).unique (y₁ := Sum.inr 0) (y₂ := Sum.inr 1)
    ⟨Subsingleton.elim _ _, by simp [leavesOf, hs]⟩ ⟨Subsingleton.elim _ _, by simp [leavesOf, hs]⟩
  exact absurd h (by decide)

end Properties

section Regular

/-- A regular lattice as a lattice. -/
def ofRegular (L : BoundaryLattice V W E) : SurfaceLattice V W E :=
  { L with }

/-- **Regular lattices.** The lattices of `StringNet.BoundaryLattice` are those in which no
plaquette is on both sides of an edge. -/
theorem exists_ofRegular_eq_iff (L : SurfaceLattice V W E) :
    (∃ L' : BoundaryLattice V W E, ofRegular L' = L) ↔ ∀ p e, L.edgePos p e ≠ .both := by
  refine ⟨?_, fun h => ⟨{ L with left_ne_right := fun e he => ?_ }, rfl⟩⟩
  · rintro ⟨L', rfl⟩ p e h
    obtain ⟨h₁, h₂⟩ := ((edgePos_eq (ofRegular L') p e).2.2.1 h :)
    exact L'.left_ne_right e (Quot.eqvGen_exact (h₁.trans h₂.symm))
  · exact h (L.plaquetteAt (.inl (e, true))) e
      ((edgePos_eq L _ e).2.2.2 ⟨rfl, (Quot.eqvGen_sound he).symm⟩)

open Classical in
/-- The plaquettes of a regular lattice and their positions are the same. -/
theorem ofRegular_edgePos (L : BoundaryLattice V W E) :
    (∀ s t, (ofRegular L).plaquetteAt s = (ofRegular L).plaquetteAt t ↔
      L.plaquetteAt s = L.plaquetteAt t) ∧
    (∀ s e, (ofRegular L).edgePos ((ofRegular L).plaquetteAt s) e =
      match L.edgePos (L.plaquetteAt s) e with
      | .left => .left
      | .right => .right
      | .away => .away) ∧
    ∀ s w, (ofRegular L).boundaryEdgePos ((ofRegular L).plaquetteAt s) w = true ↔
      L.boundaryEdgePos (L.plaquetteAt s) w = .left := by
  have hp : ∀ s t, (ofRegular L).plaquetteAt s = (ofRegular L).plaquetteAt t ↔
      L.plaquetteAt s = L.plaquetteAt t := fun _ _ => Iff.rfl
  refine ⟨hp, fun s e => ?_, fun s w => ?_⟩
  · have h : L.plaquetteAt (.inl (e, true)) ≠ L.plaquetteAt (.inl (e, false)) :=
      fun h => L.left_ne_right e (Quot.eqvGen_exact h)
    by_cases h₁ : L.plaquetteAt (.inl (e, true)) = L.plaquetteAt s
    · have h₂ : L.plaquetteAt (.inl (e, false)) ≠ L.plaquetteAt s := fun h₂ => h (h₁.trans h₂.symm)
      simp [SurfaceLattice.edgePos, BoundaryLattice.edgePos, hp, h₁, h₂]
    · by_cases h₂ : L.plaquetteAt (.inl (e, false)) = L.plaquetteAt s <;>
        simp [SurfaceLattice.edgePos, BoundaryLattice.edgePos, hp, h₁, h₂]
  · by_cases h : L.plaquetteAt (.inr w) = L.plaquetteAt s <;>
      simp [SurfaceLattice.boundaryEdgePos, BoundaryLattice.boundaryEdgePos, hp, h]

end Regular

section Directions

/-- **Every trivalent map is a lattice.** For every finite trivalent map without directions there
are directions, without source or sink at a bulk vertex, making it a lattice: the edges and their
ends, the boundary and the division of the sides into plaquettes are those of the map. Nothing is
asked of the faces: one may be on both sides of an edge. -/
theorem exists_lattice_of_map.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (hσ : Function.Involutive σ)
    (hσ' : ∀ x, σ x ≠ x) (next : Equiv.Perm W) :
    ∃ (E : Type (max u v)) (L : SurfaceLattice V W E) (φ : Side W E ≃ MapSide V W),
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
  let L : SurfaceLattice V W E :=
    { split := split, leg := leg, boundarySplit := bs, boundaryLeg := bleg, next := next
      existsUnique_end := fun e b => by
        refine ⟨ρ.symm (φ₀ (e, b)), ?_, fun y hy => ?_⟩
        · dsimp only
          rw [hend, hleave, ρ.apply_symm_apply]
          exact Prod.ext_iff.1 (φ₀.symm_apply_apply (e, b))
        · dsimp only at hy
          rw [hend, hleave] at hy
          rw [Equiv.eq_symm_apply, ← hy.1, ← hy.2, hφ₀] }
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

/-- **Planar maps.** Every connected trivalent map in a sphere with holes, one with
`V - E + F + H = 2` where `H` counts the holes and `2 E` the half-edges, is a lattice for some
directions, and a plaquette of it is on both sides of an edge exactly when the edge is a bridge. -/
theorem exists_lattice_of_planar.{u, v} {V : Type u} {W : Type v} [Finite V] [Finite W]
    (σ : V × Fin 3 ⊕ W → V × Fin 3 ⊕ W) (hσ : Function.Involutive σ) (hσ' : ∀ x, σ x ≠ x)
    (next : Equiv.Perm W)
    (hconn : ∀ a b, Relation.EqvGen (MapAdj σ next fun _ => True) a b)
    (hplanar : 2 * (Nat.card V + Nat.card (Quot (MapMeet σ next)) +
        Nat.card (Quotient (Equiv.Perm.SameCycle.setoid next))) =
      3 * Nat.card V + Nat.card W + 4) :
    ∃ (E : Type (max u v)) (L : SurfaceLattice V W E) (half : E → V × Fin 3 ⊕ W),
      L.next = next ∧ (∀ x, ∃ e, half e = x ∨ σ (half e) = x) ∧
      ∀ e, (∃ p, L.edgePos p e = .both) ↔
        ¬ Relation.EqvGen (MapAdj σ next fun y => y ≠ half e) (vertexOf (half e))
          (vertexOf (σ (half e))) := by
  obtain ⟨E, L, φ, hn, he, hw, -, -, hp⟩ := exists_lattice_of_map σ hσ hσ' next
  choose half h₁ h₂ using he
  refine ⟨E, L, half, hn, fun x => ?_, fun e => ?_⟩
  · match hs : φ.symm (.inl x) with
    | .inr w =>
      have := (φ.symm_apply_eq.1 hs).trans (hw w)
      simp at this
    | .inl (e, true) =>
      exact ⟨e, .inl (Sum.inl.inj ((h₁ e).symm.trans (φ.symm_apply_eq.1 hs).symm))⟩
    | .inl (e, false) =>
      exact ⟨e, .inr (Sum.inl.inj ((h₂ e).symm.trans (φ.symm_apply_eq.1 hs).symm))⟩
  · rw [← BoundaryLatticeSanity.sameFace_iff_bridge σ hσ hσ' next hconn hplanar, ← h₁, ← h₂, ← hp]
    exact ⟨fun ⟨p, h⟩ => ((edgePos_eq L p e).2.2.1 h).1.trans ((edgePos_eq L p e).2.2.1 h).2.symm,
      fun h => ⟨_, (edgePos_eq L _ e).2.2.2 ⟨rfl, h.symm⟩⟩⟩

end Directions

section Bridges

/-- The plaquette of a side of the disc with a loop: `true` inside the loop. -/
def loopSide : Side Unit Bool → Bool
  | .inl (e, b) => e && b
  | .inr _ => false

/-- **Example: a loop joined to the boundary by a single edge.** In a disc, a bulk vertex carries
the loop `true` and is joined to the only boundary vertex by the edge `false`. The disc has two
plaquettes and Euler characteristic `1`. The one around the loop is on both sides of the edge
`false`, on the right of the loop and next to the boundary. -/
theorem exists_loop_in_disc :
    ∃ L : SurfaceLattice Unit Unit Bool, L.leg () = ![true, true, false] ∧
      L.boundaryLeg () = false ∧ Nat.card L.Plaquette = 2 ∧
      ((1 : ℤ) + 1) - (2 + 1) + Nat.card L.Plaquette = 1 ∧
      L.edgePos (L.plaquetteAt (.inr ())) false = .both ∧
      L.edgePos (L.plaquetteAt (.inr ())) true = .right ∧
      L.edgePos (L.plaquetteAt (.inl (true, true))) false = .away := by
  let L : SurfaceLattice Unit Unit Bool :=
    { split := fun _ => true
      leg := fun _ => ![true, true, false]
      boundarySplit := fun _ => false
      boundaryLeg := fun _ => false
      next := 1
      existsUnique_end := by unfold ExistsUnique; decide }
  have h := plaquetteAt_boundaryLeg_of_comes L (w := ()) rfl
  obtain ⟨hp, key⟩ := plaquettes_of_code L loopSide
    (fun b => if b then .inl (true, true) else .inr ()) (by decide) (by decide) fun s => by
      match s with
      | .inr () => rfl
      | .inl (true, true) => rfl
      | .inl (false, true) => exact h.1
      | .inl (false, false) => exact h.2
      | .inl (true, false) => exact (plaquetteAt_right_leg L ()).trans h.2
  replace hp : Nat.card L.Plaquette = 2 := by simpa using hp
  refine ⟨L, rfl, rfl, hp, by rw [hp]; rfl, ?_, ?_, ?_⟩ <;>
    simp [SurfaceLattice.edgePos, key, loopSide]

open BoundaryLatticeSanity (torusSide) in
/-- **Example: the honeycomb in a torus**, of every size: its vertices are `(x, true)` and
`(x, false)` for `x` in `ZMod m × ZMod n`, and its `mn` plaquettes make the Euler characteristic
`0`. For `m = n = 1` a single hexagon is on both sides of each of the three edges. -/
theorem exists_honeycomb_torus (m n : ℕ) [NeZero m] [NeZero n] :
    ∃ L : SurfaceLattice ((ZMod m × ZMod n) × Bool) Empty ((ZMod m × ZMod n) × Fin 3),
      (∀ x, L.leg (x, true) = ![(x, 0), (x, 1), (x, 2)]) ∧
      (∀ x, L.leg (x, false) = ![(x + (0, 1), 0), (x - (1, 0), 2), (x, 1)]) ∧
      Nat.card L.Plaquette = m * n ∧
      (Nat.card ((ZMod m × ZMod n) × Bool) : ℤ) - Nat.card ((ZMod m × ZMod n) × Fin 3) +
        Nat.card L.Plaquette = 0 := by
  let L : SurfaceLattice ((ZMod m × ZMod n) × Bool) Empty ((ZMod m × ZMod n) × Fin 3) :=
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
            simp [endEdgeOf, leavesOf] }
  have hE : ∀ c, torusSide m n (L.cornerSides c).1 = torusSide m n (L.cornerSides c).2 := by
    rintro (⟨⟨⟨a, b⟩, _ | _⟩, l⟩ | ⟨w, _⟩)
    · fin_cases l <;> simp [SurfaceLattice.cornerSides, cornerSidesOf, torusSide, L]
    · fin_cases l <;> simp [SurfaceLattice.cornerSides, cornerSidesOf, torusSide, L]
    · exact w.elim
  have hp : Nat.card L.Plaquette = m * n := by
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
    refine (plaquettes_of_code L (torusSide m n) (fun x => .inl ((x, 2), true)) hE (fun _ => rfl)
      fun s => ?_).1.trans (by simp)
    match s with
    | .inl ((x, 0), false) => exact (hR x).symm
    | .inl ((x, 0), true) => exact (hL x).symm
    | .inl ((x, 1), false) => exact a0 x
    | .inl ((x, 1), true) => exact ((hL x).trans (a2 x)).symm
    | .inl ((x, 2), false) => exact ((hR x).trans (a1 x)).symm
    | .inl ((x, 2), true) => rfl
  refine ⟨L, fun _ => rfl, fun _ => rfl, hp, ?_⟩
  rw [hp]
  simp
  ring

/-- **Example: an annulus cut by one edge** from one boundary circle to the other, each with one
boundary vertex. It has one plaquette, which is on both sides of the edge, and Euler characteristic
`0`. -/
theorem exists_cut_annulus :
    ∃ L : SurfaceLattice Empty Bool Unit, L.boundarySplit = id ∧ L.next = 1 ∧
      Nat.card L.Plaquette = 1 ∧ ((0 : ℤ) + 2) - (1 + 2) + Nat.card L.Plaquette = 0 ∧
      ∀ p, L.edgePos p () = .both ∧ ∀ w, L.boundaryEdgePos p w = true := by
  let L : SurfaceLattice Empty Bool Unit :=
    { split := Empty.elim
      leg := Empty.elim
      boundarySplit := id
      boundaryLeg := fun _ => ()
      next := 1
      existsUnique_end := by unfold ExistsUnique; decide }
  have h₁ := plaquetteAt_boundaryLeg_of_leaves L (w := true) rfl
  have h₂ := plaquetteAt_boundaryLeg_of_comes L (w := false) rfl
  have h : ∀ s, L.plaquetteAt s = L.plaquetteAt (.inl ((), true)) := fun s => by
    match s with
    | .inl ((), true) => rfl
    | .inl ((), false) => exact h₁.2.trans h₁.1.symm
    | .inr true => exact h₁.1.symm
    | .inr false => exact h₂.1.symm
  have h' : ∀ s (p : L.Plaquette), L.plaquetteAt s = p := fun s =>
    Quot.ind fun t => (h s).trans (h t).symm
  have hp : Nat.card L.Plaquette = 1 :=
    Nat.card_eq_one_iff_exists.2 ⟨L.plaquetteAt (.inl ((), true)), fun p => (h' _ p).symm⟩
  exact ⟨L, rfl, rfl, hp, by rw [hp]; rfl,
    fun p => ⟨(edgePos_eq L p ()).2.2.2 ⟨h' _ p, h' _ p⟩, fun w => by
      simp [SurfaceLattice.boundaryEdgePos, h' _ p]⟩⟩

end Bridges

section Orientation

/-- A lattice whose sides are all on one plaquette has one plaquette. -/
theorem card_plaquette_eq_one (L : SurfaceLattice V W E) (s₀ : Side W E)
    (h : ∀ s, L.plaquetteAt s = L.plaquetteAt s₀) : Nat.card L.Plaquette = 1 :=
  Nat.card_eq_one_iff_exists.2 ⟨L.plaquetteAt s₀, Quot.ind h⟩

/-- **The order at a vertex.** Two vertices are joined by three edges. With the edges in the same
order at both, one vertex splitting and the other merging, the graph is in the sphere, with three
plaquettes; with the order at one vertex reversed it is in the torus, with a single one. -/
theorem card_plaquette_theta (L : SurfaceLattice Bool Empty (Fin 3)) (ht : L.leg true = id) :
    (L.leg false = id → Nat.card L.Plaquette = 3) ∧
      (L.leg false = ![0, 2, 1] → Nat.card L.Plaquette = 1) := by
  have h₁ := plaquetteAt_left_leg L true
  have h₂ := plaquetteAt_right_leg L true
  have h₃ := plaquetteAt_between_legs L true
  simp only [ht, id] at h₁ h₂ h₃
  refine ⟨fun hf => ?_, fun hf => card_plaquette_eq_one L (.inl (0, true)) fun s => ?_⟩
  · refine (plaquettes_of_code L BoundaryLatticeSanity.thetaSide
      ![.inl (0, false), .inl (1, false), .inl (0, true)] ?_ (by decide)
      fun s => ?_).1.trans (by simp)
    · rintro (⟨v, i⟩ | ⟨w, -⟩)
      · have hv : L.leg v = id := by cases v <;> assumption
        simp only [SurfaceLattice.cornerSides, cornerSidesOf, hv]
        revert i; decide
      · exact w.elim
    · match s with
      | .inl (0, false) => rfl
      | .inl (0, true) => rfl
      | .inl (1, false) => rfl
      | .inl (1, true) => exact h₁.symm
      | .inl (2, false) => exact h₂.symm
      | .inl (2, true) => exact h₃.symm
  · have k₁ := plaquetteAt_left_leg L false
    have k₂ := plaquetteAt_right_leg L false
    have k₃ := plaquetteAt_between_legs L false
    simp [hf] at k₁ k₂ k₃
    match s with
    | .inl (0, false) => exact h₂.trans (k₃.trans h₁.symm)
    | .inl (0, true) => rfl
    | .inl (1, false) => exact h₃.trans k₁.symm
    | .inl (1, true) => exact h₁.symm
    | .inl (2, false) => exact k₃.trans h₁.symm
    | .inl (2, true) => exact k₁.symm

/-- **The direction of the boundary.** Three boundary vertices are joined to a bulk vertex. With the
bulk on the left of the boundary the surface is a disc, with three plaquettes; with the boundary run
backwards it is a torus with a hole, with a single one. -/
theorem card_plaquette_tripod (L : SurfaceLattice Unit (Fin 3) (Fin 3)) (hleg : L.leg () = id)
    (hs : L.boundarySplit = ![true, false, false]) (hl : L.boundaryLeg = ![0, 2, 1]) :
    (L.next = finRotate 3 → Nat.card L.Plaquette = 3) ∧
      (L.next = (finRotate 3).symm → Nat.card L.Plaquette = 1) := by
  have h₀ := plaquetteAt_boundaryLeg_of_leaves L (w := 0) (by simp [hs])
  have h₁ := plaquetteAt_boundaryLeg_of_comes L (w := 1) (by simp [hs])
  have h₂ := plaquetteAt_boundaryLeg_of_comes L (w := 2) (by simp [hs])
  simp [hl] at h₀ h₁ h₂
  refine ⟨fun hn => ?_, fun hn => card_plaquette_eq_one L (.inr 0) fun s => ?_⟩
  · rw [hn, show (finRotate 3).symm 0 = 2 by decide] at h₀
    rw [hn, show (finRotate 3).symm 1 = 0 by decide] at h₁
    rw [hn, show (finRotate 3).symm 2 = 1 by decide] at h₂
    refine (plaquettes_of_code L BoundaryLatticeSanity.tripodSide .inr ?_ (by decide)
      fun s => ?_).1.trans (by simp)
    · rintro (⟨⟨⟩, i⟩ | w)
      · simp only [SurfaceLattice.cornerSides, cornerSidesOf, hleg]
        revert i; decide
      · simp only [SurfaceLattice.cornerSides, cornerSidesOf, hl, hs, hn]
        revert w; decide
    · match s with
      | .inr w => rfl
      | .inl (0, false) => exact h₀.2
      | .inl (0, true) => exact h₀.1
      | .inl (1, false) => exact h₂.2
      | .inl (1, true) => exact h₂.1
      | .inl (2, false) => exact h₁.2
      | .inl (2, true) => exact h₁.1
  · rw [hn, Equiv.symm_symm, show finRotate 3 0 = 1 by decide] at h₀
    rw [hn, Equiv.symm_symm, show finRotate 3 1 = 2 by decide] at h₁
    rw [hn, Equiv.symm_symm, show finRotate 3 2 = 0 by decide] at h₂
    have k₁ := plaquetteAt_left_leg L ()
    have k₂ := plaquetteAt_right_leg L ()
    have k₃ := plaquetteAt_between_legs L ()
    simp only [hleg, id] at k₁ k₂ k₃
    have e₁ : L.plaquetteAt (.inr 1) = L.plaquetteAt (.inr 2) := h₀.1.symm.trans (k₁.trans h₂.1)
    have e₂ : L.plaquetteAt (.inr 0) = L.plaquetteAt (.inr 2) := h₀.2.symm.trans (k₂.trans h₁.2)
    match s with
    | .inr 0 => rfl
    | .inr 1 => exact e₁.trans e₂.symm
    | .inr 2 => exact e₂.symm
    | .inl (0, false) => exact h₀.2
    | .inl (0, true) => exact h₀.1.trans (e₁.trans e₂.symm)
    | .inl (1, false) => exact h₂.2
    | .inl (1, true) => exact h₂.1.trans e₂.symm
    | .inl (2, false) => exact h₁.2.trans e₂.symm
    | .inl (2, true) => exact h₁.1.trans (e₁.trans e₂.symm)

end Orientation

end StringNet.SurfaceLatticeSanity
