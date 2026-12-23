/-
Tests for virtual links.
-/
import Canon.Virtual.VirtualLink
import Canon.GaussDiagram.Realizable.Sanity
import Canon.GaussDiagram.Reidemeister.Sanity
import Canon.Lemmas.GaussDiagram.MoveInvariants

/-!
# Tests for virtual links

A virtual link is the class of its Gauss diagrams.  The tests say that every Gauss diagram is a
diagram of exactly one virtual link, that two virtual links with a common diagram are equal, that
two Gauss diagrams belong to the same virtual link exactly if they are joined by renumberings and
moves, and that the virtual links correspond to the elements of the quotient of the Gauss
diagrams by this relation.  They compute with small diagrams: a kink, two crossed arrows of
opposite signs and a trefoil diagram with one crossing changed are diagrams of the unknot, while
the virtual trefoils, the unknot and the trefoil diagrams belong to different virtual knots and
the Hopf links differ from the unlink.  The two Hopf links differ, so the components are oriented,
and exchanging the two circles of a diagram changes nothing, so they are not numbered.  A quantity
that no step changes is a function on virtual links, such as the sum of the signs of the arrows
between different circles; the number of arrows is not.  The linking numbers from one component
to another are computed: the sum of the signs of the arrows from a circle to another circle does
not change along the moves and the renumberings of the arrows, and a renumbering of the circles
renumbers these sums, so that a virtual link with two components has two linking numbers, in an
order that a numbering of the components fixes; they are equal for a diagram from the plane and
different for the virtual Hopf link.  A virtual link is a class of Gauss diagrams with numbered
circles up to the moves, with the numbering forgotten: with two components there are two
numberings, which give one link with numbered components for the Hopf link and two for two circles
of which one passes twice over the other with crossings of the same sign.  Virtual knots and links
are more than knots and links: no Gauss diagram of the virtual trefoil or of the virtual Hopf link
comes from a plane diagram.  There is one virtual link without components.  Each of the three
moves is needed, and the moves are used in both directions: the kink is not joined to the diagram
without arrows by renumberings, second and third moves, nor by steps that only add arrows; two
circles of which one lies over the other are not joined to the unlink by renumberings, first and
third moves; and a diagram of the unlink with five arrows is not joined to the diagram without
arrows by renumberings, first and second moves.
-/

namespace GaussDiagramB

/-- On one circle, every arrow of a realizable Gauss diagram is even, by Gauss's parity condition,
so the odd writhe of a realizable Gauss diagram vanishes. -/
theorem IsRealizable.oddWrithe_eq_zero {G : GaussDiagramB 1} (h : G.IsRealizable) :
    G.oddWrithe = 0 := by
  unfold oddWrithe
  refine Finset.sum_eq_zero fun a _ => if_neg ?_
  rintro ⟨k, hk⟩
  exact absurd (h.odd_of_next_pow_eq a false (2 * k.val) hk) (by simp)

/-- Between the two circles of a realizable Gauss diagram the arrows of the two directions
balance, so the sum of the signs of the arrows between the circles is even. -/
theorem IsRealizable.even_mixedWrithe {G : GaussDiagramB 2} (h : G.IsRealizable) :
    Even G.mixedWrithe := by
  have hb := h.sum_sign_eq_sum_sign (i := 0) (j := 1) (by decide)
  have key : G.mixedWrithe =
      (∑ a : Fin G.arrows,
        if tail a ∈ G.circle 0 ∧ head a ∈ G.circle 1 then (G.sign a : ℤ) else 0) +
      ∑ a : Fin G.arrows,
        if tail a ∈ G.circle 1 ∧ head a ∈ G.circle 0 then (G.sign a : ℤ) else 0 := by
    unfold mixedWrithe
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨i, hi⟩ := G.exists_mem_circle (tail a)
    obtain ⟨j, hj⟩ := G.exists_mem_circle (head a)
    have h01 : ∀ {e : Fin G.arrows × Bool}, e ∈ G.circle 0 → e ∈ G.circle 1 → False :=
      fun h0 h1 => absurd (G.circle_unique _ h0 h1) (by decide)
    fin_cases i <;> fin_cases j
    · rw [if_pos ⟨0, hi, hj⟩, if_neg fun h => h01 hj h.2, if_neg fun h => h01 hi h.1]
      rfl
    · rw [if_neg, if_pos ⟨hi, hj⟩, if_neg fun h => h01 hi h.1, add_zero]
      rintro ⟨k, hk, hk'⟩
      exact absurd ((G.circle_unique _ hi hk).trans (G.circle_unique _ hk' hj)) (by decide)
    · rw [if_neg, if_neg fun h => h01 h.1 hi, if_pos ⟨hi, hj⟩, zero_add]
      rintro ⟨k, hk, hk'⟩
      exact absurd ((G.circle_unique _ hj hk').trans (G.circle_unique _ hk hi)) (by decide)
    · rw [if_pos ⟨1, hi, hj⟩, if_neg fun h => h01 h.1 hi, if_neg fun h => h01 h.2 hj]
      rfl
  rw [key, hb]
  exact ⟨_, rfl⟩

/-! ### The linking numbers from one circle to another -/

variable {n : ℕ}

/-- The sum of the signs of the arrows from the circle `i` to the circle `j`: for the Gauss
diagram of a link diagram, the sum of the signs of the crossings at which the component `i` passes
over the component `j`. -/
def directedLinking (D : GaussDiagramB n) (i j : Fin n) : ℤ :=
  ∑ a, if tail a ∈ D.circle i ∧ head a ∈ D.circle j then (D.sign a : ℤ) else 0

/-- A renumbering of the arrows alone: the circles keep their numbers. -/
def ArrowIso (D D' : GaussDiagramB n) : Prop :=
  ∃ σ : Fin D.arrows ≃ Fin D'.arrows,
    (∀ i, (D.circle i).map (Prod.map σ id) = D'.circle i) ∧ ∀ a, D.sign a = D'.sign (σ a)

/-- One step between Gauss diagrams that keeps the numbers of the circles: a renumbering of the
arrows, or one of the three moves. -/
def NumberedStep (D D' : GaussDiagramB n) : Prop :=
  D.ArrowIso D' ∨ VirtualEquiv.IsOmega1Move D D' ∨ VirtualEquiv.IsOmega2Move D D' ∨
    VirtualEquiv.IsOmega3Move D D'

/-- A bijection between the arrows that keeps the signs and carries the ends on the circle `i` to
the ends on the circle `ρ i` carries the sums of signs from circle to circle to each other. -/
theorem directedLinking_eq_of_equiv {D D' : GaussDiagramB n} (ρ : Equiv.Perm (Fin n))
    (σ : Fin D.arrows ≃ Fin D'.arrows) (hs : ∀ a, D'.sign (σ a) = D.sign a)
    (hm : ∀ (e : Fin D.arrows × Bool) (i : Fin n),
      (σ e.1, e.2) ∈ D'.circle (ρ i) ↔ e ∈ D.circle i) (i j : Fin n) :
    D'.directedLinking (ρ i) (ρ j) = D.directedLinking i j := by
  unfold directedLinking
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs a]
  exact if_congr (and_congr (hm (tail a) i) (hm (head a) j)) rfl rfl

/-- A renumbering of the circles and of the arrows renumbers the sums of signs from circle to
circle. -/
theorem Iso.exists_directedLinking_eq {D D' : GaussDiagramB n} (h : D.Iso D') :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i j, D'.directedLinking (ρ i) (ρ j) = D.directedLinking i j := by
  obtain ⟨ρ, σ, hs, hm⟩ := h.exists_mem_circle_iff
  exact ⟨ρ, directedLinking_eq_of_equiv ρ σ hs hm⟩

/-- A renumbering of the arrows alone is a renumbering. -/
theorem ArrowIso.iso {D D' : GaussDiagramB n} (h : D.ArrowIso D') : D.Iso D' := by
  obtain ⟨σ, h₁, h₂⟩ := h
  exact ⟨1, σ, h₁, h₂⟩

/-- A renumbering of the arrows alone keeps the sums of signs from circle to circle. -/
theorem ArrowIso.directedLinking_eq {D D' : GaussDiagramB n} (h : D.ArrowIso D') (i j : Fin n) :
    D'.directedLinking i j = D.directedLinking i j := by
  obtain ⟨σ, h₁, h₂⟩ := h
  refine directedLinking_eq_of_equiv 1 σ (fun a => (h₂ a).symm) (fun e k => ?_) i j
  rw [Equiv.Perm.one_apply, ← h₁ k, Cycle.mem_map]
  constructor
  · rintro ⟨e', he', h⟩
    have : e' = e := Prod.ext (σ.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)
    exact this ▸ he'
  · exact fun he => ⟨e, he, rfl⟩

/-- The first move keeps the sum of signs from a circle to another circle: the two ends of the
new arrow lie on one circle. -/
theorem VirtualEquiv.IsOmega1Move.directedLinking_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') {i j : Fin n} (hij : i ≠ j) :
    D'.directedLinking i j = D.directedLinking i j := by
  obtain ⟨a, ι, hι, hadj, hsub⟩ := h
  have h2 : Finset.univ.image ι = Finset.univ.erase a := by
    ext x
    simp [hι x]
  have ha : ¬ (tail a ∈ D'.circle i ∧ head a ∈ D'.circle j) := fun ⟨h1, h2⟩ =>
    hij (D'.circle_unique (head a) ((hadj.mem_circle_iff i).1 h1) h2)
  unfold directedLinking
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← h2,
    Finset.sum_image fun x _ y _ hxy => hsub.injective hxy, if_neg ha, zero_add]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hsub.2.2 b]
  exact if_congr (and_congr (hsub.mem_circle_iff (tail b) i).symm
    (hsub.mem_circle_iff (head b) j).symm) rfl rfl

/-- The second move keeps the sums of signs from circle to circle: the two new arrows run between
the same circles in the same direction and have opposite signs. -/
theorem VirtualEquiv.IsOmega2Move.directedLinking_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') (i j : Fin n) :
    D'.directedLinking i j = D.directedLinking i j := by
  obtain ⟨a, b, ι, hab, hι, hs, hT, hH, hsub⟩ := h
  have h2 : Finset.univ.image ι = (Finset.univ.erase a).erase b := by
    ext x
    simp [hι x, and_comm]
  have hiff : (tail a ∈ D'.circle i ∧ head a ∈ D'.circle j) ↔
      (tail b ∈ D'.circle i ∧ head b ∈ D'.circle j) :=
    and_congr (hT.mem_circle_iff i) (hH.mem_circle_iff j)
  have hsum : (if tail a ∈ D'.circle i ∧ head a ∈ D'.circle j then (D'.sign a : ℤ) else 0) +
      (if tail b ∈ D'.circle i ∧ head b ∈ D'.circle j then (D'.sign b : ℤ) else 0) = 0 := by
    by_cases hc : tail a ∈ D'.circle i ∧ head a ∈ D'.circle j
    · rw [if_pos hc, if_pos (hiff.1 hc), units_add_eq_zero hs]
    · rw [if_neg hc, if_neg fun h => hc (hiff.2 h), add_zero]
  unfold directedLinking
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (show b ∈ Finset.univ.erase a by simp [hab.symm]), ← h2,
    Finset.sum_image fun x _ y _ hxy => hsub.injective hxy, ← add_assoc, hsum, zero_add]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hsub.2.2 c]
  exact if_congr (and_congr (hsub.mem_circle_iff (tail c) i).symm
    (hsub.mem_circle_iff (head c) j).symm) rfl rfl

/-- The third move keeps the sums of signs from circle to circle: it keeps every arrow end on its
circle. -/
theorem VirtualEquiv.IsOmega3Move.directedLinking_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') (i j : Fin n) :
    D'.directedLinking i j = D.directedLinking i j := by
  obtain ⟨σ, hs, hm⟩ := h.exists_mem_circle_iff
  exact directedLinking_eq_of_equiv 1 σ hs hm i j

/-- A step that keeps the numbers of the circles keeps the sum of signs from a circle to another
circle. -/
theorem NumberedStep.directedLinking_eq {D D' : GaussDiagramB n} (h : D.NumberedStep D')
    {i j : Fin n} (hij : i ≠ j) : D'.directedLinking i j = D.directedLinking i j := by
  rcases h with h | h | h | h
  · exact h.directedLinking_eq i j
  · exact h.directedLinking_eq hij
  · exact h.directedLinking_eq i j
  · exact h.directedLinking_eq i j

/-- A step that keeps the numbers of the circles is a step. -/
theorem NumberedStep.step {D D' : GaussDiagramB n} (h : D.NumberedStep D') :
    VirtualEquiv.Step D D' := by
  rcases h with h | h | h | h
  · exact Or.inl h.iso
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- Along a chain of steps that keep the numbers of the circles, the sum of signs from a circle
to another circle does not change. -/
theorem directedLinking_eq_of_eqvGen_numberedStep {D D' : GaussDiagramB n}
    (h : Relation.EqvGen NumberedStep D D') {i j : Fin n} (hij : i ≠ j) :
    D.directedLinking i j = D'.directedLinking i j := by
  induction h with
  | rel D D' h => exact (h.directedLinking_eq hij).symm
  | refl D => rfl
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- A chain of steps that keep the numbers of the circles is a virtual equivalence. -/
theorem virtualEquiv_of_eqvGen_numberedStep {D D' : GaussDiagramB n}
    (h : Relation.EqvGen NumberedStep D D') : D.VirtualEquiv D' := by
  induction h with
  | rel D D' h => exact h.step.virtualEquiv
  | refl D => exact VirtualEquiv.refl D
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

/-- One step renumbers the sums of signs from a circle to another circle. -/
theorem VirtualEquiv.Step.exists_directedLinking_eq {D D' : GaussDiagramB n}
    (h : VirtualEquiv.Step D D') :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      D'.directedLinking (ρ i) (ρ j) = D.directedLinking i j := by
  rcases h with h | h | h | h
  · obtain ⟨ρ, hρ⟩ := h.exists_directedLinking_eq
    exact ⟨ρ, fun i j _ => hρ i j⟩
  · exact ⟨1, fun i j hij => h.directedLinking_eq hij⟩
  · exact ⟨1, fun i j _ => h.directedLinking_eq i j⟩
  · exact ⟨1, fun i j _ => h.directedLinking_eq i j⟩

/-- Virtually equivalent Gauss diagrams have the same sums of signs from a circle to another
circle, up to one renumbering of the circles. -/
theorem VirtualEquiv.exists_directedLinking_eq {D D' : GaussDiagramB n} (h : D.VirtualEquiv D') :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      D'.directedLinking (ρ i) (ρ j) = D.directedLinking i j := by
  induction h with
  | rel D D' h => exact h.exists_directedLinking_eq
  | refl D => exact ⟨1, fun i j _ => rfl⟩
  | symm D D' _ ih =>
    obtain ⟨ρ, hρ⟩ := ih
    refine ⟨ρ.symm, fun i j hij => ?_⟩
    have := hρ (ρ.symm i) (ρ.symm j) fun h => hij (ρ.symm.injective h)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm
  | trans D D' D'' _ _ ih ih' =>
    obtain ⟨ρ, hρ⟩ := ih
    obtain ⟨ρ', hρ'⟩ := ih'
    exact ⟨ρ.trans ρ', fun i j hij =>
      (hρ' (ρ i) (ρ j) fun h => hij (ρ.injective h)).trans (hρ i j hij)⟩


/-- Between two circles of a realizable Gauss diagram the two sums of signs agree: both are the
linking number of the two components. -/
theorem IsRealizable.directedLinking_comm {G : GaussDiagramB n} (h : G.IsRealizable) {i j : Fin n}
    (hij : i ≠ j) : G.directedLinking i j = G.directedLinking j i :=
  h.sum_sign_eq_sum_sign hij

/-- In the virtual Hopf link the first circle passes once over the second and the second never
over the first. -/
theorem directedLinking_oneBridge :
    ∀ s, (oneBridge s).directedLinking 0 1 = s ∧ (oneBridge s).directedLinking 1 0 = 0 := by
  decide

/-- In the Hopf link diagrams each circle passes once over the other. -/
theorem directedLinking_claspDiagram :
    ∀ s t, (claspDiagram s t).directedLinking 0 1 = s ∧
      (claspDiagram s t).directedLinking 1 0 = t := by
  decide

/-- Exchanging the two circles exchanges the two sums of signs. -/
theorem directedLinking_overlapDiagram :
    ∀ s t, (overlapDiagram s t).directedLinking 0 1 = s + t ∧
      (overlapDiagram s t).directedLinking 1 0 = 0 ∧
      (underlapDiagram s t).directedLinking 0 1 = 0 ∧
      (underlapDiagram s t).directedLinking 1 0 = s + t := by
  decide

/-! ### Numbered circles

The circles of a Gauss diagram are numbered, the components of a virtual link are not.  The
steps that keep the numbers of the circles are compatible with a renumbering of the circles of
both diagrams, and two Gauss diagrams give the same virtual link exactly if such steps join one
of them to the other with its circles renumbered. -/

instance (D D' : GaussDiagramB n) : Decidable (D.ArrowIso D') := by
  unfold ArrowIso; infer_instance

/-- The Gauss diagram `D` with its circles renumbered by the permutation `ρ`: the circle `i` of
`D` is the circle `ρ i` of the new diagram, with the same arrows and signs. -/
def renumber (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n)) : GaussDiagramB n where
  arrows := D.arrows
  circle i := D.circle (ρ.symm i)
  nodup i := D.nodup (ρ.symm i)
  mem_iff e := by
    obtain ⟨i, hi⟩ := D.mem_iff e
    exact ⟨ρ i, fun j => by rw [hi, Equiv.symm_apply_eq]⟩
  sign := D.sign

/-- Renumbering the circles by the identity changes nothing. -/
theorem renumber_one (D : GaussDiagramB n) : D.renumber 1 = D := by
  cases D; rfl

/-- Renumbering the circles twice is renumbering them by the composite. -/
theorem renumber_renumber (D : GaussDiagramB n) (ρ τ : Equiv.Perm (Fin n)) :
    (D.renumber ρ).renumber τ = D.renumber (τ * ρ) := by
  cases D; rfl

/-- The circle `ρ i` of the renumbered diagram is the circle `i` of the diagram. -/
theorem circle_renumber_apply (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n)) (i : Fin n) :
    (D.renumber ρ).circle (ρ i) = D.circle i := by
  change D.circle (ρ.symm (ρ i)) = D.circle i
  rw [Equiv.symm_apply_apply]

/-- A renumbering of the circles renumbers the sums of signs from circle to circle. -/
theorem directedLinking_renumber (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (D.renumber ρ).directedLinking (ρ i) (ρ j) = D.directedLinking i j := by
  unfold directedLinking
  rw [circle_renumber_apply, circle_renumber_apply]
  rfl

/-- The successor on equal cyclic words is the same. -/
theorem cycle_next_congr {α : Type*} [DecidableEq α] {s t : Cycle α} (h : s = t) (hs : s.Nodup)
    (ht : t.Nodup) (x : α) (hx : x ∈ s) (hx' : x ∈ t) : s.next hs x hx = t.next ht x hx' := by
  subst h; rfl

/-- Renumbering the circles does not change the successor of an end. -/
theorem next_renumber_apply (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n))
    (x : Fin D.arrows × Bool) : (D.renumber ρ).next x = D.next x := by
  obtain ⟨i, hi⟩ := D.exists_mem_circle x
  have he := D.circle_renumber_apply ρ i
  have hi' : x ∈ (D.renumber ρ).circle (ρ i) := he ▸ hi
  have h₁ := D.next_apply_of_mem hi
  have h₂ := (D.renumber ρ).next_apply_of_mem hi'
  rw [h₁]
  exact h₂.trans (cycle_next_congr he _ _ _ _ _)

/-- Renumbering the circles does not change which ends are neighbours. -/
theorem adjacent_renumber_iff (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n))
    (x y : Fin D.arrows × Bool) : (D.renumber ρ).Adjacent x y ↔ D.Adjacent x y := by
  change ((D.renumber ρ).next x = y ∨ (D.renumber ρ).next y = x) ↔ (D.next x = y ∨ D.next y = x)
  rw [next_renumber_apply, next_renumber_apply]
  exact Iff.rfl

/-- Renumbering the circles does not change the order of two neighbours. -/
theorem follows_renumber_iff (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n)) (o : ℤˣ)
    (x y : Fin D.arrows × Bool) : (D.renumber ρ).Follows o x y ↔ D.Follows o x y := by
  change ((o = 1 ∧ (D.renumber ρ).next x = y) ∨ (o = (-1) ∧ (D.renumber ρ).next y = x)) ↔
    ((o = 1 ∧ D.next x = y) ∨ (o = (-1) ∧ D.next y = x))
  rw [next_renumber_apply, next_renumber_apply]
  exact Iff.rfl

/-- A subdiagram stays a subdiagram when the circles of both diagrams are renumbered. -/
theorem IsSubdiagram.renumber {D D' : GaussDiagramB n} {ι : Fin D.arrows → Fin D'.arrows}
    (h : IsSubdiagram D D' ι) (ρ : Equiv.Perm (Fin n)) :
    IsSubdiagram (D.renumber ρ) (D'.renumber ρ) ι :=
  ⟨h.1, fun i => h.2.1 (ρ.symm i), h.2.2⟩

/-- A renumbering of the arrows stays one when the circles of both diagrams are renumbered. -/
theorem ArrowIso.renumber {D D' : GaussDiagramB n} (h : D.ArrowIso D') (ρ : Equiv.Perm (Fin n)) :
    (D.renumber ρ).ArrowIso (D'.renumber ρ) := by
  obtain ⟨σ, h₁, h₂⟩ := h
  exact ⟨σ, fun i => h₁ (ρ.symm i), h₂⟩

/-- A first move stays one when the circles of both diagrams are renumbered. -/
theorem VirtualEquiv.IsOmega1Move.renumber {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega1Move D D') (ρ : Equiv.Perm (Fin n)) :
    VirtualEquiv.IsOmega1Move (D.renumber ρ) (D'.renumber ρ) := by
  obtain ⟨a, ι, h₁, h₂, h₃⟩ := h
  exact ⟨a, ι, h₁, (adjacent_renumber_iff D' ρ _ _).2 h₂, h₃.renumber ρ⟩

/-- A second move stays one when the circles of both diagrams are renumbered. -/
theorem VirtualEquiv.IsOmega2Move.renumber {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega2Move D D') (ρ : Equiv.Perm (Fin n)) :
    VirtualEquiv.IsOmega2Move (D.renumber ρ) (D'.renumber ρ) := by
  obtain ⟨a, b, ι, hab, h₁, hs, h₂, h₃, h₄⟩ := h
  exact ⟨a, b, ι, hab, h₁, hs, (adjacent_renumber_iff D' ρ _ _).2 h₂,
    (adjacent_renumber_iff D' ρ _ _).2 h₃, h₄.renumber ρ⟩

/-- A third move stays one when the circles of both diagrams are renumbered. -/
theorem VirtualEquiv.IsOmega3Move.renumber {D D' : GaussDiagramB n}
    (h : VirtualEquiv.IsOmega3Move D D') (ρ : Equiv.Perm (Fin n)) :
    VirtualEquiv.IsOmega3Move (D.renumber ρ) (D'.renumber ρ) := by
  obtain ⟨a, b, c, o, σ, hab, hac, hbc, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨a, b, c, o, σ, hab, hac, hbc, (follows_renumber_iff D ρ _ _ _).2 h₁,
    (follows_renumber_iff D ρ _ _ _).2 h₂, (follows_renumber_iff D ρ _ _ _).2 h₃,
    fun i => h₄ (ρ.symm i), h₅⟩

/-- A step that keeps the numbers of the circles stays one when the circles of both diagrams are
renumbered in the same way. -/
theorem NumberedStep.renumber {D D' : GaussDiagramB n} (h : D.NumberedStep D')
    (ρ : Equiv.Perm (Fin n)) : (D.renumber ρ).NumberedStep (D'.renumber ρ) := by
  rcases h with h | h | h | h
  · exact Or.inl (h.renumber ρ)
  · exact Or.inr (Or.inl (h.renumber ρ))
  · exact Or.inr (Or.inr (Or.inl (h.renumber ρ)))
  · exact Or.inr (Or.inr (Or.inr (h.renumber ρ)))

/-- A chain of steps that keep the numbers of the circles stays one when the circles of both
diagrams are renumbered in the same way. -/
theorem eqvGen_numberedStep_renumber {D D' : GaussDiagramB n}
    (h : Relation.EqvGen NumberedStep D D') (ρ : Equiv.Perm (Fin n)) :
    Relation.EqvGen NumberedStep (D.renumber ρ) (D'.renumber ρ) := by
  induction h with
  | rel D D' h => exact Relation.EqvGen.rel _ _ (h.renumber ρ)
  | refl D => exact Relation.EqvGen.refl _
  | symm D D' _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans D D' D'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- A renumbering of the circles and of the arrows is a renumbering of the circles followed by a
renumbering of the arrows alone. -/
theorem iso_iff_exists_arrowIso_renumber {D D' : GaussDiagramB n} :
    D.Iso D' ↔ ∃ ρ : Equiv.Perm (Fin n), (D.renumber ρ).ArrowIso D' := by
  constructor
  · rintro ⟨ρ, σ, h₁, h₂⟩
    refine ⟨ρ, σ, fun i => ?_, h₂⟩
    have := h₁ (ρ.symm i)
    rwa [Equiv.apply_symm_apply] at this
  · rintro ⟨ρ, σ, h₁, h₂⟩
    refine ⟨ρ, σ, fun i => ?_, h₂⟩
    have := h₁ (ρ i)
    rwa [circle_renumber_apply] at this

/-- A Gauss diagram and the same diagram with its circles renumbered differ by a renumbering. -/
theorem iso_renumber (D : GaussDiagramB n) (ρ : Equiv.Perm (Fin n)) : D.Iso (D.renumber ρ) := by
  refine iso_iff_exists_arrowIso_renumber.2 ⟨ρ, Equiv.refl _, fun i => ?_, fun _ => rfl⟩
  rw [Equiv.coe_refl, Prod.map_id]
  exact cycle_map_id _

/-- Two Gauss diagrams give the same virtual link exactly if, after a renumbering of the circles
of the first, they are joined by a chain of steps that keep the numbers of the circles:
renumberings of the arrows and moves. -/
theorem virtualEquiv_iff_exists_renumber {G G' : GaussDiagramB n} :
    G.VirtualEquiv G' ↔
      ∃ ρ : Equiv.Perm (Fin n), Relation.EqvGen NumberedStep (G.renumber ρ) G' := by
  constructor
  · intro h
    have h' : Relation.EqvGen VirtualEquiv.Step G G' := h
    clear h
    induction h' with
    | rel D D' h =>
      rcases h with h | h | h | h
      · obtain ⟨ρ, hρ⟩ := iso_iff_exists_arrowIso_renumber.1 h
        exact ⟨ρ, Relation.EqvGen.rel _ _ (Or.inl hρ)⟩
      · exact ⟨1, by rw [renumber_one]; exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))⟩
      · exact ⟨1, by
          rw [renumber_one]; exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl h)))⟩
      · exact ⟨1, by
          rw [renumber_one]; exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr h)))⟩
    | refl D => exact ⟨1, by rw [renumber_one]; exact Relation.EqvGen.refl _⟩
    | symm D D' _ ih =>
      obtain ⟨ρ, hρ⟩ := ih
      refine ⟨ρ⁻¹, Relation.EqvGen.symm _ _ ?_⟩
      have := eqvGen_numberedStep_renumber hρ ρ⁻¹
      rwa [renumber_renumber, inv_mul_cancel, renumber_one] at this
    | trans D D' D'' _ _ ih ih' =>
      obtain ⟨ρ, hρ⟩ := ih
      obtain ⟨τ, hτ⟩ := ih'
      refine ⟨τ * ρ, Relation.EqvGen.trans _ _ _ ?_ hτ⟩
      have := eqvGen_numberedStep_renumber hρ τ
      rwa [renumber_renumber] at this
  · rintro ⟨ρ, h⟩
    exact (iso_renumber G ρ).virtualEquiv.trans (virtualEquiv_of_eqvGen_numberedStep h)

/-- Exchanging the two circles of a Hopf link diagram gives the same diagram up to the numbering
of the arrows. -/
theorem arrowIso_renumber_claspDiagram :
    ∀ s, ((claspDiagram s s).renumber (Equiv.swap 0 1)).ArrowIso (claspDiagram s s) := by
  decide

/-! ### A diagram of the unlink that needs a third move -/

/-- Two circles, the first passing twice over the second (arrows `0` and `2`) and the second
twice over the first (arrows `1` and `3`), each time with crossings of opposite signs: two second
moves lead to the diagram without arrows. -/
abbrev twoOverlapsDiagram : GaussDiagramB 2 where
  arrows := 4
  circle := ![(↑[tail (2 : Fin 4), tail 0, head 1, head 3] : Cycle (Fin 4 × Bool)),
    ↑[head (2 : Fin 4), head 0, tail 1, tail 3]]
  sign := ![1, 1, -1, -1]
  nodup := by decide
  mem_iff := by decide

/-- The diagram `twoOverlapsDiagram` with a kink on the first circle, the arrow `1`, between a
tail of the first pair of arrows and a head of the second pair.  The ends of the arrows `0`, `1`,
`2` are neighbours in pairs, as at the corners of a triangle. -/
abbrev kinkedOverlapsDiagram : GaussDiagramB 2 where
  arrows := 5
  circle := ![(↑[tail (3 : Fin 5), tail 0, tail 1, head 1, head 2, head 4] : Cycle (Fin 5 × Bool)),
    ↑[head (3 : Fin 5), head 0, tail 2, tail 4]]
  sign := ![1, 1, 1, -1, -1]
  nodup := by decide
  mem_iff := by decide

/-- What the third move on the arrows `0`, `1`, `2` makes of `kinkedOverlapsDiagram`: no arrow has
neighbouring ends any more, and no two arrows have neighbouring tails and neighbouring heads. -/
abbrev lockedOverlapsDiagram : GaussDiagramB 2 where
  arrows := 5
  circle := ![(↑[tail (3 : Fin 5), tail 1, tail 0, head 2, head 1, head 4] : Cycle (Fin 5 × Bool)),
    ↑[head (3 : Fin 5), tail 2, head 0, tail 4]]
  sign := ![1, 1, 1, -1, -1]
  nodup := by decide
  mem_iff := by decide

/-- The chain from the unlink to the locked diagram: two second moves, a first move and a third
move. -/
theorem steps_unlink_lockedOverlaps :
    VirtualEquiv.IsOmega2Move unlinkDiagram (underlapDiagram 1 (-1)) ∧
      VirtualEquiv.IsOmega2Move (underlapDiagram 1 (-1)) twoOverlapsDiagram ∧
      VirtualEquiv.IsOmega1Move twoOverlapsDiagram kinkedOverlapsDiagram ∧
      VirtualEquiv.IsOmega3Move kinkedOverlapsDiagram lockedOverlapsDiagram :=
  ⟨by decide,
    ⟨0, 2, ![1, 3], by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨1, ![0, 2, 3, 4], by decide, by decide, by decide⟩,
    ⟨0, 1, 2, 1, Equiv.refl _, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide⟩⟩

/-- No first or second move, read backwards, applies to the locked diagram: it is not reached by
such a move from any diagram, since none of its arrows has neighbouring ends and no two of its
arrows have neighbouring tails and neighbouring heads. -/
theorem not_isOmega_lockedOverlaps (D : GaussDiagramB 2) :
    ¬ VirtualEquiv.IsOmega1Move D lockedOverlapsDiagram ∧
      ¬ VirtualEquiv.IsOmega2Move D lockedOverlapsDiagram := by
  have h₁ : ∀ a : Fin 5, ¬ lockedOverlapsDiagram.Adjacent (tail a) (head a) := by decide
  have h₂ : ∀ a b : Fin 5, a ≠ b → ¬ (lockedOverlapsDiagram.Adjacent (tail a) (tail b) ∧
      lockedOverlapsDiagram.Adjacent (head a) (head b)) := by decide
  refine ⟨?_, ?_⟩
  · rintro ⟨a, -, -, hadj, -⟩
    exact h₁ a hadj
  · rintro ⟨a, b, -, hab, -, -, hT, hH, -⟩
    exact h₂ a b hab ⟨hT, hH⟩

/-- The locked diagram is virtually equivalent to the diagram of the unlink. -/
theorem virtualEquiv_unlink_lockedOverlaps :
    VirtualEquiv unlinkDiagram lockedOverlapsDiagram := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := steps_unlink_lockedOverlaps
  exact h₁.virtualEquiv.trans (h₂.virtualEquiv.trans (h₃.virtualEquiv.trans h₄.virtualEquiv))

/-- The words of the locked diagram are not trivial: along its second circle one reads the heads
and the tails of the arrows to and from the first circle alternately, and the product of the two
transpositions taken twice is not the identity. -/
theorem not_mixedWordsTrivial_lockedOverlaps : ¬ lockedOverlapsDiagram.MixedWordsTrivial :=
  fun h => absurd (h 1 [head (3 : Fin 5), tail 2, head 0, tail 4] rfl) (by decide)

end GaussDiagramB

namespace Virtual

open GaussDiagramB

variable {n : ℕ}

/-- The virtual link of a Gauss diagram: the class of the diagrams joined to it by renumberings
and moves. -/
def VirtualLink.ofDiagram (G : GaussDiagramB n) : VirtualLink n where
  diagrams := {G' | G.VirtualEquiv G'}
  nonempty := ⟨G, VirtualEquiv.refl G⟩
  mem_iff := fun _ hA _ => ⟨fun hB => (VirtualEquiv.symm hA).trans hB, fun hAB => hA.trans hAB⟩

/-- A Gauss diagram is a diagram of its virtual link. -/
theorem VirtualLink.mem_diagrams_ofDiagram (G : GaussDiagramB n) :
    G ∈ (VirtualLink.ofDiagram G).diagrams :=
  VirtualEquiv.refl G

/-- A virtual link is determined by its Gauss diagrams. -/
theorem VirtualLink.ext_diagrams {L L' : VirtualLink n} (h : L.diagrams = L'.diagrams) :
    L = L' := by
  cases L
  cases L'
  cases h
  rfl

/-- Two virtual links with a common Gauss diagram are equal. -/
theorem VirtualLink.eq_of_mem_diagrams (L L' : VirtualLink n) (G : GaussDiagramB n)
    (h : G ∈ L.diagrams) (h' : G ∈ L'.diagrams) : L = L' :=
  VirtualLink.ext_diagrams (Set.ext fun G' => (L.mem_iff G h G').trans (L'.mem_iff G h' G').symm)

/-- Every Gauss diagram is a diagram of exactly one virtual link. -/
theorem VirtualLink.existsUnique_mem_diagrams (G : GaussDiagramB n) :
    ∃! L : VirtualLink n, G ∈ L.diagrams :=
  ⟨VirtualLink.ofDiagram G, VirtualLink.mem_diagrams_ofDiagram G,
    fun L h => VirtualLink.eq_of_mem_diagrams L _ G h (VirtualLink.mem_diagrams_ofDiagram G)⟩

/-- Two Gauss diagrams are diagrams of the same virtual link exactly if they are joined by a
chain of renumberings and Reidemeister moves on Gauss diagrams. -/
theorem VirtualLink.exists_mem_diagrams_iff (G G' : GaussDiagramB n) :
    (∃ L : VirtualLink n, G ∈ L.diagrams ∧ G' ∈ L.diagrams) ↔ G.VirtualEquiv G' :=
  ⟨fun ⟨L, h, h'⟩ => (L.mem_iff G h G').1 h',
    fun h => ⟨VirtualLink.ofDiagram G, VirtualLink.mem_diagrams_ofDiagram G, h⟩⟩

/-- A virtual knot is a Gauss diagram on one circle up to the moves: two such diagrams are
diagrams of the same virtual link with one component exactly if a finite chain of steps joins
them, each a renumbering or one of the three moves, in either direction. -/
theorem VirtualLink.exists_mem_diagrams_iff_of_knot (G G' : GaussDiagramB 1) :
    (∃ L : VirtualLink 1, G ∈ L.diagrams ∧ G' ∈ L.diagrams) ↔
      Relation.EqvGen (fun A B : GaussDiagramB 1 =>
        A.Iso B ∨ VirtualEquiv.IsOmega1Move A B ∨ VirtualEquiv.IsOmega2Move A B ∨
          VirtualEquiv.IsOmega3Move A B) G G' :=
  VirtualLink.exists_mem_diagrams_iff G G'

/-- The virtual links with `n` components correspond to the classes of Gauss diagrams on `n`
circles in the quotient by renumberings and moves, a virtual link to the class of each of its
diagrams. -/
theorem VirtualLink.exists_equiv_quot :
    ∃ e : VirtualLink n ≃ Quot (VirtualEquiv (n := n)),
      ∀ (L : VirtualLink n) (G : GaussDiagramB n), G ∈ L.diagrams ↔ e L = Quot.mk _ G := by
  have key : ∀ (L : VirtualLink n) (G : GaussDiagramB n),
      G ∈ L.diagrams → VirtualLink.ofDiagram G = L := fun L G h =>
    VirtualLink.eq_of_mem_diagrams _ L G (VirtualLink.mem_diagrams_ofDiagram G) h
  refine ⟨⟨fun L => Quot.mk _ L.nonempty.some,
    Quot.lift VirtualLink.ofDiagram fun G G' h =>
      VirtualLink.eq_of_mem_diagrams _ _ G' h (VirtualLink.mem_diagrams_ofDiagram G'),
    fun L => key L _ L.nonempty.some_mem, ?_⟩, fun L G => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨G⟩
    exact Quot.sound (VirtualEquiv.symm (VirtualLink.ofDiagram G).nonempty.some_mem)
  · exact Quot.sound ((L.mem_iff _ L.nonempty.some_mem G).1 h)
  · exact (L.mem_iff _ L.nonempty.some_mem G).2 (quotMk_virtualEquiv_eq_iff.1 h)

/-- The diagram with one kink is a diagram of the unknot: a first move removes the kink. -/
theorem VirtualLink.exists_unknot_kink (s : ℤˣ) :
    ∃ L : VirtualLink 1, unknotDiagram ∈ L.diagrams ∧ kinkDiagram s ∈ L.diagrams :=
  (VirtualLink.exists_mem_diagrams_iff _ _).2 (virtualEquiv_kink_unknot s).symm

/-- Two crossed arrows of opposite signs, a diagram that no plane diagram gives, are a diagram of
the unknot: a second move removes them. -/
theorem VirtualLink.exists_unknot_crossedBigon (s : ℤˣ) :
    ∃ L : VirtualLink 1, unknotDiagram ∈ L.diagrams ∧ crossedBigonDiagram s (-s) ∈ L.diagrams :=
  (VirtualLink.exists_mem_diagrams_iff _ _).2 (virtualEquiv_unknot_crossedBigon s)

/-- The trefoil diagram with one crossing changed is a diagram of the unknot: a third move and
three first moves lead to the diagram without arrows. -/
theorem VirtualLink.exists_unknot_changedTrefoil :
    ∃ L : VirtualLink 1, unknotDiagram ∈ L.diagrams ∧
      changedTrefoilDiagram ![1, -1, 1] ∈ L.diagrams :=
  (VirtualLink.exists_mem_diagrams_iff _ _).2 virtualEquiv_changedTrefoil_unknot.symm

/-- Virtual knots are not all trivial: the virtual trefoil, two crossed arrows of the same sign,
is not a diagram of the unknot nor of a trefoil, and the two virtual trefoils differ. -/
theorem VirtualLink.not_mem_diagrams_crossed (L : VirtualLink 1) (s t : ℤˣ)
    (h : crossedDiagram s ∈ L.diagrams) :
    unknotDiagram ∉ L.diagrams ∧ trefoilDiagram t ∉ L.diagrams ∧
      (s = 1 → crossedDiagram (-1) ∉ L.diagrams) := by
  refine ⟨fun h' => ?_, fun h' => ?_, ?_⟩
  · exact not_virtualEquiv_crossed_unknot s ((L.mem_iff _ h _).1 h')
  · exact (not_virtualEquiv_crossed_trefoil s t).1 ((L.mem_iff _ h _).1 h')
  · rintro rfl h'
    exact (not_virtualEquiv_crossed_trefoil 1 t).2 ((L.mem_iff _ h _).1 h')

/-- The linking numbers `lk_{i/j}` of a virtual link with numbered components.  A Gauss diagram
numbers the components of its virtual link by its circles.  Along moves and renumberings of the
arrows, which keep the numbers of the circles, one stays among the diagrams of the virtual link,
and the sum of the signs of the arrows from the circle `i` to another circle `j`, that is, of the
crossings at which the component `i` passes over the component `j`, does not change. -/
theorem VirtualLink.directedLinking_eq_of_eqvGen_numberedStep (L : VirtualLink n)
    (G G' : GaussDiagramB n) (h : G ∈ L.diagrams) (hG : Relation.EqvGen NumberedStep G G') :
    G' ∈ L.diagrams ∧ ∀ i j, i ≠ j → G'.directedLinking i j = G.directedLinking i j :=
  ⟨(L.mem_iff G h G').2 (virtualEquiv_of_eqvGen_numberedStep hG),
    fun _ _ hij => (GaussDiagramB.directedLinking_eq_of_eqvGen_numberedStep hG hij).symm⟩

/-- The linking numbers `lk_{i/j}` depend only on the virtual link and on the numbering of its
components: for two diagrams of a virtual link, a renumbering of the circles carries the sums of
signs from circle to circle of the one to those of the other. -/
theorem VirtualLink.exists_perm_directedLinking_eq (L : VirtualLink n) (G G' : GaussDiagramB n)
    (h : G ∈ L.diagrams) (h' : G' ∈ L.diagrams) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ i j, i ≠ j →
      G'.directedLinking (ρ i) (ρ j) = G.directedLinking i j :=
  ((L.mem_iff G h G').1 h').exists_directedLinking_eq

/-- The two linking numbers `lk_{1/2}` and `lk_{2/1}` of a virtual link with two components: two
diagrams of the link give the same two numbers, in the same order or, if they number the two
components differently, exchanged. -/
theorem VirtualLink.directedLinking_eq_or_eq_swap (L : VirtualLink 2) (G G' : GaussDiagramB 2)
    (h : G ∈ L.diagrams) (h' : G' ∈ L.diagrams) :
    (G'.directedLinking 0 1 = G.directedLinking 0 1 ∧
        G'.directedLinking 1 0 = G.directedLinking 1 0) ∨
      (G'.directedLinking 0 1 = G.directedLinking 1 0 ∧
        G'.directedLinking 1 0 = G.directedLinking 0 1) := by
  obtain ⟨ρ, hρ⟩ := L.exists_perm_directedLinking_eq G G' h h'
  have h01 := hρ 0 1 (by decide)
  have h10 := hρ 1 0 (by decide)
  have key : ∀ ρ : Equiv.Perm (Fin 2), (ρ 0 = 0 ∧ ρ 1 = 1) ∨ (ρ 0 = 1 ∧ ρ 1 = 0) := by decide
  rcases key ρ with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0, e1] at h01 h10
    exact Or.inl ⟨h01, h10⟩
  · rw [e0, e1] at h01 h10
    exact Or.inr ⟨h10, h01⟩

/-- The unordered pair of the two linking numbers is a function on virtual links with two
components. -/
theorem VirtualLink.exists_forall_directedLinking_pair :
    ∃ g : VirtualLink 2 → Sym2 ℤ, ∀ (L : VirtualLink 2) (G : GaussDiagramB 2),
      G ∈ L.diagrams → g L = s(G.directedLinking 0 1, G.directedLinking 1 0) := by
  refine ⟨fun L => s(L.nonempty.some.directedLinking 0 1, L.nonempty.some.directedLinking 1 0),
    fun L G h => ?_⟩
  rcases L.directedLinking_eq_or_eq_swap G _ h L.nonempty.some_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact congrArg₂ (fun a b => s(a, b)) h1 h2
  · exact (congrArg₂ (fun a b => s(a, b)) h1 h2).trans Sym2.eq_swap

/-- The two linking numbers are independent: in every diagram of the virtual Hopf link one of
them is the sign of the crossing and the other one vanishes, while in a diagram that comes from a
plane diagram the two are equal. -/
theorem VirtualLink.directedLinking_of_mem_diagrams_oneBridge (L : VirtualLink 2) (s : ℤˣ)
    (h : oneBridge s ∈ L.diagrams) (G : GaussDiagramB 2) (hG : G ∈ L.diagrams) :
    ((G.directedLinking 0 1 = s ∧ G.directedLinking 1 0 = 0) ∨
        (G.directedLinking 0 1 = 0 ∧ G.directedLinking 1 0 = s)) ∧
      G.directedLinking 0 1 ≠ G.directedLinking 1 0 ∧ ¬ G.IsRealizable := by
  have key : ∀ s : ℤˣ, (s : ℤ) ≠ 0 := by decide
  have h₁ : (G.directedLinking 0 1 = s ∧ G.directedLinking 1 0 = 0) ∨
      (G.directedLinking 0 1 = 0 ∧ G.directedLinking 1 0 = s) := by
    have := L.directedLinking_eq_or_eq_swap (oneBridge s) G h hG
    rwa [(directedLinking_oneBridge s).1, (directedLinking_oneBridge s).2] at this
  have h₂ : G.directedLinking 0 1 ≠ G.directedLinking 1 0 := by
    rcases h₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact key s
    · rw [h1, h2]
      exact (key s).symm
  exact ⟨h₁, h₂, fun hr => h₂ (hr.directedLinking_comm (by decide))⟩

/-- The two diagrams which differ by the exchange of the two circles are diagrams of the same
virtual link and number its components differently: the first component of the one passes twice
over the second and never under it, the first component of the other passes twice under the
second; if the two crossings have the same sign, no chain of steps that keep the numbers of the
circles joins the two diagrams. -/
theorem VirtualLink.directedLinking_overlap_underlap (L : VirtualLink 2) (s t : ℤˣ)
    (h : overlapDiagram s t ∈ L.diagrams) :
    underlapDiagram s t ∈ L.diagrams ∧
      (overlapDiagram s t).directedLinking 0 1 = s + t ∧
      (overlapDiagram s t).directedLinking 1 0 = 0 ∧
      (underlapDiagram s t).directedLinking 0 1 = 0 ∧
      (underlapDiagram s t).directedLinking 1 0 = s + t ∧
      (s = t → ¬ Relation.EqvGen NumberedStep (overlapDiagram s t) (underlapDiagram s t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := directedLinking_overlapDiagram s t
  refine ⟨(L.mem_iff _ h _).2 (step_overlap_underlap s t).virtualEquiv, h1, h2, h3, h4, ?_⟩
  rintro rfl hc
  have := GaussDiagramB.directedLinking_eq_of_eqvGen_numberedStep hc (i := 0) (j := 1) (by decide)
  rw [h1, h3] at this
  revert this
  clear h hc h1 h2 h3 h4
  revert s
  decide

/-- In every diagram of a Hopf link each of the two components passes once over the other: both
linking numbers are the sign of the crossings, whatever the numbering. -/
theorem VirtualLink.directedLinking_of_mem_diagrams_clasp (L : VirtualLink 2) (s : ℤˣ)
    (h : claspDiagram s s ∈ L.diagrams) (G : GaussDiagramB 2) (hG : G ∈ L.diagrams) :
    G.directedLinking 0 1 = s ∧ G.directedLinking 1 0 = s := by
  have := L.directedLinking_eq_or_eq_swap (claspDiagram s s) G h hG
  rw [(directedLinking_claspDiagram s s).1, (directedLinking_claspDiagram s s).2] at this
  rcases this with h' | h'
  · exact h'
  · exact h'

/-- A virtual link is a link with numbered components of which the numbering is forgotten: its
diagrams are the Gauss diagrams joined to any one of them, with its circles renumbered, by a chain
of steps that keep the numbers of the circles, that is, of moves and renumberings of the arrows. -/
theorem VirtualLink.mem_diagrams_iff_exists_renumber (L : VirtualLink n) (G G' : GaussDiagramB n)
    (h : G ∈ L.diagrams) :
    G' ∈ L.diagrams ↔
      ∃ ρ : Equiv.Perm (Fin n), Relation.EqvGen NumberedStep (G.renumber ρ) G' := by
  rw [L.mem_iff G h G']
  exact virtualEquiv_iff_exists_renumber

/-- With two components there are two numberings: the diagrams of a virtual link are those
joined, by steps that keep the numbers of the circles, to a given one or to the given one with
its two circles exchanged. -/
theorem VirtualLink.mem_diagrams_iff_numbered_or_exchanged (L : VirtualLink 2)
    (G G' : GaussDiagramB 2) (h : G ∈ L.diagrams) :
    G' ∈ L.diagrams ↔ Relation.EqvGen NumberedStep G G' ∨
      Relation.EqvGen NumberedStep (G.renumber (Equiv.swap 0 1)) G' := by
  rw [L.mem_diagrams_iff_exists_renumber G G' h]
  have key : ∀ ρ : Equiv.Perm (Fin 2), ρ = 1 ∨ ρ = Equiv.swap 0 1 := by decide
  constructor
  · rintro ⟨ρ, hρ⟩
    rcases key ρ with rfl | rfl
    · rw [renumber_one] at hρ
      exact Or.inl hρ
    · exact Or.inr hρ
  · rintro (hG | hG)
    · exact ⟨1, by rw [renumber_one]; exact hG⟩
    · exact ⟨_, hG⟩

/-- The two numberings of the components of a Hopf link give the same link with numbered
components: all the diagrams of the virtual link are joined to the Hopf link diagram by steps
that keep the numbers of the circles.  For two circles of which one passes twice over the other
with crossings of the same sign, the two numberings differ. -/
theorem VirtualLink.mem_diagrams_clasp_iff (L : VirtualLink 2) (s : ℤˣ)
    (h : claspDiagram s s ∈ L.diagrams) (G : GaussDiagramB 2) :
    G ∈ L.diagrams ↔ Relation.EqvGen NumberedStep (claspDiagram s s) G := by
  rw [L.mem_diagrams_iff_numbered_or_exchanged _ G h]
  constructor
  · rintro (hG | hG)
    · exact hG
    · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
        (Relation.EqvGen.rel _ _ (Or.inl (arrowIso_renumber_claspDiagram s)))) hG
  · exact Or.inl

/-- The Hopf links are not the unlink of two components.  The components are oriented: the Hopf
link with positive crossings and the Hopf link with negative crossings, which differ by the
direction of one component, are different virtual links. -/
theorem VirtualLink.not_mem_diagrams_clasp (L : VirtualLink 2) (s : ℤˣ)
    (h : claspDiagram s s ∈ L.diagrams) :
    unlinkDiagram ∉ L.diagrams ∧ claspDiagram (-s) (-s) ∉ L.diagrams := by
  refine ⟨fun h' => not_virtualEquiv_clasp_unlink s ((L.mem_iff _ h _).1 h'), fun h' => ?_⟩
  have h₁ := ((L.mem_iff _ h _).1 h').mixedWrithe_eq
  rw [mixedWrithe_claspDiagram, mixedWrithe_claspDiagram] at h₁
  clear h h'
  revert s
  decide

/-- The Gauss diagram without arrows alone is not the class of diagrams of a virtual knot, and
neither is the set of all Gauss diagrams on one circle. -/
theorem VirtualLink.diagrams_ne (L : VirtualLink 1) :
    L.diagrams ≠ {unknotDiagram} ∧ L.diagrams ≠ Set.univ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ : kinkDiagram 1 ∈ L.diagrams :=
      (L.mem_iff unknotDiagram (h ▸ rfl) _).2 (virtualEquiv_kink_unknot 1).symm
    rw [h] at h₁
    exact absurd (congrArg GaussDiagramB.arrows h₁) (by decide)
  · exact not_virtualEquiv_crossed_unknot 1
      ((L.mem_iff (crossedDiagram 1) (h ▸ trivial) unknotDiagram).1 (h ▸ trivial))

/-- Virtual knots are more than knots: no Gauss diagram of the virtual trefoil comes from a plane
diagram, since its odd writhe does not vanish. -/
theorem VirtualLink.not_isRealizable_of_mem_diagrams_crossed (L : VirtualLink 1) (s : ℤˣ)
    (h : crossedDiagram s ∈ L.diagrams) (G : GaussDiagramB 1) (hG : G ∈ L.diagrams) :
    ¬ G.IsRealizable := by
  intro hr
  have h₁ := ((L.mem_iff _ h G).1 hG).oddWrithe_eq
  rw [oddWrithe_crossedDiagram, hr.oddWrithe_eq_zero] at h₁
  have key : ∀ s : ℤˣ, 2 * (s : ℤ) ≠ 0 := by decide
  exact key s h₁

/-- Virtual links are more than links: two circles joined by one arrow, the virtual Hopf link,
have no Gauss diagram that comes from a plane diagram, since one circle passes over the other
once more often than the other over it. -/
theorem VirtualLink.not_isRealizable_of_mem_diagrams_oneBridge (L : VirtualLink 2) (s : ℤˣ)
    (h : oneBridge s ∈ L.diagrams) (G : GaussDiagramB 2) (hG : G ∈ L.diagrams) :
    ¬ G.IsRealizable := by
  intro hr
  have h₁ := ((L.mem_iff _ h G).1 hG).mixedWrithe_eq
  have h₂ : ∀ s : ℤˣ, (oneBridge s).mixedWrithe = s := by decide
  have h₃ := hr.even_mixedWrithe
  rw [← h₁, h₂] at h₃
  have key : ∀ s : ℤˣ, ¬ Even (s : ℤ) := by decide
  exact key s h₃

/-- A quantity of Gauss diagrams that no step changes is a function on virtual links. -/
theorem VirtualLink.exists_forall_eq_of_mem_diagrams {α : Type*} (f : GaussDiagramB n → α)
    (hf : ∀ D D' : GaussDiagramB n, VirtualEquiv.Step D D' → f D = f D') :
    ∃ g : VirtualLink n → α, ∀ (L : VirtualLink n) (G : GaussDiagramB n),
      G ∈ L.diagrams → g L = f G :=
  ⟨fun L => f L.nonempty.some, fun L G h =>
    VirtualEquiv.eq_of_forall_step f hf ((L.mem_iff _ L.nonempty.some_mem G).1 h)⟩

/-- The sum of the signs of the arrows between different circles is the same for all Gauss
diagrams of a virtual link. -/
theorem VirtualLink.mixedWrithe_eq_of_mem_diagrams (L : VirtualLink n) (G G' : GaussDiagramB n)
    (h : G ∈ L.diagrams) (h' : G' ∈ L.diagrams) : G.mixedWrithe = G'.mixedWrithe :=
  ((L.mem_iff G h G').1 h').mixedWrithe_eq

/-- The number of arrows of a Gauss diagram is not a function on virtual knots: the moves change
it. -/
theorem VirtualLink.not_exists_forall_eq_arrows :
    ¬ ∃ g : VirtualLink 1 → ℕ, ∀ (L : VirtualLink 1) (G : GaussDiagramB 1),
      G ∈ L.diagrams → g L = G.arrows := by
  rintro ⟨g, hg⟩
  obtain ⟨L, h, h'⟩ := VirtualLink.exists_unknot_kink 1
  exact absurd ((hg L _ h).symm.trans (hg L _ h')) (by decide)

/-- There is exactly one virtual link without components: its diagrams are all the Gauss diagrams
on no circle. -/
theorem VirtualLink.diagrams_eq_univ (L : VirtualLink 0) : L.diagrams = Set.univ := by
  obtain ⟨G, hG⟩ := L.nonempty
  refine Set.eq_univ_of_forall fun G' => (L.mem_iff G hG G').2 (Iso.virtualEquiv ?_)
  have h : G.arrows = 0 := arrows_of_no_circle G
  have h' : G'.arrows = 0 := arrows_of_no_circle G'
  exact ⟨Equiv.refl _, finCongr (h.trans h'.symm), fun i => i.elim0, fun a => (Fin.cast h a).elim0⟩

/-! ### Each move is needed -/

/-- Two circles of which the first passes twice over the second, with crossings of opposite
signs, are a diagram of the unlink: a second move removes the two arrows. -/
theorem VirtualLink.exists_unlink_overlap (s : ℤˣ) :
    ∃ L : VirtualLink 2, unlinkDiagram ∈ L.diagrams ∧ overlapDiagram s (-s) ∈ L.diagrams :=
  (VirtualLink.exists_mem_diagrams_iff _ _).2 (isOmega2Move_unlink_overlap s).virtualEquiv

/-- The locked diagram with five arrows is a diagram of the unlink: a third move, a first move
and two second moves lead to the diagram without arrows. -/
theorem VirtualLink.exists_unlink_lockedOverlaps :
    ∃ L : VirtualLink 2, unlinkDiagram ∈ L.diagrams ∧ lockedOverlapsDiagram ∈ L.diagrams :=
  (VirtualLink.exists_mem_diagrams_iff _ _).2 virtualEquiv_unlink_lockedOverlaps

/-- The first move is needed: the diagram with one kink is a diagram of the unknot, and no chain
of renumberings, second moves and third moves joins it to the diagram without arrows, since
these keep the parity of the number of arrows. -/
theorem VirtualLink.first_move_needed (L : VirtualLink 1) (h : unknotDiagram ∈ L.diagrams) :
    kinkDiagram 1 ∈ L.diagrams ∧
      ¬ Relation.EqvGen (fun A B : GaussDiagramB 1 =>
        A.Iso B ∨ VirtualEquiv.IsOmega2Move A B ∨ VirtualEquiv.IsOmega3Move A B)
        unknotDiagram (kinkDiagram 1) :=
  ⟨(L.mem_iff _ h _).2 (virtualEquiv_kink_unknot 1).symm,
    fun hc => absurd (arrows_mod_two_eq_of_eqvGen hc) (by decide)⟩

/-- The second move is needed: two circles of which one passes twice over the other, with
crossings of opposite signs, are a diagram of the unlink, and no chain of renumberings, first
moves and third moves joins it to the diagram without arrows, since these keep the number of
arrows between different circles. -/
theorem VirtualLink.second_move_needed (L : VirtualLink 2) (h : unlinkDiagram ∈ L.diagrams) :
    overlapDiagram 1 (-1) ∈ L.diagrams ∧
      ¬ Relation.EqvGen (fun A B : GaussDiagramB 2 =>
        A.Iso B ∨ VirtualEquiv.IsOmega1Move A B ∨ VirtualEquiv.IsOmega3Move A B)
        unlinkDiagram (overlapDiagram 1 (-1)) :=
  ⟨(L.mem_iff _ h _).2 (isOmega2Move_unlink_overlap 1).virtualEquiv,
    fun hc => absurd (mixedArrows_eq_of_eqvGen hc) (by decide)⟩

/-- The third move is needed: the locked diagram is a diagram of the unlink, and no chain of
renumberings, first moves and second moves joins it to the diagram without arrows.  Such a chain
keeps the triviality of the words read along the circles, in which a second move puts a letter of
order two next to itself; the words of the diagram without arrows are empty, and the word of the
second circle of the locked diagram is not trivial. -/
theorem VirtualLink.third_move_needed (L : VirtualLink 2) (h : unlinkDiagram ∈ L.diagrams) :
    lockedOverlapsDiagram ∈ L.diagrams ∧
      ¬ Relation.EqvGen (fun A B : GaussDiagramB 2 =>
        A.Iso B ∨ VirtualEquiv.IsOmega1Move A B ∨ VirtualEquiv.IsOmega2Move A B)
        unlinkDiagram lockedOverlapsDiagram :=
  ⟨(L.mem_iff _ h _).2 virtualEquiv_unlink_lockedOverlaps,
    fun hc => not_mixedWordsTrivial_lockedOverlaps
      ((mixedWordsTrivial_iff_of_eqvGen hc).1
        (mixedWordsTrivial_of_forall_circle_eq_nil fun _ => rfl))⟩

/-- The moves are used in both directions: the diagram without arrows is a diagram of the virtual
knot of the diagram with one kink, and no chain of steps taken forwards leads from the kink to
it, since a step taken forwards removes no arrow. -/
theorem VirtualLink.backward_step_needed (L : VirtualLink 1) (h : kinkDiagram 1 ∈ L.diagrams) :
    unknotDiagram ∈ L.diagrams ∧
      ¬ Relation.ReflTransGen VirtualEquiv.Step (kinkDiagram 1) unknotDiagram :=
  ⟨(L.mem_iff _ h _).2 (virtualEquiv_kink_unknot 1),
    fun hc => absurd (arrows_le_of_reflTransGen_step hc) (by decide)⟩

end Virtual
