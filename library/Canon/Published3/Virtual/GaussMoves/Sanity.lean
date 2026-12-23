import Canon.Published3.Virtual.GaussMoves
import Canon.Topology.Knot.Virtual.Link.Sanity
import Canon.Lemmas.Links3.GaussDiagram.NumberedCircles

/-!
# Tests for isomorphisms of Gauss diagrams and the single Reidemeister moves

The examples are the small diagrams of `Canon/Topology/Knot/Virtual/Link/Sanity.lean`: kinks, the
trefoil, pairs of arrows, and the closures of the braids `σ₁σ₂σ₁` and `σ₂σ₁σ₂`.
-/

namespace Published3.GaussDiagram

open LinkGaussDiagram

/-! ### Isomorphism -/

/-- Isomorphism is the renumbering of arrows under which the library identifies Gauss diagrams:
nothing is deleted. -/
theorem isIso_iff_isDeletion {A B : LinkGaussDiagram} : IsIso A B ↔ A.IsDeletion ∅ B := by
  rw [isDeletion_empty_iff]
  constructor
  · rintro ⟨σ, hs, hn, hf⟩
    refine ⟨σ.symm, fun b => ?_, fun p => ?_, hf.symm⟩
    · rw [← hs, σ.apply_symm_apply]
    · have h1 := hn (Prod.map σ.symm id p)
      have h2 : Prod.map σ id (Prod.map σ.symm id p) = p := by ext <;> simp
      rw [h2] at h1
      rw [h1]
      ext <;> simp
  · rintro ⟨σ, hs, hn, hf⟩
    refine ⟨σ.symm, fun a => ?_, fun p => ?_, hf.symm⟩
    · rw [hs, σ.apply_symm_apply]
    · have h1 := hn (Prod.map σ.symm id p)
      have h2 : Prod.map σ id (Prod.map σ.symm id p) = p := by ext <;> simp
      rw [h2] at h1
      rw [← h1]
      ext <;> simp

theorem IsIso.refl (A : LinkGaussDiagram) : IsIso A A :=
  isIso_iff_isDeletion.2 (isDeletion_empty_self A)

theorem IsIso.symm {A B : LinkGaussDiagram} (h : IsIso A B) : IsIso B A :=
  isIso_iff_isDeletion.2 (isIso_iff_isDeletion.1 h).empty_symm

theorem IsIso.trans {A B C : LinkGaussDiagram} (h : IsIso A B) (h' : IsIso B C) : IsIso A C :=
  isIso_iff_isDeletion.2 ((isIso_iff_isDeletion.1 h).empty_trans (isIso_iff_isDeletion.1 h'))

/-- Isomorphic diagrams have the same number of circles. -/
theorem IsIso.numCircles_eq {A B : LinkGaussDiagram} (h : IsIso A B) :
    A.numCircles = B.numCircles :=
  (Move.numCircles_eq (Or.inl (isIso_iff_isDeletion.1 h))).symm

/-- Two Gauss diagrams on numbered circles differ by a renumbering of the circles and of the
arrows exactly if they are isomorphic as diagrams on unnumbered circles. -/
theorem iso_iff_isIso_toLinkGauss {n : ℕ} {D D' : GaussDiagramB n} :
    D.Iso D' ↔ IsIso D.toLinkGauss D'.toLinkGauss := by
  constructor
  · intro h
    exact (isIso_iff_isDeletion.2 (GaussDiagramB.toLinkGauss_isDeletion_of_iso h)).symm
  · rintro ⟨σ, hs, hn, hf⟩
    exact iso_of_next σ (fun a => (hs a).symm) hn hf

/-- The trefoil diagram read from another point, with the arrows numbered anew from there. -/
theorem isIso_trefoil (s : ℤˣ) :
    IsIso (trefoil s) (ofWords 3
      [[(1, true), (0, false), (2, true), (1, false), (0, true), (2, false)]] (fun _ => s) 0) :=
  ⟨Equiv.swap 0 2, fun _ => rfl, by decide +revert, rfl⟩

/-- Signs count: the two trefoil diagrams are not isomorphic. -/
theorem not_isIso_trefoil : ¬ IsIso (trefoil 1) (trefoil (-1)) := by
  rintro ⟨σ, hs, -⟩
  have h : (-1 : ℤˣ) = 1 := hs 0
  exact absurd h (by decide)

/-- The cyclic order of the ends counts: two arrows that cross are not isomorphic to two arrows
side by side. -/
theorem not_isIso_crossed_bigon (s t : ℤˣ) : ¬ IsIso (crossed s t) (bigon s t) := by
  rintro ⟨σ, -, hn, -⟩
  revert hn σ
  decide +revert

/-- The directions of the arrows count: of two neighbouring arrows one is met at its tail first
and the other at its head, which cannot be undone by a renumbering. -/
theorem not_isIso_twoKinks (s t : ℤˣ) : ¬ IsIso (twoKinks s t)
    (ofWords 2 [[(0, false), (0, true), (1, true), (1, false)]] ![s, t] 0) := by
  rintro ⟨σ, -, hn, -⟩
  revert hn σ
  decide +revert

/-- The direction of the circle counts: read backwards, two crossing arrows of different signs are
another diagram. -/
theorem not_isIso_crossed_reversed : ¬ IsIso (crossed 1 (-1))
    (ofWords 2 [[(1, true), (0, true), (1, false), (0, false)]] ![1, -1] 0) := by
  rintro ⟨σ, hs, hn, -⟩
  revert hs hn σ
  decide

/-- The circles without ends count. -/
theorem isIso_kink_free_iff (s : ℤˣ) (m n : ℕ) :
    IsIso (ofWords 1 [[(0, false), (0, true)]] (fun _ => s) m)
      (ofWords 1 [[(0, false), (0, true)]] (fun _ => s) n) ↔ m = n := by
  constructor
  · rintro ⟨-, -, -, h⟩
    exact h
  · rintro rfl
    exact IsIso.refl _

/-! ### The diagram without arrows -/

/-- There are `n` circles. -/
theorem numCircles_circles (n : ℕ) : (circles n).numCircles = n := by
  have h : circles n = unlink n := eq_unlink_of_m_eq_zero (circles n) rfl
  rw [h, numCircles_unlink]

/-- A Gauss diagram without arrows is determined by its number of circles. -/
theorem eq_circles_iff (A : LinkGaussDiagram) (n : ℕ) :
    A = circles n ↔ A.m = 0 ∧ A.numCircles = n := by
  constructor
  · rintro rfl
    exact ⟨rfl, numCircles_circles n⟩
  · rintro ⟨h, rfl⟩
    have h1 := A.eq_unlink_of_m_eq_zero h
    have h2 : A.numCircles = A.free := by
      rw [h1, numCircles_unlink]
    rw [h2]
    exact h1.trans (eq_unlink_of_m_eq_zero (circles A.free) rfl).symm

theorem unlink_eq_circles (n : ℕ) : unlink n = circles n :=
  (eq_circles_iff _ _).2 ⟨rfl, numCircles_unlink n⟩

theorem isIso_circles_iff (m n : ℕ) : IsIso (circles m) (circles n) ↔ m = n := by
  constructor
  · intro h
    have := h.numCircles_eq
    rwa [numCircles_circles, numCircles_circles] at this
  · rintro rfl
    exact IsIso.refl _

/-- The Gauss diagram of a plane diagram without crossings: one circle for each of its closed
curves, and no arrow. -/
theorem isGaussDiagramOf_circles (D : Khovanov.PlaneDiagram) (h : D.crossings = ∅) :
    (circles D.n).IsGaussDiagramOf D := by
  refine ⟨fun p => p.1.elim0, fun p => p.1.elim0, fun p => p.1.elim0, fun i s _ => ?_,
    fun a => a.elim0, fun p => p.1.elim0, ?_⟩
  · simp only [h, Set.mem_empty_iff_false, Set.mem_range, Prod.exists, false_iff, not_exists]
    exact fun a => a.elim0
  · have : {i : Fin D.n | ∀ p : Fin (circles D.n).m × Bool,
        ((p.1.elim0 : Fin D.n × ℝ)).1 ≠ i} = Set.univ :=
      Set.eq_univ_of_forall fun i p => p.1.elim0
    rw [this, Set.ncard_univ, Nat.card_fin]
    rfl

/-! ### Deletions and isomorphisms -/

/-- A diagram isomorphic to the one that a deletion leaves is left by the same deletion. -/
theorem isDeletion_of_isIso_right {A B C : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (h : A.IsDeletion S B) (h' : IsIso B C) : A.IsDeletion S C := by
  have hc := h'.numCircles_eq
  obtain ⟨e, hr, hs, hn, hcirc⟩ := h
  obtain ⟨σ, hs', hn', -⟩ := h'
  have hσ : ∀ p : Fin C.m × Bool, Prod.map σ id (Prod.map σ.symm id p) = p := fun p => by
    ext <;> simp
  refine ⟨σ.symm.toEmbedding.trans e, ?_, fun a => ?_, fun p q => ?_, hc.symm.trans hcirc⟩
  · rw [← hr]
    exact σ.symm.surjective.range_comp e
  · rw [Function.Embedding.trans_apply, ← hs, Equiv.coe_toEmbedding, ← hs', σ.apply_symm_apply]
  · have h1 : C.next p = q ↔ B.next (Prod.map σ.symm id p) = Prod.map σ.symm id q := by
      have h2 := hn' (Prod.map σ.symm id p)
      rw [hσ] at h2
      rw [h2]
      constructor
      · rintro rfl
        ext <;> simp
      · intro h3
        rw [h3, hσ]
    exact h1.trans (hn _ _)

/-- An isomorphism carries a deletion along. -/
theorem isDeletion_of_isIso_left {A A' B : LinkGaussDiagram} {S : Finset (Fin A.m)}
    (σ : Fin A.m ≃ Fin A'.m) (hs' : ∀ a, A'.sign (σ a) = A.sign a)
    (hn' : ∀ p, A'.next (Prod.map σ id p) = Prod.map σ id (A.next p)) (hf : A.free = A'.free)
    (h : A.IsDeletion S B) : A'.IsDeletion (S.map σ.toEmbedding) B := by
  have hc := IsIso.numCircles_eq ⟨σ, hs', hn', hf⟩
  obtain ⟨e, hr, hs, hn, hcirc⟩ := h
  have hpow : ∀ (k : ℕ) p, (A'.next ^ k) (Prod.map σ id p) = Prod.map σ id ((A.next ^ k) p) := by
    intro k p
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hn']
  have hinj : Function.Injective (Prod.map σ (id : Bool → Bool)) :=
    Function.Injective.prodMap σ.injective Function.injective_id
  refine ⟨e.trans σ.toEmbedding, ?_, fun a => (hs a).trans (hs' _).symm, fun p q => ?_,
    hcirc.trans hc⟩
  · have : Set.range (e.trans σ.toEmbedding) = σ '' Set.range e := Set.range_comp σ e
    rw [this, hr, Finset.coe_compl, Finset.coe_compl, Finset.coe_map,
      Set.image_compl_eq σ.bijective]
    rfl
  · refine (hn p q).trans (exists_congr fun k => and_congr_right fun _ => and_congr ?_ ?_)
    · have h1 := hpow k (Prod.map e id p)
      constructor
      · intro h2
        rw [h2] at h1
        exact h1
      · intro h2
        exact hinj (h1.symm.trans h2)
    · refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => ?_
      have h1 := hpow j (Prod.map e id p)
      have h2 : ((A'.next ^ j) (Prod.map (e.trans σ.toEmbedding) id p)).1 =
          σ ((A.next ^ j) (Prod.map e id p)).1 := congrArg Prod.fst h1
      rw [h2]
      simp

/-! ### The first move -/

/-- The first move deletes one arrow. -/
theorem IsFirstMove.m_add_one {A B : LinkGaussDiagram} (h : IsFirstMove A B) : B.m + 1 = A.m := by
  obtain ⟨a, -, h⟩ := h
  simpa using h.m_add_card

/-- The first move keeps the number of circles. -/
theorem IsFirstMove.numCircles_eq {A B : LinkGaussDiagram} (h : IsFirstMove A B) :
    B.numCircles = A.numCircles := by
  obtain ⟨a, -, -, -, -, -, h⟩ := h
  exact h

/-- The first move changes the sum of the signs by the sign of the arrow. -/
theorem IsFirstMove.exists_sum_sign {A B : LinkGaussDiagram} (h : IsFirstMove A B) :
    ∃ ε : ℤˣ, ∑ b, (B.sign b : ℤ) + ε = ∑ a, (A.sign a : ℤ) := by
  obtain ⟨a, -, h⟩ := h
  exact ⟨A.sign a, by simpa using h.sum_sign⟩

/-- The first move does not depend on the numbering of the arrows. -/
theorem IsFirstMove.of_isIso {A A' B B' : LinkGaussDiagram} (h : IsFirstMove A B)
    (hA : IsIso A A') (hB : IsIso B B') : IsFirstMove A' B' := by
  obtain ⟨a, hadj, h⟩ := h
  obtain ⟨σ, hs, hn, hf⟩ := hA
  refine ⟨σ a, ?_, ?_⟩
  · have key : ∀ p q, A.next p = q → A'.next (Prod.map σ id p) = Prod.map σ id q := by
      rintro p _ rfl
      exact hn p
    exact hadj.imp (key _ _) (key _ _)
  · have h1 := isDeletion_of_isIso_left σ hs hn hf (isDeletion_of_isIso_right h hB)
    rwa [Finset.map_singleton] at h1

/-- A circle with one kink, of either sign, becomes a circle without arrows. -/
theorem isFirstMove_kink (s : ℤˣ) : IsFirstMove (kink s) (circles 1) := by
  rw [← unlink_eq_circles]
  exact ⟨0, by unfold Adjacent; decide +revert, isDeletion_kink s⟩

/-- A kink on the trefoil is removed, whatever its sign and whether its tail or its head comes
first along the knot. -/
theorem isFirstMove_kinkedTrefoil (s t : ℤˣ) (d : Bool) :
    IsFirstMove (kinkedTrefoil s t d) (trefoil s) :=
  (move_kinkedTrefoil s t d).of_m_add_one rfl

/-- The trefoil diagram itself admits no first move, as no arrow has adjacent ends. -/
theorem not_isFirstMove_trefoil (s : ℤˣ) (B : LinkGaussDiagram) : ¬ IsFirstMove (trefoil s) B := by
  rintro ⟨a, h, -⟩
  exact not_adjacent_trefoil s a h

/-- An arrow between two circles is not removed, although each of its ends is alone on its
circle. -/
theorem not_isFirstMove_virtualHopf (s : ℤˣ) (B : LinkGaussDiagram) :
    ¬ IsFirstMove (virtualHopf s) B := by
  rintro ⟨a, h, -⟩
  unfold Adjacent at h
  clear B
  revert h a
  decide +revert

/-- The move goes in the direction that deletes an arrow. -/
theorem not_isFirstMove_circles (n : ℕ) (B : LinkGaussDiagram) : ¬ IsFirstMove (circles n) B := by
  intro h
  have := h.m_add_one
  exact absurd this (Nat.succ_ne_zero _)

/-- The first move on Gauss diagrams with numbered circles is this one, up to a renumbering. -/
theorem isFirstMove_toLinkGauss_iff {n : ℕ} {D D' : GaussDiagramB n} :
    IsFirstMove D'.toLinkGauss D.toLinkGauss ↔
      ∃ E : GaussDiagramB n, E.Iso D ∧ GaussDiagramB.VirtualEquiv.IsOmega1Move E D' := by
  constructor
  · rintro ⟨a, hadj, h⟩
    obtain ⟨E, ι, hι, hE⟩ := exists_isSubdiagram D' {a}
    have h1 := GaussDiagramB.toLinkGauss_isDeletion_of_isSubdiagram hE (S := {a}) fun x => by
      rw [hι, not_not]
    refine ⟨E, iso_iff_isIso_toLinkGauss.2 (isIso_iff_isDeletion.2 (h1.unique h)), a, ι, ?_, hadj,
      hE⟩
    intro x
    rw [hι, Finset.mem_singleton]
  · rintro ⟨E, hE, a, ι, hι, hadj, h⟩
    refine IsFirstMove.of_isIso (A := D'.toLinkGauss) ⟨a, hadj, ?_⟩ (IsIso.refl _)
      (iso_iff_isIso_toLinkGauss.1 hE)
    exact GaussDiagramB.toLinkGauss_isDeletion_of_isSubdiagram h fun x => by
      rw [Finset.mem_singleton, hι x, not_not]

/-! ### The second move -/

/-- The second move deletes two arrows. -/
theorem IsSecondMove.m_add_two {A B : LinkGaussDiagram} (h : IsSecondMove A B) :
    B.m + 2 = A.m := by
  obtain ⟨a, b, hab, -, -, -, h⟩ := h
  simpa [Finset.card_pair hab] using h.m_add_card

/-- The second move keeps the number of circles. -/
theorem IsSecondMove.numCircles_eq {A B : LinkGaussDiagram} (h : IsSecondMove A B) :
    B.numCircles = A.numCircles := by
  obtain ⟨a, b, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- The second move keeps the sum of the signs. -/
theorem IsSecondMove.sum_sign {A B : LinkGaussDiagram} (h : IsSecondMove A B) :
    ∑ b, (B.sign b : ℤ) = ∑ a, (A.sign a : ℤ) := by
  obtain ⟨a, b, hab, hs, -, -, h⟩ := h
  have := h.sum_sign
  rw [Finset.sum_pair hab, hs] at this
  simpa using this

/-- The second move does not depend on the numbering of the arrows. -/
theorem IsSecondMove.of_isIso {A A' B B' : LinkGaussDiagram} (h : IsSecondMove A B)
    (hA : IsIso A A') (hB : IsIso B B') : IsSecondMove A' B' := by
  obtain ⟨a, b, hab, hsign, ht, hh, h⟩ := h
  obtain ⟨σ, hs, hn, hf⟩ := hA
  have key : ∀ p q, A.next p = q → A'.next (Prod.map σ id p) = Prod.map σ id q := by
    rintro p _ rfl
    exact hn p
  refine ⟨σ a, σ b, σ.injective.ne hab, by rw [hs, hs, hsign], ht.imp (key _ _) (key _ _),
    hh.imp (key _ _) (key _ _), ?_⟩
  have h1 := isDeletion_of_isIso_left σ hs hn hf (isDeletion_of_isIso_right h hB)
  rwa [Finset.map_insert, Finset.map_singleton] at h1

/-- Two arrows of opposite signs side by side on a circle, or crossing each other, are removed. -/
theorem isSecondMove_bigon_crossed (s : ℤˣ) :
    IsSecondMove (bigon s (-s)) (circles 1) ∧ IsSecondMove (crossed s (-s)) (circles 1) := by
  rw [← unlink_eq_circles]
  constructor
  · obtain ⟨a, b, h1, h2, h3⟩ := (move_bigon s).of_m_add_two rfl
    exact ⟨a, b, h1, by rw [h2, neg_neg], h3⟩
  · obtain ⟨a, b, h1, h2, h3⟩ := (move_crossed s).of_m_add_two rfl
    exact ⟨a, b, h1, by rw [h2, neg_neg], h3⟩

/-- One circle pushed over another is pulled back. -/
theorem isSecondMove_overlap_iff (s t : ℤˣ) :
    IsSecondMove (overlap s t) (circles 2) ↔ t = -s := by
  constructor
  · rintro ⟨a, b, hab, hs, -⟩
    revert hs hab a b
    decide +revert
  · rintro rfl
    rw [← unlink_eq_circles]
    obtain ⟨a, b, h1, h2, h3⟩ := (move_overlap s).of_m_add_two rfl
    exact ⟨a, b, h1, by rw [h2, neg_neg], h3⟩

/-- The tails have to be adjacent: two kinks are not removed together. -/
theorem not_isSecondMove_twoKinks (s t : ℤˣ) (B : LinkGaussDiagram) :
    ¬ IsSecondMove (twoKinks s t) B := by
  rintro ⟨a, b, hab, -, h, -⟩
  unfold Adjacent at h
  clear B
  revert h hab a b
  decide +revert

/-- The two arrows of a Hopf link are not removed, whatever their signs: they point in opposite
directions. -/
theorem not_isSecondMove_hopf (s t : ℤˣ) (B : LinkGaussDiagram) :
    ¬ IsSecondMove (ofWords 2 [[(0, false), (1, true)], [(0, true), (1, false)]] ![s, t] 0) B := by
  rintro ⟨a, b, hab, -, h, -⟩
  unfold Adjacent at h
  clear B
  revert h hab a b
  decide +revert

/-- The second move on Gauss diagrams with numbered circles is this one, up to a renumbering. -/
theorem isSecondMove_toLinkGauss_iff {n : ℕ} {D D' : GaussDiagramB n} :
    IsSecondMove D'.toLinkGauss D.toLinkGauss ↔
      ∃ E : GaussDiagramB n, E.Iso D ∧ GaussDiagramB.VirtualEquiv.IsOmega2Move E D' := by
  have hsign : ∀ u v : ℤˣ, u = -v ↔ u * v = -1 := by decide
  constructor
  · rintro ⟨a, b, hab, hs, ht, hh, h⟩
    obtain ⟨E, ι, hι, hE⟩ := exists_isSubdiagram D' {a, b}
    have h1 := GaussDiagramB.toLinkGauss_isDeletion_of_isSubdiagram hE (S := {a, b}) fun x => by
      rw [hι, not_not]
    refine ⟨E, iso_iff_isIso_toLinkGauss.2 (isIso_iff_isDeletion.2 (h1.unique h)), a, b, ι, hab, ?_,
      (hsign _ _).1 hs, ht, hh, hE⟩
    intro x
    rw [hι, Finset.mem_insert, Finset.mem_singleton, not_or]
  · rintro ⟨E, hE, a, b, ι, hab, hι, hs, ht, hh, h⟩
    refine IsSecondMove.of_isIso (A := D'.toLinkGauss) ⟨a, b, hab, (hsign _ _).2 hs, ht, hh, ?_⟩
      (IsIso.refl _) (iso_iff_isIso_toLinkGauss.1 hE)
    refine GaussDiagramB.toLinkGauss_isDeletion_of_isSubdiagram h fun x => ?_
    rw [Finset.mem_insert, Finset.mem_singleton, hι x]
    tauto

/-! ### The third move -/

/-- The exchange of ends is the one of `LinkGaussDiagram.Move`. -/
theorem exchange_eq {m : ℕ} (x : Fin 3 → Fin m) : exchange x = triangleSwap x := by
  unfold exchange
  rw [Equiv.swap_comm (x 1, false), Equiv.swap_comm (x 0, true)]

theorem isThirdMove_iff {A B : LinkGaussDiagram} :
    IsThirdMove A B ↔ ∃ x f, A.IsTriangle x f ∧ IsIso (A.triangleMove x) B := by
  unfold IsThirdMove
  simp only [exchange_eq]

/-- A triangle and the exchange on it are carried along by an isomorphism. -/
theorem isTriangle_of_isIso {A A' : LinkGaussDiagram} (σ : Fin A.m ≃ Fin A'.m)
    (hs : ∀ a, A'.sign (σ a) = A.sign a)
    (hn : ∀ p, A'.next (Prod.map σ id p) = Prod.map σ id (A.next p)) (hf : A.free = A'.free)
    {x : Fin 3 → Fin A.m} {f : Fin 3 → ℤˣ} (h : A.IsTriangle x f) :
    A'.IsTriangle (σ ∘ x) f ∧ IsIso (A.triangleMove x) (A'.triangleMove (σ ∘ x)) := by
  have key : ∀ p q, A.next p = q → A'.next (Prod.map σ id p) = Prod.map σ id q := by
    rintro p _ rfl
    exact hn p
  obtain ⟨hx, a1, a2, b1, b2, c1, c2, ε, e1, e2, e3⟩ := (isTriangle_iff A x f).1 h
  refine ⟨(isTriangle_iff A' (σ ∘ x) f).2 ⟨σ.injective.comp hx, fun h => key _ _ (a1 h),
    fun h => key _ _ (a2 h), fun h => key _ _ (b1 h), fun h => key _ _ (b2 h),
    fun h => key _ _ (c1 h), fun h => key _ _ (c2 h), ε, (hs _).trans e1, (hs _).trans e2,
    (hs _).trans e3⟩, σ, hs, fun p => ?_, hf⟩
  have hσ : Function.Injective (Prod.map σ (id : Bool → Bool)) :=
    Function.Injective.prodMap σ.injective Function.injective_id
  have hswap : ∀ p, triangleSwap (σ ∘ x) (Prod.map σ id p) = Prod.map σ id (triangleSwap x p) := by
    intro p
    have h1 : ∀ u v w : Fin A.m × Bool, Equiv.swap (Prod.map σ id u) (Prod.map σ id v)
        (Prod.map σ id w) = Prod.map σ id (Equiv.swap u v w) := fun u v w =>
      (hσ.map_swap _ _ _).symm
    show Equiv.swap (Prod.map σ id (x 2, false)) (Prod.map σ id (x 1, false))
      (Equiv.swap (Prod.map σ id (x 0, false)) (Prod.map σ id (x 2, true))
        (Equiv.swap (Prod.map σ id (x 1, true)) (Prod.map σ id (x 0, true)) (Prod.map σ id p))) = _
    rw [h1, h1, h1]
    rfl
  have hinv : ∀ {m : ℕ} {y : Fin 3 → Fin m}, Function.Injective y →
      (triangleSwap y)⁻¹ = triangleSwap y := fun hy =>
    inv_eq_of_mul_eq_one_left (triangleSwap_mul_self hy)
  show triangleSwap (σ ∘ x) (A'.next ((triangleSwap (σ ∘ x))⁻¹ (Prod.map σ id p))) =
    Prod.map σ id (triangleSwap x (A.next ((triangleSwap x)⁻¹ p)))
  rw [hinv (σ.injective.comp hx), hinv hx, hswap, hn, hswap]

/-- The third move does not depend on the numbering of the arrows. -/
theorem IsThirdMove.of_isIso {A A' B B' : LinkGaussDiagram} (h : IsThirdMove A B)
    (hA : IsIso A A') (hB : IsIso B B') : IsThirdMove A' B' := by
  obtain ⟨x, f, hx, h⟩ := isThirdMove_iff.1 h
  obtain ⟨σ, hs, hn, hf⟩ := hA
  obtain ⟨h1, h2⟩ := isTriangle_of_isIso σ hs hn hf hx
  exact isThirdMove_iff.2 ⟨_, f, h1, h2.symm.trans (h.trans hB)⟩

/-- The third move is undone by a third move. -/
theorem IsThirdMove.symm {A B : LinkGaussDiagram} (h : IsThirdMove A B) : IsThirdMove B A := by
  obtain ⟨x, f, hx, h⟩ := isThirdMove_iff.1 h
  have h1 : IsThirdMove (A.triangleMove x) A :=
    isThirdMove_iff.2 ⟨x, -f, hx.triangleMove.1, by
      have := hx.triangleMove.2
      rw [this]
      exact IsIso.refl A⟩
  exact h1.of_isIso h (IsIso.refl A)

/-- The third move keeps the number of arrows and the number of circles. -/
theorem IsThirdMove.numCircles_eq {A B : LinkGaussDiagram} (h : IsThirdMove A B) :
    B.m = A.m ∧ B.numCircles = A.numCircles := by
  obtain ⟨x, f, hx, h⟩ := isThirdMove_iff.1 h
  refine ⟨?_, h.numCircles_eq.symm.trans hx.move.numCircles_eq⟩
  obtain ⟨σ, -⟩ := h
  simpa using (Fintype.card_congr σ).symm

/-- The third move keeps the sum of the signs. -/
theorem IsThirdMove.sum_sign {A B : LinkGaussDiagram} (h : IsThirdMove A B) :
    ∑ b, (B.sign b : ℤ) = ∑ a, (A.sign a : ℤ) := by
  obtain ⟨x, f, -, σ, hs, -⟩ := isThirdMove_iff.1 h
  exact (Fintype.sum_equiv σ _ _ fun a => by rw [hs]).symm

/-- The braid relation: the closure of `σ₁σ₂σ₁` becomes that of `σ₂σ₁σ₂`. -/
theorem isThirdMove_braid (s : ℤˣ) :
    IsThirdMove (braid121 fun _ => s) (braid212 fun _ => s) :=
  isThirdMove_iff.2 ⟨_, _, isTriangle_braid121 s, by
    rw [triangleMove_braid121]
    exact IsIso.refl _⟩

/-- With signs that no three strands in the plane have, there is no third move. -/
theorem not_isThirdMove_braid (s : ℤˣ) (B : LinkGaussDiagram) :
    ¬ IsThirdMove (braid121 ![s, s, -s]) B := by
  rintro ⟨x, f, h, -⟩
  exact not_isTriangle_braid121_of_sign s x f h

/-- No third move applies to the trefoil diagram. -/
theorem not_isThirdMove_trefoil (s : ℤˣ) (B : LinkGaussDiagram) : ¬ IsThirdMove (trefoil s) B := by
  rintro ⟨x, f, h, -⟩
  exact not_isTriangle_trefoil s x f h

/-- The third move on Gauss diagrams with numbered circles is this one, up to a renumbering. -/
theorem isThirdMove_toLinkGauss_iff {n : ℕ} {D D' : GaussDiagramB n} :
    IsThirdMove D.toLinkGauss D'.toLinkGauss ↔
      ∃ E : GaussDiagramB n, GaussDiagramB.VirtualEquiv.IsOmega3Move D E ∧ E.Iso D' := by
  -- the exchange of ends, followed by a renumbering `σ`, is an isomorphism onto the new diagram
  have key : ∀ (E : GaussDiagramB n) (x : Fin 3 → Fin D.arrows) (σ : Fin D.arrows ≃ Fin E.arrows),
      Function.Injective x →
      (∀ i, E.circle i =
        (D.circle i).map (Prod.map σ id ∘ GaussDiagramB.triangleSwap (x 2) (x 1) (x 0))) →
      (∀ a, E.sign (σ a) = D.sign a) → IsIso (D.toLinkGauss.triangleMove x) E.toLinkGauss := by
    intro E x σ hx hc hs
    have hswap : triangleSwap x = GaussDiagramB.triangleSwap (x 2) (x 1) (x 0) := by
      unfold triangleSwap GaussDiagramB.triangleSwap GaussDiagramB.tail GaussDiagramB.head
      rw [Equiv.swap_comm (x 0, false)]
    refine ⟨σ, hs, fun p => ?_, ?_⟩
    · have h1 := GaussDiagramB.next_apply_of_circle_map (D := D) (D' := E) _
        (fun i => ⟨i, hc i⟩) ((triangleSwap x)⁻¹ p)
      rw [← hswap] at h1
      have h2 : triangleSwap x ((triangleSwap x)⁻¹ p) = p := Equiv.apply_symm_apply _ p
      simp only [Function.comp_apply, h2] at h1
      exact h1
    · have h1 : ∀ i, (E.circle i).length = (D.circle i).length := by
        intro i
        rw [hc i]
        induction D.circle i using Quotient.inductionOn' with
        | h l => exact List.length_map _
      show (Finset.univ.filter fun i => (D.circle i).length = 0).card =
        (Finset.univ.filter fun i => (E.circle i).length = 0).card
      simp only [h1]
  constructor
  · intro h
    obtain ⟨x, f, hx, h⟩ := isThirdMove_iff.1 h
    obtain ⟨hinj, a1, a2, b1, b2, c1, c2, ε, e1, e2, e3⟩ := (isTriangle_iff _ x f).1 hx
    have hne : ∀ {i j : Fin 3}, i ≠ j → x i ≠ x j := fun hij => hinj.ne hij
    have hfollows : ∀ {u v : ℤˣ} {p q : Fin D.arrows × Bool}, v = u → (u = 1 → D.next p = q) →
        (u = -1 → D.next q = p) → D.Follows v p q := by
      intro u v p q hv h1 h2
      rw [hv]
      exact (Int.units_eq_one_or u).imp (fun hu => ⟨hu, h1 hu⟩) (fun hu => ⟨hu, h2 hu⟩)
    have hsign : ∀ ε f₀ f₁ f₂ : ℤˣ, f₂ * (-ε * f₀ * f₁) * (-ε * f₁ * f₂) = f₀ ∧
        f₂ * (-ε * f₀ * f₁) * (ε * f₀ * f₂) = -f₁ := by decide
    let τ := GaussDiagramB.triangleSwap (x 2) (x 1) (x 0)
    let E : GaussDiagramB n :=
      { arrows := D.arrows
        circle := fun i => (D.circle i).map τ
        nodup := fun i => by
          have h1 := D.nodup i
          revert h1
          induction D.circle i using Quotient.inductionOn' with
          | h l => exact List.Nodup.map τ.injective
        mem_iff := fun e => by
          obtain ⟨i, hi⟩ := D.mem_iff (τ⁻¹ e)
          refine ⟨i, fun j => ?_⟩
          rw [← hi j, Cycle.mem_map]
          exact ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun hp => ⟨_, hp, by simp⟩⟩
        sign := D.sign }
    have hc : ∀ i, E.circle i = (D.circle i).map (Prod.map (Equiv.refl (Fin D.arrows)) id ∘ τ) :=
      fun i => rfl
    have h0 : f 2 * D.sign (x 2) * D.sign (x 0) = f 0 := by
      rw [show D.sign (x 2) = _ from e1, show D.sign (x 0) = _ from e3]
      exact (hsign _ _ _ _).1
    have h1 : f 2 * D.sign (x 2) * D.sign (x 1) = -f 1 := by
      rw [show D.sign (x 2) = _ from e1, show D.sign (x 1) = _ from e2]
      exact (hsign _ _ _ _).2
    refine ⟨E, ⟨x 2, x 1, x 0, f 2, Equiv.refl _, hne (by decide), hne (by decide),
      hne (by decide), hfollows h0 a1 a2,
      hfollows h1 (fun h => b2 (neg_eq_iff_eq_neg.1 h)) (fun h => b1 (neg_injective h)),
      hfollows rfl c1 c2, hc, fun _ => rfl⟩, iso_iff_isIso_toLinkGauss.2 ?_⟩
    exact (key E x (Equiv.refl _) hinj hc fun _ => rfl).symm.trans h
  · rintro ⟨E, ⟨a, b, c, o, σ, hab, hac, hbc, h₁, h₂, h₃, hc, hs⟩, hE⟩
    have hT := GaussDiagramB.toLinkGauss_isTriangle hab hac hbc h₁ h₂ h₃
    exact isThirdMove_iff.2 ⟨_, _, hT, (key E ![c, b, a] σ hT.2.1 hc hs).trans
      (iso_iff_isIso_toLinkGauss.1 hE)⟩

/-! ### Virtual links -/

/-- One step between Gauss diagrams is an isomorphism or one of the three moves. -/
theorem isIso_or_isMove_of_move {A B : LinkGaussDiagram} (h : A.Move B) :
    IsIso A B ∨ IsFirstMove A B ∨ IsSecondMove A B ∨ IsThirdMove A B := by
  rcases (move_iff A B).1 h with h | h | ⟨a, b, h1, h2, h3⟩ | ⟨x, f, hx, rfl⟩
  · exact Or.inl (isIso_iff_isDeletion.2 h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, h1, by rw [h2, neg_neg], h3⟩))
  · exact Or.inr (Or.inr (Or.inr (isThirdMove_iff.2 ⟨x, f, hx, IsIso.refl _⟩)))

/-- Virtual links are Gauss diagrams up to isomorphism and the three moves. -/
theorem virtualLink_mk_eq_iff (A B : LinkGaussDiagram) :
    (Quot.mk _ A : VirtualLink) = Quot.mk _ B ↔
      Relation.EqvGen (fun A B => IsIso A B ∨ IsFirstMove A B ∨ IsSecondMove A B ∨ IsThirdMove A B)
        A B := by
  refine Quot.eq.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact h.mono fun _ _ => isIso_or_isMove_of_move
  · induction h with
    | rel A B h =>
      rcases h with h | h | ⟨a, b, h1, h2, h3⟩ | h
      · exact Relation.EqvGen.rel _ _ (Or.inl (isIso_iff_isDeletion.1 h))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inl h))
      · exact Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨a, b, h1, by rw [h2, neg_neg], h3⟩)))
      · obtain ⟨x, f, hx, h⟩ := isThirdMove_iff.1 h
        exact (Relation.EqvGen.rel _ _ hx.move).trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inl (isIso_iff_isDeletion.1 h)))
    | refl A => exact Relation.EqvGen.refl _
    | symm A B _ ih => exact ih.symm
    | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'

end Published3.GaussDiagram
