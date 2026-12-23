/-
Tests for webs in labelled graphs and for adjacent faces.
-/
import Canon.Published2.LabelledWeb
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests for `Published2.LabelledWeb`

* Two positive vertices joined by three of their four edges span a web; one of them alone does not,
  nor does a set with vertices of both signs or without vertices. A vertex with a loop is a web.
* Some label never leads out of a web. The condition on a web is the one that the theorem on great
  webs puts on a set of edges.
* The dual of the theta graph is a triangle, in which an edge joins the two faces beside it. Regions
  are reached by steps between adjacent faces.
-/

namespace Published2.LabelledWeb.Sanity

open Knot

variable {V F : Type*} {m : ℕ}

section Web

/-- Two positive vertices `0` and `1`, joined by three edges, and a negative vertex `2` with a loop
and with one edge to each of them, drawn on the sphere. -/
def pairGraph : LabelledGraph (Fin 3) 4 where
  partner := Function.Involutive.toPerm (fun d =>
    if d = (0, 3) then (2, 1) else if d = (2, 1) then (0, 3) else
    if d = (1, 0) then (2, 0) else if d = (2, 0) then (1, 0) else
    if d = (2, 2) then (2, 3) else if d = (2, 3) then (2, 2) else (1 - d.1, 3 - d.2))
    (by unfold Function.Involutive; decide)
  partner_partner := by decide
  vertexSign v := if v = 2 then -1 else 1
  labelSign i := if i = 0 ∨ i = 2 then 1 else -1
  parity_rule := by decide

/-- Example. The positive vertices of `pairGraph` span a web: one edge leaves each of them. -/
theorem isWeb_pairGraph : IsWeb pairGraph {0, 1} := by
  refine ⟨⟨0, by simp⟩, by simp [pairGraph], ?_⟩
  have : {d : Fin 3 × ZMod 4 | d.1 ∈ ({0, 1} : Set (Fin 3)) ∧ (pairGraph.partner d).1 ∉
      ({0, 1} : Set (Fin 3))} = {(0, 3), (1, 0)} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert d
    decide
  rw [this, Set.encard_pair (by decide)]
  exact Nat.cast_lt.2 (by decide : (2 : ℕ) < 4)

/-- Non-example. The vertices of `pairGraph` do not all have the same sign, so together they do not
span a web, though no edge leaves them. -/
theorem not_isWeb_univ_pairGraph : ¬ IsWeb pairGraph Set.univ := fun h =>
  absurd (h.vertexSign_eq 0 trivial 2 trivial) (by decide)

/-- Non-example. The empty set is not a web. -/
theorem not_isWeb_empty (Γ : LabelledGraph V m) : ¬ IsWeb Γ ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- The vertices of a graph whose vertices have one sign span a web. -/
theorem isWeb_univ [Nonempty V] [NeZero m] {Γ : LabelledGraph V m}
    (h : ∀ v w, Γ.vertexSign v = Γ.vertexSign w) : IsWeb Γ Set.univ where
  nonempty := Set.univ_nonempty
  vertexSign_eq v _ w _ := h v w
  encard_lt := by simp [pos_of_ne_zero (NeZero.ne m)]

/-- A single vertex is a web exactly if it has a loop: otherwise its edges all leave it, one for
each label. -/
theorem isWeb_singleton_iff [NeZero m] {Γ : LabelledGraph V m} {v : V} :
    IsWeb Γ {v} ↔ ∃ i, (Γ.partner (v, i)).1 = v := by
  have hm : {d : V × ZMod m | d.1 = v}.encard = m := by
    have : {d : V × ZMod m | d.1 = v} = Prod.mk v '' Set.univ := by
      ext ⟨w, i⟩
      simp [eq_comm]
    rw [this, (Prod.mk_right_injective v).encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_zmod]
  constructor
  · intro h
    by_contra! hv
    refine (h.encard_lt.trans_eq hm.symm).ne (congrArg _ (Set.ext fun d => ?_))
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact hv d.2
  · rintro ⟨i, hi⟩
    refine ⟨⟨v, rfl⟩, by simp, (Set.Finite.encard_lt_encard ?_ ?_).trans_eq hm⟩
    · exact (Set.finite_of_encard_eq_coe hm).subset fun d hd => hd.1
    · exact ⟨fun d hd => hd.1, fun h => (h (show (v, i) ∈ _ from rfl)).2 hi⟩

/-- Some label never leads out of a web: the edge with this label at a vertex of the web ends in the
web again. So one can run along edges of this label for ever. -/
theorem exists_label_of_isWeb {Γ : LabelledGraph V m} {L : Set V} (h : IsWeb Γ L) :
    ∃ i, ∀ v ∈ L, (Γ.partner (v, i)).1 ∈ L := by
  by_contra! hL
  choose v hv hout using hL
  refine h.encard_lt.not_ge ?_
  have hinj : Function.Injective fun i : ZMod m => (v i, i) := fun i j hij => (Prod.ext_iff.1 hij).2
  have hm : (m : ℕ∞) ≤ (Set.univ : Set (ZMod m)).encard := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : NeZero m := ⟨hm.ne'⟩
      rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_zmod]
  rw [← hinj.encard_image] at hm
  refine hm.trans (Set.encard_le_encard ?_)
  rintro _ ⟨i, -, rfl⟩
  exact ⟨hv i, hout i⟩

/-- Comparison with the theorem on great webs, which speaks of a set `A` of edges between vertices
of `L` that leaves out fewer than `m` endpoints at `L`. -/
theorem isWeb_iff_exists_edges [Finite V] [NeZero m] {Γ : LabelledGraph V m} {L : Set V} :
    IsWeb Γ L ↔ L.Nonempty ∧ (∀ v ∈ L, ∀ w ∈ L, Γ.vertexSign v = Γ.vertexSign w) ∧
      ∃ A : Set (V × ZMod m), (∀ d ∈ A, Γ.partner d ∈ A) ∧ (∀ d ∈ A, d.1 ∈ L) ∧
        {d : V × ZMod m | d.1 ∈ L ∧ d ∉ A}.ncard < m := by
  have hfin (s : Set (V × ZMod m)) : s.encard < m ↔ s.ncard < m := by
    rw [← (Set.toFinite s).cast_ncard_eq, Nat.cast_lt]
  constructor
  · intro h
    refine ⟨h.nonempty, h.vertexSign_eq, {d | d.1 ∈ L ∧ (Γ.partner d).1 ∈ L}, fun d hd =>
      ⟨hd.2, by rw [Γ.partner_partner]; exact hd.1⟩, fun d hd => hd.1, ?_⟩
    convert (hfin _).1 h.encard_lt using 2
    ext d
    simp only [Set.mem_ofPred_eq, not_and, and_congr_right_iff]
    exact fun hd => ⟨fun h => h hd, fun h _ => h⟩
  · rintro ⟨h0, h1, A, hA, hL, h⟩
    refine ⟨h0, h1, ((Set.encard_le_encard fun d hd => ?_).trans_lt ((hfin _).2 h))⟩
    exact ⟨hd.1, fun hdA => hd.2 (hL _ (hA d hdA))⟩

end Web

section Faces

/-- The theta graph on the sphere: a positive and a negative vertex joined by three edges. The face
between the edges `i` and `i + 1` is named `i`. -/
def theta : LabelledGraph Bool 3 where
  partner := Function.Involutive.toPerm (fun d => (!d.1, d.2))
    (by unfold Function.Involutive; decide)
  partner_partner := by decide
  vertexSign v := if v then 1 else -1
  labelSign _ := 1
  parity_rule := by decide

/-- Example. The edge `1` of the theta graph has the faces `0` and `1` beside it, and only these are
adjacent across it. -/
theorem areAdjacentAcross_theta (a b : ZMod 3) :
    AreAdjacentAcross theta Prod.snd {(true, 1)} a b ↔ a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
  simp only [AreAdjacentAcross, LabelledGraph.Crosses, Set.mem_singleton_iff, exists_eq_left]
  revert a b
  decide

/-- Example. The dual of the theta graph is a triangle: two faces are adjacent exactly if they
differ. -/
theorem areAdjacentAcross_univ_theta (a b : ZMod 3) :
    AreAdjacentAcross theta Prod.snd Set.univ a b ↔ a ≠ b := by
  simp only [AreAdjacentAcross, LabelledGraph.Crosses, Set.mem_univ, true_and]
  revert a b
  decide

/-- Adjacency is symmetric. -/
theorem areAdjacentAcross_comm {Γ : LabelledGraph V m} {face : V × ZMod m → F}
    {B : Set (V × ZMod m)} {a b : F} :
    AreAdjacentAcross Γ face B a b ↔ AreAdjacentAcross Γ face B b a :=
  or_comm

/-- For a set that holds both ends of its edges one direction is enough, as the other end of an edge
has the two faces in the other order. -/
theorem areAdjacentAcross_iff_crosses {Γ : LabelledGraph V m} {face : V × ZMod m → F}
    (hface : Γ.IsFaceMap face) {B : Set (V × ZMod m)} (hB : ∀ d ∈ B, Γ.partner d ∈ B) {a b : F} :
    AreAdjacentAcross Γ face B a b ↔ Γ.Crosses face B a b := by
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro ⟨d, hd, rfl, rfl⟩
  refine ⟨Γ.partner d, hB d hd, ?_, hface d⟩
  rw [hface, Γ.partner_partner]

/-- It does not matter which end of an edge is used to name it. -/
theorem areAdjacentAcross_image_partner {Γ : LabelledGraph V m} {face : V × ZMod m → F}
    (hface : Γ.IsFaceMap face) {B : Set (V × ZMod m)} {a b : F} :
    AreAdjacentAcross Γ face (Γ.partner '' B) a b ↔ AreAdjacentAcross Γ face B a b := by
  have (a b : F) : Γ.Crosses face (Γ.partner '' B) a b ↔ Γ.Crosses face B b a := by
    simp only [LabelledGraph.Crosses, Set.exists_mem_image]
    refine exists_congr fun d => and_congr_right fun _ => ?_
    rw [hface, Γ.partner_partner, ← hface, and_comm]
  exact (or_congr (this a b) (this b a)).trans or_comm

/-- Two faces lie in one region of the surface cut along `A` exactly if steps between faces that are
adjacent across other edges lead from one to the other. -/
theorem sameRegion_iff_reflTransGen {Γ : LabelledGraph V m} {face : V × ZMod m → F}
    {A : Set (V × ZMod m)} {a b : F} :
    Γ.SameRegion face A a b ↔ Relation.ReflTransGen (AreAdjacentAcross Γ face Aᶜ) a b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact .single (.inl h)
    | refl a => exact .refl
    | symm a b _ h =>
      have : Std.Symm (AreAdjacentAcross Γ face Aᶜ) := ⟨fun a b => areAdjacentAcross_comm.1⟩
      exact Std.Symm.symm _ _ h
    | trans a b c _ _ h h' => exact h.trans h'
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans _ _ _ (h.elim (.rel _ _) fun h => .symm _ _ (.rel _ _ h))

end Faces

end Published2.LabelledWeb.Sanity
