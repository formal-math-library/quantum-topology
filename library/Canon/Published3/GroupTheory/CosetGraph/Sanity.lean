/-
Tests for the coset graph of a group.
-/
import Canon.Published3.GroupTheory.CosetGraph
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Tests for the coset graph of a group

The group acts on the coset graph, and two cosets are joined when their representatives differ by an
element of a double coset.  The graph is connected exactly when the subgroup and the set generate
the group.  For the trivial subgroup it is the Cayley graph, and for the stabiliser of a point and a
transposition it is a complete graph.
-/

namespace Published3

namespace CosetGraphSanity

open DoubleCoset MulAction

variable {G : Type*} [Group G] {L : Subgroup G} {S : Set G} {x y : G ⧸ L}

/-- The graph is not directed. -/
theorem AreJoinedCosets.symm (h : AreJoinedCosets L S x y) : AreJoinedCosets L S y x := by
  obtain ⟨g, s, hs, h⟩ := h
  exact ⟨g, s, hs, h.symm⟩

/-- The group acts on the graph. -/
theorem areJoinedCosets_smul_iff (a : G) :
    AreJoinedCosets L S (a • x) (a • y) ↔ AreJoinedCosets L S x y := by
  have key {a : G} {x y : G ⧸ L} (h : AreJoinedCosets L S x y) :
      AreJoinedCosets L S (a • x) (a • y) := by
    obtain ⟨g, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · exact ⟨a * g, s, hs, .inl ⟨rfl, by rw [mul_assoc]; rfl⟩⟩
    · exact ⟨a * g, s, hs, .inr ⟨rfl, by rw [mul_assoc]; rfl⟩⟩
  exact ⟨fun h => by simpa using key (a := a⁻¹) h, key⟩

/-- The cosets of `g` and `h` are joined when `g⁻¹ h` or its inverse lies in a double coset `L s
L`. -/
theorem areJoinedCosets_mk_iff (g h : G) : AreJoinedCosets L S g h ↔
    ∃ s ∈ S, g⁻¹ * h ∈ doubleCoset s L L ∨ h⁻¹ * g ∈ doubleCoset s L L := by
  have key (g h s : G) : g⁻¹ * h ∈ doubleCoset s L L ↔
      ∃ k : G, (g : G ⧸ L) = k ∧ (h : G ⧸ L) = (k * s : G) := by
    rw [mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, h'⟩
      refine ⟨g * a, (QuotientGroup.eq.2 (by simpa using ha)), QuotientGroup.eq.2 ?_⟩
      rw [inv_mul_eq_iff_eq_mul] at h'
      rw [h']
      simpa [mul_assoc] using hb
    · rintro ⟨k, h1, h2⟩
      refine ⟨g⁻¹ * k, QuotientGroup.eq.1 h1, (k * s)⁻¹ * h, QuotientGroup.eq.1 h2.symm, ?_⟩
      group
  simp only [AreJoinedCosets, key]
  constructor
  · rintro ⟨k, s, hs, h | h⟩
    exacts [⟨s, hs, .inl ⟨k, h⟩⟩, ⟨s, hs, .inr ⟨k, h⟩⟩]
  · rintro ⟨s, hs, ⟨k, h⟩ | ⟨k, h⟩⟩
    exacts [⟨k, s, hs, .inl h⟩, ⟨k, s, hs, .inr h⟩]

/-- For the trivial subgroup this is the **Cayley graph** of the set. -/
theorem areJoinedCosets_bot_iff (g h : G) : AreJoinedCosets (⊥ : Subgroup G) S g h ↔
    ∃ s ∈ S, h = g * s ∨ g = h * s := by
  simp [areJoinedCosets_mk_iff, mem_doubleCoset, inv_mul_eq_iff_eq_mul]

/-- The graph is **connected** exactly when the subgroup and the set generate the group. -/
theorem connected_iff : (∀ x y : G ⧸ L, Relation.ReflTransGen (AreJoinedCosets L S) x y) ↔
    L ⊔ Subgroup.closure S = ⊤ := by
  constructor
  · refine fun h => (Subgroup.eq_top_iff' _).2 fun g => ?_
    have key (x : G ⧸ L) (hx : Relation.ReflTransGen (AreJoinedCosets L S) ((1 : G) : G ⧸ L) x) :
        ∀ g : G, (g : G ⧸ L) = x → g ∈ L ⊔ Subgroup.closure S := by
      have hL {a b : G} (h : (a : G ⧸ L) = b) (ha : a ∈ L ⊔ Subgroup.closure S) :
          b ∈ L ⊔ Subgroup.closure S := by
        simpa using mul_mem ha (Subgroup.mem_sup_left (QuotientGroup.eq.1 h))
      induction hx with
      | refl => exact fun g hg => hL hg.symm (one_mem _)
      | tail _ hxy ih =>
        obtain ⟨k, s, hs, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
        · exact fun g hg => hL hg.symm
            (mul_mem (ih k rfl) (Subgroup.mem_sup_right (Subgroup.subset_closure hs)))
        · refine fun g hg => hL hg.symm ?_
          simpa using mul_mem (ih (k * s) rfl)
            (inv_mem (Subgroup.mem_sup_right (Subgroup.subset_closure hs)))
    exact key _ (h _ _) g rfl
  · intro h
    have hlift (a : G) {x y : G ⧸ L} (hxy : Relation.ReflTransGen (AreJoinedCosets L S) x y) :
        Relation.ReflTransGen (AreJoinedCosets L S) (a • x) (a • y) :=
      hxy.lift (a • ·) fun _ _ h => (areJoinedCosets_smul_iff a).2 h
    have key (g : G) : Relation.ReflTransGen (AreJoinedCosets L S) ((1 : G) : G ⧸ L) g := by
      have hg : g ∈ Subgroup.closure (L ∪ S) := by
        rw [Subgroup.closure_union, Subgroup.closure_eq, h]
        exact Subgroup.mem_top g
      induction hg using Subgroup.closure_induction_left with
      | one => exact .refl
      | mul_left a ha b _ ih =>
        refine .trans ?_ (hlift a ih)
        rcases ha with ha | ha
        · rw [show a • ((1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L) from
            QuotientGroup.eq.2 (by simpa using ha)]
        · exact .single ⟨1, a, ha, .inl ⟨rfl, by simp⟩⟩
      | inv_mul_cancel a ha b _ ih =>
        refine .trans ?_ (hlift a⁻¹ ih)
        rcases ha with ha | ha
        · rw [show a⁻¹ • ((1 : G) : G ⧸ L) = ((1 : G) : G ⧸ L) from
            QuotientGroup.eq.2 (by simpa using ha)]
        · exact .single ⟨a⁻¹, a, ha, .inr ⟨by simp, by simp⟩⟩
    intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    simpa using hlift a (key (a⁻¹ * b))

/-- For the stabiliser of the point `a` and a transposition that moves `a`, all different cosets are
joined. -/
theorem areJoinedCosets_stabilizer_iff {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b)
    (g h : Equiv.Perm α) :
    AreJoinedCosets (stabilizer (Equiv.Perm α) a) {Equiv.swap a b} g h ↔ g a ≠ h a := by
  have key (g h : Equiv.Perm α) :
      (g : Equiv.Perm α ⧸ stabilizer (Equiv.Perm α) a) = h ↔ g a = h a := by
    rw [QuotientGroup.eq, mem_stabilizer_iff, Equiv.Perm.smul_def, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq, eq_comm]
  constructor
  · rintro ⟨k, s, rfl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ <;> rw [key] at h1 h2 <;> rw [h1, h2]
    · simpa using hab
    · simpa using hab.symm
  · intro hgh
    refine ⟨Equiv.swap (h a) (g b) * g, _, rfl, .inl ⟨(key _ _).2 ?_, (key _ _).2 ?_⟩⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hgh (g.injective.ne hab)]
    · simp

end CosetGraphSanity

end Published3
