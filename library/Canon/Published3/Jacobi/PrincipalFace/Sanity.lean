/-
Tests for the principal faces with a vertex on the knot.
-/
import Canon.Published3.Jacobi.KnotFace.Sanity
import Canon.Published3.Jacobi.PrincipalFace

/-!
# Tests for `Canon.Published3.Jacobi.PrincipalFace`

* the colliding vertices and the anchor, also for the last point on the knot;
* a face with these two colliding vertices and this anchor is one of the two;
* the open face: the vector of the second vertex in the screen is not zero, and the points of the
  other vertices are distinct;
* on the face where a free point meets the knot, every nonzero vector is one of the screen.
-/

noncomputable section

namespace Published3.PrincipalFaceSanity

open Jacobi.Diagram KnotFaceSanity

variable {t s : ℕ} {γ : ℝ → Space} {c : (Fin s → ℝ) × (Fin t → Space)}

/-- Value: of three points on the knot, the first two collide, or the last one and the first. -/
theorem legPair_one_three :
    (KnotFace.legPair 1 (by norm_num) (0 : Fin 3)).colliding = {Sum.inr 0, Sum.inr 1} ∧
      (KnotFace.legPair 1 (by norm_num) (0 : Fin 3)).anchor = Sum.inr 0 ∧
      (KnotFace.legPair 1 (by norm_num) (2 : Fin 3)).colliding = {Sum.inr 2, Sum.inr 0} ∧
      (KnotFace.legPair 1 (by norm_num) (2 : Fin 3)).anchor = Sum.inr 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Value: the second of two free points collides with the first of three points on the knot. -/
theorem legVertex_one_zero :
    (KnotFace.legVertex (1 : Fin 2) (0 : Fin 3)).colliding = {Sum.inl 1, Sum.inr 0} ∧
      (KnotFace.legVertex (1 : Fin 2) (0 : Fin 3)).anchor = Sum.inr 0 := by
  constructor <;> decide

/-- Value: for two points on the knot and one free point this is the face where the free point
stays away. -/
theorem legPair_eq_chordFace : KnotFace.legPair 1 le_rfl (0 : Fin 2) = chordFace := rfl

/-- Property: on a principal face exactly two vertices collide. -/
theorem card_colliding (v : Fin t) (l : Fin s) : (KnotFace.legVertex v l).colliding.card = 2 :=
  Finset.card_pair (by simp)

/-- Property: on a principal face exactly two vertices collide. -/
theorem card_colliding_legPair [NeZero s] (h : 2 ≤ s) (l : Fin s) :
    (KnotFace.legPair t h l).colliding.card = 2 :=
  Finset.card_pair (by simpa using (show s ≠ 1 by omega))

/-- Property: a face is given by its colliding vertices and its anchor. -/
theorem eq_of_colliding_eq {F G : KnotFace t s} (h : F.colliding = G.colliding)
    (ha : F.anchor = G.anchor) : F = G := by
  obtain ⟨A, _, a, _, _⟩ := F
  obtain ⟨B, _, b, _, _⟩ := G
  obtain rfl : A = B := h
  obtain rfl : a = b := ha
  rfl

/-- Property: every face on which just one free point and one point on the knot collide is of this
kind. -/
theorem eq_legVertex {F : KnotFace t s} {v : Fin t} {l : Fin s}
    (h : F.colliding = {Sum.inl v, Sum.inr l}) : F = KnotFace.legVertex v l := by
  refine eq_of_colliding_eq (h.trans (Finset.pair_comm _ _)) ?_
  obtain ⟨m, hm⟩ := Sum.isRight_iff.1 (F.isRight_anchor l (h ▸ by simp))
  have := F.anchor_mem
  rw [h, hm] at this
  exact hm.trans (congrArg Sum.inr (by simpa using this))

/-- The open face when one vertex collides with the anchor. -/
theorem mem_domain_pair {F : KnotFace t s} {w : Fin t ⊕ Fin s} (hw : w ≠ F.anchor)
    (hF : F.colliding = {F.anchor, w}) :
    c ∈ F.domain γ ↔ F.screen γ c w ≠ 0 ∧ Set.InjOn (knotPosition γ c) {w}ᶜ := by
  have hwF : w ∈ F.colliding := hF ▸ by simp
  have h0 : F.screen γ c F.anchor = 0 := screen_of_eq fun h => h.2 rfl
  have hF' : ∀ v, v ≠ w → v ∈ F.colliding → v = F.anchor := fun v hv h => by
    rw [hF, Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_right hv
  have hc : ∀ v, v ≠ w → F.collapsed γ c v = knotPosition γ c v := fun v hv => by
    rw [KnotFace.collapsed]
    split_ifs with h
    · rw [hF' v hv h]
    · rfl
  have hcw : F.collapsed γ c w = F.collapsed γ c F.anchor := by
    rw [KnotFace.collapsed, KnotFace.collapsed, if_pos hwF, if_pos F.anchor_mem]
  constructor
  · intro h
    refine ⟨fun h' => hw (h.2 hwF F.anchor_mem (h'.trans h0.symm)), fun u hu v hv huv => ?_⟩
    rcases h.1 u v (by rwa [hc u hu, hc v hv]) with h' | h'
    · exact h'
    · exact (hF' u hu h'.1).trans (hF' v hv h'.2).symm
  · intro ⟨h, h'⟩
    have key : ∀ v, F.collapsed γ c w = F.collapsed γ c v → w = v ∨ v ∈ F.colliding := by
      intro v hv
      by_cases hvw : v = w
      · exact Or.inl hvw.symm
      · rw [hcw, hc _ hw.symm, hc v hvw] at hv
        exact Or.inr (h' hw.symm hvw hv ▸ F.anchor_mem)
    refine ⟨fun u v huv => ?_, fun u hu v hv huv => ?_⟩
    · by_cases hu : u = w
      · subst hu
        exact (key v huv).imp id fun h => ⟨hwF, h⟩
      by_cases hv : v = w
      · subst hv
        exact (key u huv.symm).imp Eq.symm fun h => ⟨h, hwF⟩
      · exact Or.inl (h' hu hv (by rwa [hc u hu, hc v hv] at huv))
    · rw [hF] at hu hv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · rfl
      · exact absurd (huv.symm.trans h0) h
      · exact absurd (huv.trans h0) h
      · rfl

/-- Property: the open face where two neighbouring points on the knot collide.  The second one is
not at the origin of the tangent line, and the points of the other vertices are distinct. -/
theorem mem_domain_legPair [NeZero s] (h : 2 ≤ s) (l : Fin s) :
    c ∈ (KnotFace.legPair t h l).domain γ ↔
      c.1 (l + 1) • deriv γ (c.1 l) ≠ 0 ∧ Set.InjOn (knotPosition γ c) {Sum.inr (l + 1)}ᶜ := by
  have hl : (Sum.inr (l + 1) : Fin t ⊕ Fin s) ≠ Sum.inr l := by
    simpa using (show s ≠ 1 by omega)
  rw [mem_domain_pair (F := KnotFace.legPair t h l) hl rfl, screen_of_ne]
  · rfl
  · exact ⟨by simp [KnotFace.legPair], hl⟩

/-- Property: on the face where a free point meets the knot, its vector in the screen is its
coordinate. -/
theorem screen_legVertex (v : Fin t) (l : Fin s) :
    (KnotFace.legVertex v l).screen γ c (Sum.inl v) = c.2 v :=
  screen_of_ne ⟨by simp [KnotFace.legVertex], by simp [KnotFace.legVertex]⟩

/-- Property: the open face where a free point meets the knot.  Its vector in the screen is any
vector other than zero, and the points of the other vertices are distinct. -/
theorem mem_domain_legVertex (v : Fin t) (l : Fin s) :
    c ∈ (KnotFace.legVertex v l).domain γ ↔
      c.2 v ≠ 0 ∧ Set.InjOn (knotPosition γ c) {Sum.inl v}ᶜ := by
  rw [mem_domain_pair (F := KnotFace.legVertex v l) (w := Sum.inl v) (by simp [KnotFace.legVertex])
    rfl, screen_legVertex]

end Published3.PrincipalFaceSanity

end
