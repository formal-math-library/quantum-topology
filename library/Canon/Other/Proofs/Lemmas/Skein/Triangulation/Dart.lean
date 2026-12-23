import Canon.Other.Proofs.Skein.ChekhovFock.Gluing
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.WellFounded
import Mathlib.Tactic.FinCases

/-!
# Sides of faces of a triangle gluing

A side of a face, or dart, is directed anticlockwise round its face. Given a set `M` of edges,
the other edges are treated as walls along which the surface is cut: two faces are linked when
they are joined across edges of `M`, a labelling gives the tail of a dart the label of its vertex,
and a height increases as one turns anticlockwise about a vertex, which is possible when all
vertices lie on the boundary.

## Main definitions

* `Canon.TriangleGluing.IsHeight`, `IsLabelling`: heights and vertex labellings.
* `Canon.TriangleGluing.Linked`: faces joined across edges of `M`.
* `Canon.TriangleGluing.HasTwoWalls`: every part of the cut surface has two sides on walls.
-/

namespace Canon.TriangleGluing

variable {E F : Type*}

/-- The next side of the same face, anticlockwise. -/
def nextSide (d : F × Fin 3) : F × Fin 3 :=
  (d.1, d.2 + 1)

@[simp] theorem nextSide_fst (d : F × Fin 3) : (nextSide d).1 = d.1 := rfl

@[simp] theorem nextSide_snd (d : F × Fin 3) : (nextSide d).2 = d.2 + 1 := rfl

/-- Going round a face three times returns to the first side. -/
@[simp] theorem nextSide_nextSide_nextSide (d : F × Fin 3) :
    nextSide (nextSide (nextSide d)) = d := by
  simp only [nextSide, add_assoc, show (1 : Fin 3) + (1 + 1) = 0 by decide, add_zero, Prod.mk.eta]

/-- A side differs from the next one. -/
theorem nextSide_ne (d : F × Fin 3) : nextSide d ≠ d := by
  obtain ⟨f, n⟩ := d
  fin_cases n <;> simp [nextSide]

/-- Passing to the next side is injective. -/
theorem nextSide_injective : Function.Injective (nextSide (F := F)) := fun d e h => by
  simpa using congrArg (fun x => nextSide (nextSide x)) h

variable (G : TriangleGluing E F) (M : Set E)

/-- Two different sides lie on one edge of `M`. -/
def Glued (a b : F × Fin 3) : Prop :=
  a ≠ b ∧ G.side a.1 a.2 = G.side b.1 b.2 ∧ G.side a.1 a.2 ∈ M

/-- A height on darts: it increases at each anticlockwise step about a vertex. -/
def IsHeight (r : F × Fin 3 → ℤ) : Prop :=
  ∀ a b, G.Glued Set.univ a b → r (nextSide a) < r b

/-- A labelling of darts by tail vertices of the surface cut along the edges outside `M`. -/
def IsLabelling {V : Type*} (v : F × Fin 3 → V) : Prop :=
  ∀ a b, G.Glued M a b → v (nextSide a) = v b

/-- Two faces are linked when they are joined across edges of `M`. -/
def Linked : F → F → Prop :=
  Relation.EqvGen fun f g => ∃ a b, G.Glued M a b ∧ a.1 = f ∧ b.1 = g

/-- Each part of the surface cut along the edges outside `M` has two sides on such edges, that is
two segments of boundary. -/
def HasTwoWalls : Prop :=
  ∀ f, ∃ a b : F × Fin 3, a ≠ b ∧ G.Linked M f a.1 ∧ G.Linked M f b.1 ∧
    G.side a.1 a.2 ∉ M ∧ G.side b.1 b.2 ∉ M

variable {G M}

/-- Being glued is symmetric. -/
theorem Glued.symm {a b : F × Fin 3} (h : G.Glued M a b) : G.Glued M b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.1 ▸ h.2.2⟩

/-- Being glued is monotone in the set of edges. -/
theorem Glued.mono {M' : Set E} (hM : M ⊆ M') {a b : F × Fin 3} (h : G.Glued M a b) :
    G.Glued M' a b :=
  ⟨h.1, h.2.1, hM h.2.2⟩

/-- The two sides of an edge of `M` determine each other. -/
theorem Glued.unique {a b c : F × Fin 3} (h : G.Glued M a b) (h' : G.Glued M a c) : b = c := by
  by_contra hbc
  have h3 : ({a, b, c} : Set (F × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, h.1, h'.1, hbc, rfl⟩
  have hsub : ({a, b, c} : Set (F × Fin 3)) ⊆ {p | G.side p.1 p.2 = G.side a.1 a.2} := by
    rintro p (rfl | rfl | rfl)
    exacts [rfl, h.2.1.symm, h'.2.1.symm]
  have hfin : {p : F × Fin 3 | G.side p.1 p.2 = G.side a.1 a.2}.Finite :=
    Set.finite_of_ncard_ne_zero (by rcases G.ncard_incidences (G.side a.1 a.2) with h | h <;> omega)
  have := Set.ncard_le_ncard hsub hfin
  rcases G.ncard_incidences (G.side a.1 a.2) with h | h <;> omega

/-- A side on an edge of two incidences has a partner. -/
theorem exists_glued (hM : M ⊆ {e | G.IsInteriorEdge e}) {a : F × Fin 3}
    (ha : G.side a.1 a.2 ∈ M) : ∃ b, G.Glued M a b := by
  obtain ⟨x, y, hxy, hs⟩ := Set.ncard_eq_two.1 (hM ha)
  have mem : ∀ p, G.side p.1 p.2 = G.side a.1 a.2 ↔ p = x ∨ p = y := fun p => by
    simpa [incidences] using Set.ext_iff.1 hs p
  rcases (mem a).1 rfl with rfl | rfl
  · exact ⟨y, hxy, ((mem y).2 (Or.inr rfl)).symm, ha⟩
  · exact ⟨x, hxy.symm, ((mem x).2 (Or.inl rfl)).symm, ha⟩

/-- Labellings restrict to smaller sets of edges. -/
theorem IsLabelling.mono {M' : Set E} {V : Type*} {v : F × Fin 3 → V} (hv : G.IsLabelling M' v)
    (hM : M ⊆ M') : G.IsLabelling M v :=
  fun a b h => hv a b (h.mono hM)

/-- Faces linked across fewer edges are linked across more. -/
theorem Linked.mono {M' : Set E} (hM : M ⊆ M') {f g : F} (h : G.Linked M f g) :
    G.Linked M' f g :=
  by
  induction h with
  | rel x y h =>
    obtain ⟨a, b, hab, e⟩ := h
    exact .rel _ _ ⟨a, b, hab.mono hM, e⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A face is linked to itself. -/
theorem Linked.refl (f : F) : G.Linked M f f := Relation.EqvGen.refl f

/-- Being linked is symmetric. -/
theorem Linked.symm {f g : F} (h : G.Linked M f g) : G.Linked M g f := Relation.EqvGen.symm _ _ h

/-- Being linked is transitive. -/
theorem Linked.trans {f g k : F} (h : G.Linked M f g) (h' : G.Linked M g k) : G.Linked M f k :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Glued sides belong to linked faces. -/
theorem Glued.linked {a b : F × Fin 3} (h : G.Glued M a b) : G.Linked M a.1 b.1 :=
  Relation.EqvGen.rel _ _ ⟨a, b, h, rfl, rfl⟩

section Height

variable {r : F × Fin 3 → ℤ} (hr : G.IsHeight r)
include hr

/-- When there is a height, no face is glued to itself. -/
theorem IsHeight.fst_ne {a b : F × Fin 3} (h : G.Glued M a b) : a.1 ≠ b.1 := by
  intro e
  have h₁ := hr a b (h.mono (Set.subset_univ M))
  have h₂ := hr b a (h.symm.mono (Set.subset_univ M))
  obtain ⟨f, m⟩ := a
  obtain ⟨g, n⟩ := b
  obtain rfl : f = g := e
  have hmn : m ≠ n := fun e => h.1 (by rw [e])
  have key : n = m + 1 ∨ m = n + 1 := by
    revert hmn; fin_cases m <;> fin_cases n <;> decide
  rcases key with rfl | rfl
  · exact lt_irrefl _ h₁
  · exact lt_irrefl _ h₂

/-- Different sides of one face lie on different edges of `M`. -/
theorem IsHeight.side_nextSide_ne {a : F × Fin 3} (ha : G.side a.1 a.2 ∈ M) :
    G.side (nextSide a).1 (nextSide a).2 ≠ G.side a.1 a.2 := fun e =>
  hr.fst_ne (M := M) (a := a) (b := nextSide a) ⟨(nextSide_ne a).symm, e.symm, ha⟩ rfl

variable [Finite F] (hM : M ⊆ {e | G.IsInteriorEdge e})
include hM

/-- Turning anticlockwise about a vertex ends at a wall, without changing the label or the part. -/
theorem IsHeight.exists_wall (d : F × Fin 3) :
    ∃ w, G.side w.1 w.2 ∉ M ∧ G.Linked M d.1 w.1 ∧
      ∀ (V : Type*) (v : F × Fin 3 → V), G.IsLabelling M v → v d = v (nextSide w) := by
  have : IsStrictOrder (F × Fin 3) fun a b => r b < r a :=
    { irrefl := fun _ => lt_irrefl _, trans := fun _ _ _ h h' => h'.trans h }
  have wf : WellFounded fun a b => r b < r a := Finite.wellFounded_of_trans_of_irrefl _
  induction d using wf.induction with | _ d ih => ?_
  by_cases hd : G.side (nextSide (nextSide d)).1 (nextSide (nextSide d)).2 ∈ M
  · obtain ⟨b, hb⟩ := exists_glued hM hd
    have hlt := hr _ _ (hb.mono (Set.subset_univ M))
    rw [nextSide_nextSide_nextSide] at hlt
    obtain ⟨w, hw, hl, hv⟩ := ih b hlt
    refine ⟨w, hw, Linked.trans hb.linked hl, fun V v h => ?_⟩
    rw [← hv V v h, ← h _ _ hb, nextSide_nextSide_nextSide]
  · exact ⟨nextSide (nextSide d), hd, .refl _, fun V v _ => by rw [nextSide_nextSide_nextSide]⟩

end Height

end Canon.TriangleGluing
