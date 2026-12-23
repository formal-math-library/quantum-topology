/-
Laying lifts down one by one and taking them up again.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Lift

/-!
# Steps of a layering

A step lays a lift on two exposed sides and exposes its two other sides.  Seen through the gluing
of sides it is the step of taking the lift up from the other side.  Sequences of steps give
layerings.

## Main results

* `SpineCalculus.Realisation.IsLayStep.image`: steps reverse.
* `SpineCalculus.Realisation.isLayered_of_steps`: steps give a layering.
-/

noncomputable section

open Set Function Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold OnePoint

namespace SpineCalculus.Realisation

/-- The complement of two of four is two. -/
theorem exists_other_pair : ∀ {a a' : Fin 4}, a ≠ a' →
    ∃ b b', b ≠ b' ∧ ∀ c, (c ≠ a ∧ c ≠ a') ↔ (c = b ∨ c = b') := by
  decide

section Steps

variable {α : Type*} (μ : α × Fin 4 → α × Fin 4)

/-- The tetrahedron `x` is laid on two of the exposed sides `X` and exposes two new ones. -/
def IsLayStep (X : Set (α × Fin 4)) (x : α) (X' : Set (α × Fin 4)) : Prop :=
  ∃ a a', a ≠ a' ∧ μ (x, a) ∈ X ∧ μ (x, a') ∈ X ∧
    (∀ z, z.1 = x → z.2 ≠ a → z.2 ≠ a' → z ∉ X) ∧
    X' = (X \ {μ (x, a), μ (x, a')}) ∪ {z | z.1 = x ∧ z.2 ≠ a ∧ z.2 ≠ a'}

variable {μ}

/-- **A step seen from the other side is a step back.** -/
theorem IsLayStep.image (hμ : Involutive μ) {X X' : Set (α × Fin 4)} {x : α}
    (h : IsLayStep μ X x X') : IsLayStep μ (μ '' X') x (μ '' X) := by
  obtain ⟨a, a', hne, ha, ha', hnew, rfl⟩ := h
  obtain ⟨b, b', hbb, hiff⟩ := exists_other_pair hne
  have hold : ∀ c : Fin 4, (c ≠ b ∧ c ≠ b') ↔ (c = a ∨ c = a') := fun c => by
    have := hiff c
    tauto
  have hb : (x, b) ∈ {z : α × Fin 4 | z.1 = x ∧ z.2 ≠ a ∧ z.2 ≠ a'} :=
    ⟨rfl, (hiff b).2 (.inl rfl)⟩
  have hb' : (x, b') ∈ {z : α × Fin 4 | z.1 = x ∧ z.2 ≠ a ∧ z.2 ≠ a'} :=
    ⟨rfl, (hiff b').2 (.inr rfl)⟩
  have hnewX : ∀ {z : α × Fin 4}, z = (x, b) ∨ z = (x, b') → z ∉ X := by
    rintro z (rfl | rfl)
    exacts [hnew _ hb.1 hb.2.1 hb.2.2, hnew _ hb'.1 hb'.2.1 hb'.2.2]
  refine ⟨b, b', hbb, mem_image_of_mem μ (.inr hb), mem_image_of_mem μ (.inr hb'),
    fun z hz hzb hzb' hzX => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := hzX
    have hold' := (hold _).1 ⟨hzb, hzb'⟩
    have hwold : w ∈ ({μ (x, a), μ (x, a')} : Set (α × Fin 4)) := hold'.imp
      (fun e => by rw [← hμ w, show μ w = (x, a) from Prod.ext hz e])
      fun e => by rw [mem_singleton_iff, ← hμ w, show μ w = (x, a') from Prod.ext hz e]
    rcases hw with ⟨-, hw⟩ | ⟨hwx, hwa, hwa'⟩
    · exact hw hwold
    · rcases hwold with rfl | rfl
      · exact hnew _ hwx hwa hwa' ha
      · exact hnew _ hwx hwa hwa' ha'
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwold : w = μ (x, a) ∨ w = μ (x, a')
      · refine .inr ?_
        rcases hwold with rfl | rfl <;> rw [hμ]
        exacts [⟨rfl, (hold a).2 (.inl rfl)⟩, ⟨rfl, (hold a').2 (.inr rfl)⟩]
      · refine .inl ⟨mem_image_of_mem μ (.inl ⟨hw, hwold⟩), ?_⟩
        rintro (e | e)
        exacts [hnewX (.inl (hμ.injective e)) hw, hnewX (.inr (hμ.injective e)) hw]
    · rintro (⟨⟨w, hw, rfl⟩, hno⟩ | ⟨hz, hzb⟩)
      · rcases hw with hw | ⟨hwx, hwab⟩
        · exact mem_image_of_mem μ hw.1
        · refine absurd ?_ hno
          rcases (hiff _).1 hwab with e | e
          exacts [.inl (congrArg μ (Prod.ext hwx e)), .inr (congrArg μ (Prod.ext hwx e))]
      · obtain ⟨y, c⟩ := z
        obtain rfl : y = x := hz
        rcases (hold _).1 hzb with (rfl : c = a) | (rfl : c = a')
        exacts [⟨_, ha, hμ _⟩, ⟨_, ha', hμ _⟩]

end Steps

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M}
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- The side glued to a side of a lift. -/
def nextSide (p : T.Lift S × Fin 4) : T.Lift S × Fin 4 :=
  (neighbourLift p.1 p.2, (T.neighbourSide p.1.tet p.2).2)

/-- The side glued to a side is that of any lift glued along it. -/
theorem nextSide_eq {x y : T.Lift S} {a a' : Fin 4} (h : x.IsGlued a y)
    (h' : (T.neighbourSide x.tet a).2 = a') : nextSide (x, a) = (y, a') :=
  Prod.ext (eq_neighbourLift h).symm h'

/-- Gluing of sides is symmetric. -/
theorem nextSide_involutive : Involutive (nextSide (T := T) (S := S)) := fun p => by
  refine Prod.ext (neighbourLift_neighbourLift p.1 p.2) ?_
  show (T.neighbourSide (neighbourLift p.1 p.2).tet (T.neighbourSide p.1.tet p.2).2).2 = p.2
  rw [(isGlued_neighbourLift p.1 p.2).1, T.neighbourSide_neighbourSide]

/-- A lift is glued to the lift across a side along the side glued to that side. -/
theorem isGlued_nextSide (p : T.Lift S × Fin 4) : (nextSide p).1.IsGlued (nextSide p).2 p.1 := by
  have := isGlued_neighbourLift (nextSide p).1 (nextSide p).2
  rwa [show neighbourLift (nextSide p).1 (nextSide p).2 = p.1 from
    congrArg Prod.fst (nextSide_involutive p)] at this

/-- **Steps lay lifts down** between triangulations of a polygon, from the first stage to the
triangulation to which the last one is glued. -/
theorem isLayered_of_steps {v : T.Lift S → Fin 4 → OnePoint ℂ} {P : Set (OnePoint ℂ)}
    {l : List (T.Lift S)} {X : ℕ → Set (T.Lift S × Fin 4)} {Y : Set (T.Lift S × Fin 4)}
    (hside : ∀ x ∈ l, ∀ c, sideVertices v (nextSide (x, c)) = sideVertices v (x, c))
    (hstage : ∀ i ≤ l.length, IsPolygonTriangulation v P (X i))
    (hX : ∀ i (hi : i < l.length), IsLayStep nextSide (X i) l[i] (X (i + 1)))
    (hY : IsPolygonTriangulation v P Y) (hlast : ∀ s ∈ X l.length, ∃ s' ∈ Y, IsGluedSide v s s') :
    IsLayered v P (X 0) l Y := by
  induction l generalizing X with
  | nil => exact .nil (hstage 0 le_rfl) hY hlast
  | cons x l ih =>
    obtain ⟨a, a', hne, ha, ha', -, e⟩ := hX 0 (Nat.succ_pos _)
    rw [List.getElem_cons_zero] at ha ha' e
    have hglue : ∀ c, IsGluedSide v (nextSide (x, c)) (x, c) := fun c =>
      ⟨isGlued_nextSide (x, c), congrArg Prod.snd (nextSide_involutive (x, c)),
        hside x List.mem_cons_self c⟩
    refine .cons (hstage 0 (Nat.zero_le _)) ha ha' hne (hglue a) (hglue a') ?_
    rw [← e]
    exact ih (X := fun i => X (i + 1)) (fun y hy => hside y (List.mem_cons_of_mem _ hy))
      (fun i hi => hstage (i + 1) (Nat.succ_le_succ hi))
      (fun i hi => hX (i + 1) (Nat.succ_lt_succ hi)) hlast

end SpineCalculus.Realisation

end
