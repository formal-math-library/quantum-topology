import Canon.Other.Proofs.Lemmas.Skein.Splitting.Outlet
import Canon.Other.Proofs.Lemmas.Skein.Stated.ReversedCap
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Two slots in a family of surfaces

The two sides of a cut are two slots in the pieces of the cut surface, possibly in the same piece.
A family of stated tangles in the pieces that agree outside the two slots has as value the tensor
product of its classes. It depends only on the parts in the slots, and a relation in one slot is a
relation of these values.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet)

/-- The part of a tangle in a slot: the coordinates of its points and its signed ends on the
edge. -/
@[ext]
structure Part where
  /-- The coordinates of the points. -/
  coords : Set (ℝ × ℝ × ℝ)
  /-- The coordinates of the signed ends on the edge. -/
  ends : Set ((ℝ × ℝ × ℝ) × ℤˣ)

/-- The part given by curves with signs. -/
def Part.of {n m : ℕ} (loop : Fin n → StripCurve) (arc : Fin m → StripCurve)
    (ν μ : Fin m → ℤˣ) : Part :=
  ⟨coordSet loop arc, edgeEnds arc ν μ⟩

/-- The subset of one member of a family of types given by a subset of another. -/
def sigmaPart {κ : Type*} {A : κ → Type*} (j : κ) (S : Set (A j)) (k : κ) : Set (A k) :=
  Sigma.mk k ⁻¹' (Sigma.mk j '' S)

/-- In its own member a subset is itself. -/
@[simp] lemma sigmaPart_self {κ : Type*} {A : κ → Type*} (j : κ) (S : Set (A j)) :
    sigmaPart j S j = S :=
  preimage_image_eq S sigma_mk_injective

/-- In the other members it is empty. -/
lemma sigmaPart_of_ne {κ : Type*} {A : κ → Type*} {j k : κ} (h : k ≠ j) (S : Set (A j)) :
    sigmaPart j S k = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, _, e⟩ => h (congrArg Sigma.fst e).symm

variable {κ : Type*} {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)] [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)]
  (o : ∀ k, ManifoldOrientation (𝓡∂ 2) (M k))

/-- Two slots with separate charts in a family of surfaces and what lies outside them. Each edge
component through a slot stays in the chart of that slot. -/
structure SlotPair where
  /-- The surface of each slot. -/
  place : Bool → κ
  /-- The slots. -/
  slot : ∀ s, Slot (o (place s))
  /-- The framed points outside. -/
  rest : ∀ k, Set (FramedPoint (M k))
  /-- The signed ends outside. -/
  restEnds : ∀ k, Set ((M k × ℝ) × ℤˣ)
  avoids : ∀ s, ∀ q ∈ rest (place s), q.proj ∉ (slot s).inner
  avoids_ends : ∀ s, ∀ e ∈ restEnds (place s), e.1 ∉ (slot s).inner
  gap : ∀ s, IsHeightGap ((slot s).surf 0 0) (slot s).center ((slot s).size / 4) (rest (place s))
  apart : ∀ (s : Bool) (x y : EuclideanHalfSpace 2),
    (⟨place s, (slot s).chart x⟩ : Σ k, M k) ≠ ⟨place !s, (slot !s).chart y⟩
  edge : ∀ s z, SameBoundaryEdge ((slot s).surf 0 0) z → z ∈ Set.range (slot s).chart

namespace SlotPair

variable {o} (D : SlotPair o)

/-- The framed points of a part in one slot, in every surface of the family. -/
def points (P : Part) (s : Bool) (k : κ) : Set (FramedPoint (M k)) :=
  sigmaPart (A := fun k => FramedPoint (M k)) (D.place s) ((D.slot s).frame '' P.coords) k

/-- The signed ends of a part in one slot, in every surface of the family. -/
def endsOf (P : Part) (s : Bool) (k : κ) : Set ((M k × ℝ) × ℤˣ) :=
  sigmaPart (A := fun k => (M k × ℝ) × ℤˣ) (D.place s)
    (Prod.map (D.slot s).point id '' P.ends) k

/-- Stated tangles in the surfaces made of the outside and the parts in the slots. -/
def IsFilled (P : Bool → Part) (T : ∀ k, StatedTangle (M k)) : Prop :=
  ∀ k, (T k).support = D.rest k ∪ D.points (P true) true k ∪ D.points (P false) false k ∧
    (T k).statedEnds = D.restEnds k ∪ D.endsOf (P true) true k ∪ D.endsOf (P false) false k

variable {D}

omit [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)] in
/-- The union over the two slots, one of them first. -/
lemma union_comm_sides {α : Type*} (A : Set α) (f : Bool → Set α) (s : Bool) :
    A ∪ f true ∪ f false = A ∪ f (!s) ∪ f s := by
  cases s
  · rfl
  · rw [union_assoc, union_comm (f true), ← union_assoc]; rfl

/-- The support of a filling, one slot first. -/
lemma IsFilled.support_eq {P : Bool → Part} {T : ∀ k, StatedTangle (M k)} (h : D.IsFilled P T)
    (s : Bool) (k : κ) :
    (T k).support = D.rest k ∪ D.points (P (!s)) (!s) k ∪ D.points (P s) s k :=
  (h k).1.trans (union_comm_sides _ (fun s => D.points (P s) s k) s)

/-- The signed ends of a filling, one slot first. -/
lemma IsFilled.statedEnds_eq {P : Bool → Part} {T : ∀ k, StatedTangle (M k)}
    (h : D.IsFilled P T) (s : Bool) (k : κ) :
    (T k).statedEnds = D.restEnds k ∪ D.endsOf (P (!s)) (!s) k ∪ D.endsOf (P s) s k :=
  (h k).2.trans (union_comm_sides _ (fun s => D.endsOf (P s) s k) s)

variable (D)

/-- Points of one slot do not lie in the chart of the other. -/
lemma notMem_range_of_mem_points {P : Part} {s : Bool} {q : FramedPoint (M (D.place s))}
    (h : q ∈ D.points P (!s) (D.place s)) : q.proj.1 ∉ Set.range (D.slot s).chart := by
  obtain ⟨_, ⟨c, -, rfl⟩, e⟩ := h
  rintro ⟨x, hx⟩
  refine D.apart s x (planeCoords c.1 c.2.1) ?_
  rw [hx]
  exact (congrArg (fun p : Σ k, FramedPoint (M k) => (⟨p.1, p.2.proj.1⟩ : Σ k, M k)) e).symm

/-- One slot of a pair as an outlet, the part in the other slot outside. -/
def outlet (P : Bool → Part) (s : Bool) : Outlet (o (D.place s)) where
  toSlot := D.slot s
  rest := D.rest (D.place s) ∪ D.points (P (!s)) (!s) (D.place s)
  restEnds := D.restEnds (D.place s) ∪ D.endsOf (P (!s)) (!s) (D.place s)
  avoids q hq := hq.elim (D.avoids s q) fun h ⟨_, _, e⟩ =>
    D.notMem_range_of_mem_points h ⟨_, congrArg Prod.fst e⟩
  avoids_ends e he := by
    rcases he with he | ⟨_, ⟨c, -, rfl⟩, h⟩
    · exact D.avoids_ends s e he
    · rintro ⟨q, -, hq⟩
      refine D.apart s (planeCoords q.1 q.2.1) (planeCoords c.1.1 c.1.2.1) ?_
      have h' := congrArg (fun p : Σ k, (M k × ℝ) × ℤˣ => (⟨p.1, p.2.1.1⟩ : Σ k, M k)) h
      rw [← hq] at h'
      exact h'.symm
  gap q hq hs := hq.elim (fun h => D.gap s q h hs) fun h =>
    absurd (D.edge s _ hs) (D.notMem_range_of_mem_points h)

variable {D} {P : Bool → Part} {T : ∀ k, StatedTangle (M k)} {n m : ℕ} {s : Bool}
  {loop : Fin n → StripCurve} {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ}

/-- In one slot a filling fills the outlet. -/
lemma IsFilled.outlet (h : D.IsFilled P T) (hs : P s = Part.of loop arc ν μ) :
    (D.outlet P s).IsFilled loop arc ν μ (T (D.place s)) := by
  refine ⟨(h.support_eq s _).trans ?_, (h.statedEnds_eq s _).trans ?_⟩
  · simp only [points, sigmaPart_self, hs]; rfl
  · simp only [endsOf, sigmaPart_self, hs]; rfl

variable [DecidableEq κ]

/-- Replacing the part in one slot by a filling of the outlet. -/
lemma IsFilled.update (h : D.IsFilled P T) {T' : StatedTangle (M (D.place s))}
    (h' : (D.outlet P s).IsFilled loop arc ν μ T') :
    D.IsFilled (Function.update P s (Part.of loop arc ν μ))
      (Function.update T (D.place s) T') := by
  intro k
  rw [union_comm_sides _ (fun t => D.points (Function.update P s _ t) t k) s,
    union_comm_sides _ (fun t => D.endsOf (Function.update P s _ t) t k) s,
    update_of_ne (show (!s) ≠ s by simp), update_self]
  rcases eq_or_ne k (D.place s) with rfl | hk
  · rw [update_self, h'.support_eq, h'.statedEnds_eq]
    refine ⟨?_, ?_⟩
    · simp only [points, sigmaPart_self]; rfl
    · simp only [endsOf, sigmaPart_self]; rfl
  · rw [update_of_ne hk, h.support_eq s, h.statedEnds_eq s]
    simp only [points, endsOf, sigmaPart_of_ne hk, and_self]

variable [∀ k, T2Space (M k)] {R : Type*} [CommRing R] (u : Rˣ)

open scoped Classical in
/-- The tensor product of the classes of a filling, zero if there is none. -/
def value (D : SlotPair o) (P : Bool → Part) : ⨂[R] k, StatedSkeinAlgebra (o k) u :=
  if h : ∃ T, D.IsFilled P T then
    PiTensorProduct.tprod R fun k => StatedSkeinAlgebra.mk (o k) u (h.choose k)
  else 0

variable {u}

omit [DecidableEq κ] in
/-- Fillings with the same parts are isotopic in every surface. -/
lemma IsFilled.isIsotopic {T' : ∀ k, StatedTangle (M k)} (h : D.IsFilled P T)
    (h' : D.IsFilled P T') (k : κ) : (T k).IsIsotopic (T' k) := by
  refine StatedTangle.isIsotopic_of_support_eq ((h k).1.trans (h' k).1.symm) fun p q e => ?_
  obtain ⟨q', hq'⟩ : (((T k).endPoint p).proj, (T k).state p) ∈ (T' k).statedEnds :=
    (h k).2.trans (h' k).2.symm ▸ ⟨p, rfl⟩
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hq'
  obtain rfl : q' = q := (T' k).endPoint_injective (e1.trans e)
  exact e2

omit [DecidableEq κ] in
/-- The value is the tensor product of the classes of any filling. -/
lemma value_eq (h : D.IsFilled P T) :
    D.value u P = PiTensorProduct.tprod R fun k => StatedSkeinAlgebra.mk (o k) u (T k) := by
  have hex : ∃ T, D.IsFilled P T := ⟨T, h⟩
  rw [value, dif_pos hex]
  exact congrArg _ (funext fun k =>
    StatedSkeinAlgebra.mk_congr (hex.choose_spec.isIsotopic h k))

/-- A relation between fillings of one slot is a relation between the values. -/
theorem value_relation (h : D.IsFilled P T) {a b : R} {n' m' n'' m'' : ℕ}
    {loop' : Fin n' → StripCurve} {arc' : Fin m' → StripCurve} {ν' μ' : Fin m' → ℤˣ}
    {loop'' : Fin n'' → StripCurve} {arc'' : Fin m'' → StripCurve} {ν'' μ'' : Fin m'' → ℤˣ}
    {T' T'' : StatedTangle (M (D.place s))}
    (h' : (D.outlet P s).IsFilled loop' arc' ν' μ' T')
    (h'' : (D.outlet P s).IsFilled loop'' arc'' ν'' μ'' T'')
    (he : StatedSkeinAlgebra.mk (o (D.place s)) u (T (D.place s)) =
      a • StatedSkeinAlgebra.mk (o (D.place s)) u T' +
        b • StatedSkeinAlgebra.mk (o (D.place s)) u T'') :
    D.value u P = a • D.value u (Function.update P s (Part.of loop' arc' ν' μ')) +
      b • D.value u (Function.update P s (Part.of loop'' arc'' ν'' μ'')) := by
  rw [value_eq h, value_eq (h.update h'), value_eq (h.update h'')]
  set v := fun k => StatedSkeinAlgebra.mk (o k) u (T k) with hv
  have key : ∀ X : StatedTangle (M (D.place s)),
      (fun k => StatedSkeinAlgebra.mk (o k) u (Function.update T (D.place s) X k)) =
        Function.update v (D.place s) (StatedSkeinAlgebra.mk (o (D.place s)) u X) := fun X =>
    funext fun k => apply_update (fun k => StatedSkeinAlgebra.mk (o k) u) T (D.place s) X k
  rw [key, key, ← (PiTensorProduct.tprod R).map_update_smul,
    ← (PiTensorProduct.tprod R).map_update_smul,
    ← (PiTensorProduct.tprod R).map_update_add, ← he, show Function.update v (D.place s) _ = v from
      update_eq_self (D.place s) v]

/-- A scalar relation in one slot is one between the values. -/
theorem value_smul (h : D.IsFilled P T) {a : R} {n' m' : ℕ} {loop' : Fin n' → StripCurve}
    {arc' : Fin m' → StripCurve} {ν' μ' : Fin m' → ℤˣ} {T' : StatedTangle (M (D.place s))}
    (h' : (D.outlet P s).IsFilled loop' arc' ν' μ' T')
    (he : StatedSkeinAlgebra.mk (o (D.place s)) u (T (D.place s)) =
      a • StatedSkeinAlgebra.mk (o (D.place s)) u T') :
    D.value u P = a • D.value u (Function.update P s (Part.of loop' arc' ν' μ')) := by
  have := value_relation (u := u) (a := a) (b := 0) h h' h' (by simp [he])
  simpa using this

end SlotPair

end Canon.Skein.Splitting

end
