import Canon.Published3.ConfigurationSpace.OpenDiagonal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic

/-!
# Tests of the open diagonals

* Three points of which the first two coincide.
* For at most one index these are the families of distinct points, for all indices the constant
  ones.
* The families are the injective ones on the set of indices with those of the subset identified.
* The set of indices is determined by the family, and the open diagonals are the diagonals without
  the others that do not contain them.
-/

namespace Published3.OpenDiagonal.Sanity

variable {A M : Type*}

/-- Of three points the first two coincide and the third one is different. -/
theorem isOnOpenDiagonal_pair :
    IsOnOpenDiagonal {a | a ≠ 2} (![0, 0, 1] : Fin 3 → ℕ) := by
  unfold IsOnOpenDiagonal
  decide

/-- Three equal points do not lie on the open diagonal of the first two. -/
theorem not_isOnOpenDiagonal_const :
    ¬ IsOnOpenDiagonal {a | a ≠ 2} (![0, 0, 0] : Fin 3 → ℕ) := by
  unfold IsOnOpenDiagonal
  decide

/-- Neither do three distinct points. -/
theorem not_isOnOpenDiagonal_distinct :
    ¬ IsOnOpenDiagonal {a | a ≠ 2} (![0, 1, 2] : Fin 3 → ℕ) := by
  unfold IsOnOpenDiagonal
  decide

/-- For a set with at most one element: the points are distinct. -/
theorem isOnOpenDiagonal_iff_injective {S : Set A} (hS : S.Subsingleton) (c : A → M) :
    IsOnOpenDiagonal S c ↔ Function.Injective c := by
  refine ⟨fun h a b hab => ?_, fun h a b => ?_⟩
  · rcases (h a b).1 hab with e | ⟨ha, hb⟩
    · exact e
    · exact hS ha hb
  · rw [h.eq_iff]
    exact ⟨Or.inl, fun e => e.elim id fun ⟨ha, hb⟩ => hS ha hb⟩

/-- For all indices: the points are all equal. -/
theorem isOnOpenDiagonal_univ_iff (c : A → M) :
    IsOnOpenDiagonal Set.univ c ↔ ∀ a b, c a = c b := by
  simp [IsOnOpenDiagonal]

/-- The families are the configurations of distinct points on the quotient of the set of indices in
which those in `S` are identified. -/
theorem isOnOpenDiagonal_iff_exists_injective (S : Set A) (c : A → M) :
    IsOnOpenDiagonal S c ↔ ∃ x : Quot (fun a b => a ∈ S ∧ b ∈ S) → M,
      Function.Injective x ∧ ∀ a, c a = x (Quot.mk _ a) := by
  constructor
  · intro h
    refine ⟨Quot.lift c fun a b hab => (h a b).2 (Or.inr hab), ?_, fun _ => rfl⟩
    rintro ⟨a⟩ ⟨b⟩ hab
    obtain rfl | h' := (h a b).1 hab
    exacts [rfl, Quot.sound h']
  · rintro ⟨x, hx, hc⟩ a b
    rw [hc, hc, hx.eq_iff, Quot.eq]
    constructor
    · intro h
      induction h with
      | rel a b h => exact Or.inr h
      | refl a => exact Or.inl rfl
      | symm a b _ h => exact h.imp Eq.symm And.symm
      | trans a b c _ _ h h' =>
        obtain rfl | h := h
        · exact h'
        · exact Or.inr (h'.elim (fun e => e ▸ h) fun h' => ⟨h.1, h'.2⟩)
    · rintro (rfl | h)
      exacts [Relation.EqvGen.refl _, Relation.EqvGen.rel _ _ h]

/-- The diagonal of a set `T` of indices. -/
def diagonal (M : Type*) (T : Set A) : Set (A → M) :=
  {c | ∀ a ∈ T, ∀ b ∈ T, c a = c b}

/-- A family on the open diagonal of `S` lies on the diagonal of a set with at least two elements
exactly when this is part of `S`. -/
theorem mem_diagonal_iff_subset {S T : Set A} {c : A → M} (h : IsOnOpenDiagonal S c)
    (hT : T.Nontrivial) : c ∈ diagonal M T ↔ T ⊆ S := by
  refine ⟨fun hc a ha => ?_, fun hTS a ha b hb => (h a b).2 (Or.inr ⟨hTS ha, hTS hb⟩)⟩
  obtain ⟨b, hb, hab⟩ := hT.exists_ne a
  exact (((h a b).1 (hc a ha b hb)).resolve_left hab.symm).1

/-- The open diagonal is the diagonal without all further diagonals that do not contain it. -/
theorem isOnOpenDiagonal_iff_mem_diagonal {S : Set A} {c : A → M} :
    IsOnOpenDiagonal S c ↔
      c ∈ diagonal M S ∧ ∀ T : Set A, T.Nontrivial → c ∈ diagonal M T → T ⊆ S := by
  constructor
  · intro h
    exact ⟨fun a ha b hb => (h a b).2 (Or.inr ⟨ha, hb⟩),
      fun T hT => (mem_diagonal_iff_subset h hT).1⟩
  · rintro ⟨h, h'⟩ a b
    constructor
    · intro hab
      by_cases e : a = b
      · exact Or.inl e
      · have hsub := h' {a, b} (Set.nontrivial_pair e) <| by
          rintro x (rfl | rfl) y (rfl | rfl)
          exacts [rfl, hab, hab.symm, rfl]
        exact Or.inr ⟨hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ rfl)⟩
    · rintro (rfl | ⟨ha, hb⟩)
      · rfl
      · exact h a ha b hb

/-- The family determines the set of indices, if this has at least two elements. -/
theorem eq_of_isOnOpenDiagonal {S T : Set A} {c : A → M} (hS : IsOnOpenDiagonal S c)
    (hT : IsOnOpenDiagonal T c) (hS' : S.Nontrivial) (hT' : T.Nontrivial) : S = T :=
  Set.Subset.antisymm
    ((mem_diagonal_iff_subset hT hS').1 fun a ha b hb => (hS a b).2 (Or.inr ⟨ha, hb⟩))
    ((mem_diagonal_iff_subset hS hT').1 fun a ha b hb => (hT a b).2 (Or.inr ⟨ha, hb⟩))

end Published3.OpenDiagonal.Sanity
