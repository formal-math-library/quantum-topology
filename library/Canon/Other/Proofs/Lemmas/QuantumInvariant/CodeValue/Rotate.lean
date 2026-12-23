import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Side

/-!
# Starting points do not matter for planarity

## Main results

* `Canon.CrossingCode.IsPlanarPair.of_isRotated`: codes that differ by the starting points of the
  circles are planar together.
-/

namespace Canon

open List

namespace StringNet.PlanarWords

variable {κ : Type*}

/-- Rotating any of the words keeps a collection planar. -/
theorem IsPlanar.of_forall₂_isRotated {W W' : List (List (TangleEnd κ))} (h : IsPlanar W)
    (hW : List.Forall₂ (· ~r ·) W W') : IsPlanar W' := by
  suffices key : ∀ P, IsPlanar (P ++ W) → IsPlanar (P ++ W') from key [] h
  clear h
  induction hW with
  | nil => exact fun _ h => h
  | @cons w w' R R' hw _ ih =>
    intro P hP
    have h' := ((hP.perm perm_middle).of_isRotated hw).perm perm_middle.symm
    simpa using ih (P ++ [w']) (by simpa using h')

end StringNet.PlanarWords

namespace CrossingCode

variable {g g' n : ℕ} {c c₁ : CrossingCode g g' n}

/-- Other starting points keep the code planar. -/
theorem IsPlanar.of_isRotated (h : c.IsPlanar) (hc : c.IsSimple) (hu : ∀ i, c.upper i ~r c₁.upper i)
    (hl : ∀ j, c.lower j ~r c₁.lower j) (hs : c₁.isPositive = c.isPositive) : c₁.IsPlanar := by
  have hn : c₁.nextUpper = c.nextUpper := by
    unfold nextUpper
    congr 2
    exact funext fun i => (formPerm_eq_of_isRotated (hc.nodup_upper i) (hu i)).symm
  have he : ∀ left, c₁.sideEnd left = c.sideEnd left := fun left => funext fun p => by
    simp [sideEnd, hs, hn]
  have hw : ∀ j left, c.sideWord j left ~r c₁.sideWord j left := fun j left => by
    rw [sideWord, sideWord, he]
    cases left
    · exact (hl j).map _
    · exact (hl j).reverse.map _
  refine StringNet.PlanarWords.IsPlanar.of_forall₂_isRotated h ?_
  show Forall₂ _ c.sideWords c₁.sideWords
  unfold sideWords
  induction List.finRange g' with
  | nil => simp
  | cons j L ih => simpa [hw j true, hw j false] using ih

/-- Other starting points keep both families cutting into planar pieces. -/
theorem IsPlanarPair.of_isRotated (h : c.IsPlanarPair) (hc : c.IsSimple)
    (hu : ∀ i, c.upper i ~r c₁.upper i) (hl : ∀ j, c.lower j ~r c₁.lower j)
    (hs : c₁.isPositive = c.isPositive) : c₁.IsPlanarPair :=
  ⟨h.1.of_isRotated hc hu hl hs, h.2.of_isRotated hc.swap hl hu hs⟩

end CrossingCode

end Canon
