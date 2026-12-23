import Canon.Published3.Surface.BoundaryWord

/-!
# Tests for the boundary words of a compact surface
-/

namespace Published3.BoundaryWordTests

open FreeGroup (of)

variable {o : Bool} {g m : ℕ}

/-- The word of each of the first circles is a generator. -/
theorem boundaryWord_castSucc (i : Fin m) : boundaryWord o g m i.castSucc = of (.a i) :=
  Fin.snoc_castSucc (α := fun _ => FreeGroup (Seifert.Generator g m o)) _ _ i

theorem boundaryWord_last : boundaryWord o g m (Fin.last m) = Seifert.orbifoldWord g m o :=
  Fin.snoc_last (α := fun _ => FreeGroup (Seifert.Generator g m o)) _ _

/-- The Möbius band has one boundary circle, which runs twice along its core. -/
theorem boundaryWord_moebiusBand : boundaryWord false 1 0 0 = of (.v 0) ^ 2 :=
  boundaryWord_last.trans (by simp [Seifert.orbifoldWord])

/-- The boundary of the one-holed torus is a commutator. -/
theorem boundaryWord_oneHoledTorus :
    boundaryWord true 1 0 0 = of (.u 0) * of (.v 0) * (of (.u 0))⁻¹ * (of (.v 0))⁻¹ :=
  boundaryWord_last.trans (by simp [Seifert.orbifoldWord])

/-- The two boundary circles of the annulus are homotopic. -/
theorem boundaryWord_annulus : boundaryWord true 0 1 0 = boundaryWord true 0 1 1 :=
  (boundaryWord_castSucc 0).trans
    (.trans (by simp [Seifert.orbifoldWord]) (boundaryWord_last (m := 1)).symm)

/-- The third boundary circle of the sphere with three holes is the product of the two others. -/
theorem boundaryWord_pairOfPants :
    boundaryWord true 0 2 2 = boundaryWord true 0 2 0 * boundaryWord true 0 2 1 :=
  (boundaryWord_last (m := 2)).trans (.trans (by simp [Seifert.orbifoldWord])
    (congrArg₂ (· * ·) (boundaryWord_castSucc (m := 2) 0) (boundaryWord_castSucc (m := 2) 1)).symm)

/-- The boundary circle of the disc is trivial. -/
theorem boundaryWord_disc : boundaryWord true 0 0 0 = 1 :=
  boundaryWord_last.trans (by simp [Seifert.orbifoldWord])

/-- Discs glued to all boundary circles give the closed surface: its relators are the boundary
words. -/
theorem range_boundaryWord :
    Set.range (boundaryWord o g m) = Seifert.orbifoldRelators o g fun _ : Fin m => 1 := by
  ext w
  simp only [Set.mem_range, Seifert.orbifoldRelators, pow_one, Set.mem_insert_iff]
  constructor
  · rintro ⟨j, rfl⟩
    refine Fin.lastCases (.inl boundaryWord_last) (fun i => .inr ⟨i, ?_⟩) j
    rw [boundaryWord_castSucc]
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨_, boundaryWord_last⟩
    · exact ⟨_, boundaryWord_castSucc i⟩

/-- Boundary circles preserve the orientation. -/
theorem lift_sign_boundaryWord (j : Fin (m + 1)) :
    FreeGroup.lift Seifert.Generator.sign (boundaryWord o g m j) = 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [boundaryWord_last, Seifert.lift_sign_orbifoldWord]
  · rw [boundaryWord_castSucc, FreeGroup.lift_apply_of]
    rfl

end Published3.BoundaryWordTests
