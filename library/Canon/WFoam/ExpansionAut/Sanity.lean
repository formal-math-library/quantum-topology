import Canon.Lemmas.WFoam.Classify.SolutionEquiv
import Canon.Lemmas.FurtherProofs.WFoam.EvenSolutions
import Canon.WFoam.ExpansionAut
import Canon.WFoam.VertexAut.Sanity

/-!
# Tests of the tangential automorphism attached to an expansion

An expansion of the orientable w-tangled foams has at most one tangential automorphism.  The
relation is a bijection from the group-like, v-small expansions that commute with the operations
used in the source's proof to the solutions of the Kashiwara–Vergne equations.  The expansions that
commute with all operations go to the solutions with even Duflo function, on the orientable foams
and on all w-tangled foams.
-/

namespace WFoamB.ExpansionAutSanity

open KV

variable {K : Type*} [Field K] [CharZero K]

/-- An expansion has at most one tangential automorphism. -/
theorem isExpansionAut_unique {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    {L L' : tder K 2} (h : IsExpansionAut K true Z L) (h' : IsExpansionAut K true Z L') :
    L = L' := by
  obtain ⟨V, hV, hL⟩ := h
  obtain ⟨V', hV', hL'⟩ := h'
  obtain rfl := ArrowSpace.eq_of_isVertexValue hV hV'
  exact StrandWords.isVertexTangentialAut_unique hL hL'

variable (K) in
/-- **The bijection with the solutions**, and the solutions of the expansions that commute with all
the operations. -/
theorem exists_equiv_isSolution :
    ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
              (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃ {L : tder K 2 // IsSolution L},
      (∀ Z L, IsExpansionAut K true Z.1 L ↔ L = (e Z).1) ∧
      ∀ Z, IsHomomorphicExpansionO K Z.1 ↔
        ∀ a, IsDufloFunction (e Z).1 a → PowerSeries.evalNegHom a = a := by
  obtain ⟨e, he, ho⟩ := WFoamB.exists_equiv_isSolution K
  exact ⟨e, fun Z L => ⟨fun h => isExpansionAut_unique h (he Z), fun h => h ▸ he Z⟩, ho⟩

/-- Every group-like, v-small homomorphic expansion of the orientable w-tangled foams has exactly
one tangential automorphism, and it solves the Kashiwara–Vergne equations. -/
theorem existsUnique_isExpansionAut
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    (hv : ArrowSpace.IsVSmall K true Z) :
    (∃! L, IsExpansionAut K true Z L) ∧ ∀ L, IsExpansionAut K true Z L → IsSolution L := by
  obtain ⟨e, he, -⟩ := exists_equiv_isSolution K
  have h := he ⟨Z, ⟨hZ.1, fun β x _ => hZ.2 β x⟩, hg, hv⟩
  exact ⟨⟨_, (h _).2 rfl, fun L => (h L).1⟩, fun L hL => (h L).1 hL ▸ (e _).2⟩

/-- Expansions of all w-tangled foams: there is one whose tangential automorphism solves the
Kashiwara–Vergne equations. -/
theorem exists_isExpansionAut_wTF :
    ∃ (Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m) (L : tder ℚ 2),
      IsHomomorphicExpansion ℚ Z ∧ IsExpansionAut ℚ false Z L ∧ IsSolution L := by
  obtain ⟨-, e, he⟩ := FurtherProofs.expansions_wTF_equiv_evenSolutions
  obtain ⟨L, a, hL, ha, -, h⟩ := exists_isSolution_even ℚ
  obtain ⟨V, hV, hu, -⟩ := (he (e.symm ⟨(L, a), hL, ha, h⟩)).1
  rw [e.apply_symm_apply] at hu
  exact ⟨_, L, (e.symm ⟨(L, a), hL, ha, h⟩).2.1, ⟨V, hV, hu⟩, hL⟩

/-- The family of maps zero is no expansion and has no tangential automorphism. -/
theorem not_isExpansionAut_zero (L : tder K 2) : ¬ IsExpansionAut K true (fun _ _ _ => 0) L := by
  rintro ⟨V, hV, hL⟩
  obtain rfl : V = 0 := ArrowSpace.eq_of_isVertexValue hV fun m => ⟨0, by simp, by simp; rfl⟩
  exact VertexAutSanity.not_isVertexTangentialAut_zero L hL

end WFoamB.ExpansionAutSanity
