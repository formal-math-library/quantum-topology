/-
The parents about BrFus, reduced to the existence of a presented BrFus.
-/
import Canon.BraidedDualizability.BrFus.Proofs.Closure
import Canon.BraidedDualizability.BrFusAdjoints.Proofs.FunctorAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.AllAdjoints
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Fixing
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.UpperLevels
import Canon.PrTensor.Presentation.Statements

/-!
# The theorems on `BrFus` from its existence

A sub-4-category that is `BrFus` is determined by its cells, so one presented `BrFus` serves for
all of them, and every space presented as one has duals.

* `BraidedDualizability.BrTensModel.eq_brFus`: there is only one sub-4-category that is `BrFus`.
* `BraidedDualizability.BrTensModel.hasDuals_of_isBrFus`: every presented `BrFus` has duals.
* `BraidedDualizability.BrTensModel.brFus_hasDuals_of_exists`,
  `BraidedDualizability.BrTensModel.adjunctions_and_brFus_hasDuals_of_exists`: the two theorems,
  given that some presented `BrFus` exists.
-/

namespace BraidedDualizability.BrTensModel

open CategoryTheory HigherCat PrTensor Reading

universe v u

variable {k : Type u} [Field k]

/-- A sub-4-category that is `BrFus` is the one given by the cells of `BrFus`. -/
theorem eq_brFus [CharZero k] {S : SubBrTens k} (hS : S.IsBrFus) : S = Closure.brFus k := by
  obtain ⟨-, hobj, hone, htwo, hthree⟩ := hS
  have e0 : ∀ X, S.obj X ↔ (Closure.brFus k).obj X := hobj
  have e1 : ∀ {A B : BrTensCat k} (C : CentralAlg A B),
      S.one C ↔ (Closure.brFus k).one C := fun {A B} C =>
    ⟨fun h => ⟨(hobj A).1 (S.obj_source h), (hobj B).1 (S.obj_target h),
      (hone (X := ⟨A, S.obj_source h⟩) (Y := ⟨B, S.obj_target h⟩) C).1 h⟩,
    fun h => (hone (X := ⟨A, (hobj A).2 h.1⟩) (Y := ⟨B, (hobj B).2 h.2.1⟩) C).2 h.2.2⟩
  have e2 : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D),
      S.two M ↔ (Closure.brFus k).two M := fun {A B C D} M =>
    ⟨fun h => ⟨(e1 C).1 (S.one_source h), (e1 D).1 (S.one_target h),
      (htwo (X := ⟨A, S.obj_source (S.one_source h)⟩) (Y := ⟨B, S.obj_target (S.one_source h)⟩)
        (C := ⟨C, S.one_source h⟩) (D := ⟨D, S.one_target h⟩) M).1 h⟩,
    fun h => (htwo (X := ⟨A, (hobj A).2 h.1.1⟩) (Y := ⟨B, (hobj B).2 h.1.2.1⟩)
        (C := ⟨C, (e1 C).2 h.1⟩) (D := ⟨D, (e1 D).2 h.2.1⟩) M).2 h.2.2⟩
  have e3 : ∀ {A B : BrTensCat k} {C D : CentralAlg A B} {M N : CenteredBimod C D} (f : M ⟶ N),
      S.three f ↔ (Closure.brFus k).three f := fun {A B C D M N} f =>
    ⟨fun h => ⟨(e2 M).1 (S.two_source h), (e2 N).1 (S.two_target h),
      (hthree (X := ⟨A, S.obj_source (S.one_source (S.two_source h))⟩)
        (Y := ⟨B, S.obj_target (S.one_source (S.two_source h))⟩)
        (C := ⟨C, S.one_source (S.two_source h)⟩) (D := ⟨D, S.one_target (S.two_source h)⟩)
        (M := ⟨M, S.two_source h⟩) (N := ⟨N, S.two_target h⟩) f).1 h⟩,
    fun h => (hthree (X := ⟨A, (hobj A).2 h.1.1.1⟩) (Y := ⟨B, (hobj B).2 h.1.1.2.1⟩)
        (C := ⟨C, (e1 C).2 h.1.1⟩) (D := ⟨D, (e1 D).2 h.1.2.1⟩)
        (M := ⟨M, (e2 M).2 h.1⟩) (N := ⟨N, (e2 N).2 h.2.1⟩) f).2 h.2.2⟩
  generalize Closure.brFus k = T at e0 e1 e2 e3 ⊢
  cases S; cases T
  simp only [SubBrTens.mk.injEq]
  refine ⟨funext fun X => propext (e0 X), ?_, ?_, ?_⟩
  · funext A B C; exact propext (e1 C)
  · funext A B C D M; exact propext (e2 M)
  · funext A B C D M N f; exact propext (e3 f)

/-- Every space presented by a sub-4-category that is `BrFus` has duals, in any universe. -/
theorem hasDuals_of_isBrFus {S : SubBrTens k} (hS : S.IsBrFus)
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (P : BrTensPresentation S B) : HasDuals B := by
  have := hS.1
  have kan : ∀ m, SSet.KanComplex ((B.obj (1 : ℕ)).obj m) := fun m => P.complete.2.1 m.unop
  refine ⟨Objects.admitsAdjoints_one P hS, fun j hj hj' => ?_⟩
  interval_cases j
  · exact (LevelOne.admitsAdjointCells_one_of_labelEnds P hS (LevelOne.exists_adjunctions_point hS)
      (LevelOne.exists_adjunctions_copoint hS)).admitsAdjoints kan
  · exact (admitsAdjointCells_two hS P).admitsAdjoints kan
  · exact (admitsAdjointCells_three hS P).admitsAdjoints kan

/-- One presented `BrFus` gives one for every sub-4-category that is `BrFus`. -/
theorem exists_presented_of_isBrFus [CharZero k]
    (h : ∃ S : SubBrTens k, S.IsBrFus ∧ ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
      IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B))
    {T : SubBrTens k} (hT : T.IsBrFus) :
    ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
      IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation T B) := by
  obtain ⟨S, hS, hB⟩ := h
  rw [eq_brFus hS] at hB
  rwa [eq_brFus hT]

/-- `BrFus` is fully dualizable, given that it exists as a presented space. -/
theorem brFus_hasDuals_of_exists
    (h : ∃ S : SubBrTens k, S.IsBrFus ∧ ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
      IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B)) :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
        IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B) ∧ HasDuals B) ∧
        ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4, IsSymmetricMonoidalComplete B →
          Nonempty (BrTensPresentation S B) → HasDuals B := by
  obtain ⟨S, hS, B, hB, ⟨P⟩⟩ := h
  exact ⟨S, hS, ⟨B, hB, ⟨P⟩, hasDuals_of_isBrFus hS P⟩,
    fun _ _ ⟨Q⟩ => hasDuals_of_isBrFus hS Q⟩

/-- Adjoints of compact preserving centered functors and full dualizability of `BrFus`, given
that it exists as a presented space. -/
theorem adjunctions_and_brFus_hasDuals_of_exists [CharZero k]
    (h : ∃ S : SubBrTens k, S.IsBrFus ∧ ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
      IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B)) :
    (∀ (A B : BrTensCat k) (C D : CentralAlg A B) (M N : CenteredBimod C D) (F : M ⟶ N),
        IsPrFusion k A.carrier → IsPrFusion k B.carrier →
        IsPrFusion k C.toTensCat.carrier → IsPrFusion k D.toTensCat.carrier →
        IsFiniteSemisimple k M.carrier → IsFiniteSemisimple k N.carrier →
        PreservesCompactObjects F.toHom.toBimoduleFunctor.toFunctor →
        (∃ G : N ⟶ M, PreservesCompactObjects G.toHom.toBimoduleFunctor.toFunctor ∧
            Nonempty (Bicategory.Adjunction G F)) ∧
          ∃ G : N ⟶ M, PreservesCompactObjects G.toHom.toBimoduleFunctor.toFunctor ∧
            Nonempty (Bicategory.Adjunction F G)) ∧
      (∃ S : SubBrTens k, S.IsBrFus) ∧
        ∀ S : SubBrTens k, S.IsBrFus →
          (∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
            IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B)) ∧
            ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4, IsSymmetricMonoidalComplete B →
              Nonempty (BrTensPresentation S B) → HasDuals B :=
  ⟨fun _ _ _ _ _ _ F _ _ hC hD hM hN hF =>
      FunctorAdjoints.exists_adjoints hC.2.1 hD.2.1 hM hN F hF,
    ⟨_, Closure.isBrFus_brFus k⟩, fun _ hS => ⟨exists_presented_of_isBrFus h hS,
      fun _ _ ⟨P⟩ => hasDuals_of_isBrFus hS P⟩⟩

end BraidedDualizability.BrTensModel
