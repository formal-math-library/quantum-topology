import Canon.PrTensor.FramedFieldTheory.Proofs.Strict.PairFibration
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# The space of paths of a functor out of `Γ`

The levelwise paths of a symmetric monoidal complete fold Segal space form one. Its two
evaluations are levelwise trivial fibrations and together a fibration, so cells with equivalent
values are joined by cells of paths with exactly those values.

## Main definitions and results

* `BraidedDualizability.FFT.pathsGamma A`, `BraidedDualizability.FFT.evGamma A i`
* `BraidedDualizability.FFT.isSymmetricMonoidalComplete_pathsGamma`
* `BraidedDualizability.FFT.IsPairFibration.exists_arrow`: lifts of identities.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace BraidedDualizability.FFT

open _root_.HigherCat BraidedDualizability.Transport

open NUpleSimplicialSpace

/-- The evaluation of paths at an end, natural in the simplicial set. -/
noncomputable def pathSpace.evNatTrans (i : Fin 2) : ihom (Δ[1] : SSet.{u}) ⟶ 𝟭 SSet.{u} where
  app Z := pathSpace.ev Z i
  naturality _ _ γ := pathSpace.map_ev γ i

variable {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- The functor out of `Γ` of levelwise paths. -/
noncomputable def pathsGamma : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  A ⋙ (Functor.whiskeringRight _ _ _).obj (ihom (Δ[1] : SSet.{u}))

/-- The evaluation of levelwise paths at an end. -/
noncomputable def evGamma (i : Fin 2) : pathsGamma A ⟶ A where
  app m := Functor.whiskerLeft (A.obj m) (pathSpace.evNatTrans i)
  naturality _ _ φ := by
    ext M : 2
    exact pathSpace.map_ev _ i

variable {A}

/-- The two evaluations of levelwise paths in Kan complexes form a fibration. -/
theorem isPairFibration_evGamma (hA : IsSymmetricMonoidalComplete A) (m : SegalGamma) :
    IsPairFibration ((evGamma A 0).app m) ((evGamma A 1).app m) := fun M =>
  have := (hA.2 m).2.1 M.unop
  fibration_lift_pathSpace_ev ((A.obj m).obj M)

/-- The evaluation of levelwise paths in Kan complexes is a levelwise trivial fibration. -/
theorem isLevelTrivialFibration_evGamma (hA : IsSymmetricMonoidalComplete A) (m : SegalGamma)
    (i : Fin 2) : IsLevelTrivialFibration ((evGamma A i).app m) := fun M => by
  intro P Q j hj
  have : SSet.KanComplex ((A.obj m).obj M) := (hA.2 m).2.1 M.unop
  have := kanComplex_pathSpace ((A.obj m).obj M)
  have := fibration_lift_pathSpace_ev ((A.obj m).obj M)
  have := fibration_fst ((A.obj m).obj M) ((A.obj m).obj M)
  have := fibration_snd ((A.obj m).obj M) ((A.obj m).obj M)
  have : Fibration (pathSpace.ev ((A.obj m).obj M) i) := by
    have h : i = 0 ∨ i = 1 := by omega
    rcases h with rfl | rfl
    · rw [← lift_fst (pathSpace.ev ((A.obj m).obj M) 0) (pathSpace.ev ((A.obj m).obj M) 1)]
      infer_instance
    · rw [← lift_snd (pathSpace.ev ((A.obj m).obj M) 0) (pathSpace.ev ((A.obj m).obj M) 1)]
      infer_instance
  have : Mono j := hj
  exact hasLiftingProperty_of_fibration_of_isWeakEquivalence
    (isWeakEquivalence_pathSpace_ev _ i) j

/-- The levelwise paths of a symmetric monoidal complete fold Segal space form one. -/
theorem isSymmetricMonoidalComplete_pathsGamma (hA : IsSymmetricMonoidalComplete A) :
    IsSymmetricMonoidalComplete (pathsGamma A) :=
  isSymmetricMonoidalComplete_of_levelwise (evGamma A 0)
    (fun m M => have := (hA.2 m).2.1 M.unop; kanComplex_pathSpace ((A.obj m).obj M))
    (fun _ _ => isWeakEquivalence_pathSpace_ev _ 0) hA

/-- Equivalent objects are the ends of an object of paths. -/
theorem exists_path (hA : IsSymmetricMonoidalComplete A) {m : SegalGamma} {x y : (A.obj m).Obj}
    (h : IsEquivalentObj (A.obj m) x y) :
    ∃ p, objMap ((evGamma A 0).app m) p = x ∧ objMap ((evGamma A 1).app m) p = y := by
  have := (hA.2 m).2.1 (zeroIndex n)
  have hev : ∀ i, objMap ((evGamma A i).app m)
      ((pathSpace.const _).app (op ⦋0⦌) x : ((pathsGamma A).obj m).Obj) = x := fun i =>
    ConcreteCategory.congr_hom (congr_app (pathSpace.const_ev _ i) (op ⦋0⦌)) x
  exact (isPairFibration_evGamma hA m).exists_objMap_eq
    ((pathSpace.const _).app (op ⦋0⦌) x : ((pathsGamma A).obj m).Obj)
    (congrArg SSet.π₀.mk (hev 0))
    ((congrArg SSet.π₀.mk (hev 1)).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 m) x y).1 h))

/-- An arrow equivalent to an identity is one end of an arrow whose other end is an identity. -/
theorem IsPairFibration.exists_arrow
    {X Y₁ Y₂ : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y₁} {g : X ⟶ Y₂}
    (h : IsPairFibration f g) (h₁ : IsCompleteNFoldSegal Y₁) (h₂ : IsCompleteNFoldSegal Y₂)
    (x : X.Obj) {a : (Y₁.homSpace (objMap f x) (objMap f x)).Obj}
    (ha : IsEquivalentObj _ a (Y₁.idHom (objMap f x))) :
    ∃ L, objMap (NUpleSimplicialSpace.homSpaceMap f x x) L = a ∧
      objMap (NUpleSimplicialSpace.homSpaceMap g x x) L = Y₂.idHom (objMap g x) := by
  have c₁ := isCompleteNFoldSegal_homSpace h₁ (objMap f x) (objMap f x)
  have c₂ := isCompleteNFoldSegal_homSpace h₂ (objMap g x) (objMap g x)
  have := c₁.2.1 (zeroIndex n)
  have := c₂.2.1 (zeroIndex n)
  refine (h.homSpaceMap x x).exists_objMap_eq (X.idHom x) ?_ ?_
  · rw [objMap_homSpaceMap_idHom]
    exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal c₁ _ _).1 ha).symm
  · rw [objMap_homSpaceMap_idHom]

end BraidedDualizability.FFT
