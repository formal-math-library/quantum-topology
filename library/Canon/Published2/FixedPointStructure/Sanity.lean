/-
Tests for objects with the structure of a homotopy fixed point.
-/
import Canon.Published2.FixedPointStructure
import Canon.Bordism.Higher.PointEvaluation.Sanity
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.Links2.FixedPointStructure.FixedTheory
import Canon.Topology.RotationGroup

/-!
# Tests for objects with the structure of a homotopy fixed point

For the trivial group the structure is a framed field theory with the object as its value at the
point. Field theories on manifolds without framings give objects with the structure for every group.
In dimension one, where the reflection of the line sends an object to its dual, the integer `1` is
the value of a framed field theory and has no structure for `O(1)`.
-/

namespace Published2.FixedPointStructure.Test

open CategoryTheory Simplicial Opposite HigherCat HigherBord

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {G : Type} [TopologicalSpace G]
  [Group G] [IsTopologicalGroup G] {χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ}
  {x y : (C.obj (1 : ℕ)).Obj}

/-- The structure passes to equivalent objects. -/
theorem HasFixedPointStructure.congr (hC : IsCompleteNFoldSegal (C.obj (1 : ℕ)))
    (h : HasFixedPointStructure C χ x) (e : IsEquivalentObj (C.obj (1 : ℕ)) x y) :
    HasFixedPointStructure C χ y := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z,
    FurtherTheory.FusionLoops.HigherCat.isEquivalentObj_trans_of_isCompleteNFoldSegal hC hz e⟩

/-- **Framings.**  For the trivial group the structure says that the object is the value at the
point of a framed field theory, up to equivalence. -/
theorem hasFixedPointStructure_one_iff :
    HasFixedPointStructure C (1 : PUnit →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) x ↔
      ∃ Z : (symmMonoidalFun (PBordFrGamma n n) C).core _⦋0⦌,
        IsEquivalentObj (C.obj (1 : ℕ)) ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌) Z) x := by
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨_, hx⟩
  · rintro ⟨Z, hZ⟩
    refine ⟨PBordFrGamma.trivialFixedPoint Z, ?_⟩
    rwa [PBordFrGamma.forget_trivialFixedPoint]

/-- A map to a discrete space takes the same value at the underlying point of a homotopy fixed point
of a group `G`, which acts through `χ : G → H`, and at its translates. -/
theorem app_forget_eq {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H] (χ : G →ₜ* H)
    {Y : SSet.{0}} (m : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) Y) {S : Type}
    (f : Y ⟶ discrete.obj S)
    (h : letI := extSing.compHom χ Y
      (homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G) Y) _⦋0⦌) (g : G) :
    letI := extSing.compHom χ Y
    f.app (op ⦋0⦌) ((homotopyFixedPoints.forget _ Y).app (op ⦋0⦌) h) =
      f.app (op ⦋0⦌) (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) Y
        (ContinuousMap.const _ (χ g)) ((homotopyFixedPoints.forget _ Y).app (op ⦋0⦌) h)) := by
  let := extSing.compHom χ Y
  obtain ⟨e, e1, e0⟩ := homotopyFixedPoints.exists_edge_forget_smulApp _ Y h
    (ContinuousMap.const _ g)
  refine (congrArg _ e1).symm.trans (Eq.trans ?_ (congrArg _ e0))
  exact (NatTrans.naturality_apply f (SimplexCategory.δ 1).op e).trans
    (NatTrans.naturality_apply f (SimplexCategory.δ 0).op e).symm

/-- **Self-duality.**  In dimension one, when an element `g` of the group acts as the reflection of
the line, an object with the structure is its own dual: in a commutative monoid, an element `a` with
`a + a = 0`. -/
theorem add_self_eq_zero {M : Type} [AddCommMonoid M] {a : M}
    {χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ} {g : G} (hg : χ g = -1)
    (h : HasFixedPointStructure ((gammaConst 1).obj (AddCommMonCat.of M)) χ
      (gammaConst.ofElement 1 (op (zeroIndex 1)) a)) : a + a = 0 := by
  obtain ⟨h, hx⟩ := h
  have hd := app_forget_eq χ (PBordFrGamma.symmMonoidalFunModObj 1
    ((gammaConst 1).obj (AddCommMonCat.of M))) (S := Fin 1 → M)
    (PBordFrGamma.evalPoint 1 ((gammaConst 1).obj (AddCommMonCat.of M))) h g
  rw [hg] at hd
  have ha := congrArg gammaConst.toElement
    (eq_of_isEquivalentObj_const_discrete (S := Fin 1 → M) hx)
  exact (congrArg₂ (· + ·) ha ((congrArg gammaConst.toElement hd.symm).trans ha)).symm.trans
    (PointEvaluationSanity.evalPoint_add_smul_neg_one _)

/-- **Theories without framings.**  The value at the point of a field theory `F` on the manifolds
without framing has the structure for every group, in particular for the rotation group. -/
theorem hasFixedPointStructure_forget (F : PBordGamma n n ⟶ C) :
    HasFixedPointStructure C χ
      (((((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F).app
        (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) (PBordFrGamma.point n)) := by
  obtain ⟨h, hh⟩ := exists_forget_eq χ
    ((PBordStrGamma.forget _ _ n n : PBordFrGamma n n ⟶ PBordGamma n n) ≫ F)
    fun m k c γ x => congrArg (((F.app m).app k).app c) (StableStrTuple.forget_rotate γ x)
  have e := (congrArg ((PBordFrGamma.evalPoint n C).app (op ⦋0⦌)) hh).trans
    (PointEvaluationSanity.evalPoint_ofNatTrans n _)
  exact ⟨h, (congrArg (IsEquivalentObj (C.obj (1 : ℕ)) _) e).mp (isEquivalentObj_self _ _)⟩

/-- The constant framed field theory with a truth value `b` as its only value is fixed by the
rotations, so that `b` has the structure of a homotopy fixed point of `SO(3)`. -/
theorem hasFixedPointStructure_const (b : Bool) :
    HasFixedPointStructure (boolTarget 3) (Matrix.rotationGroup.inclusion 3) b :=
  hasFixedPointStructure_forget (C := boolTarget 3)
    { app := fun _ => { app := fun _ => SSet.const (Y := discrete.obj Bool) b } }

/-- The integer `1` is the value at the point of no field theory on manifolds without orientation:
it has no structure for `O(1)`. -/
theorem not_hasFixedPointStructure_int :
    ¬ HasFixedPointStructure ((gammaConst 1).obj (AddCommMonCat.of ℤ))
      (ContinuousMonoidHom.id (Matrix.orthogonalGroup (Fin 1) ℝ))
      (gammaConst.ofElement 1 (op (zeroIndex 1)) 1) := fun h => by
  simpa using add_self_eq_zero (g := -1) rfl h

/-- **Objects without duals.**  In the natural numbers the object `1` has no dual, so that it has no
structure for any group. -/
theorem not_hasFixedPointStructure_nat (χ : G →ₜ* Matrix.orthogonalGroup (Fin 1) ℝ) :
    ¬ HasFixedPointStructure ((gammaConst 1).obj (AddCommMonCat.of ℕ)) χ
      (gammaConst.ofElement 1 (op (zeroIndex 1)) 1) := fun ⟨_, hx⟩ =>
  PointEvaluationSanity.evalPoint_ne_one _
    (eq_of_isEquivalentObj_const_discrete (S := Fin 1 → ℕ) hx)

end Published2.FixedPointStructure.Test
