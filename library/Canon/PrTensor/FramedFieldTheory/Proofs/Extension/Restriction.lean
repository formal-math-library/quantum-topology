import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.Stabilisation
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.StabilisationMap

/-!
# The restriction of a theory along the stabilisation at the point

The stabilisation carries the framed point to the framed point, so the restriction of a theory has
at the point the value of the theory at the point of one dimension more.

## Main results

* `BraidedDualizability.FFT.evalObj_objMap_precomp`: values of a restriction.
* `BraidedDualizability.FFT.evalObj_point_restriction`: the value of a restriction at the point.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord HigherCat.NUpleSimplicialSpace

universe u

namespace BraidedDualizability.FFT

/-- Restriction of coherent maps, followed by evaluation, is evaluation at the image. -/
private theorem precomp_evalAt {n : ℕ} {D : Type} [SmallCategory D]
    (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F) (G : D ⥤ SSet.{u})
    (d : D) (x : F'.obj d _⦋0⦌) :
    (coherentHom.precomp P α G).app (op (zeroIndex n)) ≫
        coherentHom.evalAt P (F := F') (G := G) d x =
      coherentHom.evalAt P (F := F) (G := G) d ((α.app d).app _ x) :=
  coherentNat.precomp_evalAt _ _ _

/-- The value of a restriction at an object is the value at the image of the object. -/
theorem evalObj_objMap_precomp {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (ι : A ⟶ A') (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (x : (A.obj (1 : ℕ)).Obj)
    (Z : (symmMonoidalFun A' B).Obj) :
    (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) (objMap (symmMonoidalFun.precomp ι B) Z) =
      (symmMonoidalFun.evalObj B (objMap (ι.app (1 : ℕ)) x)).app (op ⦋0⦌) Z := by
  rw [symmMonoidalFun.evalObj_eq, symmMonoidalFun.evalObj_eq]
  have h := precomp_evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
    (Functor.uncurry.map ι) (Functor.uncurry.obj B)
    (((1 : ℕ), op (zeroIndex n)) : SegalGamma × _) x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) Z

/-- The stabilisation sends the framed point to the framed point. -/
theorem app_point_of_isStabilisation {n : ℕ}
    {ι : PBordFrGamma n n ⋙ extensionFunctor n ⟶ PBordFrGamma (n + 1) (n + 1)}
    (h : PBordFrGamma.IsStabilisation ι) :
    ((ι.app (1 : ℕ)).app (op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) (PBordFrGamma.point n) =
      PBordFrGamma.point (n + 1) := by
  obtain ⟨h₁, h₂, h₃⟩ := h 1 (fun _ ↦ ⦋0⦌) 0 (PBordFrGamma.point n)
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (funext fun β ↦ Set.ext fun z ↦ ?_))
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact IntSimplex.ext (funext₂ fun j s ↦ (h₂ j s).1) (funext₂ fun j s ↦ (h₂ j s).2)
    · exact h₁ j
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    rw [h₃ 0, PBordFrGamma.mem_point_graph]
    refine (GraphInf.mem_prodInterval_iff _ z).trans ?_
    rw [PBordFrGamma.mem_point_graph]
    constructor
    · rintro ⟨⟨e₁, e₂, e₃, e₄⟩, h₄, h₅, h₆⟩
      refine ⟨e₁, Fin.lastCases ⟨h₄, h₅⟩ e₂, e₃, ?_⟩
      obtain ⟨_, ⟨⟨⟩, e⟩⟩ := z
      refine congrArg (Bundle.TotalSpace.mk PUnit.unit) ?_
      ext i
      refine Fin.lastCases h₆ (fun j ↦ ?_) i
      exact congrArg (fun e ↦ e.2 j) e₄
    · rintro ⟨e₁, e₂, e₃, e₄⟩
      exact ⟨⟨e₁, fun i ↦ e₂ i.castSucc, e₃, by rw [GraphInf.dropLast, e₄]⟩,
        (e₂ (Fin.last n)).1, (e₂ (Fin.last n)).2, by rw [e₄]⟩

/-- A restriction along the stabilisation keeps the value at the point. -/
theorem evalObj_point_restriction {n : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {ι : PBordFrGamma n n ⋙ extensionFunctor n ⟶ PBordFrGamma (n + 1) (n + 1)}
    (hι : PBordFrGamma.IsStabilisation ι)
    (Z' : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) B).Obj) :
    (symmMonoidalFun.evalObj B (ULift.up (PBordFrGamma.point n))).app (op ⦋0⦌)
        (objMap (symmMonoidalFun.precomp
          (A := (PBordFrGamma n n ⋙
            (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) ⋙ extensionFunctor n)
          (Functor.whiskerRight ι
            ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0})) B) Z') =
      (symmMonoidalFun.evalObj B (ULift.up (PBordFrGamma.point (n + 1)))).app (op ⦋0⦌) Z' :=
  (evalObj_objMap_precomp (n := n + 1)
    (A := (PBordFrGamma n n ⋙
      (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0}) ⋙ extensionFunctor n)
    (Functor.whiskerRight ι ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0})) B
    (ULift.up (PBordFrGamma.point n)) Z').trans (congrArg
      (fun x ↦ (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z')
      (congrArg ULift.up (app_point_of_isStabilisation hι)))

end BraidedDualizability.FFT
