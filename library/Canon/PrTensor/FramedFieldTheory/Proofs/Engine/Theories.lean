/-
Field theories in every universe from objects with duals over a target.
-/
import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.LaxArrow
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Completion
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.Descent

/-!
# Field theories in every universe

The cobordism hypothesis for targets in universe zero gives, for a map from a symmetric monoidal
object with duals to a complete target in any universe and an object of its source, a field theory
with that value at the point and all values, up to paths, in the image of the map.

## Main results

* `BraidedDualizability.FFTEngine.exists_theory_over`
-/

universe v

open CategoryTheory Opposite Simplicial HigherCat HigherBord MonoidalCategory
  CartesianMonoidalCategory
open BraidedDualizability.BrTensModel.Small

namespace BraidedDualizability.FFTEngine

variable {n : ℕ}

/-- The value of a coherent map at a vertex of any level of its source. -/
abbrev valueAt {F A : Diagram.{v} n} (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (y : ((F.obj d.1).obj d.2) _⦋0⦌) (Z : (symmMonoidalFun F A).Obj) :
    ((A.obj d.1).obj d.2) _⦋0⦌ :=
  (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
    (F := Functor.uncurry.obj F) (G := Functor.uncurry.obj A) d y).app (op ⦋0⦌) Z

theorem valueAt_postcompObj {F A B : Diagram.{v} n} (g : A ⟶ B)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (y : ((F.obj d.1).obj d.2) _⦋0⦌)
    (Z : (symmMonoidalFun F A).Obj) :
    valueAt d y (symmMonoidalFun.postcompObj g Z) =
      ((g.app d.1).app d.2).app (op ⦋0⦌) (valueAt d y Z) := by
  have h := coherentNat.postcomp_evalAt
    (F := Functor.uncurry.obj F ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{v} n).obj (zeroIndex n)))
    (Functor.uncurry.map g) d ⟨y, ULift.up (Quot.mk _ (toZero d.2.unop))⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) Z

theorem evalObj_eq_valueAt {F A : Diagram.{v} n} (p : (F.obj (1 : ℕ)).Obj)
    (Z : (symmMonoidalFun F A).Obj) :
    (symmMonoidalFun.evalObj (A := F) A p).app (op ⦋0⦌) Z =
      valueAt (F := F) ((((1 : ℕ) : SegalGamma), op (zeroIndex n))) p Z := by
  rw [symmMonoidalFun.evalObj_eq (A := F) A p]
  rfl

/-- The values of a lifted theory followed by a map out of its lifted target. -/
theorem valueAt_lift {P C : Diagram.{0} n} {A : Diagram.{v} n} (g : liftGamma.{v} C ⟶ A)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (y : ((P.obj d.1).obj d.2) _⦋0⦌)
    (Z : (symmMonoidalFun P C).Obj) :
    valueAt (F := liftGamma.{v} P) d (ULift.up.{v, 0} y)
        (symmMonoidalFun.postcompObj g ((liftCore P C).app (op ⦋0⦌) (ULift.up.{v, 0} Z))) =
      ((g.app d.1).app d.2).app (op ⦋0⦌) (ULift.up.{v, 0} (valueAt d y Z)) := by
  refine (valueAt_postcompObj (F := liftGamma.{v} P) g d (ULift.up.{v, 0} y) _).trans ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (liftCore_evalAt.{v} P C d y) (op ⦋0⦌))
    (ULift.up.{v, 0} Z)
  exact congrArg (fun t => ((g.app d.1).app d.2).app (op ⦋0⦌) t) h

/-- The elements of a lifted diagram form a small type. -/
theorem small_range_elMap {C : Diagram.{0} n} {X : Diagram.{v} n} (α : liftGamma.{v} C ⟶ X) :
    Small.{0} (Set.range (elMap α)) :=
  have : Small.{0} (El (liftGamma.{v} C)) :=
    small_of_surjective (f := fun p : Σ d : Idx n, (((C.obj d.1.1).obj d.1.2).obj d.2) =>
      (⟨p.1, ULift.up.{v, 0} p.2⟩ : El (liftGamma.{v} C))) fun ⟨d, x⟩ => ⟨⟨d, x.down⟩, rfl⟩
  small_range _

/-- A map whose elements lie in the image of an injective map factors through it. -/
theorem exists_factor {P Q X : Diagram.{v} n} (α : P ⟶ X) (ι : Q ⟶ X) (hι : IsInjective ι)
    (h : Set.range (elMap α) ⊆ Set.range (elMap ι)) : ∃ β : P ⟶ Q, β ≫ ι = α := by
  have he : ∀ m K q (x : ((P.obj m).obj K).obj q), ∃ y,
      ((ι.app m).app K).app q y = ((α.app m).app K).app q x := fun m K q x => by
    obtain ⟨⟨d, y⟩, hy⟩ := h ⟨⟨((m, K), q), x⟩, rfl⟩
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hy
    exact ⟨y, eq_of_heq hy⟩
  choose f hf using he
  refine ⟨{
    app := fun m =>
      { app := fun K =>
          { app := fun q => ↾(f m K q)
            naturality := fun q q' g => ConcreteCategory.hom_ext _ _ fun x => hι m K q' (by
              refine (hf m K q' _).trans (Eq.trans ?_
                (NatTrans.naturality_apply ((ι.app m).app K) g (f m K q x)).symm)
              rw [hf]
              exact NatTrans.naturality_apply ((α.app m).app K) g x) }
        naturality := fun K L φ => by
          ext q x
          refine hι m L q ((hf m L q _).trans (Eq.trans ?_ (ConcreteCategory.congr_hom
            (NatTrans.congr_app ((ι.app m).naturality φ) q) (f m K q x)).symm))
          refine (ConcreteCategory.congr_hom (NatTrans.congr_app ((α.app m).naturality φ) q)
            x).trans ?_
          exact congrArg (fun t => ((X.obj m).map φ).app q t) (hf m K q x).symm }
    naturality := fun m m' g => by
      ext K q x
      refine hι m' K q ((hf m' K q _).trans (Eq.trans ?_ (ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app (ι.naturality g) K) q) (f m K q x)).symm))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (α.naturality g) K) q) x).trans ?_
      exact congrArg (fun t => ((X.map g).app K).app q t) (hf m K q x).symm }, ?_⟩
  ext m K q x
  exact hf m K q x

/-- Paths between the values in universe zero give paths between their lifts' images. -/
theorem π₀_mk_app_up {P : SSet.{0}} {Y : SSet.{v}} (g : SSet.uliftFunctor.{v, 0}.obj P ⟶ Y)
    {a b : P _⦋0⦌} (h : SSet.π₀.mk a = SSet.π₀.mk b) :
    SSet.π₀.mk (g.app (op ⦋0⦌) (ULift.up.{v, 0} a)) =
      SSet.π₀.mk (g.app (op ⦋0⦌) (ULift.up.{v, 0} b)) := by
  have := congrArg (π₀Map (K := P) (K' := Y)
    { app := fun m x => g.app m (ULift.up.{v, 0} x)
      naturality := fun φ x => NatTrans.naturality_apply g φ (ULift.up.{v, 0} x) }) h
  rwa [π₀Map_mk, π₀Map_mk] at this

/-- **Field theories in every universe.** For a map from a symmetric monoidal object with duals to
a symmetric monoidal complete one and an object of the source there is a framed field theory with
that value at the point whose values are, up to paths, images of cells of the source. -/
theorem exists_theory_over {A : Diagram.{v} (n + 1)} (hA : IsSymmetricMonoidalComplete A)
    {D : Diagram.{v} (n + 1)} (hD : IsSymmetricMonoidal D) (hd : HasDuals D) (F : D ⟶ A)
    (x : (D.obj (1 : ℕ)).Obj) :
    ∃ Z : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma (n + 1) (n + 1))) A).Obj,
      SSet.π₀.mk ((symmMonoidalFun.evalObj A (A := liftGamma.{v} (PBordFrGamma (n + 1) (n + 1)))
          (ULift.up.{v, 0} (PBordFrGamma.point (n + 1)))).app (op ⦋0⦌) Z) =
        SSet.π₀.mk (NUpleSimplicialSpace.objMap (F.app (1 : ℕ)) x) ∧
      ∀ d y, ∃ b, SSet.π₀.mk (valueAt d y Z) =
        SSet.π₀.mk (((F.app d.1).app d.2).app (op ⦋0⦌) b) := by
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) :=
    fun m K => (hD.1 m).1.kanComplex_obj 0 K.unop
  obtain ⟨CD, ιD, -, hxD, -, hCD⟩ := exists_pure_descent
    ({⟨((((1 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _), op ⦋0⦌), x⟩} : Set (El D))
  obtain ⟨⟨d₀, x₀⟩, hx₀⟩ := hxD rfl
  obtain ⟨rfl, hx₀⟩ := Sigma.mk.inj_iff.1 hx₀
  have := small_range_elMap (ιD ≫ F)
  obtain ⟨CA, ιA, hιA, hSA, hCA, -⟩ := exists_pure_descent (Set.range (elMap (ιD ≫ F)))
  obtain ⟨β, hβ⟩ := exists_factor (ιD ≫ F) ιA hιA hSA
  obtain ⟨F₀, rfl⟩ := exists_liftHom_eq β
  obtain ⟨B', F', hB', hdB', hfwd, hbwd⟩ :=
    exists_complete_over (hCA hA) ((hCD kD).1 hD) ((hCD kD).2 hd) F₀
  obtain ⟨b₀, hb₀⟩ := hfwd (1 : ℕ) (op (zeroIndex (n + 1))) x₀.down
  obtain ⟨c, hc⟩ :=
    ((cobordism_hypothesis_framed_proved (n + 1) B' hB').2 hdB').2.bijective_mapπ₀.2
      (SSet.π₀.mk b₀)
  obtain ⟨Z₀, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  let Z₁ : (symmMonoidalFun (liftGamma.{v} (PBordFrGamma (n + 1) (n + 1)))
      (liftGamma.{v} B')).Obj := (liftCore _ B').app (op ⦋0⦌) (ULift.up.{v, 0} Z₀)
  refine ⟨symmMonoidalFun.postcompObj (liftHom F' ≫ ιA) Z₁, ?_⟩
  have hval : ∀ d y, valueAt d (ULift.up.{v, 0} y)
      (symmMonoidalFun.postcompObj (liftHom F' ≫ ιA) Z₁) =
        ((ιA.app d.1).app d.2).app (op ⦋0⦌)
          (ULift.up.{v, 0} (((F'.app d.1).app d.2).app (op ⦋0⦌) (valueAt d y Z₀))) := fun d y => by
    exact valueAt_lift (liftHom F' ≫ ιA) d y Z₀
  have hι : ∀ m K b, ((ιA.app m).app K).app (op ⦋0⦌)
      (ULift.up.{v, 0} (((F₀.app m).app K).app (op ⦋0⦌) b)) =
        ((F.app m).app K).app (op ⦋0⦌) (((ιD.app m).app K).app (op ⦋0⦌) (ULift.up.{v, 0} b)) :=
    fun m K b => ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (NatTrans.congr_app hβ m) K) (op ⦋0⦌)) (ULift.up.{v, 0} b)
  refine ⟨?_, fun d ⟨y⟩ => ?_⟩
  · refine (congrArg SSet.π₀.mk ((evalObj_eq_valueAt
      (F := liftGamma.{v} (PBordFrGamma (n + 1) (n + 1))) (A := A)
      (ULift.up.{v, 0} (PBordFrGamma.point (n + 1))) _).trans
      (hval (((1 : ℕ), op (zeroIndex (n + 1))) : SegalGamma × _)
        (PBordFrGamma.point (n + 1))))).trans ?_
    rw [← evalObj_eq_valueAt (F := PBordFrGamma (n + 1) (n + 1)) (A := B')
      (PBordFrGamma.point (n + 1)) Z₀]
    refine (π₀_mk_app_up _ ?_).trans ((congrArg SSet.π₀.mk (hι _ _ x₀.down)).trans ?_)
    · refine Eq.trans ?_ hb₀
      have := congrArg (SSet.mapπ₀ ((F'.app (1 : ℕ)).app (op (zeroIndex (n + 1))))) hc
      exact ((SSet.mapπ₀_mk _ _).symm.trans this).trans (SSet.mapπ₀_mk _ _)
    · exact congrArg (fun t => SSet.π₀.mk (((F.app (1 : ℕ)).app _).app (op ⦋0⦌) t))
        (eq_of_heq hx₀)
  · obtain ⟨b, hb⟩ := hbwd d.1 d.2 (valueAt d y Z₀)
    refine ⟨((ιD.app d.1).app d.2).app (op ⦋0⦌) (ULift.up.{v, 0} b), ?_⟩
    rw [hval, ← hι]
    exact π₀_mk_app_up _ hb

end BraidedDualizability.FFTEngine
