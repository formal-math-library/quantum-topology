/-
Objects of the pointed space over the objects of a sub-4-category.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointVertex

/-!
# The pointed object of an object of the sub-4-category

The label of the point of an object `X` is a 1-morphism out of the image of the unit, so it is a
vertex of the point fibre followed by an equivalence. This vertex is a point, and the object of
the pointed space over it lies over the presented object of `X`.

* `BraidedDualizability.RigidField.exists_pointed_object`: the object.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k)

/-- A map from `⟨1⟩` to itself is the identity or factors through `⟨0⟩`. -/
theorem eq_id_or_eq_zeroHom_comp (φ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :
    φ = 𝟙 _ ∨ φ = SegalGamma.zeroHom _ ≫ SegalGamma.fromZero := by
  have h0 : φ.hom.toFun (0 : Fin 2) = (0 : Fin 2) := φ.hom.map_point
  rcases Fin.exists_fin_two.mp ⟨φ.hom.toFun (1 : Fin 2), rfl⟩ with h | h
  · right
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext i
    fin_cases i
    · exact h0
    · exact h
  · left
    apply InducedCategory.hom_ext
    apply Pointed.Hom.ext
    funext i
    fin_cases i
    · exact h0
    · exact h

variable {P hP R}

/-- A vertex at `⟨1⟩` is a point at all images when it is one and products of points are
points. -/
theorem isPointAt_one {z : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z)
    (hz : IsPoint P (markedComparison P.complete) R (unitArr P hP z)) : IsPointAt P hP R z := by
  intro φ
  rcases eq_id_or_eq_zeroHom_comp φ with rfl | rfl
  · rw [CategoryTheory.Functor.map_id]
    exact hz
  · rw [CategoryTheory.Functor.map_comp]
    exact hprod 0 _ (fun β => β.elim0) SegalGamma.fromZero

/-- An identification of 1-morphisms out of the image of the unit, moved to the label of the
vector spaces. -/
theorem nonempty_iso_unitArr_comp {a : levelHomotopyBicat P.complete.1.1}
    (h₀ : (⟨baseVertex A e (1 : ℕ)⟩ : levelHomotopyBicat P.complete.1.1) = a)
    {b c : levelHomotopyBicat P.complete.1.1}
    {f : (⟨baseVertex A e (1 : ℕ)⟩ : levelHomotopyBicat P.complete.1.1) ⟶ c}
    {g : (⟨baseVertex A e (1 : ℕ)⟩ : levelHomotopyBicat P.complete.1.1) ⟶ b}
    {w : b ⟶ c} {f' : a ⟶ c} {g' : a ⟶ b} (ef : f'.edge = f.edge) (eg : g'.edge = g.edge)
    (h : Nonempty (f ≅ g ≫ w)) : Nonempty (f' ≅ g' ≫ w) := by
  subst h₀
  obtain rfl := FFT.markedArr_ext ef
  obtain rfl := FFT.markedArr_ext eg
  exact h

variable (hP R) in
/-- The label of the point of an object is a point followed by an equivalence. -/
theorem exists_isPoint_of_obj {X : BrTensCat k} (hX : R.obj X) :
    ∃ z : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌,
      IsPoint P (markedComparison P.complete) R (unitArr P hP z) ∧
        SSet.π₀.mk (pointEnd z) = SSet.π₀.mk (levelObject (P.obj ⟨X, trivial⟩)) := by
  let C₀ := markedComparison P.complete
  let i : (oneLabels P).Bicat C₀ := ⟨⟨X, trivial⟩⟩
  let p := labelHom P C₀ (pointLabel P C₀ i)
  let f : (⟨baseVertex A e (1 : ℕ)⟩ : levelHomotopyBicat P.complete.1.1) ⟶ labelObj P C₀ i :=
    ⟨p.edge, p.start_eq.trans (baseVertex_one P hP).symm, p.end_eq⟩
  obtain ⟨z, w, hw, hi, hend⟩ := exists_pointArr_comp_iso P.complete.1.1 f
  obtain ⟨j⟩ := nonempty_iso_unitArr_comp (P := P) (congrArg MarkedBicat.mk (baseVertex_one P hP))
    (f' := p) (g' := unitArr P hP z) rfl rfl hi
  obtain ⟨w', ⟨η⟩, ⟨ε⟩⟩ := hw
  have hp : IsPoint P C₀ R p :=
    ⟨{ obj := i
       mem := hX
       equiv := Bicategory.Equivalence.id _
       iso := ρ_ _ }⟩
  exact ⟨z, hp.comp_of_iso (w := w') ⟨w, ⟨ε.symm⟩, ⟨η.symm⟩⟩
    (whiskerRightIso j w' ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ η.symm ≪≫ ρ_ _), hend⟩

variable (hP R) in
/-- **The pointed object of an object.** Over the presented object of an object of the
sub-4-category lies an object of the pointed space. -/
theorem exists_pointed_object (hA : IsSymmetricMonoidalComplete A)
    (hprod : ∀ (m : ℕ) z, (∀ β, IsPointAt P hP R
      (((pointFibre A e).map (SegalGamma.segalMorphism m β)).app (op ⦋0⦌) z)) →
        IsPointAt P hP R z)
    {X : BrTensCat k} (hX : R.obj X) :
    ∃ y : ((pointed P hP R).obj (1 : ℕ)).Obj, IsEquivalentObj (A.obj (1 : ℕ))
      (objMap ((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)) y)
      (P.obj ⟨X, trivial⟩) := by
  obtain ⟨z, hz, hend⟩ := exists_isPoint_of_obj hP R hX
  let q := pointVertex P hP R z (isPointAt_one hprod hz)
  obtain ⟨w, -, hw, -⟩ := exists_objects (A := A) (g := pointSpaceTarget P hP R) (1 : ℕ)
  let f : zeroIndex 4 ⟶ (consFunctor 3).obj (⦋0⦌, zeroIndex 3) :=
    eqToHom (funext fun i => Fin.cases rfl (fun _ => rfl) i)
  refine ⟨(((pointed P hP R).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (w.app (op ⦋0⦌) q), ?_⟩
  refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2 ?_
  have hι : objMap ((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ))
      ((((pointed P hP R).obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (w.app (op ⦋0⦌) q)) =
      ((A.obj (1 : ℕ)).map f.op).app (op ⦋0⦌)
        (((pointSpaceTarget P hP R).app (1 : ℕ)).app (op ⦋0⦌) q) :=
    (congrArg (fun t => t.app (op ⦋0⦌) (w.app (op ⦋0⦌) q))
      (((repointedι (n := 2 + 1) A (pointSpaceTarget P hP R)).app (1 : ℕ)).naturality f.op)).trans
      (congrArg (((A.obj (1 : ℕ)).map f.op).app (op ⦋0⦌))
        (congrArg (fun t => t.app (op ⦋0⦌) q) hw))
  have hq : ((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌) q = z :=
    componentsFunctorι_componentsVertex (map_mem_pointSet P hP R) z _
  have hg : ((pointSpaceTarget P hP R).app (1 : ℕ)).app (op ⦋0⦌) q =
      ((A.obj (1 : ℕ)).map (simplexIndexIso 2 ⦋0⦌).inv.op).app (op ⦋0⦌) (pointEnd z) :=
    congrArg (fun x => ((A.obj (1 : ℕ)).map (simplexIndexIso 2 ⦋0⦌).inv.op).app (op ⦋0⦌)
      (pointEnd x)) hq
  rw [hι, hg]
  refine (π₀_mk_app_eq ((A.obj (1 : ℕ)).map f.op)
    (π₀_mk_app_eq ((A.obj (1 : ℕ)).map (simplexIndexIso 2 ⦋0⦌).inv.op) hend)).trans ?_
  refine congrArg SSet.π₀.mk ?_
  refine ((map_app_map_app (A.obj (1 : ℕ)) _ _ _).trans (map_app_map_app (A.obj (1 : ℕ)) _ _ _)).trans
    ?_
  exact (congrArg (fun t => ((A.obj (1 : ℕ)).map (Quiver.Hom.op t)).app (op ⦋0⦌) _)
    (hom_zeroIndex_ext _ (𝟙 (zeroIndex 4)))).trans (by simp)

end BraidedDualizability.RigidField

end
