/-
The networks of the five tetrahedra under a linear ribbon functor.
-/
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorTrace
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The networks under a ribbon functor

A linear ribbon functor, with the comparison isomorphisms of its tensor products, takes the two
networks of a 4-simplex to networks with the same values: it keeps braidings and the scalars of
traces, and a trace does not change under conjugation.

## Main results

* `HandleCalculus.fifteenJPos_map`, `HandleCalculus.fifteenJNeg_map`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon (endScalar catTrace)
open Canon.StateSum

namespace HandleCalculus

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Canon.RibbonCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] [Canon.RibbonCategory D]
  {F : C ⥤ D} [F.Monoidal] (h : Canon.IsRibbonFunctor F)

include h in
/-- A ribbon functor takes braidings to braidings. -/
theorem braiding_obj_hom (X Y : C) :
    (β_ (F.obj X) (F.obj Y)).hom = μ F X Y ≫ F.map (β_ X Y).hom ≫ δ F Y X := by
  rw [← Category.assoc, h.map_braiding X Y]
  simp

include h in
/-- A ribbon functor takes inverse braidings to inverse braidings. -/
theorem braiding_obj_inv (X Y : C) :
    (β_ (F.obj X) (F.obj Y)).inv = μ F Y X ≫ F.map (β_ X Y).inv ≫ δ F X Y := by
  rw [← cancel_epi (β_ (F.obj X) (F.obj Y)).hom, Iso.hom_inv_id, braiding_obj_hom h]
  simp

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [Canon.IsFiniteSemisimpleSpherical k C]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [Canon.IsFiniteSemisimpleSpherical k D]

omit [MonoidalPreadditive D] [MonoidalLinear k D] [Canon.IsFiniteSemisimpleSpherical k D] in
/-- The scalar of a trace is kept by conjugation. -/
theorem endScalar_catTrace_conj [Canon.HasScalarEnd_o k (𝟙_ D)] [Canon.IsSpherical D] {P Q : D}
    (i : P ⟶ Q) (j : Q ⟶ P) (hji : j ≫ i = 𝟙 Q) (e' : Q ⟶ Q) :
    endScalar k (catTrace (i ≫ e' ≫ j)) = endScalar k (catTrace e') := by
  congr 1
  rw [Canon.IsSpherical.trace_eq, Canon.rightCatTrace_comm, Category.assoc, hji,
    Category.comp_id, ← Canon.IsSpherical.trace_eq]

variable [F.Linear k] {a034 a023 a012 a013 a123 a014 a134 a124 a234 a024 : C}

include h in
/-- A linear ribbon functor keeps the value of the positive network. -/
theorem fifteenJPos_map (g4 : a023 ⊗ a012 ⟶ a123 ⊗ a013) (g2 : a034 ⊗ a013 ⟶ a134 ⊗ a014)
    (g0 : a134 ⊗ a123 ⟶ a234 ⊗ a124) (f3 : a124 ⊗ a014 ⟶ a024 ⊗ a012)
    (f1 : a234 ⊗ a024 ⟶ a034 ⊗ a023) :
    fifteenJPos k (μ F _ _ ≫ F.map g4 ≫ δ F _ _) (μ F _ _ ≫ F.map g2 ≫ δ F _ _)
      (μ F _ _ ≫ F.map g0 ≫ δ F _ _) (μ F _ _ ≫ F.map f3 ≫ δ F _ _)
      (μ F _ _ ≫ F.map f1 ≫ δ F _ _) = fifteenJPos k g4 g2 g0 f3 f1 := by
  unfold fifteenJPos
  rw [← h.endScalar_catTrace_map (k := k),
    ← endScalar_catTrace_conj (k := k)
      (F.obj a034 ◁ μ F a023 a012 ≫ μ F a034 (a023 ⊗ a012))
      (δ F a034 (a023 ⊗ a012) ≫ F.obj a034 ◁ δ F a023 a012) (by simp) (F.map _)]
  congr 2
  simp only [braiding_obj_hom h, braiding_obj_inv h, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  simp

include h in
/-- A linear ribbon functor keeps the value of the negative network. -/
theorem fifteenJNeg_map (g1 : a034 ⊗ a023 ⟶ a234 ⊗ a024) (g3 : a024 ⊗ a012 ⟶ a124 ⊗ a014)
    (f0 : a234 ⊗ a124 ⟶ a134 ⊗ a123) (f2 : a134 ⊗ a014 ⟶ a034 ⊗ a013)
    (f4 : a123 ⊗ a013 ⟶ a023 ⊗ a012) :
    fifteenJNeg k (μ F _ _ ≫ F.map g1 ≫ δ F _ _) (μ F _ _ ≫ F.map g3 ≫ δ F _ _)
      (μ F _ _ ≫ F.map f0 ≫ δ F _ _) (μ F _ _ ≫ F.map f2 ≫ δ F _ _)
      (μ F _ _ ≫ F.map f4 ≫ δ F _ _) = fifteenJNeg k g1 g3 f0 f2 f4 := by
  unfold fifteenJNeg
  rw [← h.endScalar_catTrace_map (k := k),
    ← endScalar_catTrace_conj (k := k)
      (F.obj a034 ◁ μ F a023 a012 ≫ μ F a034 (a023 ⊗ a012))
      (δ F a034 (a023 ⊗ a012) ≫ F.obj a034 ◁ δ F a023 a012) (by simp) (F.map _)]
  congr 2
  simp only [braiding_obj_hom h, braiding_obj_inv h, Functor.map_comp,
    Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerRight,
    Functor.Monoidal.map_associator, Functor.Monoidal.map_associator_inv,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]
  simp

end HandleCalculus

end
