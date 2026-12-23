import Canon.AlgebraicGeometry.Perverse.HardLefschetz.Decomposition
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Pi.Basic

universe u v

open CategoryTheory Limits Triangulated

namespace RT.Witnesses.AlgebraicGeometry.Perverse.HardLefschetz.Decomposition

section Perversity

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The shifted t-structure `D^{≤n} := t.le (a + n)`, `D^{≥n} := t.ge (a + n)`. -/
def shiftedTStructure (t : TStructure D) (a : ℤ) : TStructure D where
  le n := t.le (a + n)
  ge n := t.ge (a + n)
  le_shift n b n' h X hX := t.le_shift (a + n) b (a + n') (by omega) X hX
  ge_shift n b n' h X hX := t.ge_shift (a + n) b (a + n') (by omega) X hX
  zero' X Y f hX hY := by
    have : t.IsLE X (a + 0) := ⟨hX⟩
    have : t.IsGE Y (a + 1) := ⟨hY⟩
    exact t.zero f (a + 0) (a + 1)
  le_zero_le := t.le_monotone (by omega)
  ge_one_le := t.ge_antitone (by omega)
  exists_triangle_zero_one A := t.exists_triangle A (a + 0) (a + 1) (by omega)

end Perversity

section Pointwise

variable (I : Type*) (C : Type*) [Category* C]

instance piPreadditive [Preadditive C] : Preadditive (I → C) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

variable {I C} in
lemma isZero_pi_iff [Preadditive C] {X : I → C} : IsZero X ↔ ∀ i, IsZero (X i) := by
  simp only [IsZero.iff_id_eq_zero]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

open ZeroObject in
instance piHasZeroObject [Preadditive C] [HasZeroObject C] : HasZeroObject (I → C) :=
  ⟨⟨fun _ => 0, isZero_pi_iff.2 fun _ => isZero_zero C⟩⟩

variable [HasShift C ℤ]

/-- The pointwise shift on `I → C`. -/
noncomputable def piShiftCore : ShiftMkCore (I → C) ℤ where
  F n := Functor.pi fun _ => shiftFunctor C n
  zero := NatIso.pi fun _ => shiftFunctorZero C ℤ
  add a b := NatIso.pi fun _ => shiftFunctorAdd C a b
  assoc_hom_app a b c X := funext fun i => by
    have := shiftFunctorAdd_assoc_hom_app a b c (X i)
    simp only [shiftFunctorAdd', Iso.trans_hom, eqToIso.hom, NatTrans.comp_app,
      eqToHom_app, Category.assoc] at this
    simp only [NatIso.pi, Pi.comp_apply, Functor.eqToHom_proj, NatTrans.pi_app, Functor.pi_map]
    exact this
  zero_add_hom_app n X := funext fun i => by
    simp only [NatIso.pi, Pi.comp_apply, Functor.eqToHom_proj, NatTrans.pi_app, Functor.pi_map]
    exact shiftFunctorAdd_zero_add_hom_app n (X i)
  add_zero_hom_app n X := funext fun i => by
    simp only [NatIso.pi, Pi.comp_apply, Functor.eqToHom_proj, NatTrans.pi_app]
    exact shiftFunctorAdd_add_zero_hom_app n (X i)

noncomputable instance piHasShift : HasShift (I → C) ℤ := hasShiftMk _ _ (piShiftCore I C)

instance piShiftAdditive [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) :
    (shiftFunctor (I → C) n).Additive where
  map_add {_ _ f g} := funext fun i => (shiftFunctor C n).map_add (f := f i) (g := g i)

open Pretriangulated

variable [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The `i`-th component of a triangle in `I → C`. -/
def evalTriangle (T : Triangle (I → C)) (i : I) : Triangle C :=
  Triangle.mk (T.mor₁ i) (T.mor₂ i) (T.mor₃ i)

open ZeroObject in
/-- `I → C` is pretriangulated, a triangle being distinguished iff it is so at every point. -/
noncomputable instance piPretriangulated : Pretriangulated (I → C) where
  distinguishedTriangles := {T | ∀ i, evalTriangle I C T i ∈ distTriang C}
  isomorphic_distinguished T₁ h T₂ e i :=
    isomorphic_distinguished _ (h i) _
      (Triangle.isoMk _ _ (Pi.isoApp (Triangle.π₁.mapIso e) i)
        (Pi.isoApp (Triangle.π₂.mapIso e) i) (Pi.isoApp (Triangle.π₃.mapIso e) i)
        (congrFun e.hom.comm₁ i) (congrFun e.hom.comm₂ i) (congrFun e.hom.comm₃ i))
  contractible_distinguished X i := by
    have hz : IsZero ((contractibleTriangle X).obj₃ i) := isZero_pi_iff.1 (isZero_zero _) i
    refine isomorphic_distinguished _ (contractible_distinguished (X i)) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (IsZero.iso hz (isZero_zero C)) ?_
        ((isZero_zero C).eq_of_tgt _ _) (hz.eq_of_src _ _))
    simp only [Iso.refl_hom]
    rfl
  distinguished_cocone_triangle f := by
    choose Z g h hT using fun i => distinguished_cocone_triangle (f i)
    exact ⟨Z, g, h, hT⟩
  rotate_distinguished_triangle T :=
    forall_congr' fun i => rotate_distinguished_triangle (evalTriangle I C T i)
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    choose c hc₁ hc₂ using fun i => complete_distinguished_triangle_morphism _ _ (h₁ i) (h₂ i)
      (a i) (b i) (congrFun comm i)
    exact ⟨c, funext hc₁, funext hc₂⟩

variable {I C}

/-- The t-structure on `I → C` given by a t-structure `t i` at each point `i`. -/
def piTStructure (t : I → TStructure C) : TStructure (I → C) where
  le n X := ∀ i, (t i).le n (X i)
  ge n X := ∀ i, (t i).ge n (X i)
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h i => ((t i).le n).prop_of_iso (Pi.isoApp e i) (h i)⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h i => ((t i).ge n).prop_of_iso (Pi.isoApp e i) (h i)⟩
  le_shift n a n' h X hX i := (t i).le_shift n a n' h (X i) (hX i)
  ge_shift n a n' h X hX i := (t i).ge_shift n a n' h (X i) (hX i)
  zero' _ _ f hX hY := funext fun i => (t i).zero' (f i) (hX i) (hY i)
  le_zero_le _ hX i := (t i).le_zero_le _ (hX i)
  ge_one_le _ hX i := (t i).ge_one_le _ (hX i)
  exists_triangle_zero_one A := by
    choose X Y hX hY f g h hT using fun i => (t i).exists_triangle_zero_one (A i)
    exact ⟨X, Y, hX, hY, f, g, h, show ∀ i, _ from hT⟩

end Pointwise

/- `TStructure.PerversityFamily` has no witness here: it lives on the derived category of
sheaves on a stratified space, and the t-structures above, on `D(pt)` and `D(pt)^I`, are not
carried over to sheaves on the point and on a discrete space. -/

end RT.Witnesses.AlgebraicGeometry.Perverse.HardLefschetz.Decomposition
