/-
The cells at words of the homomorphism of a model, and of a composite with it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Classification.FreeModel
import Canon.Lemmas.FurtherTheory.Bicategory.CompositeWithIdentity

/-!
# The homomorphism of a model at words

The homomorphism from the syntactic free bicategory given by a model takes the words, the sentences
and their tensor products to their values.  Its cells at words are those of the identity of the
target at the values.  So a composite with a further homomorphism `Z` has at words the cells of `Z`
at the values, up to the unit constraints of `Z`.

## Main results

* `BordismPresentation.WordCells.ω_eq`, `γ_eq`, `u_eq`: the cells at words.
* `BordismPresentation.WordCells.comp_χ`, `comp_ω`, `comp_γ`, `comp_u`: those of a composite.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂ u

noncomputable section

namespace BordismPresentation.WordCells

section Lifts

variable {P : SymmetricMonoidalPresentation.{u}} {F : SymMonBicat.{u, u, u}}
  {c : Universal.Coordinates P F} {N : SymMonBicat.{w₁, v₁, u₁}} {φ : P.Model N}

open Universal.Coordinates

/-- The associativity cell at lifts is that of the identity. -/
theorem omegaLift_heq {x y z : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lz : c.ObjLift z) (lxy : c.ObjLift (F.monoidal.tensorObj x y))
    (lyz : c.ObjLift (F.monoidal.tensorObj y z))
    (l : c.ObjLift (F.monoidal.tensorObj (F.monoidal.tensorObj x y) z))
    (l' : c.ObjLift (F.monoidal.tensorObj x (F.monoidal.tensorObj y z)))
    (la : c.HomLift l l' (F.monoidal.assocApp x y z)) :
    omegaLift (φ := φ) lx ly lz lxy lyz l l' la ≍ SymBicatId.omega
      (S := N.monoidal.toTensorAssociator) (φ.word lx.1) (φ.word ly.1) (φ.word lz.1) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain ⟨d, rfl⟩ := lz
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyz = ⟨b.tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨(a.tensor b).tensor d, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l' = ⟨a.tensor (b.tensor d), rfl⟩ := Subsingleton.elim _ _
  obtain rfl : la = ⟨symSentence (.assoc a b d), HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

/-- The left unit cell at lifts is that of the identity. -/
theorem gammaLift_heq {x : F.carrier} (lu : c.ObjLift F.monoidal.tensorUnit.unit)
    (lx : c.ObjLift x) (l : c.ObjLift (F.monoidal.tensorObj F.monoidal.tensorUnit.unit x))
    (ll : c.HomLift l lx (F.monoidal.tensorUnit.lApp x)) :
    gammaLift (φ := φ) lu lx l ll ≍ SymBicatId.gamma (S := N.monoidal.toTensorAssociator)
      (U := N.monoidal.tensorUnit) (φ.word lx.1) := by
  obtain ⟨a, rfl⟩ := lx
  obtain rfl : lu = ⟨.unit, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : l = ⟨FreeMonoidalCategory.tensor .unit a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : ll = ⟨symSentence (.leftUnitor a), HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

/-- The braiding cell at lifts is that of the identity. -/
theorem braidLift_heq {x y : F.carrier} (lx : c.ObjLift x) (ly : c.ObjLift y)
    (lxy : c.ObjLift (F.monoidal.tensorObj x y)) (lyx : c.ObjLift (F.monoidal.tensorObj y x))
    (lb : c.HomLift lxy lyx (F.sylleptic.braiding.bApp x y)) :
    braidLift (φ := φ) lx ly lxy lyx lb ≍
      idNat (N.sylleptic.braiding.bApp (φ.word lx.1) (φ.word ly.1)) := by
  obtain ⟨a, rfl⟩ := lx
  obtain ⟨b, rfl⟩ := ly
  obtain rfl : lxy = ⟨a.tensor b, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lyx = ⟨b.tensor a, rfl⟩ := Subsingleton.elim _ _
  obtain rfl : lb = ⟨symSentence (.braid a b), HEq.rfl⟩ := Subsingleton.elim _ _
  rfl

end Lifts

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w₁, v₁, u₁}}

/-- The homomorphism of a model. -/
abbrev hom (φ : P.Model N) : SymmetricMonoidalHomomorphism P.freeQuotient N :=
  (Classification.freeCoordinates P).homomorphism φ

section

variable (φ : P.Model N) (a b c : P.freeQuotient.carrier)

/-- The associativity cell at words. -/
theorem ω_eq : (hom φ).ω a b c = SymBicatId.omega (S := N.monoidal.toTensorAssociator)
    (φ.word a) (φ.word b) (φ.word c) :=
  eq_of_heq (omegaLift_heq _ _ _ _ _ _ _ _)

/-- The left unit cell at a word. -/
theorem γ_eq : (hom φ).γ a = SymBicatId.gamma (S := N.monoidal.toTensorAssociator)
    (U := N.monoidal.tensorUnit) (φ.word a) :=
  let c := Classification.freeCoordinates P
  eq_of_heq (gammaLift_heq (c := c) (φ := φ) (c.objLift _) (c.objLift a) (c.objLift _)
    (c.homLift _ _ _))

/-- The braiding cell at words. -/
theorem u_eq : (hom φ).u a b = idNat (N.sylleptic.braiding.bApp (φ.word a) (φ.word b)) :=
  eq_of_heq (braidLift_heq _ _ _ _ _)

end

section Composite

open FurtherTheory.CompositeWithIdentity

variable {B : SymMonBicat.{w₂, v₂, u₂}} {φ : P.Model B} (Z : SymmetricMonoidalHomomorphism B N)

/-- The tensor comparison of a composite at words and that of `Z` at the values. -/
abbrev collapse (A A' : B.carrier) :
    Z.χ.hom.app (A, A') ≫ Z.map (𝟙 (B.monoidal.tensorObj A A')) ⟶ Z.χ.hom.app (A, A') :=
  Z.χ.hom.app (A, A') ◁ (Z.mapId (B.monoidal.tensorObj A A')).hom ≫ (ρ_ _).hom

/-- The naturality square of the tensor comparison of a composite. -/
theorem comp_χ {a b a' b' : P.freeQuotient.carrier} (s : a ⟶ a') (t : b ⟶ b') :
    (tensorComparisonNat ((hom φ).comp Z).χ.hom s t).hom ≫
        collapse Z (φ.word a) (φ.word b) ▷
          Z.map (B.monoidal.tensorHom (φ.sentence s) (φ.sentence t)) =
      N.monoidal.tensorHom (Z.map (φ.sentence s)) (Z.map (φ.sentence t)) ◁
          collapse Z (φ.word a') (φ.word b') ≫
        (tensorComparisonNat Z.χ.hom (φ.sentence s) (φ.sentence t)).hom :=
  braidPaste_id_left Z.toPseudofunctor
    (tensorComparisonNat Z.χ.hom (φ.sentence s) (φ.sentence t))

variable (a b c : P.freeQuotient.carrier)

/-- The braiding cell of a composite. -/
theorem comp_u :
    (((hom φ).comp Z).u a b).hom ≫ collapse Z (φ.word a) (φ.word b) ▷
          Z.map (B.sylleptic.braiding.bApp (φ.word a) (φ.word b)) =
      N.sylleptic.braiding.bApp (Z.obj (φ.word a)) (Z.obj (φ.word b)) ◁
          collapse Z (φ.word b) (φ.word a) ≫
        (Z.u (φ.word a) (φ.word b)).hom := by
  have h := braidPaste_id_left Z.toPseudofunctor (Z.u (φ.word a) (φ.word b))
  rw [← u_eq φ a b] at h
  exact h

/-- The associativity cell of a composite. -/
theorem comp_ω :
    (((hom φ).comp Z).ω a b c).hom ≫
        _ ◁ ((N.monoidal.toTensorAssociator.tensorHomIso (Iso.refl _)
            (whiskerLeftIso _ (Z.mapId (B.monoidal.tensorObj (φ.word b) (φ.word c))) ≪≫
              ρ_ (Z.χ.hom.app (φ.word b, φ.word c)))).hom ▷ _ ≫
          _ ◁ collapse Z (φ.word a) (B.monoidal.tensorObj (φ.word b) (φ.word c))) =
      (N.monoidal.toTensorAssociator.tensorHomIso
          (whiskerLeftIso _ (Z.mapId (B.monoidal.tensorObj (φ.word a) (φ.word b))) ≪≫
            ρ_ (Z.χ.hom.app (φ.word a, φ.word b))) (Iso.refl _)).hom ▷ _ ≫
        _ ◁ collapse Z (B.monoidal.tensorObj (φ.word a) (φ.word b)) (φ.word c) ▷ _ ≫
        (Z.ω (φ.word a) (φ.word b) (φ.word c)).hom := by
  have h := omegaPaste_of_naturality (Z.ω (φ.word a) (φ.word b) (φ.word c)) _ _ _ _ _ _ _ _
    (Z.χ.hom.naturality_id (B.monoidal.tensorObj (φ.word a) (φ.word b), φ.word c))
    (Z.χ.hom.naturality_id (φ.word a, B.monoidal.tensorObj (φ.word b) (φ.word c)))
    _ (mapOmega_id Z.toPseudofunctor (B.monoidal.tensor.mapId _) (B.monoidal.tensor.mapId _) _)
    _ _ _ (tensorator_split_left N.monoidal.tensor _ (Z.mapId _) (Z.mapId _))
    _ _ (tensorator_merge_right N.monoidal.tensor _ (Z.mapId _) (Z.mapId _))
  have e : ((hom φ).comp Z).ω a b c = SymBicatComp.compOmega (hom φ).χ Z.χ (fun a b c =>
      SymBicatId.omega (S := B.monoidal.toTensorAssociator) (φ.word a) (φ.word b) (φ.word c))
      Z.ω a b c :=
    congrArg (fun ω => SymBicatComp.compOmega (hom φ).χ Z.χ ω Z.ω a b c)
      (funext fun a => funext fun b => funext fun c => ω_eq φ a b c)
  exact (congrArg (fun t => Iso.hom t ≫ _) e).trans h

/-- The left unit cell of a composite. -/
theorem comp_γ :
    (((hom φ).comp Z).γ a).hom ≫
        (N.monoidal.toTensorAssociator.tensorHomIso
          (whiskerLeftIso _ (Z.mapId B.monoidal.tensorUnit.unit) ≪≫ ρ_ Z.ι.hom)
          (Iso.refl _)).hom ▷ _ ≫
        _ ◁ collapse Z B.monoidal.tensorUnit.unit (φ.word a) ▷ _ =
      (Z.γ (φ.word a)).hom := by
  have h := unitPaste_left_of_naturality (Z.γ (φ.word a)) _ _ _ _
    (Z.χ.hom.naturality_id (B.monoidal.tensorUnit.unit, φ.word a))
    _ (mapGamma_id Z.toPseudofunctor (B.monoidal.tensor.mapId _) _) _
    (N.monoidal.toTensorAssociator.tensorHomIso
      (whiskerLeftIso _ (Z.mapId B.monoidal.tensorUnit.unit) ≪≫ ρ_ Z.ι.hom) (Iso.refl _))
    (tensorator_unit N.monoidal.tensor Z.ι.hom (Z.mapId _) (Z.mapId _))
  have e : ((hom φ).comp Z).γ a = SymBicatComp.compGamma (hom φ).χ Z.χ (fun a =>
      SymBicatId.gamma (S := B.monoidal.toTensorAssociator) (U := B.monoidal.tensorUnit)
        (φ.word a)) Z.γ a :=
    congrArg (fun γ => SymBicatComp.compGamma (hom φ).χ Z.χ γ Z.γ a)
      (funext fun a => γ_eq φ a)
  exact (congrArg (fun t => Iso.hom t ≫ _) e).trans h

end Composite

end BordismPresentation.WordCells
