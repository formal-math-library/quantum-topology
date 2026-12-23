import Canon.Topology.Algebra.Module.LinearlyCompact
import Canon.Topology.Algebra.Module.LinearlyCompact.Sanity
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Localization.Monoidal.Functor

open CategoryTheory
open MonoidalCategory Limits

namespace RT.Witnesses.Topology.Algebra.Module.LinearlyCompact

/-- Rational representations of the group with two elements, as a category. -/
abbrev RepZ2 :=
  Rep.{0} ℚ (Multiplicative (ZMod 2))

/-- The forgetful functor `Rep_ℚ(ℤ/2) → Vect_ℚ`, keeping only the underlying space. -/
abbrev forgetRep :
    RepZ2 ⥤ VectRat :=
  forget₂ RepZ2 VectRat

noncomputable instance :
    Functor.Monoidal forgetRep :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun _ _ => by
      ext
      rfl
    μIso_hom_natural_right := fun _ _ => by
      ext
      rfl
    associativity := fun V₁ V₂ V₃ => by
      ext : 1
      exact TensorProduct.ext_threefold fun _ _ _ => rfl
    left_unitality := fun V₁ => by
      ext : 1
      exact TensorProduct.ext' fun _ _ => rfl
    right_unitality := fun V₁ => by
      ext : 1
      exact TensorProduct.ext' fun _ _ => rfl }

noncomputable instance :
    Functor.Braided forgetRep where
  braided V₁ V₂ := by
    ext
    rfl

namespace RepSide

noncomputable instance tensorLeft_preservesColimits (V : RepZ2) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor RepZ2).obj V) :=
  (ihom.adjunction V).leftAdjoint_preservesColimits

noncomputable instance tensorRight_preservesColimits (V : RepZ2) :
    PreservesColimitsOfSize.{0, 0} ((curriedTensor RepZ2).flip.obj V) :=
  preservesColimits_of_natIso
    (NatIso.ofComponents (fun W => β_ V W) : tensorLeft V ≅ tensorRight V)

lemma whiskerLeft_units_smul (V : RepZ2) {W W' : RepZ2} (ε : ℤˣ) (g : W ⟶ W') :
    V ◁ (ε • g) = ε • (V ◁ g) := by
  have hz := (tensorLeft V).map_zsmul (f := g) (r := (ε : ℤ))
  iterate 2 rw [Units.smul_def]
  exact hz

lemma units_smul_whiskerRight {W W' : RepZ2} (ε : ℤˣ) (g : W ⟶ W') (V : RepZ2) :
    (ε • g) ▷ V = ε • (g ▷ V) := by
  have hz := (tensorRight V).map_zsmul (f := g) (r := (ε : ℤ))
  iterate 2 rw [Units.smul_def]
  exact hz

namespace Koszul

open GradedObject
open GradedObject.Monoidal

variable (K L M : GradedObject ℤ RepZ2)

/-- The Koszul-signed braiding of `ℤ`-graded objects: on `x` of degree `p` and `y` of degree `q`
it is `x ⊗ y ↦ (-1)^{pq} y ⊗ x`. -/
noncomputable def braiding : K ⊗ L ≅ L ⊗ K where
  hom s := tensorObjDesc fun i j hs => (i * j).negOnePow •
    ((β_ (K i) (L j)).hom ≫ ιTensorObj L K j i s (by rw [add_comm]; exact hs))
  inv s := tensorObjDesc fun j i hs => (i * j).negOnePow •
    ((β_ (K i) (L j)).inv ≫ ιTensorObj K L i j s (by rw [add_comm]; exact hs))
  hom_inv_id := by
    ext s : 1
    apply tensorObj_ext
    intro i j hs
    simp only [categoryOfGradedObjects_comp, categoryOfGradedObjects_id, Category.assoc,
      ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.units_smul_comp, Linear.comp_units_smul,
      Iso.hom_inv_id_assoc, smul_smul, Int.units_mul_self, one_smul]
    symm
    exact Category.comp_id _
  inv_hom_id := by
    ext s : 1
    apply tensorObj_ext
    intro j i hs
    simp only [categoryOfGradedObjects_comp, categoryOfGradedObjects_id, Category.assoc,
      ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.units_smul_comp, Linear.comp_units_smul,
      Iso.inv_hom_id_assoc, smul_smul, Int.units_mul_self, one_smul]
    symm
    exact Category.comp_id _

@[reassoc]
lemma ι_braiding_hom (i j s : ℤ) (hs : i + j = s) :
    ιTensorObj K L i j s hs ≫ (braiding K L).hom s =
      (i * j).negOnePow •
        (ιTensorObj K L i j s hs ≫ (GradedObject.Monoidal.braiding K L).hom s) := by
  simp [ι_tensorObjDesc, braiding, GradedObject.Monoidal.braiding]

variable {K L M} in
@[reassoc]
lemma ι_whiskerRight (g : K ⟶ L) (i j s : ℤ) (hs : i + j = s) :
    ιTensorObj K M i j s hs ≫ (g ▷ M) s = (g i ▷ M j) ≫ ιTensorObj L M i j s hs := by
  suffices aux : ιTensorObj K M i j s hs ≫ Monoidal.tensorHom g (𝟙 M) s =
      (g i ▷ M j) ≫ ιTensorObj L M i j s hs from aux
  rw [ι_tensorHom]
  simp

variable {L M} in
@[reassoc]
lemma ι_whiskerLeft (g : L ⟶ M) (i j s : ℤ) (hs : i + j = s) :
    ιTensorObj K L i j s hs ≫ (K ◁ g) s = (K i ◁ g j) ≫ ιTensorObj K M i j s hs := by
  suffices aux : ιTensorObj K L i j s hs ≫ Monoidal.tensorHom (𝟙 K) g s =
      (K i ◁ g j) ≫ ιTensorObj K M i j s hs from aux
  rw [ι_tensorHom]
  simp

/-- The sign-free braiding of graded objects from Mathlib. -/
local notation "uβ" =>
  GradedObject.Monoidal.braiding

@[reassoc]
lemma ι_uβ_hom (i j s : ℤ) (hs : i + j = s) :
    ιTensorObj K L i j s hs ≫ (uβ K L).hom s =
      (β_ (K i) (L j)).hom ≫ ιTensorObj L K j i s (by rw [add_comm]; exact hs) := by
  simp [ι_tensorObjDesc, GradedObject.Monoidal.braiding]

@[reassoc]
lemma ι₃'_braiding_whiskerRight (a b c s : ℤ) (hs : a + b + c = s) :
    ιTensorObj₃' K L M a b c s hs ≫ ((braiding K L).hom ▷ M) s =
      (a * b).negOnePow • (ιTensorObj₃' K L M a b c s hs ≫ ((uβ K L).hom ▷ M) s) := by
  simp only [ιTensorObj₃'_eq K L M a b c s hs _ rfl, ι_whiskerRight, Category.assoc,
    ← comp_whiskerRight_assoc, ι_braiding_hom, Linear.units_smul_comp, units_smul_whiskerRight]
  rfl

@[reassoc]
lemma ι₃_whiskerLeft_braiding (a b c s : ℤ) (hs : a + b + c = s) :
    ιTensorObj₃ K L M a b c s hs ≫ (K ◁ (braiding L M).hom) s =
      (b * c).negOnePow • (ιTensorObj₃ K L M a b c s hs ≫ (K ◁ (uβ L M).hom) s) := by
  simp only [ιTensorObj₃_eq K L M a b c s hs _ rfl, ι_whiskerLeft, Category.assoc,
    ← whiskerLeft_comp_assoc, ι_braiding_hom, Linear.units_smul_comp, whiskerLeft_units_smul]
  rfl

@[reassoc]
lemma ι₃_braiding (a b c s : ℤ) (hs : a + b + c = s) :
    ιTensorObj₃ K L M a b c s hs ≫ (braiding K (L ⊗ M)).hom s =
      (a * (b + c)).negOnePow • (ιTensorObj₃ K L M a b c s hs ≫ (uβ K (L ⊗ M)).hom s) := by
  have hs' : a + (b + c) = s := by omega
  simp only [ιTensorObj₃_eq K L M a b c s hs _ rfl, Category.assoc]
  have signed := congrArg (fun ψ => (K a ◁ ιTensorObj L M b c (b + c) rfl) ≫ ψ)
    (ι_braiding_hom K (L ⊗ M) a (b + c) s hs')
  exact signed.trans (Linear.comp_units_smul _ _ _)

@[reassoc]
lemma ι₃'_braiding (a b c s : ℤ) (hs : a + b + c = s) :
    ιTensorObj₃' K L M a b c s hs ≫ (braiding (K ⊗ L) M).hom s =
      ((a + b) * c).negOnePow •
        (ιTensorObj₃' K L M a b c s hs ≫ (uβ (K ⊗ L) M).hom s) := by
  simp only [ιTensorObj₃'_eq K L M a b c s hs _ rfl, Category.assoc]
  have signed := congrArg (fun ψ => (ιTensorObj K L a b (a + b) rfl ▷ M c) ≫ ψ)
    (ι_braiding_hom (K ⊗ L) M (a + b) c s hs)
  exact signed.trans (Linear.comp_units_smul _ _ _)

@[reassoc]
lemma ι₃'_associator_hom (a b c s : ℤ) (hs : a + b + c = s) :
    ιTensorObj₃' K L M a b c s hs ≫ (α_ K L M).hom s =
      (α_ _ _ _).hom ≫ ιTensorObj₃ K L M a b c s hs :=
  ιTensorObj₃'_associator_hom K L M a b c s hs

@[reassoc]
lemma ι₃_associator_inv (a b c s : ℤ) (hs : a + b + c = s) :
    ιTensorObj₃ K L M a b c s hs ≫ (α_ K L M).inv s =
      (α_ _ _ _).inv ≫ ιTensorObj₃' K L M a b c s hs :=
  ιTensorObj₃_associator_inv K L M a b c s hs

@[reassoc]
lemma ι₃'_uβ_whiskerRight (a b c s : ℤ) (hs : a + b + c = s) (hs' : b + a + c = s) :
    ιTensorObj₃' K L M a b c s hs ≫ ((uβ K L).hom ▷ M) s =
      ((β_ (K a) (L b)).hom ▷ M c) ≫ ιTensorObj₃' L K M b a c s hs' := by
  have hba : b + a = a + b := add_comm _ _
  simp only [ιTensorObj₃'_eq K L M a b c s hs _ rfl,
    ιTensorObj₃'_eq L K M b a c s hs' (a + b) hba, ι_whiskerRight, Category.assoc,
    ← comp_whiskerRight_assoc, ι_uβ_hom]

@[reassoc]
lemma ι₃_uβ_whiskerLeft (a b c s : ℤ) (hs : a + b + c = s) (hs' : a + c + b = s) :
    ιTensorObj₃ K L M a b c s hs ≫ (K ◁ (uβ L M).hom) s =
      (K a ◁ (β_ (L b) (M c)).hom) ≫ ιTensorObj₃ K M L a c b s hs' := by
  have hcb : c + b = b + c := add_comm _ _
  simp only [ιTensorObj₃_eq K L M a b c s hs _ rfl,
    ιTensorObj₃_eq K M L a c b s hs' (b + c) hcb, ι_whiskerLeft, Category.assoc,
    ← whiskerLeft_comp_assoc, ι_uβ_hom]

lemma hexagon_forward :
    (α_ K L M).hom ≫ (braiding K (L ⊗ M)).hom ≫ (α_ L M K).hom =
      ((braiding K L).hom ▷ M) ≫ (α_ L K M).hom ≫ (L ◁ (braiding K M).hom) := by
  ext s : 1
  apply tensorObj₃'_ext
  intro a b c hs
  have hs' : b + a + c = s := by omega
  -- the hexagon for the sign-free braiding, restricted to one summand
  have plain := congrArg (fun ψ => ιTensorObj₃' K L M a b c s hs ≫ ψ s)
    (BraidedCategory.hexagon_forward (C := GradedObject ℤ RepZ2) K L M)
  simp only [categoryOfGradedObjects_comp] at plain ⊢
  have unsigned : ιTensorObj₃' K L M a b c s hs ≫ (α_ K L M).hom s ≫
      (uβ K (L ⊗ M)).hom s ≫ (α_ L M K).hom s =
        ιTensorObj₃' K L M a b c s hs ≫ ((uβ K L).hom ▷ M) s ≫
          (α_ L K M).hom s ≫ (L ◁ (uβ K M).hom) s := plain
  -- moving `K` past `L ⊗ M` in one go
  have oneStep : ιTensorObj₃' K L M a b c s hs ≫ (α_ K L M).hom s ≫
      (braiding K (L ⊗ M)).hom s ≫ (α_ L M K).hom s =
        (a * (b + c)).negOnePow • (ιTensorObj₃' K L M a b c s hs ≫
          (α_ K L M).hom s ≫ (uβ K (L ⊗ M)).hom s ≫ (α_ L M K).hom s) := by
    rw [ι₃'_associator_hom_assoc,
      ι₃'_associator_hom_assoc,
      ← Category.assoc (ιTensorObj₃ _ _ _ _ _ _ _ _),
      ι₃_braiding, Linear.units_smul_comp, Linear.comp_units_smul,
      Category.assoc]
  -- moving `K` past `L`, then past `M`
  have twoSteps : ιTensorObj₃' K L M a b c s hs ≫ ((braiding K L).hom ▷ M) s ≫
      (α_ L K M).hom s ≫ (L ◁ (braiding K M).hom) s =
        ((a * b).negOnePow * (a * c).negOnePow) •
          (ιTensorObj₃' K L M a b c s hs ≫ ((uβ K L).hom ▷ M) s ≫ (α_ L K M).hom s ≫
            (L ◁ (uβ K M).hom) s) := by
    rw [ι₃'_braiding_whiskerRight_assoc,
      Linear.units_smul_comp]
    simp only [Category.assoc, ι₃'_uβ_whiskerRight_assoc K L M a b c s hs hs']
    rw [ι₃'_associator_hom_assoc,
      ι₃'_associator_hom_assoc, ι₃_whiskerLeft_braiding,
      Linear.comp_units_smul, Linear.comp_units_smul, smul_smul]
  rw [mul_add, Int.negOnePow_add, unsigned] at oneStep
  exact oneStep.trans twoSteps.symm

lemma hexagon_reverse :
    (α_ K L M).inv ≫ (braiding (K ⊗ L) M).hom ≫ (α_ M K L).inv =
      (K ◁ (braiding L M).hom) ≫ (α_ K M L).inv ≫ ((braiding K M).hom ▷ L) := by
  ext s : 1
  apply tensorObj₃_ext
  intro a b c hs
  have hs' : a + c + b = s := by omega
  -- the hexagon for the sign-free braiding, restricted to one summand
  have plain := congrArg (fun ψ => ιTensorObj₃ K L M a b c s hs ≫ ψ s)
    (BraidedCategory.hexagon_reverse (C := GradedObject ℤ RepZ2) K L M)
  simp only [categoryOfGradedObjects_comp] at plain ⊢
  have unsigned : ιTensorObj₃ K L M a b c s hs ≫ (α_ K L M).inv s ≫
      (uβ (K ⊗ L) M).hom s ≫ (α_ M K L).inv s =
        ιTensorObj₃ K L M a b c s hs ≫ (K ◁ (uβ L M).hom) s ≫
          (α_ K M L).inv s ≫ ((uβ K M).hom ▷ L) s := plain
  -- moving `M` past `K ⊗ L` in one go
  have oneStep : ιTensorObj₃ K L M a b c s hs ≫ (α_ K L M).inv s ≫
      (braiding (K ⊗ L) M).hom s ≫ (α_ M K L).inv s =
        ((a + b) * c).negOnePow • (ιTensorObj₃ K L M a b c s hs ≫
          (α_ K L M).inv s ≫ (uβ (K ⊗ L) M).hom s ≫ (α_ M K L).inv s) := by
    rw [ι₃_associator_inv_assoc,
      ι₃_associator_inv_assoc,
      ι₃'_braiding_assoc, Linear.units_smul_comp,
      Linear.comp_units_smul,
      Category.assoc]
  -- moving `M` past `L`, then past `K`
  have twoSteps : ιTensorObj₃ K L M a b c s hs ≫ (K ◁ (braiding L M).hom) s ≫
      (α_ K M L).inv s ≫ ((braiding K M).hom ▷ L) s =
        ((b * c).negOnePow * (a * c).negOnePow) •
          (ιTensorObj₃ K L M a b c s hs ≫ (K ◁ (uβ L M).hom) s ≫ (α_ K M L).inv s ≫
            ((uβ K M).hom ▷ L) s) := by
    rw [ι₃_whiskerLeft_braiding_assoc,
      Linear.units_smul_comp]
    simp only [Category.assoc, ι₃_uβ_whiskerLeft_assoc K L M a b c s hs hs']
    rw [ι₃_associator_inv_assoc,
      ι₃_associator_inv_assoc, ι₃'_braiding_whiskerRight,
      Linear.comp_units_smul, Linear.comp_units_smul, smul_smul]
  rw [add_mul, Int.negOnePow_add, mul_comm ((a * c).negOnePow), unsigned] at oneStep
  exact oneStep.trans twoSteps.symm

variable {K L M} in
lemma braiding_naturality_right (g : L ⟶ M) :
    K ◁ g ≫ (braiding K M).hom = (braiding K L).hom ≫ g ▷ K := by
  ext s : 1
  apply tensorObj_ext
  intro i j hs
  have plain := congrArg (fun ψ => ιTensorObj K L i j s hs ≫ ψ s)
    (BraidedCategory.braiding_naturality_right (C := GradedObject ℤ RepZ2) K g)
  simp only [categoryOfGradedObjects_comp] at plain ⊢
  rw [ι_whiskerLeft_assoc] at plain ⊢
  rw [ι_braiding_hom, ι_braiding_hom_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp]
  exact congrArg _ plain

variable {K L M} in
lemma braiding_naturality_left (g : K ⟶ L) :
    g ▷ M ≫ (braiding L M).hom = (braiding K M).hom ≫ M ◁ g := by
  ext s : 1
  apply tensorObj_ext
  intro i j hs
  have plain := congrArg (fun ψ => ιTensorObj K M i j s hs ≫ ψ s)
    (BraidedCategory.braiding_naturality_left (C := GradedObject ℤ RepZ2) g M)
  simp only [categoryOfGradedObjects_comp] at plain ⊢
  rw [ι_whiskerRight_assoc] at plain ⊢
  rw [ι_braiding_hom, ι_braiding_hom_assoc,
    Linear.comp_units_smul, Linear.units_smul_comp]
  exact congrArg _ plain

lemma symmetry : (braiding K L).hom ≫ (braiding L K).hom = 𝟙 _ := by
  ext s : 1
  apply tensorObj_ext
  intro i j hs
  simp only [braiding, categoryOfGradedObjects_comp, categoryOfGradedObjects_id,
    Category.assoc, ι_tensorObjDesc, ι_tensorObjDesc_assoc, Linear.units_smul_comp,
    Linear.comp_units_smul, SymmetricCategory.symmetry_assoc, smul_smul, mul_comm j i,
    Int.units_mul_self, one_smul]
  symm
  exact Category.comp_id _

end Koszul

section Complexes

open HomologicalComplex

/-- The sign-free isomorphism of bicomplexes which in bidegree `(p, q)` is the symmetry
`P^p ⊗ Q^q ≅ Q^q ⊗ P^p` of the underlying tensor product. -/
noncomputable def tensorBicomplexBraiding (P Q : CochainComplex RepZ2 ℤ) :
    (((curriedTensor RepZ2).mapBifunctorHomologicalComplex _ _).obj P).obj Q ≅
      (((curriedTensor RepZ2).flip.mapBifunctorHomologicalComplex (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj P).obj Q :=
  HomologicalComplex.Hom.isoOfComponents (fun p =>
      HomologicalComplex.Hom.isoOfComponents (fun q => β_ (P.X p) (Q.X q))
        (fun q q' _ => (BraidedCategory.braiding_naturality_right (P.X p) (Q.d q q')).symm))
    (fun p p' _ => by
      ext q : 1
      exact (BraidedCategory.braiding_naturality_left _ (Q.X q)).symm)

/-- For cochain complexes of `ℚ[ℤ/2]`-modules, the symmetry `P ⊗ Q ≅ Q ⊗ P` with Koszul
signs. -/
noncomputable def braidingComplex (P Q : CochainComplex RepZ2 ℤ) : P ⊗ Q ≅ Q ⊗ P :=
  HomologicalComplex₂.total.mapIso (tensorBicomplexBraiding P Q) (ComplexShape.up ℤ) ≪≫
    HomologicalComplex.mapBifunctorFlipIso Q P (curriedTensor RepZ2) (ComplexShape.up ℤ)

/-- In each degree, the Koszul braiding of two complexes is the one of their underlying graded
objects. -/
lemma braidingComplex_hom_f (P Q : CochainComplex RepZ2 ℤ) (s : ℤ) :
    (braidingComplex P Q).hom.f s = (Koszul.braiding P.X Q.X).hom s := by
  apply mapBifunctor.hom_ext
  intro a b hs
  erw [Koszul.ι_braiding_hom P.X Q.X a b s hs, Koszul.ι_uβ_hom]
  simp only [HomologicalComplex₂.total.mapIso_hom, Iso.trans_hom, comp_f,
    braidingComplex, tensorBicomplexBraiding]
  erw [HomologicalComplex₂.ιTotal_map_assoc]; simp only [Hom.isoOfComponents_hom_f]
  erw [ι_mapBifunctorFlipIso_hom]
  refine (Linear.comp_units_smul ..).trans ?_
  rw [mul_comm a b]
  rfl

/-- The graded object formed by the terms of a cochain complex, without the differential. -/
abbrev gr (P : CochainComplex RepZ2 ℤ) :
    GradedObject ℤ RepZ2 :=
  P.X

lemma braidingComplex_hom_f' (P Q : CochainComplex RepZ2 ℤ) :
    (braidingComplex P Q).hom.f = (Koszul.braiding P.X Q.X).hom :=
  funext fun s => braidingComplex_hom_f P Q s

lemma whiskerRight_f' {P Q : CochainComplex RepZ2 ℤ} (g : P ⟶ Q)
    (R : CochainComplex RepZ2 ℤ) (s : ℤ) :
    (g ▷ R).f s = ((g.f : gr P ⟶ gr Q) ▷ gr R) s :=
  rfl

lemma whiskerLeft_f' (P : CochainComplex RepZ2 ℤ)
    {Q R : CochainComplex RepZ2 ℤ} (g : Q ⟶ R) (s : ℤ) :
    (P ◁ g).f s = (gr P ◁ (g.f : gr Q ⟶ gr R)) s :=
  rfl

lemma associator_hom_f' (P Q R : CochainComplex RepZ2 ℤ) (s : ℤ) :
    (α_ P Q R).hom.f s = (α_ (gr P) (gr Q) (gr R)).hom s :=
  rfl

lemma associator_inv_f' (P Q R : CochainComplex RepZ2 ℤ) (s : ℤ) :
    (α_ P Q R).inv.f s = (α_ (gr P) (gr Q) (gr R)).inv s :=
  rfl

/-- Cochain complexes of `ℚ[ℤ/2]`-modules form a symmetric monoidal category under the Koszul sign
rule. Each axiom holds because it holds for graded objects, degree by degree. -/
noncomputable instance :
    SymmetricCategory (CochainComplex RepZ2 ℤ) where
  braiding := braidingComplex
  braiding_naturality_right P Q R g := by
    ext s : 1
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', braidingComplex_hom_f']
    exact congrArg (fun ψ => ψ s) (@Koszul.braiding_naturality_right P.X Q.X R.X g.f)
  braiding_naturality_left g R := by
    ext s : 1
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', braidingComplex_hom_f']
    exact congrArg (fun ψ => ψ s) (@Koszul.braiding_naturality_left _ _ R.X g.f)
  hexagon_forward P Q R := by
    ext s : 1
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', associator_hom_f',
      braidingComplex_hom_f']
    exact congrArg (fun ψ => ψ s) (Koszul.hexagon_forward P.X Q.X R.X)
  hexagon_reverse P Q R := by
    ext s : 1
    simp only [comp_f, whiskerRight_f', whiskerLeft_f', associator_inv_f',
      braidingComplex_hom_f']
    exact congrArg (fun ψ => ψ s) (Koszul.hexagon_reverse P.X Q.X R.X)
  symmetry P Q := by
    ext s : 1
    simp only [id_f, comp_f, braidingComplex_hom_f']
    exact congrArg (fun ψ => ψ s) (Koszul.symmetry P.X Q.X)

end Complexes

section ForgetGraded

open GradedObject
open GradedObject.Monoidal

lemma forgetRep_map_whiskerRight {V W : RepZ2} (g : V ⟶ W) (U : RepZ2) :
    forgetRep.map (g ▷ U) = forgetRep.map g ▷ forgetRep.obj U := by
  ext
  rfl

lemma forgetRep_map_whiskerLeft (U : RepZ2) {V W : RepZ2} (g : V ⟶ W) :
    forgetRep.map (U ◁ g) = forgetRep.obj U ◁ forgetRep.map g := by
  ext
  rfl

lemma forgetRep_map_associator_hom (V W U : RepZ2) :
    forgetRep.map (α_ V W U).hom =
      (α_ (forgetRep.obj V) (forgetRep.obj W) (forgetRep.obj U)).hom := by
  ext : 1
  exact TensorProduct.ext_threefold fun _ _ _ => rfl

lemma forgetRep_map_braiding_hom (V W : RepZ2) :
    forgetRep.map (β_ V W).hom = (β_ (forgetRep.obj V) (forgetRep.obj W)).hom := by
  ext
  rfl

/-- The graded vector space underlying a graded representation. -/
abbrev fg (V : GradedObject ℤ RepZ2) : GradedObject ℤ VectRat :=
  fun s => forgetRep.obj (V s)

variable (V W : GradedObject ℤ RepZ2)

/-- The functor `forgetRep` preserves colimits, so the coproduct
`(V ⊗ W)_s = ∐_{a+b=s} V_a ⊗ W_b` is still a coproduct of vector spaces. -/
noncomputable def isColimitForgetTensor (s : ℤ) :
    IsColimit
      (CofanMapObjFun.mk
        (((mapBifunctor (curriedTensor VectRat) ℤ ℤ).obj (fg V)).obj (fg W))
        (fun ⟨a, b⟩ => a + b) s (forgetRep.obj ((V ⊗ W) s))
        (fun ⟨a, b⟩ hs => forgetRep.map (ιTensorObj V W a b s hs))) :=
  (isColimitMapCoconeCofanMkEquiv forgetRep _ _) (isColimitOfPreserves forgetRep
    (isColimitCofanMapObj _ _ s))

/-- The comparison isomorphism `forget(V) ⊗ forget(W) ≅ forget(V ⊗ W)` of graded vector spaces. -/
noncomputable def μg :
    fg V ⊗ fg W ≅ fg (V ⊗ W) :=
  GradedObject.isoMk _ _ fun s => (CofanMapObjFun.iso (isColimitForgetTensor V W s)).symm

@[reassoc (attr := simp)]
lemma ι_μg_hom (a b s : ℤ) (hs : a + b = s) :
    ιTensorObj (fg V) (fg W) a b s hs ≫ (μg V W).hom s =
      forgetRep.map (ιTensorObj V W a b s hs) :=
  CofanMapObjFun.ιMapObj_iso_inv (isColimitForgetTensor V W s) ⟨a, b⟩ hs

/-- The map of graded vector spaces underlying a map of graded representations. -/
abbrev fgMap {V V' : GradedObject ℤ RepZ2} (g : V ⟶ V') :
    fg V ⟶ fg V' :=
  fun s => forgetRep.map (g s)

variable {V W} in
lemma μg_natural_left {V' : GradedObject ℤ RepZ2} (g : V ⟶ V') :
    fgMap g ▷ fg W ≫ (μg V' W).hom = (μg V W).hom ≫ fgMap (g ▷ W) := by
  ext s : 1
  apply tensorObj_ext
  intro a b hs; simp only [categoryOfGradedObjects_comp]
  rw [LinearlyCompact.Koszul.ι_whiskerRight_assoc,
    ι_μg_hom, ι_μg_hom_assoc]
  erw [← Functor.map_comp]
  rw [Koszul.ι_whiskerRight g a b s hs,
    Functor.map_comp, forgetRep_map_whiskerRight]

variable {V W} in
lemma μg_natural_right {W' : GradedObject ℤ RepZ2} (g : W ⟶ W') :
    fg V ◁ fgMap g ≫ (μg V W').hom = (μg V W).hom ≫ fgMap (V ◁ g) := by
  ext s : 1
  apply tensorObj_ext
  intro a b hs; simp only [categoryOfGradedObjects_comp]
  rw [LinearlyCompact.Koszul.ι_whiskerLeft_assoc,
    ι_μg_hom, ι_μg_hom_assoc]
  erw [← Functor.map_comp]
  rw [Koszul.ι_whiskerLeft,
    Functor.map_comp, forgetRep_map_whiskerLeft]

lemma μg_braiding :
    (μg V W).hom ≫ fgMap (Koszul.braiding V W).hom =
      (LinearlyCompact.Koszul.braiding (fg V) (fg W)).hom ≫ (μg W V).hom := by
  ext s : 1
  apply tensorObj_ext
  intro a b hs; simp only [categoryOfGradedObjects_comp]
  rw [ι_μg_hom_assoc,
    LinearlyCompact.Koszul.ι_braiding_hom_assoc]
  simp only [Category.assoc, Preadditive.zsmul_comp, Units.smul_def, ι_μg_hom,
    LinearlyCompact.Koszul.ι_uβ_hom_assoc]
  erw [← Functor.map_comp]
  rw [Koszul.ι_braiding_hom, Koszul.ι_uβ_hom, Units.smul_def]
  rw [Functor.map_zsmul, Functor.map_comp, forgetRep_map_braiding_hom]

lemma μg_associativity (U : GradedObject ℤ RepZ2) :
    (μg V W).hom ▷ fg U ≫ (μg (V ⊗ W) U).hom ≫ fgMap (α_ V W U).hom =
      (α_ (fg V) (fg W) (fg U)).hom ≫ fg V ◁ (μg W U).hom ≫ (μg V (W ⊗ U)).hom := by
  ext s : 1
  apply tensorObj₃'_ext
  intro a b c hs; simp only [categoryOfGradedObjects_comp]
  -- Restrict the right-hand side to the summand `V_a ⊗ W_b ⊗ U_c`.
  rw [LinearlyCompact.Koszul.ι₃'_associator_hom_assoc,
    ιTensorObj₃_eq _ _ _ a b c s hs _ rfl, Category.assoc,
    LinearlyCompact.Koszul.ι_whiskerLeft_assoc,
    ← whiskerLeft_comp_assoc, ι_μg_hom, ι_μg_hom]
  -- Do the same on the left-hand side.
  rw [ιTensorObj₃'_eq _ _ _ a b c s hs _ rfl, Category.assoc,
    LinearlyCompact.Koszul.ι_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ι_μg_hom, ι_μg_hom_assoc]
  -- What remains is `forgetRep` applied to an identity between representations.
  rw [← forgetRep_map_whiskerLeft,
    ← forgetRep_map_whiskerRight,
    ← forgetRep_map_associator_hom]
  erw [← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  have key := Koszul.ι₃'_associator_hom V W U a b c s hs
  rw [ιTensorObj₃'_eq _ _ _ a b c s hs _ rfl, ιTensorObj₃_eq _ _ _ a b c s hs _ rfl] at key
  simp only [Category.assoc] at key
  exact key

end ForgetGraded

section ForgetComplexes

open HomologicalComplex

/-- The functor induced by `forgetRep` between categories of cochain complexes. -/
abbrev forgetC :
    CochainComplex RepZ2 ℤ ⥤ CochainComplex VectRat ℤ :=
  Functor.mapHomologicalComplex forgetRep (ComplexShape.up ℤ)

variable (P Q : CochainComplex RepZ2 ℤ)

/-- The comparison `forget(P) ⊗ forget(Q) ≅ forget(P ⊗ Q)` in a single degree `s`. -/
noncomputable def μn (s : ℤ) :
    (forgetC.obj P ⊗ forgetC.obj Q).X s ≅ (forgetC.obj (P ⊗ Q)).X s :=
  (GradedObject.eval s).mapIso (μg P.X Q.X)

@[reassoc]
lemma ι_μn (a b s : ℤ) (hs : a + b = s) :
    ιMapBifunctor (forgetC.obj P) (forgetC.obj Q) (curriedTensor VectRat)
        (ComplexShape.up ℤ) a b s hs ≫ (μn P Q s).hom =
      forgetRep.map
        (ιMapBifunctor P Q (curriedTensor RepZ2) (ComplexShape.up ℤ) a b s hs) :=
  ι_μg_hom P.X Q.X a b s hs

@[reassoc]
lemma ι_d_rep (a b s t : ℤ) (hs : a + b = s) (ht : s + 1 = t) :
    ιMapBifunctor P Q (curriedTensor RepZ2) (ComplexShape.up ℤ) a b s hs ≫ (P ⊗ Q).d s t =
      (P.d a (a + 1) ▷ Q.X b) ≫
          ιMapBifunctor P Q (curriedTensor RepZ2) (ComplexShape.up ℤ) (a + 1) b t
            (by dsimp; omega) +
        a.negOnePow • ((P.X a ◁ Q.d b (b + 1)) ≫
          ιMapBifunctor P Q (curriedTensor RepZ2) (ComplexShape.up ℤ) a (b + 1) t
            (by dsimp; omega)) := by
  have rela : (ComplexShape.up ℤ).Rel a (a + 1) := rfl
  have relb : (ComplexShape.up ℤ).Rel b (b + 1) := rfl
  erw [mapBifunctor.d_eq]
  rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₁_eq _ _ _ _ rela b t (by dsimp; omega),
    mapBifunctor.d₂_eq _ _ _ _ a relb t (by dsimp; omega)]
  exact congrArg₂ (fun u v => u + v) (one_smul ℤˣ _) rfl

@[reassoc]
lemma ι_d_vect (E F : CochainComplex VectRat ℤ) (a b s t : ℤ)
    (hs : a + b = s) (ht : s + 1 = t) :
    ιMapBifunctor E F (curriedTensor VectRat) (ComplexShape.up ℤ) a b s hs ≫ (E ⊗ F).d s t =
      (E.d a (a + 1) ▷ F.X b) ≫
          ιMapBifunctor E F (curriedTensor VectRat) (ComplexShape.up ℤ) (a + 1) b t
            (by dsimp; omega) +
        a.negOnePow • ((E.X a ◁ F.d b (b + 1)) ≫
          ιMapBifunctor E F (curriedTensor VectRat) (ComplexShape.up ℤ) a (b + 1) t
            (by dsimp; omega)) := by
  have rela : (ComplexShape.up ℤ).Rel a (a + 1) := rfl
  have relb : (ComplexShape.up ℤ).Rel b (b + 1) := rfl
  erw [mapBifunctor.d_eq]
  rw [Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂]
  rw [mapBifunctor.d₁_eq _ _ _ _ rela b t (by dsimp; omega),
    mapBifunctor.d₂_eq _ _ _ _ a relb t (by dsimp; omega)]
  exact congrArg₂ (fun u v => u + v) (one_smul ℤˣ _) rfl

lemma μc_comm (s t : ℤ) (hst : (ComplexShape.up ℤ).Rel s t) :
    (μn P Q s).hom ≫ (forgetC.obj (P ⊗ Q)).d s t =
      (forgetC.obj P ⊗ forgetC.obj Q).d s t ≫ (μn P Q t).hom := by
  have hsucc : s + 1 = t := hst
  refine mapBifunctor.hom_ext (F := curriedTensor VectRat) (c := ComplexShape.up ℤ)
    (K₁ := forgetC.obj P) (K₂ := forgetC.obj Q) fun a b hs => ?_
  rw [ι_μn_assoc, ι_d_vect_assoc (forgetC.obj P) (forgetC.obj Q) a b s t hs hsucc,
    Preadditive.add_comp, Category.assoc,
    Linear.units_smul_comp, Category.assoc,
    ι_μn, ι_μn, Functor.mapHomologicalComplex_obj_d]
  erw [← Functor.map_comp]
  rw [ι_d_rep P Q a b s t hs hsucc, Functor.map_add, Functor.map_units_smul,
    Functor.map_comp, Functor.map_comp,
    forgetRep_map_whiskerRight, forgetRep_map_whiskerLeft]
  rfl

/-- The comparison isomorphism `forget(P) ⊗ forget(Q) ≅ forget(P ⊗ Q)` of cochain complexes. -/
noncomputable def μc :
    forgetC.obj P ⊗ forgetC.obj Q ≅ forgetC.obj (P ⊗ Q) :=
  Hom.isoOfComponents (fun s => μn P Q s) (fun s t hst => μc_comm P Q s t hst)

@[reassoc]
lemma ι_μn_inv (a b s : ℤ) (hs : a + b = s) :
    forgetRep.map
        (ιMapBifunctor P Q (curriedTensor RepZ2) (ComplexShape.up ℤ) a b s hs) ≫
          (μn P Q s).inv =
      ιMapBifunctor (forgetC.obj P) (forgetC.obj Q) (curriedTensor VectRat)
        (ComplexShape.up ℤ) a b s hs :=
  (Iso.comp_inv_eq _).2 (ι_μn P Q a b s hs).symm

lemma forgetRep_map_leftUnitor_inv (V : RepZ2) :
    forgetRep.map (λ_ V).inv = (λ_ (forgetRep.obj V)).inv := by
  ext
  rfl

lemma forgetRep_map_rightUnitor_inv (V : RepZ2) :
    forgetRep.map (ρ_ V).inv = (ρ_ (forgetRep.obj V)).inv := by
  ext
  rfl

/-- The comparison isomorphism `𝟙 ≅ forget(𝟙)` between the unit complexes. -/
noncomputable def εc :
    𝟙_ (CochainComplex VectRat ℤ) ≅
      forgetC.obj (𝟙_ (CochainComplex RepZ2 ℤ)) :=
  ((singleMapHomologicalComplex forgetRep (ComplexShape.up ℤ) 0).app
    (𝟙_ RepZ2)).symm

lemma leftUnitor_inv_forgetC :
    (λ_ (forgetC.obj P)).inv =
      forgetC.map (λ_ P).inv ≫ (μc (𝟙_ _) P).inv ≫ (εc.inv ▷ forgetC.obj P) := by
  ext s : 1
  simp only [comp_f]
  -- In degree `s` the inverse unitor includes the summand indexed by `(0, s)`.
  change (HomologicalComplex.leftUnitor' (forgetC.obj P)).inv s =
    forgetRep.map ((HomologicalComplex.leftUnitor' P).inv s) ≫ (μn (𝟙_ _) P s).inv ≫ _
  rw [HomologicalComplex.leftUnitor'_inv,
    HomologicalComplex.leftUnitor'_inv,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [ι_μn_inv_assoc]
  rw [LinearlyCompact.whiskerRight_f']; erw [LinearlyCompact.Koszul.ι_whiskerRight]
  rw [forgetRep_map_leftUnitor_inv,
    forgetRep_map_whiskerRight]
  erw [← comp_whiskerRight_assoc]
  congr 3

lemma rightUnitor_inv_forgetC :
    (ρ_ (forgetC.obj P)).inv =
      forgetC.map (ρ_ P).inv ≫ (μc P (𝟙_ _)).inv ≫ (forgetC.obj P ◁ εc.inv) := by
  ext s : 1
  simp only [comp_f]
  -- This time the summand is the one indexed by `(s, 0)`.
  change (HomologicalComplex.rightUnitor' (forgetC.obj P)).inv s =
    forgetRep.map ((HomologicalComplex.rightUnitor' P).inv s) ≫ (μn P (𝟙_ _) s).inv ≫ _
  rw [HomologicalComplex.rightUnitor'_inv,
    HomologicalComplex.rightUnitor'_inv,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [ι_μn_inv_assoc P (𝟙_ _) s 0 s (add_zero s)]
  rw [LinearlyCompact.whiskerLeft_f']; erw [LinearlyCompact.Koszul.ι_whiskerLeft]
  rw [forgetRep_map_rightUnitor_inv,
    forgetRep_map_whiskerLeft]
  erw [← whiskerLeft_comp_assoc]
  congr 3

end ForgetComplexes

section ForgetMonoidal

open HomologicalComplex

noncomputable instance :
    Functor.Monoidal forgetC :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := εc
    μIso := μc
    μIso_hom_natural_left := fun g Q => by
      ext s : 1
      exact congrArg (fun u => u s) (μg_natural_left (W := Q.X) g.f)
    μIso_hom_natural_right := fun P g => by
      ext s : 1
      exact congrArg (fun u => u s) (μg_natural_right (V := P.X) g.f)
    associativity := fun P Q R => by
      ext s : 1
      exact congrArg (fun u => u s) (μg_associativity P.X Q.X R.X)
    left_unitality := fun P => by
      refine (cancel_epi (λ_ (forgetC.obj P)).inv).mp ?_
      rw [Iso.inv_hom_id, leftUnitor_inv_forgetC]
      simp only [Category.assoc, Category.id_comp,
        ← comp_whiskerRight_assoc, id_whiskerRight,
        Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        ← Functor.map_comp]
      exact Eq.symm (CategoryTheory.Functor.map_id _ _)
    right_unitality := fun P => by
      refine (cancel_epi (ρ_ (forgetC.obj P)).inv).mp ?_
      rw [Iso.inv_hom_id, rightUnitor_inv_forgetC]
      simp only [Category.assoc, Category.id_comp,
        ← whiskerLeft_comp_assoc, whiskerLeft_id,
        Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        ← Functor.map_comp]
      exact Eq.symm (CategoryTheory.Functor.map_id _ _) }

noncomputable instance :
    Functor.Braided forgetC where
  braided P Q := by
    ext s : 1
    change (μn P Q s).hom ≫ forgetRep.map ((braidingComplex P Q).hom.f s) =
      (LinearlyCompact.braidingComplex (forgetC.obj P) (forgetC.obj Q)).hom.f s ≫
        (μn Q P s).hom
    rw [LinearlyCompact.braidingComplex_hom_f, braidingComplex_hom_f]
    exact congrArg (fun u => u s) (μg_braiding P.X Q.X)

end ForgetMonoidal

section DerivedRep

open HomologicalComplex Localization.Monoidal
open Functor.LaxMonoidal Functor.OplaxMonoidal

instance :
    Functor.ReflectsIsomorphisms forgetRep := by
  have hforget : (forgetRep ⋙ CategoryTheory.forget VectRat).ReflectsIsomorphisms :=
    inferInstanceAs
      (Functor.ReflectsIsomorphisms (CategoryTheory.forget RepZ2))
  refine reflectsIsomorphisms_of_comp forgetRep (CategoryTheory.forget VectRat)

lemma quasiIso_of_forgetC {P Q : CochainComplex RepZ2 ℤ} (g : P ⟶ Q)
    [QuasiIso (forgetC.map g)] :
    QuasiIso g := by
  have hiff := quasiIso_map_iff_of_preservesHomology g forgetRep
  exact hiff.mp inferInstance

lemma quasiIso_whiskerRight_rep {P Q : CochainComplex RepZ2 ℤ} (g : P ⟶ Q)
    [QuasiIso g] (R : CochainComplex RepZ2 ℤ) :
    QuasiIso (g ▷ R) := by
  have hunder : QuasiIso (forgetC.map g ▷ forgetC.obj R) := quasiIso_whiskerRight _ _
  have hmap : QuasiIso (forgetC.map (g ▷ R)) := by
    rw [Functor.Monoidal.map_whiskerRight]; infer_instance
  exact quasiIso_of_forgetC _

/-- Tensoring a quasi-isomorphism of complexes of `ℚ[ℤ/2]`-modules with any complex, on either
side, gives a quasi-isomorphism. -/
instance :
    MorphismProperty.IsMonoidal
      (HomologicalComplex.quasiIso RepZ2 (ComplexShape.up ℤ)) where
  whiskerRight g qg R := by
    rw [HomologicalComplex.mem_quasiIso_iff] at qg ⊢
    exact quasiIso_whiskerRight_rep g R
  whiskerLeft R _ _ g qg := by
    rw [HomologicalComplex.mem_quasiIso_iff] at qg ⊢
    have hswap : R ◁ g = (β_ R _).hom ≫ (g ▷ R) ≫ (β_ R _).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact BraidedCategory.braiding_naturality_right R g
    have hother := quasiIso_whiskerRight_rep g R
    rw [hswap]
    infer_instance

attribute [local instance]
  HasDerivedCategory.standard

/-- The derived tensor product as a monoidal structure on `D(Rep_ℚ(ℤ/2))`. -/
@[instance_reducible]
noncomputable def derivedMonoidalRep : MonoidalCategory
    (DerivedCategory RepZ2) :=
  inferInstanceAs
    (MonoidalCategory
      (LocalizedMonoidal DerivedCategory.Q
        (HomologicalComplex.quasiIso RepZ2 (ComplexShape.up ℤ))
        (Iso.refl _)))

attribute [local instance high]
  derivedMonoidalRep

/-- The symmetry of the derived tensor product on `D(Rep_ℚ(ℤ/2))`. -/
@[instance_reducible]
noncomputable def derivedSymmetricRep : SymmetricCategory
    (DerivedCategory RepZ2) :=
  inferInstanceAs
    (SymmetricCategory
      (LocalizedMonoidal DerivedCategory.Q
        (HomologicalComplex.quasiIso RepZ2 (ComplexShape.up ℤ))
        (Iso.refl _)))

attribute [local instance high]
  derivedSymmetricRep
  LinearlyCompact.derivedMonoidal LinearlyCompact.derivedSymmetric

/-- The braided monoidal structure on the localization functor `Q : C(Rep) → D(Rep)`. -/
@[instance_reducible]
noncomputable def qRepBraided :
    (DerivedCategory.Q :
      CochainComplex RepZ2 ℤ ⥤ DerivedCategory RepZ2).Braided :=
  inferInstanceAs
    (toMonoidalCategory DerivedCategory.Q
      (HomologicalComplex.quasiIso RepZ2 (ComplexShape.up ℤ))
      (Iso.refl _)).Braided

attribute [local instance]
  qRepBraided

/-- The braided monoidal structure on the localization functor `Q : C(Vect) → D(Vect)`. -/
@[instance_reducible]
noncomputable def qVectBraided :
    (DerivedCategory.Q :
      CochainComplex VectRat ℤ ⥤ DerivedCategory VectRat).Braided :=
  inferInstanceAs
    (toMonoidalCategory DerivedCategory.Q
      (HomologicalComplex.quasiIso VectRat (ComplexShape.up ℤ))
      (Iso.refl _)).Braided

attribute [local instance]
  qVectBraided

/-- Forgetting the `ℤ/2`-action on derived categories, `D(Rep_ℚ(ℤ/2)) → D(Vect_ℚ)`. -/
noncomputable abbrev forgetD :
    DerivedCategory RepZ2 ⥤ DerivedCategory VectRat :=
  Functor.mapDerivedCategory forgetRep

/-- The monoidal structure on `forgetD`, induced from that of `forgetC ⋙ Q` by the universal
property of the localization. -/
@[instance_reducible]
noncomputable def forgetDMonoidal :
    Functor.Monoidal forgetD :=
  functorMonoidalOfComp DerivedCategory.Q
    (HomologicalComplex.quasiIso RepZ2 (ComplexShape.up ℤ))
    forgetD
    (forgetC ⋙ DerivedCategory.Q)

attribute [local instance]
  forgetDMonoidal

lemma forgetD_braided_Q (P R : CochainComplex RepZ2 ℤ) :
    μ forgetD (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj R) ≫
        forgetD.map (β_ (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj R)).hom =
      (β_ (forgetD.obj (DerivedCategory.Q.obj P)) (forgetD.obj (DerivedCategory.Q.obj R))).hom ≫
        μ forgetD (DerivedCategory.Q.obj R) (DerivedCategory.Q.obj P) := by
  have hδ :
      δ DerivedCategory.Q P R ≫
          (β_ (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj R)).hom =
        DerivedCategory.Q.map (β_ P R).hom ≫ δ DerivedCategory.Q R P := by
    rw [Functor.map_braiding]
    simp
  let fac := Localization.Lifting.iso DerivedCategory.Q
    (HomologicalComplex.quasiIso RepZ2 (ComplexShape.up ℤ))
    (forgetC ⋙ DerivedCategory.Q)
    forgetD
  have hfac := fac.inv.naturality (β_ P R).hom
  have hbraid := Functor.LaxBraided.braided (F := forgetC ⋙ DerivedCategory.Q) P R
  iterate 2 rw [functorMonoidalOfComp_μ]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hδ, Functor.map_comp]
  erw [← reassoc_of% hfac, reassoc_of% hbraid,
    BraidedCategory.braiding_naturality_assoc]
  rfl

noncomputable instance :
    Functor.Braided forgetD where
  braided A B := by
    let eA := DerivedCategory.Q.objObjPreimageIso A
    let eB := DerivedCategory.Q.objObjPreimageIso B
    rw [← cancel_epi (forgetD.map eA.hom ⊗ₘ forgetD.map eB.hom),
      μ_natural_assoc, ← Functor.map_comp,
      BraidedCategory.braiding_naturality,
      Functor.map_comp, reassoc_of% (forgetD_braided_Q _ _),
      BraidedCategory.braiding_naturality_assoc, μ_natural]

lemma forgetD_isZero {A : DerivedCategory RepZ2} (hA : IsZero (forgetD.obj A)) :
    IsZero A := by
  let P := DerivedCategory.Q.objPreimage A
  let eP : forgetD.obj A ≅ DerivedCategory.Q.obj (forgetC.obj P) :=
    forgetD.mapIso (DerivedCategory.Q.objObjPreimageIso A).symm ≪≫
      forgetRep.mapDerivedCategoryFactors.app P
  -- The cohomology of the representing complex vanishes, since it does after forgetting.
  have hP : ∀ n, IsZero (P.homology n) := by
    intro n
    have hunder : IsZero ((forgetC.obj P).homology n) :=
      ((DerivedCategory.homologyFunctor VectRat n).map_isZero (hA.of_iso eP.symm)).of_iso
        ((DerivedCategory.homologyFunctorFactors VectRat n).app _).symm
    have hobj : IsZero (forgetRep.obj (P.homology n)) :=
      hunder.of_iso ((P.sc n).mapHomologyIso forgetRep).symm
    rw [IsZero.iff_id_eq_zero] at hobj ⊢
    apply forgetRep.map_injective
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact hobj
  have hcoh : ∀ n, IsZero ((DerivedCategory.homologyFunctor RepZ2 n).obj A) := fun n =>
    (hP n).of_iso ((DerivedCategory.homologyFunctor RepZ2 n).mapIso
      (DerivedCategory.Q.objObjPreimageIso A).symm ≪≫
        (DerivedCategory.homologyFunctorFactors RepZ2 n).app P)
  -- Hence `A` lies in degrees `≤ 0` and in degrees `≥ 1` at once.
  have hlow : A.IsLE 0 := (A.isLE_iff 0).2 fun n _ => hcoh n
  have hhigh : A.IsGE 1 := (A.isGE_iff 1).2 fun n _ => hcoh n
  exact DerivedCategory.TStructure.t.isZero A 0 1

instance :
    Functor.ReflectsIsomorphisms forgetD where
  reflects {A B} g hg := by
    obtain ⟨Z, u, v, htri⟩ := Pretriangulated.distinguished_cocone_triangle g
    have htri' := forgetD.map_distinguished _ htri
    have hZ : IsZero (forgetD.obj Z) :=
      (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ htri').2 hg
    exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ htri).1 (forgetD_isZero hZ)

/-- For `π₁(X, x) = ℤ/2`, local systems are representations of `ℤ/2`, and the fiber functor
`ev_x : QLisse(X) → Vect_ℚ` becomes the forgetful functor `D(Rep_ℚ(ℤ/2)) → D(Vect_ℚ)`. It is
triangulated, conservative and t-exact for the canonical t-structures, and it is symmetric monoidal
for the derived tensor products, which come from the Koszul sign rule on complexes by localizing at
the quasi-isomorphisms.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support, §1.2.8,
eq. (1.3). -/
noncomputable def _root_.fiberFunctorRepZ2 : Triangulated.TStructure.FiberFunctor
    (DerivedCategory.TStructure.t (C := RepZ2))
    (DerivedCategory.TStructure.t
      (C := VectRat)) where
  functor := forgetD
  le_zero A hA := by
    obtain ⟨P, e, hP⟩ := hA
    exact ⟨forgetC.obj P, forgetD.mapIso e ≪≫ forgetRep.mapDerivedCategoryFactors.app P,
      inferInstance⟩
  ge_zero A hA := by
    obtain ⟨P, e, hP⟩ := hA
    exact ⟨forgetC.obj P, forgetD.mapIso e ≪≫ forgetRep.mapDerivedCategoryFactors.app P,
      inferInstance⟩

/-- The trivial one-dimensional representation, placed in degree `0`, is a non-zero object, so
`D(Rep_ℚ(ℤ/2))` is a non-zero category. -/
theorem not_isZero_single_rep :
    ¬ IsZero
      ((DerivedCategory.singleFunctor RepZ2 0).obj (𝟙_ RepZ2)) := by
  intro hz
  have hunit : 𝟙 (𝟙_ RepZ2) = 0 :=
    (DerivedCategory.singleFunctor RepZ2 0).map_injective (hz.eq_of_src _ _)
  have hval := congrArg (fun u : 𝟙_ RepZ2 ⟶ 𝟙_ RepZ2 => u.hom (1 : ℚ)) hunit
  simp at hval

end DerivedRep

end RepSide

end LinearlyCompact

end RT.Witnesses.Topology.Algebra.Module
