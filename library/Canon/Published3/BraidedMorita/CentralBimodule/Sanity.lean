import Canon.Lemmas.TensorCat.LaxLineator
import Canon.PrTensor.RegularAlgebra
import Canon.Published3.BraidedMorita.CentralBimodule

/-!
# Tests for the bimodule category of a central algebra

The two actions are tensoring with the values of the central functor, and their associators are the
tensor constraints of this functor. The identity 1-morphism of a braided tensor category `A`, the
regular central algebra, gives the identity 1-morphism of the tensor category `A`: as a bimodule
category it is equivalent to `A` acting on itself from both sides.
-/

namespace Published3.CentralAlgebra.bimodule

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe v u

variable {k : Type u} [Field k] {A B : BrTensCat k}

attribute [local instance] sectLMonoidal sectRMonoidal

/-- An object `a` of `A` acts from the left by `a ⊙ c = F (a ⊠ 𝟙) ⊗ c`. -/
theorem left_obj (C : CentralAlg A B) (a : A.toTensCat.carrier) (c : (bimodule C).carrier) :
    a ⊙ₗ c = ((C.functor.obj (a, 𝟙_ B.bop.carrier)).1 ⊗ c : C.carrier) :=
  rfl

/-- An object `b` of `B` acts from the right by `c ⊙ b = c ⊗ F (𝟙 ⊠ b)`. -/
theorem right_obj (C : CentralAlg A B) (c : (bimodule C).carrier) (b : B.toTensCat.carrier) :
    c ⊙ᵣ b = (c ⊗ (C.functor.obj (𝟙_ A.carrier, b)).1 : C.carrier) :=
  rfl

/-- The isomorphism `a ⊙ (a' ⊙ c) ≅ (a ⊗ a') ⊙ c` is the tensor constraint of `F` on `A`. -/
theorem left_assoc (C : CentralAlg A B) (a a' : A.toTensCat.carrier) (c : C.carrier) :
    (MonoidalLeftActionStruct.actionAssocIso (D := (bimodule C).carrier) a a' c).inv =
      (α_ (C.left.obj a).1 (C.left.obj a').1 c).inv ≫ (μ C.left a a').f ▷ c :=
  congrArg (fun t => (α_ (C.left.obj a).1 (C.left.obj a').1 c).inv ≫ t ▷ c)
    (Category.id_comp (μ C.left a a').f)

/-- The isomorphism `(c ⊙ b) ⊙ b' ≅ c ⊙ (b ⊗ b')` is the tensor constraint of `F` on `B`. -/
theorem right_assoc (C : CentralAlg A B) (c : C.carrier) (b b' : B.toTensCat.carrier) :
    (MonoidalRightActionStruct.actionAssocIso (D := (bimodule C).carrier) c b b').inv =
      (α_ c (C.right.obj b).1 (C.right.obj b').1).hom ≫ c ◁ (μ C.right b b').f :=
  congrArg (fun t => (α_ c (C.right.obj b).1 (C.right.obj b').1).hom ≫ c ◁ t)
    (Category.id_comp (μ C.right b b').f)

/-! ### The regular central algebra -/

section Constraints

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {F : E ⥤ E} [F.Monoidal]

/-- A monoidal transformation to the identity determines the unit constraint. -/
theorem app_unit {φ : F ⟶ 𝟭 E} (h : NatTrans.IsMonoidal φ) : φ.app (𝟙_ E) = η F := by
  have := η F ≫= h.unit
  rw [Functor.Monoidal.η_ε_assoc] at this
  exact this.trans (Category.comp_id _)

/-- A monoidal transformation to the identity at a tensor product. -/
theorem app_tensor {φ : F ⟶ 𝟭 E} (h : NatTrans.IsMonoidal φ) (a b : E) :
    φ.app (a ⊗ b) = δ F a b ≫ (φ.app a ⊗ₘ φ.app b) := by
  have := δ F a b ≫= h.tensor a b
  rw [Functor.Monoidal.δ_μ_assoc] at this
  exact this.trans (congrArg (δ F a b ≫ ·) (Category.comp_id _))

variable {L L' T a a' : E} (i : L ≅ a) (i' : L' ≅ a') (c : E)

omit [MonoidalCategory E] in
theorem inv_naturality {f : a ⟶ a'} {g : L ⟶ L'} (h : g ≫ i'.hom = i.hom ≫ f) :
    f ≫ i'.inv = i.inv ≫ g := by
  rw [Iso.eq_inv_comp, ← reassoc_of% h, i'.hom_inv_id, Category.comp_id]

theorem inv_tensor (j : T ≅ a ⊗ a') {d : T ⟶ L ⊗ L'} (h : j.hom = d ≫ (i.hom ⊗ₘ i'.hom)) :
    j.inv ≫ d = i.inv ⊗ₘ i'.inv := by
  rw [Iso.inv_comp_eq, h, Category.assoc, tensorHom_comp_tensorHom, i.hom_inv_id,
    i'.hom_inv_id, id_tensorHom_id, Category.comp_id]

theorem left_naturality {f : a ⟶ a'} {g : L ⟶ L'} (h : g ≫ i'.hom = i.hom ≫ f) :
    f ▷ c ≫ i'.inv ▷ c = i.inv ▷ c ≫ g ▷ c := by
  rw [← comp_whiskerRight, ← comp_whiskerRight, inv_naturality i i' h]

theorem right_naturality {f : a ⟶ a'} {g : L ⟶ L'} (h : g ≫ i'.hom = i.hom ≫ f) :
    c ◁ f ≫ c ◁ i'.inv = c ◁ i.inv ≫ c ◁ g := by
  rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    inv_naturality i i' h]

theorem left_associativity (j : T ≅ a ⊗ a') {d : T ⟶ L ⊗ L'}
    (h : j.hom = d ≫ (i.hom ⊗ₘ i'.hom)) :
    j.inv ▷ c ≫ d ▷ c ≫ (α_ L L' c).hom =
      (α_ a a' c).hom ≫ a ◁ (i'.inv ▷ c) ≫ i.inv ▷ (L' ⊗ c) := by
  rw [← comp_whiskerRight_assoc, inv_tensor i i' j h, tensorHom_def']
  monoidal

theorem right_associativity (j : T ≅ a ⊗ a') {d : T ⟶ L ⊗ L'}
    (h : j.hom = d ≫ (i.hom ⊗ₘ i'.hom)) :
    c ◁ j.inv ≫ c ◁ d ≫ (α_ c L L').inv =
      (α_ c a a').inv ≫ (c ◁ i.inv) ▷ a' ≫ (c ⊗ L) ◁ i'.inv := by
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, inv_tensor i i' j h, tensorHom_def]
  monoidal

theorem middle_compatibility :
    (α_ L c L').hom ≫ i.hom ▷ (c ⊗ L') ≫ a ◁ (c ◁ i'.hom) =
      (L ⊗ c) ◁ i'.hom ≫ (i.hom ▷ c) ▷ a' ≫ (α_ a c a').hom := by
  rw [whisker_exchange_assoc]
  monoidal

theorem left_unitality (j : T ≅ 𝟙_ E) {d : T ⟶ 𝟙_ E} (h : j.hom = d) :
    (λ_ c).hom = j.inv ▷ c ≫ d ▷ c ≫ (λ_ c).hom := by
  rw [← h, ← comp_whiskerRight_assoc, j.inv_hom_id, id_whiskerRight,
    Category.id_comp]

theorem right_unitality (j : T ≅ 𝟙_ E) {d : T ⟶ 𝟙_ E} (h : j.hom = d) :
    (ρ_ c).hom = c ◁ j.inv ≫ c ◁ d ≫ (ρ_ c).hom := by
  rw [← h, ← MonoidalCategory.whiskerLeft_comp_assoc, j.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Constraints

attribute [local instance] CentralAlg.Regular.leftFunctorMonoidal
  CentralAlg.Regular.rightFunctorMonoidal

/-- The regular central algebra of `A` as a bimodule category is equivalent to the tensor category
`A` as a bimodule category over itself. -/
theorem exists_isEquivalence_regular (A : BrTensCat k) :
    ∃ F : bimodule (CentralAlg.regular A) ⟶ BimodCatB.regular A.toTensCat,
      F.toBimoduleFunctor.toFunctor.IsEquivalence := by
  let R := CentralAlg.Regular.canonical A
  let φ := R.leftFunctorIso
  let ψ := R.rightFunctorIso
  have hφ : NatTrans.IsMonoidal φ.hom := R.leftFunctorIso_isMonoidal
  have hψ : NatTrans.IsMonoidal ψ.hom := R.rightFunctorIso_isMonoidal
  let G : (bimodule (CentralAlg.regular A)).carrier ⥤
    (BimodCatB.regular A.toTensCat).carrier := 𝟭 A.carrier
  let l : G.LeftLinear A.toTensCat.carrier := TensorCat.leftLinearOfLaxLineator G
    (fun a c => whiskerRightIso (C := A.carrier) (φ.app a).symm c)
    (fun {a a'} f c => left_naturality (E := A.carrier) (φ.app a) (φ.app a') c (φ.hom.naturality f))
    (fun a _ _ f => whisker_exchange (C := A.carrier) (φ.inv.app a) f)
    (fun a a' c => left_associativity (E := A.carrier) (φ.app a) (φ.app a') c
      (φ.app (a ⊗ a' : A.carrier)) (app_tensor hφ a a'))
    (fun c => left_unitality (E := A.carrier) c (φ.app (𝟙_ A.carrier)) (app_unit hφ))
  let r : G.RightLinear A.toTensCat.carrier := TensorCat.rightLinearOfLaxLineator G
    (fun c b => whiskerLeftIso (C := A.carrier) c (ψ.app b).symm)
    (fun c {b b'} f =>
      right_naturality (E := A.carrier) (ψ.app b) (ψ.app b') c (ψ.hom.naturality f))
    (fun f b => (whisker_exchange (C := A.carrier) f (ψ.inv.app b)).symm)
    (fun c b b' => right_associativity (E := A.carrier) (ψ.app b) (ψ.app b') c
      (ψ.app (b ⊗ b' : A.carrier)) (app_tensor hψ b b'))
    (fun c => right_unitality (E := A.carrier) c (ψ.app (𝟙_ A.carrier)) (app_unit hψ))
  refine ⟨⟨⟨G, ⟨(inferInstance : (𝟭 A.carrier).Additive),
    (inferInstance : (𝟭 A.carrier).Linear k),
    (inferInstance : Limits.PreservesFiniteColimits (𝟭 A.carrier))⟩, fun a c b => ?_⟩,
    (inferInstance : Limits.PreservesColimitsOfSize.{u, u} (𝟭 A.carrier))⟩,
    (inferInstance : (𝟭 A.carrier).IsEquivalence)⟩
  exact middle_compatibility (E := A.carrier) (φ.app a) (ψ.app b) c

end Published3.CentralAlgebra.bimodule
