/-
Tests for the relation that describes the associator of the composition of bimodule
categories.
-/
import Canon.Lemmas.TensorCat.AssociatorBasic
import Canon.Lemmas.TensorCat.AssociatorUnique
import Canon.Lemmas.TensorCat.FiniteModules.VectAssociator
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.BimoduleBalancedAction
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Composite.Sanity

/-!
# Tests for associators

The relation between balanced functors, `TensorCat.IsAssociator`:

* For an `A`–`B`-bimodule category `M`, the identity functor of `M` matches the two ways of
  composing the left action functors `A × A → A` and `A × M → M`, through the associator of
  the action. The five conditions are the naturality of the action associator, the pentagon
  of the action and the pentagon of the middle associator.
* On the pointed category of a group, the identity functor with left lineator twisted by a
  character does so for the tensor product exactly when the character is trivial
  (`not_isAssociator_twistedId`, `isAssociator_twistedId_iff`).

The associator of composites, `TensorCat.FinBimodCat.Composite.IsAssociator`:

* The identity 2-morphism is the associator for the unit laws: the associativity
  `(A ⊠ A) ⊠ M ≃ A ⊠ (A ⊠ M)` (`FinBimodCat.Composite.isAssociator_leftUnit`).
* An associator that is not an identity: for three finite-dimensional algebras, restriction
  of scalars along `A ⊗ (B ⊗ C) ≃ (A ⊗ B) ⊗ C` is the associator for the composites of
  module categories given by the tensor product of modules
  (`FinBimodCat.isAssociator_reassociate`), and it is an equivalence.
* Uniqueness: for four presentations of composites of finite bimodule categories, two
  associators are isomorphic 2-morphisms (`FinBimodCat.isAssociator_unique`). So the
  relation computes its 2-morphism: every associator for the unit laws is isomorphic to the
  identity, and every associator for the composites of module categories is isomorphic to
  the restriction of scalars above.
* 2-morphisms that are not associators, for the unit laws: the zero functor on vector
  spaces (`FinBimodCat.Composite.not_isAssociator_zero`), and on the graded vector spaces
  of the group `{1, -1}` the identity functor whose left lineator is twisted by the sign
  character, an equivalence (`FinBimodCat.Composite.not_isAssociator_twistedId_signChar`).
* Invariance and composition: conversely a 2-morphism isomorphic to an associator is an
  associator, so the associators form exactly one isomorphism class
  (`FinBimodCat.isAssociator_iff_nonempty_iso`); an associator followed by the comparison
  of two presentations of the last composite is an associator for the new presentation
  (`FinBimodCat.isAssociator_comp_isInduced`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Actions

variable {k : Type w} [Field k]
variable {A B : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Preadditive A] [Linear k A]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]

open BimoduleCategory

/-- The identity functor of an `A`–`B`-bimodule category `M` matches the two ways of
composing the left action functors: with `bP : A × A → A` the tensor product and
`bX = bQ = bY : A × M → M` the action, the isomorphisms `(a ⊗ a') ⊙ₗ m ≅ a ⊙ₗ (a' ⊙ₗ m)` are
the associator of the action. -/
theorem isAssociator_ofLeftAction
    (hA : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A A))
    (hM : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A M)) :
    IsAssociator (BalancedFunctor.ofLeftAction k A A hA) (BalancedFunctor.ofLeftAction k A M hM)
      (BalancedFunctor.ofLeftAction k A M hM) (BalancedFunctor.ofLeftAction k A M hM)
      (BimoduleFunctor.id k A B M) := by
  refine ⟨BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    fun a a' m => αₗ a a' m, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ a₃ a₄ m m' f g h
    change ((f ▷ a₃ ≫ a₂ ◁ g) ⊵ₗ m ≫ (a₂ ⊗ a₄) ⊴ₗ h) ≫ (αₗ a₂ a₄ m').hom =
      (αₗ a₁ a₃ m).hom ≫ f ⊵ₗ (a₃ ⊙ₗ m) ≫ a₂ ⊴ₗ (g ⊵ₗ m ≫ a₄ ⊴ₗ h)
    rw [← MonoidalCategory.tensorHom_def, ← MonoidalLeftAction.actionHom_def,
      MonoidalLeftAction.actionAssocIso_hom_naturality, MonoidalLeftAction.actionHom_def f,
      MonoidalLeftAction.actionHom_def g]
  · intro a β a' m
    exact MonoidalLeftAction.associator_actionHom a β a' m
  · intro a a' γ m
    change ((α_ a a' γ).inv ⊵ₗ m ≫ (αₗ (a ⊗ a') γ m).hom) ≫ (αₗ a a' (γ ⊙ₗ m)).hom =
      (αₗ a (a' ⊗ γ) m).hom ≫ a ⊴ₗ (αₗ a' γ m).hom
    rw [Category.assoc, ← MonoidalLeftAction.associator_actionHom,
      MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  · intro α a a' m
    change ((α_ α a a').hom ⊵ₗ m ≫ (αₗ α (a ⊗ a') m).hom) ≫ 𝟙 _ ≫ α ⊴ₗ (αₗ a a' m).hom =
      (αₗ (α ⊗ a) a' m).hom ≫ (αₗ α a (a' ⊙ₗ m)).hom
    rw [Category.id_comp, Category.assoc, MonoidalLeftAction.associator_actionHom]
  · intro a a' m d
    change (middleAssocIso (a ⊗ a') m d).inv ≫ 𝟙 _ ≫ (αₗ a a' m).hom ⊵ᵣ d =
      (αₗ a a' (m ⊙ᵣ d)).hom ≫ a ⊴ₗ (middleAssocIso a' m d).inv ≫
        (middleAssocIso a (a' ⊙ₗ m) d).inv
    rw [Category.id_comp, Iso.inv_comp_eq, ← Category.assoc, ← pentagon_left]
    simp [← MonoidalLeftAction.actionHomRight_comp_assoc]

end Actions

section Twist

/-- On the pointed category of a group `G`, regarded as a bimodule category over itself, the
identity functor with left lineator twisted by a non-trivial character `χ` is not an
associator for the tensor product taken four times: the isomorphisms `e` would have to
absorb the scalars `χ a` while being constant along the two balancings and the right
lineator. -/
theorem not_isAssociator_twistedId (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ)
    (hχ : χ ≠ 1) :
    ¬ IsAssociator
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (PointedSkel.twistedId χ) := by
  rintro ⟨-, -, -, -, e, -, hB, hC, hleft, hright⟩
  apply hχ
  have h2 : ∀ x b y z : G, (e ⟨x⟩ ⟨b * y⟩ ⟨z⟩).hom.1 = (e ⟨x * b⟩ ⟨y⟩ ⟨z⟩).hom.1 := by
    intro x b y z
    have h : (1 : k) * ((e ⟨x⟩ ⟨b * y⟩ ⟨z⟩).hom.1 * 1) = (e ⟨x * b⟩ ⟨y⟩ ⟨z⟩).hom.1 * 1 :=
      congrArg Subtype.val (hB ⟨x⟩ ⟨b⟩ ⟨y⟩ ⟨z⟩)
    simpa using h
  have h3 : ∀ x y c z : G, (e ⟨x⟩ ⟨y⟩ ⟨c * z⟩).hom.1 = (e ⟨x⟩ ⟨y * c⟩ ⟨z⟩).hom.1 := by
    intro x y c z
    have h : (((1⁻¹ : kˣ) : k) * 1) * (e ⟨x⟩ ⟨y⟩ ⟨c * z⟩).hom.1 =
        (e ⟨x⟩ ⟨y * c⟩ ⟨z⟩).hom.1 * 1 :=
      congrArg Subtype.val (hC ⟨x⟩ ⟨y⟩ ⟨c⟩ ⟨z⟩)
    simpa using h
  have h4 : ∀ a x y z : G, (χ a : k) * (e ⟨x⟩ ⟨y⟩ ⟨z⟩).hom.1 = (e ⟨a * x⟩ ⟨y⟩ ⟨z⟩).hom.1 := by
    intro a x y z
    have h : ((1 : k) * 1) * ((χ a : k) * (e ⟨x⟩ ⟨y⟩ ⟨z⟩).hom.1) =
        (e ⟨a * x⟩ ⟨y⟩ ⟨z⟩).hom.1 * 1 :=
      congrArg Subtype.val (hleft ⟨a⟩ ⟨x⟩ ⟨y⟩ ⟨z⟩)
    simpa using h
  have h5 : ∀ x y z d : G, (e ⟨x⟩ ⟨y⟩ ⟨z⟩).hom.1 = (e ⟨x⟩ ⟨y⟩ ⟨z * d⟩).hom.1 := by
    intro x y z d
    have h : ((1⁻¹ : kˣ) : k) * (1 * (e ⟨x⟩ ⟨y⟩ ⟨z⟩).hom.1) =
        (e ⟨x⟩ ⟨y⟩ ⟨z * d⟩).hom.1 * (((1⁻¹ : kˣ) : k) * ((1⁻¹ : kˣ) : k)) :=
      congrArg Subtype.val (hright ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨d⟩)
    simpa using h
  ext g
  have h0 : (e (⟨1⟩ : PointedSkel k G) ⟨1⟩ ⟨1⟩).hom.1 ≠ 0 := PointedSkel.iso_hom_val_ne_zero _
  have ha := h4 g 1 1 1
  have hb := h2 1 g 1 1
  have hc := h3 1 1 g 1
  have hd := h5 1 1 1 g
  rw [mul_one] at ha hb hc
  rw [one_mul] at hb hc hd
  rw [← hb, ← hc, ← hd] at ha
  simpa using mul_right_cancel₀ h0 (ha.trans (one_mul _).symm)

/-- Over `ℚ`, on the pointed category of the group `{1, -1}`, the identity functor with left
lineator twisted by the sign character is not an associator for the tensor product. -/
theorem not_isAssociator_twistedId_signChar :
    ¬ IsAssociator
        (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ))
        (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ))
        (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ))
        (BalancedFunctor.ofLeftAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
          (PointedSkel.isRightExactBilinear_leftAction ℚ ℤˣ))
        (PointedSkel.twistedId PointedSkel.signChar) :=
  not_isAssociator_twistedId ℚ ℤˣ PointedSkel.signChar PointedSkel.signChar_ne_one

/-- On the pointed category of a group `G`, the identity functor with left lineator twisted
by a character `χ` is an associator for the tensor product taken four times exactly when
`χ` is trivial: for `χ = 1` the isomorphisms `e` are the associator of the tensor product. -/
theorem isAssociator_twistedId_iff (k : Type) [Field k] (G : Type) [Group G] (χ : G →* kˣ) :
    IsAssociator
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (BalancedFunctor.ofLeftAction k (PointedSkel k G) (PointedSkel k G)
          (PointedSkel.isRightExactBilinear_leftAction k G))
        (PointedSkel.twistedId χ) ↔ χ = 1 := by
  refine ⟨fun h => by_contra fun hχ => not_isAssociator_twistedId k G χ hχ h, ?_⟩
  rintro rfl
  refine ⟨BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    BalancedFunctor.isBimoduleBalanced_ofLeftAction _ _ _ _ _,
    fun m n x => (α_ m n x : (m ⊗ n) ⊗ x ≅ m ⊗ (n ⊗ x)), ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' f g h
    exact PointedSkel.hom_ext (by
      change ((f.1 * g.1) * h.1) * (1 : k) = 1 * (f.1 * (g.1 * h.1))
      ring)
  · intro m β n x
    exact PointedSkel.hom_ext (by
      change (1 : k) * (1 * 1) = 1 * 1
      ring)
  · intro m n γ x
    exact PointedSkel.hom_ext (by
      change (((1⁻¹ : kˣ) : k) * 1) * 1 = 1 * 1
      simp)
  · intro α m n x
    exact PointedSkel.hom_ext (by
      change ((1 : k) * 1) * ((((1 : G →* kˣ) α.as : kˣ) : k) * 1) = 1 * 1
      simp)
  · intro m n x d
    exact PointedSkel.hom_ext (by
      change ((1⁻¹ : kˣ) : k) * (1 * 1) = 1 * (((1⁻¹ : kˣ) : k) * ((1⁻¹ : kˣ) : k))
      simp)

end Twist

namespace FinBimodCat

open TensorProduct

section Unique

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A B} {N : FinBimodCat k B C} {K : FinBimodCat k C D}
  {P : FinBimodCat k A C} {Q : FinBimodCat k B D} {X Y : FinBimodCat k A D}

/-- An associator is unique up to isomorphism: for presentations of `P` as the composite of
`M` and `N`, of `X` as the composite of `P` and `K`, of `Q` as the composite of `N` and `K`
and of `Y` as the composite of `M` and `Q`, two 2-morphisms `X ⟶ Y` that are associators
are isomorphic, by an isomorphism of bimodule functors. -/
theorem isAssociator_unique (cP : Composite M N P) (cX : Composite P K X)
    (cQ : Composite N K Q) (cY : Composite M Q Y) {a a' : X ⟶ Y}
    (h : Composite.IsAssociator cP cX cQ cY a) (h' : Composite.IsAssociator cP cX cQ cY a') :
    Nonempty (a ≅ a') :=
  IsAssociator.nonempty_iso cP.isRelativeDeligneProduct cX.isRelativeDeligneProduct
    Y.isFiniteAbelian.abelian (fun γ => P.rightAction_bilinear.1 γ)
    (fun α => X.leftAction_bilinear.1 α) (fun d => X.rightAction_bilinear.1 d)
    (fun α => Y.leftAction_bilinear.1 α) (fun d => Y.rightAction_bilinear.1 d) h h'

/-- The identity 2-morphism of `M` is the associator for the unit laws `A ⊠ A ≃ A` and
`A ⊠ M ≃ M`, taken as the four composites: this is the associativity
`(A ⊠ A) ⊠ M ≃ A ⊠ (A ⊠ M)`. -/
theorem Composite.isAssociator_leftUnit (M : FinBimodCat k A B) :
    Composite.IsAssociator (Composite.leftUnit (regular A)) (Composite.leftUnit M)
      (Composite.leftUnit M) (Composite.leftUnit M) (𝟙 M) :=
  isAssociator_ofLeftAction A.tensor_bilinear M.leftAction_bilinear

/-- The associator of the unit laws is the identity: a 2-morphism `M ⟶ M` that is an
associator for the unit laws `A ⊠ A ≃ A` and `A ⊠ M ≃ M` is isomorphic to the identity
2-morphism. -/
theorem nonempty_iso_id_of_isAssociator_leftUnit (M : FinBimodCat k A B) {a : M ⟶ M}
    (h : Composite.IsAssociator (Composite.leftUnit (regular A)) (Composite.leftUnit M)
      (Composite.leftUnit M) (Composite.leftUnit M) a) :
    Nonempty (a ≅ 𝟙 M) :=
  isAssociator_unique (Composite.leftUnit (regular A)) (Composite.leftUnit M)
    (Composite.leftUnit M) (Composite.leftUnit M) h (Composite.isAssociator_leftUnit M)

/-- A 2-morphism that is not an associator: on the category of finite-dimensional vector
spaces, with the unit law as each of the four composites, the zero functor is not an
associator. -/
theorem Composite.not_isAssociator_zero (k : Type w) [Field k] :
    ¬ Composite.IsAssociator (Composite.leftUnit (regular (FinTensorCat.vect k)))
      (Composite.leftUnit (regular (FinTensorCat.vect k)))
      (Composite.leftUnit (regular (FinTensorCat.vect k)))
      (Composite.leftUnit (regular (FinTensorCat.vect k)))
      (toZero (regular (FinTensorCat.vect k)) ≫ ofZero (regular (FinTensorCat.vect k))) := by
  rintro ⟨-, -, -, -, e, -⟩
  have := (ofZero (regular (FinTensorCat.vect k))).isRightExactLinear.1
  have hz : ∀ x : (regular (FinTensorCat.vect k)).carrier,
      Limits.IsZero ((toZero (regular (FinTensorCat.vect k)) ≫
        ofZero (regular (FinTensorCat.vect k))).toFunctor.obj x) := fun x =>
    (ofZero (regular (FinTensorCat.vect k))).toFunctor.map_isZero
      (zero_isZero ((toZero (regular (FinTensorCat.vect k))).toFunctor.obj x))
  exact not_isZero_tensorUnit_vect k
    ((((hz _).of_iso
      (e (𝟙_ (FinTensorCat.vect k).carrier) (𝟙_ (FinTensorCat.vect k).carrier)
        (𝟙_ (FinTensorCat.vect k).carrier)).symm).of_iso
          (λ_ (𝟙_ (FinTensorCat.vect k).carrier ⊗ 𝟙_ (FinTensorCat.vect k).carrier)).symm).of_iso
            (λ_ (𝟙_ (FinTensorCat.vect k).carrier)).symm)

/-- An equivalence that is not an associator, over a finite tensor category that is not
`Vect`: on the graded vector spaces of the group `{1, -1}` over `ℚ`, with the unit law as
each of the four composites, the identity functor whose left lineator is twisted by the
sign character is not an associator, although it is an associator up to the compatibility
with the left lineators. -/
theorem Composite.not_isAssociator_twistedId_signChar :
    ¬ Composite.IsAssociator
      (Composite.leftUnit
        (regular (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))))
      (Composite.leftUnit
        (regular (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))))
      (Composite.leftUnit
        (regular (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))))
      (Composite.leftUnit
        (regular (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))))
      (VecG.twistedId 1 PointedSkel.signChar) := fun h =>
  VecG.not_nonempty_iso_twistedId 1 PointedSkel.signChar PointedSkel.signChar_ne_one
    (isAssociator_unique _ _ _ _ (Composite.isAssociator_leftUnit _) h)

end Unique

section Reassociate

variable (k : Type w) [Field k] (A B C : Type w) [Ring A] [Ring B] [Ring C]
variable [Algebra k A] [Algebra k B] [Algebra k C]
variable [Module.Finite k A] [Module.Finite k B] [Module.Finite k C]

/-- Modules over `(A ⊗ B) ⊗ C` as modules over `A ⊗ (B ⊗ C)`, as a 2-morphism between
bimodule categories over vector spaces. -/
noncomputable def reassociate :
    fgModuleCat k ((A ⊗[k] B) ⊗[k] C) ⟶ fgModuleCat k (A ⊗[k] (B ⊗[k] C)) :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.assocFunctor k A B C)
    (FiniteModules.isRightExactLinear_restrictFunctor k _)

/-- Modules over `A ⊗ (B ⊗ C)` as modules over `(A ⊗ B) ⊗ C`, as a 2-morphism between
bimodule categories over vector spaces. -/
noncomputable def reassociateInv :
    fgModuleCat k (A ⊗[k] (B ⊗[k] C)) ⟶ fgModuleCat k ((A ⊗[k] B) ⊗[k] C) :=
  FiniteModules.vectBimoduleFunctor k (FiniteModules.assocInvFunctor k A B C)
    (FiniteModules.isRightExactLinear_restrictFunctor k _)

/-- An associator that is not an identity: for three finite-dimensional algebras, restriction
of scalars along `A ⊗ (B ⊗ C) ≃ (A ⊗ B) ⊗ C` is an associator for the composites of module
categories given by the tensor product of modules, by `(M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P)`. -/
theorem isAssociator_reassociate :
    Composite.IsAssociator (Composite.fgModuleCat k A B)
      (Composite.fgModuleCat k (A ⊗[k] B) C) (Composite.fgModuleCat k B C)
      (Composite.fgModuleCat k A (B ⊗[k] C)) (reassociate k A B C) := by
  -- over vector spaces natural isomorphisms suffice: the compatibility with the balancings
  -- and the lineators is automatic
  have key : ∀ {M N Z P Q X Y : FinBimodCat k (FinTensorCat.fgModuleCat k)
      (FinTensorCat.fgModuleCat k)} (cP : Composite M N P) (cX : Composite P Z X)
      (cQ : Composite N Z Q) (cY : Composite M Q Y) (a : X ⟶ Y)
      (e : ∀ (m : M.carrier) (n : N.carrier) (x : Z.carrier),
        a.toFunctor.obj ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≅
          (cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x)),
      (∀ {m m' : M.carrier} {n n' : N.carrier} {x x' : Z.carrier} (f : m ⟶ m')
        (g : n ⟶ n') (h : x ⟶ x'),
        a.toFunctor.map ((cX.functor.functor.map ((cP.functor.functor.map f).app n ≫
              (cP.functor.functor.obj m').map g)).app x ≫
            (cX.functor.functor.obj ((cP.functor.functor.obj m').obj n')).map h) ≫
            (e m' n' x').hom =
          (e m n x).hom ≫
            (cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x) ≫
              (cY.functor.functor.obj m').map
                ((cQ.functor.functor.map g).app x ≫ (cQ.functor.functor.obj n').map h)) →
      IsAssociator cP.functor cX.functor cQ.functor cY.functor a := by
    intro M N Z P Q X Y cP cX cQ cY a e he
    let : MonoidalLeftAction (FGModuleCat.{w} k) M.carrier := M.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) M.carrier := M.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) N.carrier := N.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) N.carrier := N.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) N.carrier := N.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) Z.carrier := Z.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) Z.carrier := Z.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Z.carrier := Z.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) P.carrier := P.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) P.carrier := P.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) P.carrier := P.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) Q.carrier := Q.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) Q.carrier := Q.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Q.carrier := Q.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) X.carrier := X.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) X.carrier := X.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) X.carrier := X.bimodule
    let : MonoidalLeftAction (FGModuleCat.{w} k) Y.carrier := Y.leftAction
    let : MonoidalRightAction (FGModuleCat.{w} k) Y.carrier := Y.rightAction
    let : BimoduleCategory (FGModuleCat.{w} k) (FGModuleCat.{w} k) Y.carrier := Y.bimodule
    let : ∀ n : N.carrier, Functor.LeftLinear (cP.functor.functor.flip.obj n)
      (FGModuleCat.{w} k) := cP.leftLinear
    let : ∀ m : M.carrier, Functor.RightLinear (cP.functor.functor.obj m)
      (FGModuleCat.{w} k) := cP.rightLinear
    let : ∀ x : Z.carrier, Functor.LeftLinear (cX.functor.functor.flip.obj x)
      (FGModuleCat.{w} k) := cX.leftLinear
    let : ∀ p : P.carrier, Functor.RightLinear (cX.functor.functor.obj p)
      (FGModuleCat.{w} k) := cX.rightLinear
    let : ∀ x : Z.carrier, Functor.LeftLinear (cQ.functor.functor.flip.obj x)
      (FGModuleCat.{w} k) := cQ.leftLinear
    let : ∀ n : N.carrier, Functor.RightLinear (cQ.functor.functor.obj n)
      (FGModuleCat.{w} k) := cQ.rightLinear
    let : ∀ q : Q.carrier, Functor.LeftLinear (cY.functor.functor.flip.obj q)
      (FGModuleCat.{w} k) := cY.leftLinear
    let : ∀ m : M.carrier, Functor.RightLinear (cY.functor.functor.obj m)
      (FGModuleCat.{w} k) := cY.rightLinear
    exact FiniteModules.isAssociator_of_natIso M.leftAction_bilinear M.rightAction_bilinear
      N.rightAction_bilinear Z.rightAction_bilinear cP.functor cX.functor cQ.functor
      cY.functor a e he cP.isBimoduleBalanced cX.isBimoduleBalanced cQ.isBimoduleBalanced
      cY.isBimoduleBalanced
  refine key (Composite.fgModuleCat k A B) (Composite.fgModuleCat k (A ⊗[k] B) C)
    (Composite.fgModuleCat k B C) (Composite.fgModuleCat k A (B ⊗[k] C)) _ ?e ?he
  case e => exact fun M N P => FiniteModules.assocObjIso k A B C M N P
  case he =>
    intro M M' N N' P P' f g h
    exact FiniteModules.assocFunctor_tensorObj_hom_ext k fun _ _ _ => rfl

/-- The associator of module categories is restriction of scalars: every 2-morphism that is
an associator for the composites of module categories given by the tensor product of
modules is isomorphic to `reassociate k A B C`. -/
theorem nonempty_iso_reassociate_of_isAssociator
    {a : fgModuleCat k ((A ⊗[k] B) ⊗[k] C) ⟶ fgModuleCat k (A ⊗[k] (B ⊗[k] C))}
    (h : Composite.IsAssociator (Composite.fgModuleCat k A B)
      (Composite.fgModuleCat k (A ⊗[k] B) C) (Composite.fgModuleCat k B C)
      (Composite.fgModuleCat k A (B ⊗[k] C)) a) :
    Nonempty (a ≅ reassociate k A B C) :=
  isAssociator_unique _ _ _ _ h (isAssociator_reassociate k A B C)

/-- Reassociating forth and back is isomorphic to the identity 2-morphism. -/
theorem nonempty_reassociate_comp_reassociateInv_iso :
    Nonempty (reassociate k A B C ≫ reassociateInv k A B C ≅ 𝟙 _) :=
  ⟨isoOfNatIso k (FiniteModules.assocFunctorCompInvIso k A B C)⟩

/-- Reassociating back and forth is isomorphic to the identity 2-morphism. -/
theorem nonempty_reassociateInv_comp_reassociate_iso :
    Nonempty (reassociateInv k A B C ≫ reassociate k A B C ≅ 𝟙 _) :=
  ⟨isoOfNatIso k (FiniteModules.assocInvFunctorCompIso k A B C)⟩

end Reassociate

section Invariance

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k}
  {M : FinBimodCat k A B} {N : FinBimodCat k B C} {K : FinBimodCat k C D}
  {P : FinBimodCat k A C} {Q : FinBimodCat k B D} {X Y : FinBimodCat k A D}

/-- The associators form exactly one isomorphism class: for four presentations of
composites and an associator `a : X ⟶ Y` for them, a 2-morphism `a' : X ⟶ Y` is an
associator for the same presentations if and only if it is isomorphic to `a`. -/
theorem isAssociator_iff_nonempty_iso (cP : Composite M N P) (cX : Composite P K X)
    (cQ : Composite N K Q) (cY : Composite M Q Y) {a a' : X ⟶ Y}
    (h : Composite.IsAssociator cP cX cQ cY a) :
    Composite.IsAssociator cP cX cQ cY a' ↔ Nonempty (a ≅ a') :=
  ⟨fun h' => isAssociator_unique cP cX cQ cY h h', fun ⟨η⟩ => h.of_iso η⟩

/-- Associators compose with the comparison of two presentations of the last composite: if
`cY` and `cY'` present `Y` and `Y'` as composites of `M` and `Q` and `H : Y ⟶ Y'` is induced
by the identities of `M` and `Q`, then an associator `a : X ⟶ Y` for `cP`, `cX`, `cQ`, `cY`
gives the associator `a ≫ H` for `cP`, `cX`, `cQ`, `cY'`. -/
theorem isAssociator_comp_isInduced (cP : Composite M N P) (cX : Composite P K X)
    (cQ : Composite N K Q) (cY : Composite M Q Y) {Y' : FinBimodCat k A D}
    (cY' : Composite M Q Y') {a : X ⟶ Y} {H : Y ⟶ Y'}
    (h : Composite.IsAssociator cP cX cQ cY a) (hH : cY.IsInduced cY' (𝟙 M) (𝟙 Q) H) :
    Composite.IsAssociator cP cX cQ cY' (a ≫ H) :=
  h.comp_isInducedFunctor hH cY'.isBimoduleBalanced

end Invariance

end FinBimodCat

end TensorCat
