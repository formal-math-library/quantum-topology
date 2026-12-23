/-
External products compose bimodule categories between loops of the vector spaces.
-/
import Canon.PrTensor.ExternalProduct
import Canon.PrTensor.HComposite
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Loops.ProductComposite

/-!
# Horizontal composites of loops from external products

Let `e` exhibit a bimodule category `Q` as the external product of bimodule categories `M` and
`N` between loops of the vector spaces, over products presenting composites of the loops. With
the unique centred structures it exhibits `Q` as the horizontal composite of `M` and `N`: each
law is an equality at `k`.

The actions through central functors are matched only up to unfolding, so some declarations set
`backward.isDefEq.respectTransparency` to false.

* `BraidedDualizability.AdjointOne.loopHComposite`: the horizontal composite.
-/

noncomputable section

universe u

namespace BraidedDualizability.AdjointOne

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

open TensorCat (BimoduleCategory)

open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction endofunctorMonoidalCategory sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

/-- An equation of composites, followed by a morphism. -/
theorem comp_eq_assoc {W : Type*} [Category W] {x y z : W} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z}
    (e : f ≫ g = h) {z' : W} (g' : z ⟶ z') : f ≫ g ≫ g' = h ≫ g' := by
  rw [← e, Category.assoc]

/-- An equation of composites of three morphisms, followed by a morphism. -/
theorem comp_comp_eq_assoc {W : Type*} [Category W] {w x y z : W} {f : w ⟶ x} {g : x ⟶ y}
    {g' : y ⟶ z} {h : w ⟶ z} (e : f ≫ g ≫ g' = h) {z' : W} (r : z ⟶ z') :
    f ≫ g ≫ g' ≫ r = h ≫ r := by
  simp [← e]

/-- Squares on the two sides of a middle square, pasted. -/
theorem paste_naturality {W : Type*} [Category W] {P P' P'' Q' Q'' B : W}
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : W} {c : P ⟶ Q'} {i : P ⟶ P'} {l : P' ⟶ P''} {i' : Q' ⟶ Q''}
    {u : P'' ⟶ X₁} {u' : X₁ ⟶ X₂} {l' : Q'' ⟶ X₂} {θ : X₂ ⟶ Y₁} {θ' : Y₁ ⟶ Y₂}
    {φ : P'' ⟶ Z₁} {φ' : Z₁ ⟶ Z₂} {v : Z₂ ⟶ B} {v' : B ⟶ Y₂} {R R' S S' : W} {r : Z₂ ⟶ R}
    {h : R ⟶ R'} {r' : Y₂ ⟶ S} {h' : S ⟶ S'} {d : R' ⟶ S'}
    (hl : i ≫ l ≫ u ≫ u' = c ≫ i' ≫ l') (hm : (u ≫ u') ≫ θ ≫ θ' = (φ ≫ φ') ≫ v ≫ v')
    (hr : (v ≫ v') ≫ r' ≫ h' = r ≫ h ≫ d) :
    c ≫ i' ≫ l' ≫ θ ≫ θ' ≫ r' ≫ h' = (i ≫ l ≫ φ ≫ φ' ≫ r ≫ h) ≫ d := by
  simp only [Category.assoc] at hl hm hr ⊢
  rw [← reassoc_of% hl, reassoc_of% hm, hr]

/-- The two halves of a composite at the unit, pasted. -/
theorem paste_unit {W : Type*} [Category W] {P P' P'' U U' B Y R R' R'' : W}
    {i : P ⟶ P'} (l : P'' ≅ P') {θ : P'' ⟶ B} {θ' : B ⟶ Y} {L : P'' ⟶ U'} {R₀ : U' ⟶ Y}
    {r : Y ⟶ R} {η₀ : P' ⟶ U} {lam : U ⟶ U'} {η' : R ⟶ R'} {hom : R ⟶ R''} {ε' : R' ⟶ R''}
    {c : P ⟶ U} {rho : U' ⟶ R'} (hF : θ ≫ θ' = L ≫ R₀)
    (hL : L = l.hom ≫ η₀ ≫ lam) (hR : R₀ ≫ r ≫ η' = rho) (hh : hom = η' ≫ ε')
    (hi : i ≫ η₀ = c) : i ≫ l.inv ≫ θ ≫ θ' ≫ r ≫ hom = c ≫ lam ≫ rho ≫ ε' := by
  rw [reassoc_of% hF, hL, hh, ← hR, ← hi]
  simp

section Units

variable {C D : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}

set_option backward.isDefEq.respectTransparency false in
/-- The counit of the right restriction of a central functor is that of the functor. -/
theorem η_right : (η C.right).f = leftCounit C := by
  change ((C.functor.map (η (Prod.sectR _ _))) ≫ η C.functor).f = _
  rw [show η (Prod.sectR (𝟙_ (BrTensCat.vect k).carrier) (BrTensCat.vect k).bop.carrier) = 𝟙 _
    from rfl, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The counit of the left restriction of a central functor is that of the functor. -/
theorem η_left : (η C.left).f = leftCounit C := by
  change ((C.functor.map (η (Prod.sectL _ _))) ≫ η C.functor).f = _
  rw [show η (Prod.sectL (BrTensCat.vect k).carrier (𝟙_ (BrTensCat.vect k).bop.carrier)) = 𝟙 _
    from rfl, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The unit of the central functor cancels the counit. -/
theorem rightUnit_comp_leftCounit : rightUnit C ≫ leftCounit C = 𝟙 _ :=
  congrArg Center.Hom.f (Functor.Monoidal.ε_η C.functor)

variable (M : BimodCatB C.toTensCat D.toTensCat)

/-- The unitor of the right action of the vector spaces on a bimodule category, out of the
action of the tensor category. -/
abbrev bimodRightUnit (m : M.carrier) :
    m ⊙ᵣ (D.right.obj (𝟙_ (BrTensCat.vect k).carrier)).1 ⟶ m :=
  letI : MonoidalRightAction (BrTensCat.vect k).carrier M.carrier :=
    CenteredBimod.rightAction (centre M)
  (ρᵣ m : m ⊙ᵣ (𝟙_ (BrTensCat.vect k).carrier) ≅ m).hom

/-- The unitor of the left action of the vector spaces on a bimodule category, out of the action
of the tensor category. -/
abbrev bimodLeftUnit (m : M.carrier) :
    (C.left.obj (𝟙_ (BrTensCat.vect k).carrier)).1 ⊙ₗ m ⟶ m :=
  letI : MonoidalLeftAction (BrTensCat.vect k).carrier M.carrier :=
    CenteredBimod.leftAction (centre M)
  (λₗ m : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ m ≅ m).hom

/-- The inverse of the unitor of the left action. -/
abbrev bimodLeftUnitInv (m : M.carrier) :
    m ⟶ (C.left.obj (𝟙_ (BrTensCat.vect k).carrier)).1 ⊙ₗ m :=
  letI : MonoidalLeftAction (BrTensCat.vect k).carrier M.carrier :=
    CenteredBimod.leftAction (centre M)
  (λₗ m : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ m ≅ m).inv

/-- It is inverse to the unitor. -/
theorem bimodLeftUnit_inv (m : M.carrier) : bimodLeftUnit M m ≫ bimodLeftUnitInv M m = 𝟙 _ :=
  letI : MonoidalLeftAction (BrTensCat.vect k).carrier M.carrier :=
    CenteredBimod.leftAction (centre M)
  (λₗ m : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ m ≅ m).hom_inv_id

set_option backward.isDefEq.respectTransparency false in
/-- Its value. -/
theorem bimodRightUnit_eq (m : M.carrier) :
    bimodRightUnit M m = m ⊴ᵣ (η D.right).f ≫ (ρᵣ m : m ⊙ᵣ 𝟙_ D.carrier ≅ m).hom := by
  change _ ≫ _ = _
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Its value. -/
theorem bimodLeftUnit_eq (m : M.carrier) :
    bimodLeftUnit M m = (η C.left).f ⊵ₗ m ≫ (λₗ m : 𝟙_ C.carrier ⊙ₗ m ≅ m).hom := by
  change _ ≫ _ = _
  simp
  exact Category.assoc _ _ _

end Units

variable {C₁ C₂ CC D₁ D₂ DD : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
  {M : BimodCatB C₁.toTensCat D₁.toTensCat} {N : BimodCatB C₂.toTensCat D₂.toTensCat}
  {Q : BimodCatB CC.toTensCat DD.toTensCat}
  {TA : TensCat.Product C₁.toTensCat C₂.toTensCat CC.toTensCat}
  {TB : TensCat.Product D₁.toTensCat D₂.toTensCat DD.toTensCat}
  (e : BimodCatB.ExternalProduct M N TA TB Q)

/-- The vector spaces act cocontinuously linearly on the first factor. -/
theorem isCocontinuousLinear_fstAction (m : (centre M).carrier) :
    IsCocontinuousLinear k ((MonoidalRightAction.curriedAction (BrTensCat.vect k).carrier
      (centre M).carrier).flip.obj m) :=
  D₁.isCocontinuousLinear_right_forget.comp k (M.rightAction_bilinear.2 m)

/-- The vector spaces act cocontinuously linearly on the second factor. -/
theorem isCocontinuousLinear_sndAction (n : (centre N).carrier) :
    IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction (BrTensCat.vect k).carrier
      (centre N).carrier).flip.obj n) :=
  (PrTensorLemmas.isCocontinuousLinear_left_forget C₂).comp k (N.leftAction_bilinear.2 n)

/-- The balanced functor of an external product. -/
abbrev externalBalanced :
    TensorCat.BalancedFunctor k (BrTensCat.vect k).carrier (centre M).carrier (centre N).carrier
      (centre Q).carrier :=
  vectBalanced (M := (centre M).carrier) (N := (centre N).carrier) (L := (centre Q).carrier)
    (F := e.functor) isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
    e.isDeligneKellyProduct.isCocontinuousBilinear

section Laws

/-- Passing a value of the central functors across the first factor by the centring. -/
abbrev centringPass (a : (BrTensCat.vect k).carrier) (c₁ : C₁.carrier) (m : M.carrier) :
    (c₁ ⊙ᵣ a) ⊙ₗ m ⟶ (c₁ ⊙ₗ m) ⊙ᵣ (D₁.right.obj a).1 :=
  (αₗ c₁ (C₁.right.obj a).1 m).hom ≫
    c₁ ⊴ₗ (centring M (𝟙_ (BrTensCat.vect k).carrier, a) m).hom ≫
      (BimoduleCategory.middleAssocIso c₁ m (D₁.right.obj a).1).inv

set_option backward.isDefEq.respectTransparency false in
/-- It is natural in the value. -/
theorem centringPass_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a')
    (c₁ : C₁.carrier) (m : M.carrier) :
    (c₁ ⊴ᵣ t) ⊵ₗ m ≫ centringPass a' c₁ m =
      centringPass a c₁ m ≫ (c₁ ⊙ₗ m) ⊴ᵣ (D₁.right.map t).f := by
  change (c₁ ◁ (C₁.right.map t).f) ⊵ₗ m ≫ _ = _
  simp only [centringPass, Category.assoc]
  rw [MonoidalLeftAction.whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← middle_inv_right, ← MonoidalLeftAction.actionHomRight_comp_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc]
  exact congrArg (fun f => _ ≫ c₁ ⊴ₗ f ≫ _) (centring_naturality_left M
    (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier)) t) m)

set_option backward.isDefEq.respectTransparency false in
/-- At the unit it is that of the unit objects. -/
theorem centringPass_unit (c₁ : C₁.carrier) (m : M.carrier) :
    centringPass (𝟙_ _) c₁ m ≫ bimodRightUnit M (c₁ ⊙ₗ m) = rightUnit' c₁ ⊵ₗ m := by
  rw [bimodRightUnit_eq, loopRight_unitor, η_right, η_right]
  simp only [centringPass, Category.assoc]
  change (αₗ c₁ (C₁.functor.obj (𝟙_ (Pairs k))).1 m).hom ≫
      c₁ ⊴ₗ (centring M (𝟙_ (Pairs k)) m).hom ≫
        (BimoduleCategory.middleAssocIso c₁ m (D₁.functor.obj (𝟙_ (Pairs k))).1).inv ≫
          (c₁ ⊙ₗ m) ⊴ᵣ leftCounit D₁ ≫ (ρᵣ (c₁ ⊙ₗ m)).hom =
    (c₁ ◁ leftCounit C₁ ≫ (ρ_ c₁).hom) ⊵ₗ m
  rw [centring_unit, reassoc_of% (middle_inv_right M c₁ m (leftCounit D₁)).symm,
    ← MonoidalLeftAction.actionHomRight_comp_assoc]
  simp only [Category.assoc]
  rw [← MonoidalRightAction.actionHomRight_comp, rightUnit_comp_leftCounit,
    MonoidalRightAction.actionHomRight_id, Category.comp_id, ← BimoduleCategory.triangle_right,
    Iso.inv_hom_id_assoc, ← MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, MonoidalLeftAction.actionHomRight_comp]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The left action at the unit, past the associator. -/
theorem bimodLeftUnit_assoc (c₂ : C₂.carrier) (n : N.carrier) :
    (αₗ (C₂.left.obj (𝟙_ _)).1 c₂ n).hom ≫ bimodLeftUnit N (c₂ ⊙ₗ n) = leftUnit' c₂ ⊵ₗ n := by
  rw [bimodLeftUnit_eq, loopLeft_unitor, η_left]
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The unit on the left, with a point, past the associator. -/
theorem bimodLeftUnit_point {a : (BrTensCat.vect k).carrier}
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) (c₂ : C₂.carrier) (n : N.carrier) :
    ((λₗ c₂).inv ≫ t ⊵ₗ c₂) ⊵ₗ n =
      bimodLeftUnitInv N (c₂ ⊙ₗ n) ≫
        (C₂.left.map t).f ⊵ₗ (c₂ ⊙ₗ n) ≫ (αₗ (C₂.left.obj a).1 c₂ n).inv := by
  rw [MonoidalLeftAction.comp_actionHomLeft]
  have h : ((C₂.left.map t).f ▷ c₂) ⊵ₗ n =
      (αₗ _ c₂ n).hom ≫ (C₂.left.map t).f ⊵ₗ (c₂ ⊙ₗ n) ≫ (αₗ _ c₂ n).inv :=
    MonoidalLeftAction.whiskerRight_actionHomLeft _ _ _
  have h' : (λₗ c₂ : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ c₂ ≅ c₂).inv ⊵ₗ n ≫
      (αₗ (C₂.left.obj (𝟙_ _)).1 c₂ n).hom = bimodLeftUnitInv N (c₂ ⊙ₗ n) := by
    rw [← Category.comp_id (_ ≫ _)]
    erw [← bimodLeftUnit_inv N (c₂ ⊙ₗ n)]
    rw [Category.assoc]
    erw [reassoc_of% (bimodLeftUnit_assoc c₂ n)]
    rw [← Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft]
    refine (congrArg (fun f => f ⊵ₗ n ≫ bimodLeftUnitInv N (c₂ ⊙ₗ n))
      ((λₗ c₂ : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ c₂ ≅ c₂).inv_hom_id)).trans ?_
    rw [MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  exact (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h'))

set_option backward.isDefEq.respectTransparency false in
/-- Moving a vector space between the factors of the acting object on the left. -/
theorem external_leftIso_balancing (c₁ : C₁.carrier) (a : (BrTensCat.vect k).carrier)
    (c₂ : C₂.carrier) (m : M.carrier) (n : N.carrier) :
    (e.leftIso (c₁ ⊙ᵣ a) c₂ m n).hom ≫
        ((loopBalanced TA).balancing c₁ a c₂).hom ⊵ₗ (e.functor.obj m).obj n =
      (e.functor.map (centringPass a c₁ m)).app (c₂ ⊙ₗ n) ≫
        ((externalBalanced e).balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
          (e.functor.obj (c₁ ⊙ₗ m)).map (αₗ (C₂.left.obj a).1 c₂ n).inv ≫
            (e.leftIso c₁ (a ⊙ₗ c₂) m n).hom := by
  have hG := isCocontinuousLinear_iff.1
    (((isCocontinuousLinear_loopRight c₁).comp k (M.leftAction_bilinear.2 m)).comp k
      (e.isDeligneKellyProduct.isCocontinuousBilinear.2 (c₂ ⊙ₗ n)))
  refine Canon.CocontinuousModule.hom_ext_of_points hG (V := a) fun
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) => ?_
  change (e.functor.map ((c₁ ⊴ᵣ t) ⊵ₗ m)).app (c₂ ⊙ₗ n) ≫ _ =
    (e.functor.map ((c₁ ⊴ᵣ t) ⊵ₗ m)).app (c₂ ⊙ₗ n) ≫ _
  let X := (e.functor.obj m).obj n
  have n₁ := e.leftIso_naturality (c₁ ⊴ᵣ t) (𝟙 c₂) (𝟙 m) (𝟙 n)
  have n₂ := e.leftIso_naturality (rightUnit' c₁) ((λₗ c₂).inv ≫ (t ⊵ₗ c₂)) (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id, MonoidalLeftAction.id_actionHomLeft, Category.id_comp] at n₁ n₂
  let g : (C₂.left.obj a).1 ⊙ₗ (c₂ ⊙ₗ n) ⟶ (a ⊙ₗ c₂) ⊙ₗ n := (αₗ (C₂.left.obj a).1 c₂ n).inv
  have hP := vectBalanced_point (M := (centre M).carrier) (N := (centre N).carrier)
    isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
    e.isDeligneKellyProduct.isCocontinuousBilinear (centringPass_naturality t c₁ m) g
  rw [reassoc_of% n₁, ← MonoidalLeftAction.comp_actionHomLeft, loopBalanced_naturality,
    loopBalanced_unit, ← TA.functor.map_comp]
  refine Eq.trans ?_ (((congrArg (· ≫ (e.leftIso c₁ (a ⊙ₗ c₂) m n).hom) hP).symm).trans ?_)
  · refine Eq.trans ?_ ((congrArg₂ (fun f (h : (e.functor.obj (c₁ ⊙ₗ m)).obj (c₂ ⊙ₗ n) ⟶
          (e.functor.obj (c₁ ⊙ₗ m)).obj ((a ⊙ₗ c₂) ⊙ₗ n)) =>
        (e.functor.map f).app (c₂ ⊙ₗ n) ≫ h ≫ (e.leftIso c₁ (a ⊙ₗ c₂) m n).hom)
      (centringPass_unit c₁ m).symm (congrArg (e.functor.obj (c₁ ⊙ₗ m)).map
        (bimodLeftUnit_point t c₂ n))).trans (Category.assoc _ _ _).symm)
    exact (congrArg (fun f => _ ≫ TA.functor.map f ⊵ₗ X)
      (Prod.hom_ext (Category.comp_id (rightUnit' c₁))
        (show ((λₗ c₂).inv ≫ t ⊵ₗ c₂) = _ from rfl))).trans n₂.symm
  · simp only [Category.assoc]
    rfl

/-- The right action at the unit, past the middle associator. -/
theorem middle_inv_bimodRightUnit (c₁ : C₁.carrier) (m : M.carrier) :
    (BimoduleCategory.middleAssocIso c₁ m (D₁.right.obj (𝟙_ _)).1).inv ≫
        bimodRightUnit M (c₁ ⊙ₗ m) = c₁ ⊴ₗ bimodRightUnit M m := by
  rw [bimodRightUnit_eq, bimodRightUnit_eq, η_right]
  change (BimoduleCategory.middleAssocIso c₁ m (D₁.functor.obj (𝟙_ (Pairs k))).1).inv ≫
      (c₁ ⊙ₗ m) ⊴ᵣ leftCounit D₁ ≫ (ρᵣ (c₁ ⊙ₗ m)).hom =
    c₁ ⊴ₗ (m ⊴ᵣ leftCounit D₁ ≫ (ρᵣ m).hom)
  rw [reassoc_of% (middle_inv_right M c₁ m (leftCounit D₁)).symm, ← BimoduleCategory.triangle_right,
    Iso.inv_hom_id_assoc, MonoidalLeftAction.actionHomRight_comp]

/-- Passing a value of the central functor of `C₂` across an object acting on the second
factor. -/
abbrev crossPass (a : (BrTensCat.vect k).carrier) (c₂ : C₂.carrier) (n : N.carrier) :
    (C₂.left.obj a).1 ⊙ₗ (c₂ ⊙ₗ n) ⟶ c₂ ⊙ₗ ((C₂.left.obj a).1 ⊙ₗ n) :=
  (αₗ (C₂.left.obj a).1 c₂ n).inv ≫ ((C₂.left.obj a).2.β c₂).hom ⊵ₗ n ≫
    (αₗ c₂ (C₂.left.obj a).1 n).hom

/-- It is natural in the value. -/
theorem crossPass_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a') (c₂ : C₂.carrier)
    (n : N.carrier) :
    (C₂.left.map t).f ⊵ₗ (c₂ ⊙ₗ n) ≫ crossPass a' c₂ n =
      crossPass a c₂ n ≫ c₂ ⊴ₗ ((C₂.left.map t).f ⊵ₗ n) := by
  have h₁ : (C₂.left.map t).f ⊵ₗ (c₂ ⊙ₗ n) ≫ (αₗ (C₂.left.obj a').1 c₂ n).inv =
      (αₗ (C₂.left.obj a).1 c₂ n).inv ≫ ((C₂.left.map t).f ▷ c₂) ⊵ₗ n := by
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
    exact (Iso.inv_hom_id_assoc _ _).symm
  have h₂ : (c₂ ◁ (C₂.left.map t).f) ⊵ₗ n ≫ (αₗ c₂ (C₂.left.obj a').1 n).hom =
      (αₗ c₂ (C₂.left.obj a).1 n).hom ≫ c₂ ⊴ₗ ((C₂.left.map t).f ⊵ₗ n) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [crossPass]
  rw [← Category.assoc, h₁, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    (C₂.left.map t).comm, MonoidalLeftAction.comp_actionHomLeft_assoc, h₂, Category.assoc,
    Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- At the unit it is that of the unit object. -/
theorem crossPass_unit (c₂ : C₂.carrier) (n : N.carrier) :
    crossPass (𝟙_ _) c₂ n ≫ c₂ ⊴ₗ bimodLeftUnit N n = bimodLeftUnit N (c₂ ⊙ₗ n) := by
  refine (cancel_epi (αₗ (C₂.left.obj (𝟙_ _)).1 c₂ n).hom).1 ?_
  refine Eq.trans ?_ (bimodLeftUnit_assoc c₂ n).symm
  simp only [crossPass, Category.assoc, Iso.hom_inv_id_assoc]
  rw [bimodLeftUnit_eq, loopLeft_unitor]
  have h₂ : (c₂ ◁ (η C₂.left).f) ⊵ₗ n ≫ (αₗ c₂ (𝟙_ C₂.carrier) n).hom =
      (αₗ c₂ (C₂.left.obj (𝟙_ _)).1 n).hom ≫ c₂ ⊴ₗ ((η C₂.left).f ⊵ₗ n) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))
  rw [MonoidalLeftAction.actionHomRight_comp, ← Category.assoc (αₗ c₂ _ n).hom, ← h₂,
    Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
  refine (congrArg (fun f => f ⊵ₗ n ≫ _) ((η C₂.left).comm c₂).symm).trans ?_
  change ((η C₂.left).f ▷ c₂ ≫ (λ_ c₂).hom ≫ (ρ_ c₂).inv) ⊵ₗ n ≫ _ = _
  simp
  have h₃ : (ρ_ c₂).inv ⊵ₗ n ≫ (αₗ c₂ (𝟙_ C₂.carrier) n).hom ≫ c₂ ⊴ₗ (λₗ n).hom =
      𝟙 (c₂ ⊙ₗ n) := by
    have h₄ : (ρ_ c₂).hom ⊵ₗ n =
        (αₗ c₂ (𝟙_ C₂.carrier) n).hom ≫ c₂ ⊴ₗ (λₗ n).hom := by simp
    rw [← h₄, ← MonoidalLeftAction.comp_actionHomLeft, Iso.inv_hom_id,
      MonoidalLeftAction.id_actionHomLeft]
  rw [h₃, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Moving a vector space between the factors commutes with the left actions. -/
theorem external_balancing_leftIso (c₁ : C₁.carrier) (c₂ : C₂.carrier) (m : M.carrier)
    (a : (BrTensCat.vect k).carrier) (n : N.carrier) :
    (e.leftIso c₁ c₂ (m ⊙ᵣ (D₁.right.obj a).1) n).hom ≫
        ((TA.functor.obj (c₁, c₂)) ⊴ₗ ((externalBalanced e).balancing m a n).hom) =
      (e.functor.map (BimoduleCategory.middleAssocIso c₁ m (D₁.right.obj a).1).inv).app
          (c₂ ⊙ₗ n) ≫
        ((externalBalanced e).balancing (c₁ ⊙ₗ m) a (c₂ ⊙ₗ n)).hom ≫
          (e.functor.obj (c₁ ⊙ₗ m)).map (crossPass a c₂ n) ≫
            (e.leftIso c₁ c₂ m ((C₂.left.obj a).1 ⊙ₗ n)).hom := by
  have hG := isCocontinuousLinear_iff.1
    (((isCocontinuousLinear_fstAction m).comp k (M.leftAction_bilinear.1 c₁)).comp k
      (e.isDeligneKellyProduct.isCocontinuousBilinear.2 (c₂ ⊙ₗ n)))
  refine Canon.CocontinuousModule.hom_ext_of_points hG (V := a) fun
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) => ?_
  change (e.functor.map (c₁ ⊴ₗ (m ⊴ᵣ (D₁.right.map t).f))).app (c₂ ⊙ₗ n) ≫ _ =
    (e.functor.map (c₁ ⊴ₗ (m ⊴ᵣ (D₁.right.map t).f))).app (c₂ ⊙ₗ n) ≫ _
  have idT : TA.functor.map (𝟙 c₁ ×ₘ 𝟙 c₂) = 𝟙 (TA.functor.obj (c₁, c₂)) :=
    TA.functor.map_id (c₁, c₂)
  let g₂ : n ⟶ (C₂.left.obj a).1 ⊙ₗ n := bimodLeftUnitInv N n ≫ (C₂.left.map t).f ⊵ₗ n
  have n₁ := e.leftIso_naturality (𝟙 c₁) (𝟙 c₂) (m ⊴ᵣ (D₁.right.map t).f) (𝟙 n)
  have n₂ := e.leftIso_naturality (𝟙 c₁) (𝟙 c₂) (bimodRightUnit M m) g₂
  simp only [idT, MonoidalLeftAction.actionHom_def, MonoidalLeftAction.id_actionHomLeft,
    MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp] at n₁ n₂
  let g : (C₂.left.obj a).1 ⊙ₗ (c₂ ⊙ₗ n) ⟶ c₂ ⊙ₗ ((C₂.left.obj a).1 ⊙ₗ n) := crossPass a c₂ n
  have hP := vectBalanced_point (M := (centre M).carrier) (N := (centre N).carrier)
    isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
    e.isDeligneKellyProduct.isCocontinuousBilinear
    (middle_inv_right M c₁ m (D₁.right.map t).f) g
  have hb : (e.functor.map (m ⊴ᵣ (D₁.right.map t).f)).app n ≫
      ((externalBalanced e).balancing m a n).hom =
        (e.functor.map (bimodRightUnit M m)).app n ≫ (e.functor.obj m).map g₂ := by
    refine (vectBalanced_naturality (M := (centre M).carrier) (N := (centre N).carrier)
      isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
      e.isDeligneKellyProduct.isCocontinuousBilinear t m n).trans ?_
    erw [vectBalanced_unit]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((e.functor.obj m).map_comp _ _).symm)
  rw [comp_eq_assoc n₁, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp]
  refine Eq.trans ?_ (((congrArg (· ≫ (e.leftIso c₁ c₂ m ((C₂.left.obj a).1 ⊙ₗ n)).hom)
    hP).symm).trans ?_)
  · have hg : c₂ ⊴ₗ g₂ = bimodLeftUnitInv N (c₂ ⊙ₗ n) ≫ (C₂.left.map t).f ⊵ₗ (c₂ ⊙ₗ n) ≫ g := by
      rw [crossPass_naturality, ← Category.assoc, MonoidalLeftAction.actionHomRight_comp]
      refine congrArg (· ≫ _) ?_
      rw [← Category.comp_id (_ ≫ crossPass _ _ _)]
      have h : c₂ ⊴ₗ bimodLeftUnit N n ≫ c₂ ⊴ₗ bimodLeftUnitInv N n = 𝟙 _ := by
        rw [← MonoidalLeftAction.actionHomRight_comp, bimodLeftUnit_inv]
        exact MonoidalLeftAction.actionHomRight_id _ _
      rw [← h, Category.assoc, comp_eq_assoc (crossPass_unit c₂ n) _]
      let : MonoidalLeftAction (BrTensCat.vect k).carrier N.carrier :=
        CenteredBimod.leftAction (centre N)
      exact (Iso.inv_hom_id_assoc (λₗ (c₂ ⊙ₗ n)) _).symm
    refine Eq.trans ?_ ((congrArg₂ (fun f (h : (e.functor.obj (c₁ ⊙ₗ m)).obj (c₂ ⊙ₗ n) ⟶
          (e.functor.obj (c₁ ⊙ₗ m)).obj (c₂ ⊙ₗ ((C₂.left.obj a).1 ⊙ₗ n))) =>
        (e.functor.map f).app (c₂ ⊙ₗ n) ≫ h ≫
          (e.leftIso c₁ c₂ m ((C₂.left.obj a).1 ⊙ₗ n)).hom)
      (middle_inv_bimodRightUnit c₁ m).symm
      (congrArg (e.functor.obj (c₁ ⊙ₗ m)).map hg)).trans (Category.assoc _ _ _).symm)
    exact (congrArg (fun f => _ ≫ TA.functor.obj (c₁, c₂) ⊴ₗ f) hb).trans n₂.symm
  · simp only [Category.assoc]
    rfl

/-- Passing a value of the central functor of `D₁` across an object acting on the first
factor. -/
abbrev rightPass (a : (BrTensCat.vect k).carrier) (m : M.carrier) (d₁ : D₁.carrier) :
    (m ⊙ᵣ (D₁.right.obj a).1) ⊙ᵣ d₁ ⟶ (m ⊙ᵣ d₁) ⊙ᵣ (D₁.right.obj a).1 :=
  (αᵣ m (D₁.right.obj a).1 d₁).inv ≫ m ⊴ᵣ ((D₁.right.obj a).2.β d₁).hom ≫
    (αᵣ m d₁ (D₁.right.obj a).1).hom

/-- The associator is natural in the value. -/
theorem assoc_naturality_value {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a') (m : M.carrier)
    (d₁ : D₁.carrier) :
    m ⊴ᵣ (d₁ ◁ (D₁.right.map t).f) ≫ (αᵣ m d₁ (D₁.right.obj a').1).hom =
      (αᵣ m d₁ (D₁.right.obj a).1).hom ≫ (m ⊙ᵣ d₁) ⊴ᵣ (D₁.right.map t).f := by
  rw [MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- It is natural in the value. -/
theorem rightPass_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a') (m : M.carrier)
    (d₁ : D₁.carrier) :
    (m ⊴ᵣ (D₁.right.map t).f) ⊵ᵣ d₁ ≫ rightPass a' m d₁ =
      rightPass a m d₁ ≫ (m ⊙ᵣ d₁) ⊴ᵣ (D₁.right.map t).f := by
  have h₁ : (m ⊴ᵣ (D₁.right.map t).f) ⊵ᵣ d₁ ≫ (αᵣ m (D₁.right.obj a').1 d₁).inv =
      (αᵣ m (D₁.right.obj a).1 d₁).inv ≫ m ⊴ᵣ ((D₁.right.map t).f ▷ d₁) := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight]
    exact (Iso.inv_hom_id_assoc _ _).symm
  simp only [rightPass, Category.assoc]
  rw [← assoc_naturality_value, ← Category.assoc, h₁, Category.assoc,
    ← MonoidalRightAction.actionHomRight_comp_assoc, (D₁.right.map t).comm,
    MonoidalRightAction.actionHomRight_comp_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The right action at the unit, past the associator. -/
theorem assoc_bimodRightUnit (m : M.carrier) (d₁ : D₁.carrier) :
    (αᵣ m d₁ (D₁.right.obj (𝟙_ _)).1).hom ≫ bimodRightUnit M (m ⊙ᵣ d₁) =
      m ⊴ᵣ rightUnit' d₁ := by
  rw [bimodRightUnit_eq, loopRight_unitor, η_right, MonoidalRightAction.actionHomRight_comp]
  simp
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- At the unit it is that of the unit object. -/
theorem rightPass_unit (m : M.carrier) (d₁ : D₁.carrier) :
    rightPass (𝟙_ _) m d₁ ≫ bimodRightUnit M (m ⊙ᵣ d₁) = bimodRightUnit M m ⊵ᵣ d₁ := by
  simp only [rightPass, Category.assoc]
  rw [assoc_bimodRightUnit, ← MonoidalRightAction.actionHomRight_comp, Iso.inv_comp_eq,
    bimodRightUnit_eq, loopRight_unitor]
  refine (congrArg (m ⊴ᵣ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((η D₁.right).comm d₁).symm))).trans ?_
  change m ⊴ᵣ (((η D₁.right).f ▷ d₁ ≫ (λ_ d₁).hom ≫ (ρ_ d₁).inv) ≫ (ρ_ d₁).hom) = _
  simp
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))

/-- Passing a value of the central functors across the second factor by the centring. -/
abbrev leftPass (a : (BrTensCat.vect k).carrier) (n : N.carrier) (d₂ : D₂.carrier) :
    (C₂.left.obj a).1 ⊙ₗ (n ⊙ᵣ d₂) ⟶ n ⊙ᵣ (a ⊙ₗ d₂) :=
  (BimoduleCategory.middleAssocIso (C₂.left.obj a).1 n d₂).inv ≫
    (centring N (a, 𝟙_ (BrTensCat.vect k).bop.carrier) n).hom ⊵ᵣ d₂ ≫
      (αᵣ n (D₂.left.obj a).1 d₂).inv

set_option backward.isDefEq.respectTransparency false in
/-- It is natural in the value. -/
theorem leftPass_naturality {a a' : (BrTensCat.vect k).carrier} (t : a ⟶ a') (n : N.carrier)
    (d₂ : D₂.carrier) :
    (C₂.left.map t).f ⊵ₗ (n ⊙ᵣ d₂) ≫ leftPass a' n d₂ =
      leftPass a n d₂ ≫ n ⊴ᵣ (t ⊵ₗ d₂) := by
  change _ = _ ≫ n ⊴ᵣ ((D₂.left.map t).f ▷ d₂)
  simp only [leftPass, Category.assoc]
  rw [comp_eq_assoc (middle_inv_left N (C₂.left.map t).f n d₂) _, Category.assoc,
    ← MonoidalRightAction.comp_actionHomLeft_assoc]
  refine (congrArg (fun f => _ ≫ f ⊵ᵣ d₂ ≫ _) (centring_naturality_left N
    (Prod.mkHom t (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier))) n)).trans ?_
  rw [MonoidalRightAction.comp_actionHomLeft_assoc]
  refine congrArg (fun f => _ ≫ _ ≫ f) ?_
  rw [MonoidalRightAction.actionHomRight_whiskerRight]
  exact (Iso.inv_hom_id_assoc _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The left action at the unit, past the middle associator. -/
theorem middle_inv_bimodLeftUnit (n : N.carrier) (d₂ : D₂.carrier) :
    (BimoduleCategory.middleAssocIso (C₂.left.obj (𝟙_ _)).1 n d₂).inv ≫
        bimodLeftUnit N n ⊵ᵣ d₂ = bimodLeftUnit N (n ⊙ᵣ d₂) := by
  rw [bimodLeftUnit_eq, bimodLeftUnit_eq, MonoidalRightAction.comp_actionHomLeft,
    ← Category.assoc]
  refine (congrArg (· ≫ _) (middle_inv_left N (η C₂.left).f n d₂).symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  rw [Iso.inv_comp_eq]
  exact (BimoduleCategory.triangle_left n d₂).symm

set_option backward.isDefEq.respectTransparency false in
/-- At the unit it is that of the unit object. -/
theorem leftPass_unit (n : N.carrier) (d₂ : D₂.carrier) :
    leftPass (𝟙_ _) n d₂ ≫ n ⊴ᵣ leftUnit' d₂ = bimodLeftUnit N (n ⊙ᵣ d₂) := by
  rw [← middle_inv_bimodLeftUnit]
  simp only [leftPass, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have h₁ : (αᵣ n (D₂.left.obj (𝟙_ _)).1 d₂).inv ≫ n ⊴ᵣ leftUnit' d₂ =
      (n ⊴ᵣ (η D₂.left).f ≫ (ρᵣ n).hom) ⊵ᵣ d₂ := by
    rw [loopLeft_unitor, MonoidalRightAction.actionHomRight_comp, Iso.inv_comp_eq]
    simp
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))
  rw [h₁, ← MonoidalRightAction.comp_actionHomLeft, bimodLeftUnit_eq]
  refine congrArg (· ⊵ᵣ d₂) ?_
  rw [η_left, η_left]
  refine (congrArg (· ≫ _) (centring_unit N n)).trans ?_
  simp only [Category.assoc]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, rightUnit_comp_leftCounit,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The unit on the left, with a point, past the middle associator. -/
theorem bimodLeftUnitInv_middle (n : N.carrier) (d₂ : D₂.carrier) :
    bimodLeftUnitInv N (n ⊙ᵣ d₂) ≫
        (BimoduleCategory.middleAssocIso (C₂.left.obj (𝟙_ _)).1 n d₂).inv =
      bimodLeftUnitInv N n ⊵ᵣ d₂ := by
  let : MonoidalLeftAction (BrTensCat.vect k).carrier N.carrier :=
    CenteredBimod.leftAction (centre N)
  refine (cancel_mono (bimodLeftUnit N n ⊵ᵣ d₂)).1 ?_
  rw [Category.assoc, middle_inv_bimodLeftUnit, ← MonoidalRightAction.comp_actionHomLeft]
  refine (Iso.inv_hom_id (λₗ (n ⊙ᵣ d₂))).trans ?_
  exact (MonoidalRightAction.id_actionHomLeft _ _).symm.trans
    (congrArg (· ⊵ᵣ d₂) (Iso.inv_hom_id (λₗ n)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Moving a vector space between the factors of the acting object on the right. -/
theorem external_rightIso_balancing (m : M.carrier) (n : N.carrier) (d₁ : D₁.carrier)
    (a : (BrTensCat.vect k).carrier) (d₂ : D₂.carrier) :
    (e.rightIso m n (d₁ ⊙ᵣ a) d₂).hom ≫
        (e.functor.obj m).obj n ⊴ᵣ ((loopBalanced TB).balancing d₁ a d₂).hom =
      (e.functor.map (αᵣ m d₁ (D₁.right.obj a).1).hom).app (n ⊙ᵣ d₂) ≫
        ((externalBalanced e).balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
          (e.functor.obj (m ⊙ᵣ d₁)).map (leftPass a n d₂) ≫
            (e.rightIso m n d₁ (a ⊙ₗ d₂)).hom := by
  have hG := isCocontinuousLinear_iff.1
    (((isCocontinuousLinear_loopRight d₁).comp k (M.rightAction_bilinear.2 m)).comp k
      (e.isDeligneKellyProduct.isCocontinuousBilinear.2 (n ⊙ᵣ d₂)))
  refine Canon.CocontinuousModule.hom_ext_of_points hG (V := a) fun
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) => ?_
  change (e.functor.map (m ⊴ᵣ (d₁ ⊴ᵣ t))).app (n ⊙ᵣ d₂) ≫ _ =
    (e.functor.map (m ⊴ᵣ (d₁ ⊴ᵣ t))).app (n ⊙ᵣ d₂) ≫ _
  let X := (e.functor.obj m).obj n
  have n₁ := e.rightIso_naturality (𝟙 m) (𝟙 n) (d₁ ⊴ᵣ t) (𝟙 d₂)
  have n₂ := e.rightIso_naturality (𝟙 m) (𝟙 n) (rightUnit' d₁) ((λₗ d₂).inv ≫ (t ⊵ₗ d₂))
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.comp_id, MonoidalRightAction.actionHomRight_id, Category.id_comp] at n₁ n₂
  let g : (C₂.left.obj a).1 ⊙ₗ (n ⊙ᵣ d₂) ⟶ n ⊙ᵣ (a ⊙ₗ d₂) := leftPass a n d₂
  have hP := vectBalanced_point (M := (centre M).carrier) (N := (centre N).carrier)
    isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
    e.isDeligneKellyProduct.isCocontinuousBilinear (assoc_naturality_value t m d₁) g
  rw [comp_eq_assoc n₁, Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
    loopBalanced_naturality, loopBalanced_unit, ← TB.functor.map_comp]
  refine Eq.trans ?_ (((congrArg (· ≫ (e.rightIso m n d₁ (a ⊙ₗ d₂)).hom) hP).symm).trans ?_)
  · have hg : n ⊴ᵣ ((λₗ d₂).inv ≫ t ⊵ₗ d₂) =
        bimodLeftUnitInv N (n ⊙ᵣ d₂) ≫ (C₂.left.map t).f ⊵ₗ (n ⊙ᵣ d₂) ≫ g := by
      rw [leftPass_naturality, ← Category.assoc, MonoidalRightAction.actionHomRight_comp]
      refine congrArg (· ≫ _) ?_
      rw [← Category.comp_id (_ ≫ leftPass _ _ _)]
      have h : n ⊴ᵣ leftUnit' d₂ ≫
          n ⊴ᵣ (λₗ d₂ : (𝟙_ (BrTensCat.vect k).carrier) ⊙ₗ d₂ ≅ d₂).inv = 𝟙 _ := by
        rw [← MonoidalRightAction.actionHomRight_comp, Iso.hom_inv_id]
        exact MonoidalRightAction.actionHomRight_id _ _
      erw [← h]
      rw [Category.assoc]
      erw [comp_eq_assoc (leftPass_unit n d₂) _]
      let : MonoidalLeftAction (BrTensCat.vect k).carrier N.carrier :=
        CenteredBimod.leftAction (centre N)
      exact (Iso.inv_hom_id_assoc (λₗ (n ⊙ᵣ d₂)) _).symm
    refine Eq.trans ?_ ((congrArg₂ (fun f (h : (e.functor.obj (m ⊙ᵣ d₁)).obj (n ⊙ᵣ d₂) ⟶
          (e.functor.obj (m ⊙ᵣ d₁)).obj (n ⊙ᵣ (a ⊙ₗ d₂))) =>
        (e.functor.map f).app (n ⊙ᵣ d₂) ≫ h ≫ (e.rightIso m n d₁ (a ⊙ₗ d₂)).hom)
      (assoc_bimodRightUnit m d₁).symm
      (congrArg (e.functor.obj (m ⊙ᵣ d₁)).map hg)).trans (Category.assoc _ _ _).symm)
    exact (congrArg (fun f => _ ≫ X ⊴ᵣ TB.functor.map f)
      (Prod.hom_ext (Category.comp_id (rightUnit' d₁))
        (show ((λₗ d₂).inv ≫ t ⊵ₗ d₂) = _ from rfl))).trans n₂.symm
  · simp only [Category.assoc]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Moving a vector space between the factors commutes with the right actions. -/
theorem external_balancing_rightIso (m : M.carrier) (a : (BrTensCat.vect k).carrier)
    (n : N.carrier) (d₁ : D₁.carrier) (d₂ : D₂.carrier) :
    (e.rightIso (m ⊙ᵣ (D₁.right.obj a).1) n d₁ d₂).hom ≫
        ((externalBalanced e).balancing m a n).hom ⊵ᵣ TB.functor.obj (d₁, d₂) =
      (e.functor.map (rightPass a m d₁)).app (n ⊙ᵣ d₂) ≫
        ((externalBalanced e).balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
          (e.functor.obj (m ⊙ᵣ d₁)).map
              (BimoduleCategory.middleAssocIso (C₂.left.obj a).1 n d₂).inv ≫
            (e.rightIso m ((C₂.left.obj a).1 ⊙ₗ n) d₁ d₂).hom := by
  have hG := isCocontinuousLinear_iff.1
    (((isCocontinuousLinear_fstAction m).comp k (M.rightAction_bilinear.1 d₁)).comp k
      (e.isDeligneKellyProduct.isCocontinuousBilinear.2 (n ⊙ᵣ d₂)))
  refine Canon.CocontinuousModule.hom_ext_of_points hG (V := a) fun
    (t : 𝟙_ (BrTensCat.vect k).carrier ⟶ a) => ?_
  change (e.functor.map ((m ⊴ᵣ (D₁.right.map t).f) ⊵ᵣ d₁)).app (n ⊙ᵣ d₂) ≫ _ =
    (e.functor.map ((m ⊴ᵣ (D₁.right.map t).f) ⊵ᵣ d₁)).app (n ⊙ᵣ d₂) ≫ _
  have idT : TB.functor.map (𝟙 d₁ ×ₘ 𝟙 d₂) = 𝟙 (TB.functor.obj (d₁, d₂)) :=
    TB.functor.map_id (d₁, d₂)
  let g₂ : n ⟶ (C₂.left.obj a).1 ⊙ₗ n := bimodLeftUnitInv N n ≫ (C₂.left.map t).f ⊵ₗ n
  have n₁ := e.rightIso_naturality (m ⊴ᵣ (D₁.right.map t).f) (𝟙 n) (𝟙 d₁) (𝟙 d₂)
  have n₂ := e.rightIso_naturality (bimodRightUnit M m) g₂ (𝟙 d₁) (𝟙 d₂)
  simp only [idT, MonoidalRightAction.actionHom_def, MonoidalRightAction.id_actionHomLeft,
    MonoidalRightAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Category.id_comp] at n₁ n₂
  let g : (C₂.left.obj a).1 ⊙ₗ (n ⊙ᵣ d₂) ⟶ ((C₂.left.obj a).1 ⊙ₗ n) ⊙ᵣ d₂ :=
    (BimoduleCategory.middleAssocIso (C₂.left.obj a).1 n d₂).inv
  have hP := vectBalanced_point (M := (centre M).carrier) (N := (centre N).carrier)
    isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
    e.isDeligneKellyProduct.isCocontinuousBilinear (rightPass_naturality t m d₁) g
  have hb : (e.functor.map (m ⊴ᵣ (D₁.right.map t).f)).app n ≫
      ((externalBalanced e).balancing m a n).hom =
        (e.functor.map (bimodRightUnit M m)).app n ≫ (e.functor.obj m).map g₂ := by
    refine (vectBalanced_naturality (M := (centre M).carrier) (N := (centre N).carrier)
      isCocontinuousLinear_fstAction isCocontinuousLinear_sndAction
      e.isDeligneKellyProduct.isCocontinuousBilinear t m n).trans ?_
    erw [vectBalanced_unit]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((e.functor.obj m).map_comp _ _).symm)
  rw [comp_eq_assoc n₁, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft]
  refine Eq.trans ?_ (((congrArg (· ≫ (e.rightIso m ((C₂.left.obj a).1 ⊙ₗ n) d₁ d₂).hom)
    hP).symm).trans ?_)
  · have hg : g₂ ⊵ᵣ d₂ =
        bimodLeftUnitInv N (n ⊙ᵣ d₂) ≫ (C₂.left.map t).f ⊵ₗ (n ⊙ᵣ d₂) ≫ g := by
      rw [middle_inv_left, MonoidalRightAction.comp_actionHomLeft,
        comp_eq_assoc (bimodLeftUnitInv_middle n d₂) _]
    refine Eq.trans ?_ ((congrArg₂ (fun f (h : (e.functor.obj (m ⊙ᵣ d₁)).obj (n ⊙ᵣ d₂) ⟶
          (e.functor.obj (m ⊙ᵣ d₁)).obj (((C₂.left.obj a).1 ⊙ₗ n) ⊙ᵣ d₂)) =>
        (e.functor.map f).app (n ⊙ᵣ d₂) ≫ h ≫
          (e.rightIso m ((C₂.left.obj a).1 ⊙ₗ n) d₁ d₂).hom)
      (rightPass_unit m d₁).symm
      (congrArg (e.functor.obj (m ⊙ᵣ d₁)).map hg)).trans (Category.assoc _ _ _).symm)
    exact (congrArg (fun f => _ ≫ f ⊵ᵣ TB.functor.obj (d₁, d₂)) hb).trans n₂.symm
  · simp only [Category.assoc]
    rfl

/-- A bifunctor on composites. -/
theorem bifunctor_map_comp {m m' m'' : M.carrier} {n n' n'' : N.carrier} (f : m ⟶ m')
    (f' : m' ⟶ m'') (g : n ⟶ n') (g' : n' ⟶ n'') :
    (e.functor.map (f ≫ f')).app n ≫ (e.functor.obj m'').map (g ≫ g') =
      ((e.functor.map f).app n ≫ (e.functor.obj m').map g) ≫
        (e.functor.map f').app n' ≫ (e.functor.obj m'').map g' := by
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← NatTrans.naturality_assoc]

/-- The inverse of the comparison at the unit of the composite, after the counit. -/
theorem centralIso_inv_unit {E₁ E₂ EE : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)}
    (T : TensCat.Product E₁.toTensCat E₂.toTensCat EE.toTensCat) :
    letI := loopMonoidal T
    (loopComposite T).centralIso.inv.app (𝟙_ (Pairs k)) ≫ η (outerFunctor T) = leftCounit EE := by
  let := loopMonoidal T
  have h : η (EE.functor ⋙ Center.forget EE.carrier) = leftCounit EE := Category.comp_id _
  have h' : (exists_outerCentralIso T).choose.hom.app (𝟙_ (Pairs k)) ≫
      η (EE.functor ⋙ Center.forget EE.carrier) = η (outerFunctor T) := by
    rw [(exists_outerCentralIso T).choose_spec, Category.assoc, Functor.Monoidal.ε_η]
    exact Category.comp_id _
  rw [← h, ← h']
  exact Iso.inv_hom_id_app_assoc (exists_outerCentralIso T).choose _ _

set_option backward.isDefEq.respectTransparency false in
/-- The counits on the left of the factors are that of the product. -/
theorem leftIso_counit (m : M.carrier) (n : N.carrier) :
    (e.functor.map (leftCounit C₁ ⊵ₗ m ≫ (λₗ m).hom)).app
          ((C₂.right.obj (𝟙_ _)).1 ⊙ₗ n) ≫
        (e.functor.obj m).map (leftCounit C₂ ⊵ₗ n ≫ (λₗ n).hom) =
      (e.leftIso (C₁.left.obj (𝟙_ _)).1 (C₂.right.obj (𝟙_ _)).1 m n).hom ≫
        (letI := loopMonoidal TA; η (outerFunctor TA)) ⊵ₗ (e.functor.obj m).obj n ≫
          (λₗ ((e.functor.obj m).obj n)).hom := by
  have n₁ := e.leftIso_naturality (leftCounit C₁) (leftCounit C₂) (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at n₁
  refine (bifunctor_map_comp e _ _ _ _).trans ?_
  rw [← e.leftIso_unitality, η_outerFunctor, η_left, η_right,
    MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc]
  exact (comp_comp_eq_assoc n₁ _).trans (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The counits on the right of the factors are that of the product. -/
theorem rightIso_counit (m : M.carrier) (n : N.carrier) :
    (e.functor.map (m ⊴ᵣ leftCounit D₁ ≫ (ρᵣ m).hom)).app
          (n ⊙ᵣ (D₂.right.obj (𝟙_ _)).1) ≫
        (e.functor.obj m).map (n ⊴ᵣ leftCounit D₂ ≫ (ρᵣ n).hom) =
      (e.rightIso m n (D₁.left.obj (𝟙_ _)).1 (D₂.right.obj (𝟙_ _)).1).hom ≫
        (e.functor.obj m).obj n ⊴ᵣ (letI := loopMonoidal TB; η (outerFunctor TB)) ≫
          (ρᵣ ((e.functor.obj m).obj n)).hom := by
  have n₁ := e.rightIso_naturality (𝟙 m) (𝟙 n) (leftCounit D₁) (leftCounit D₂)
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at n₁
  refine (bifunctor_map_comp e _ _ _ _).trans ?_
  rw [← e.rightIso_unitality, η_outerFunctor, η_left, η_right,
    MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]
  exact (comp_comp_eq_assoc n₁ _).trans (Category.assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The units on the right of the factors are that of the product. -/
theorem rightIso_unit (m : M.carrier) (n : N.carrier) :
    ((e.functor.map ((ρᵣ m).inv ≫ m ⊴ᵣ rightUnit D₁)).app n ≫
          (e.functor.obj (m ⊙ᵣ (D₁.left.obj (𝟙_ _)).1)).map ((ρᵣ n).inv ≫ n ⊴ᵣ rightUnit D₂)) ≫
        (e.rightIso m n (D₁.left.obj (𝟙_ _)).1 (D₂.right.obj (𝟙_ _)).1).hom ≫
          (e.functor.obj m).obj n ⊴ᵣ (letI := loopMonoidal TB; η (outerFunctor TB)) =
      (ρᵣ ((e.functor.obj m).obj n)).inv := by
  rw [← cancel_mono (ρᵣ ((e.functor.obj m).obj n)).hom, Iso.inv_hom_id]
  simp only [Category.assoc]
  rw [← rightIso_counit e m n]
  refine (Category.assoc _ _ _).symm.trans ((bifunctor_map_comp e _ _ _ _).symm.trans ?_)
  simp only [Category.assoc]
  rw [← MonoidalRightAction.actionHomRight_comp_assoc, rightUnit_comp_leftCounit,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id,
    ← MonoidalRightAction.actionHomRight_comp_assoc, rightUnit_comp_leftCounit,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of pairs, on the external product of the values of the outer functor. -/
theorem externalLeft_naturality {p q : Pairs k} (f : p ⟶ q) (m : M.carrier) (n : N.carrier) :
    (loopComposite TA).centralIso.inv.app p ⊵ₗ (e.functor.obj m).obj n ≫
          (e.leftIso (C₁.left.obj p.1).1 (C₂.right.obj p.2).1 m n).inv ≫
            (e.functor.map ((C₁.left.map f.1).f ⊵ₗ m)).app ((C₂.right.obj p.2).1 ⊙ₗ n) ≫
              (e.functor.obj ((C₁.left.obj q.1).1 ⊙ₗ m)).map ((C₂.right.map f.2).f ⊵ₗ n) =
      (CC.functor.map f).f ⊵ₗ (e.functor.obj m).obj n ≫
        (loopComposite TA).centralIso.inv.app q ⊵ₗ (e.functor.obj m).obj n ≫
          (e.leftIso (C₁.left.obj q.1).1 (C₂.right.obj q.2).1 m n).inv := by
  have n₁ := e.leftIso_naturality (C₁.left.map f.1).f (C₂.right.map f.2).f (𝟙 m) (𝟙 n)
  simp only [MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at n₁
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← Category.assoc, ← Category.assoc,
    Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [n₁, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft]
  refine congrArg (· ⊵ₗ _) ?_
  exact (congrArg (_ ≫ ·) (uncurry_curry_map TA _).symm).trans
    ((loopComposite TA).centralIso.inv.naturality f).symm

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of pairs, past the external product of the values of the outer functor. -/
theorem externalRight_naturality {p q : Pairs k} (f : p ⟶ q) (m : M.carrier) (n : N.carrier) :
    ((e.functor.map (m ⊴ᵣ (D₁.left.map f.1).f)).app (n ⊙ᵣ (D₂.right.obj p.2).1) ≫
          (e.functor.obj (m ⊙ᵣ (D₁.left.obj q.1).1)).map (n ⊴ᵣ (D₂.right.map f.2).f)) ≫
        (e.rightIso m n (D₁.left.obj q.1).1 (D₂.right.obj q.2).1).hom ≫
          (e.functor.obj m).obj n ⊴ᵣ (loopComposite TB).centralIso.hom.app q =
      (e.rightIso m n (D₁.left.obj p.1).1 (D₂.right.obj p.2).1).hom ≫
        (e.functor.obj m).obj n ⊴ᵣ (loopComposite TB).centralIso.hom.app p ≫
          (e.functor.obj m).obj n ⊴ᵣ (DD.functor.map f).f := by
  have n₁ := e.rightIso_naturality (𝟙 m) (𝟙 n) (D₁.left.map f.1).f (D₂.right.map f.2).f
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at n₁
  simp only [Category.assoc]
  refine (comp_comp_eq_assoc n₁ _).trans ?_
  rw [Category.assoc, ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp]
  refine congrArg (fun f => _ ≫ _ ⊴ᵣ f) ?_
  exact (congrArg (· ≫ _) (uncurry_curry_map TB _).symm).trans
    ((loopComposite TB).centralIso.hom.naturality f)

/-- The centrings of the factors are that of the product. -/
theorem external_centering_eq (p : Pairs k) (m : M.carrier) (n : N.carrier) :
    (centring Q p ((e.functor.obj m).obj n)).hom =
      (loopComposite TA).centralIso.inv.app p ⊵ₗ (e.functor.obj m).obj n ≫
        (e.leftIso (C₁.left.obj p.1).1 (C₂.right.obj p.2).1 m n).inv ≫
          (e.functor.map (centring M (p.1, 𝟙_ (BrTensCat.vect k).bop.carrier) m).hom).app
              ((C₂.right.obj p.2).1 ⊙ₗ n) ≫
            (e.functor.obj (m ⊙ᵣ (D₁.left.obj p.1).1)).map
                (centring N (𝟙_ (BrTensCat.vect k).carrier, p.2) n).hom ≫
              (e.rightIso m n (D₁.left.obj p.1).1 (D₂.right.obj p.2).1).hom ≫
                (e.functor.obj m).obj n ⊴ᵣ (loopComposite TB).centralIso.hom.app p := by
  let X := (e.functor.obj m).obj n
  let a : centralLeft Q X ⟶ centralRight Q X := (exists_centring Q X).choose.hom
  let b : centralLeft Q X ⟶ centralRight Q X :=
    { app := fun p => (loopComposite TA).centralIso.inv.app p ⊵ₗ X ≫
        (e.leftIso (C₁.left.obj p.1).1 (C₂.right.obj p.2).1 m n).inv ≫
          (e.functor.map (centring M (p.1, 𝟙_ (BrTensCat.vect k).bop.carrier) m).hom).app
              ((C₂.right.obj p.2).1 ⊙ₗ n) ≫
            (e.functor.obj (m ⊙ᵣ (D₁.left.obj p.1).1)).map
                (centring N (𝟙_ (BrTensCat.vect k).carrier, p.2) n).hom ≫
              (e.rightIso m n (D₁.left.obj p.1).1 (D₂.right.obj p.2).1).hom ≫
                X ⊴ᵣ (loopComposite TB).centralIso.hom.app p
      naturality := fun p q f => by
        change (CC.functor.map f).f ⊵ₗ X ≫ _ = _ ≫ X ⊴ᵣ (DD.functor.map f).f
        refine paste_naturality (externalLeft_naturality e f m n) ?_
          (externalRight_naturality e f m n)
        refine (bifunctor_map_comp e _ _ _ _).symm.trans
          (Eq.trans ?_ (bifunctor_map_comp e _ _ _ _))
        exact congrArg₂ (fun a b => (e.functor.map a).app _ ≫ (e.functor.obj _).map b)
          (centring_naturality_left M
            (Prod.mkHom f.1 (𝟙 (𝟙_ (BrTensCat.vect k).bop.carrier))) m)
          (centring_naturality_left N
            (Prod.mkHom (𝟙 (𝟙_ (BrTensCat.vect k).carrier)) f.2) n) }
  refine congrArg (fun t => t.app p)
    (pairUnit_ext (isCocontinuousBilinear_centralLeft Q X) (α := a) (β := b) ?_)
  change (centring Q (𝟙_ (Pairs k)) X).hom = _
  have hF := (congrArg₂ (fun a b => (e.functor.map a).app ((C₂.right.obj (𝟙_ _)).1 ⊙ₗ n) ≫
      (e.functor.obj (m ⊙ᵣ (D₁.left.obj (𝟙_ _)).1)).map b)
    ((centring_unit M m).trans (Category.assoc _ _ _).symm)
    ((centring_unit N n).trans (Category.assoc _ _ _).symm)).trans (bifunctor_map_comp e _ _ _ _)
  have hh : (loopComposite TB).centralIso.hom.app (𝟙_ (Pairs k)) =
      (letI := loopMonoidal TB; η (outerFunctor TB)) ≫ rightUnit DD := by
    refine (exists_outerCentralIso TB).choose_spec.trans (congrArg (_ ≫ ·) ?_)
    exact Category.id_comp _
  rw [centring_unit]
  exact (paste_unit (e.leftIso _ _ m n) hF (leftIso_counit e m n) (rightIso_unit e m n)
    ((congrArg (X ⊴ᵣ ·) hh).trans (MonoidalRightAction.actionHomRight_comp _ _ _))
    ((MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      (congrArg (· ⊵ₗ X) (centralIso_inv_unit TA)))).symm

end Laws

attribute [local instance] CentralAlg.Composite.monoidal

/-- An external product of bimodule categories between loops of the vector spaces is their
horizontal composite. -/
def loopHComposite :
    CenteredBimod.HComposite (centre M) (centre N) (loopComposite TA) (loopComposite TB)
      (centre Q) where
  functor := externalBalanced e
  isRelativeDeligneKellyProduct :=
    isRelativeDeligneKellyProduct_vectBalanced _ _ _ e.isDeligneKellyProduct
  leftIso := e.leftIso
  rightIso := e.rightIso
  leftIso_naturality f₁ f₂ g h :=
    (e.leftIso_naturality f₁ f₂ g h).trans (congrArg (fun t => _ ≫ (t ⊙ₗₘ _))
      (uncurry_curry_map TA (f₁ ×ₘ f₂)).symm)
  rightIso_naturality g h f₁ f₂ :=
    (e.rightIso_naturality g h f₁ f₂).trans (congrArg (fun t => _ ≫ (_ ⊙ᵣₘ t))
      (uncurry_curry_map TB (f₁ ×ₘ f₂)).symm)
  leftIso_associativity := e.leftIso_associativity
  leftIso_unitality := e.leftIso_unitality
  rightIso_associativity := e.rightIso_associativity
  rightIso_unitality := e.rightIso_unitality
  middle := e.middle
  leftIso_balancing c₁ a c₂ m n := external_leftIso_balancing e c₁ a c₂ m n
  balancing_leftIso c₁ c₂ m a n := external_balancing_leftIso e c₁ c₂ m a n
  rightIso_balancing m n d₁ a d₂ := external_rightIso_balancing e m n d₁ a d₂
  balancing_rightIso m a n d₁ d₂ := external_balancing_rightIso e m a n d₁ d₂
  centering_eq p m n := external_centering_eq e p m n

end BraidedDualizability.AdjointOne

end
