import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.CentreTranslation

/-!
# The inverse of a centred invertible bimodule is centred

Let `M` from `C` to `D` and `N` from `D` to `C` compose in both orders to the regular bimodules,
and let `M` be centred for central functors `F` and `G` of one category. Then `N` is centred for
`G` and `F`, and the composite `C` of `M` and `N` carries the two centred structures to the
half-braidings of `F`.

* `BraidedDualizability.BrTensModel.Duals.exists_inverseCentring`: the centred structure on `N`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.BrTensModel.Duals

open Canon BraidedDualizability.Objects

universe w v u v₀ u₀

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  Canon.BimoduleCategory.regular

variable {k : Type w} [CommRing k] {C D : Canon.TensorCat.{w, v, u} k}
  {M : TensorCatBimodule C D} {N : TensorCatBimodule D C}
  {Z : Type u₀} [Category.{v₀} Z] [MonoidalCategory Z]
  {F : Z ⥤ DrinfeldCenter C.carrier} [F.Monoidal] {G : Z ⥤ DrinfeldCenter D.carrier} [G.Monoidal]
  (T : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier C.carrier)
  (η : CenteredStructure k F G M.carrier)

/-- The central object of `C` acting on a pure tensor, as the one of `D` acting on the second
factor. -/
noncomputable def passIso (a : Z) (m : M.carrier) (n : N.carrier) :
    (F.obj a).1 ⊗ (T.toFunctor.obj m).obj n ≅
      (T.toFunctor.obj m).obj ((G.obj a).1 ⊙ₗ n) :=
  T.leftIso (F.obj a).1 m n ≪≫ (T.toFunctor.mapIso (η.iso a m)).app n ≪≫
    T.balance m (G.obj a).1 n

/-- Passing a central object through a balanced product, written out. -/
theorem passIso_hom (a : Z) (m : M.carrier) (n : N.carrier) :
    (passIso T η a m n).hom = (T.leftIso (F.obj a).1 m n).hom ≫
      (T.toFunctor.map (η.iso a m).hom).app n ≫ (T.balance m (G.obj a).1 n).hom :=
  rfl

/-- Passing is natural in the first factor. -/
theorem passIso_naturality_middle (a : Z) {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) :
    (F.obj a).1 ◁ (T.toFunctor.map f).app n ≫ (passIso T η a m' n).hom =
      (passIso T η a m n).hom ≫ (T.toFunctor.map f).app ((G.obj a).1 ⊙ₗ n) := by
  have h₁ : (F.obj a).1 ◁ (T.toFunctor.map f).app n ≫ (T.leftIso (F.obj a).1 m' n).hom =
      (T.leftIso (F.obj a).1 m n).hom ≫ (T.toFunctor.map ((F.obj a).1 ⊴ₗ f)).app n :=
    T.leftIso_naturality_middle _ f n
  simp only [passIso_hom, Category.assoc, ← T.balance_naturality_left f (G.obj a).1 n,
    reassoc_of% h₁]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, η.naturality_right a f]
  simp

/-- Passing is natural in the second factor. -/
theorem passIso_naturality_right (a : Z) (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') :
    (F.obj a).1 ◁ (T.toFunctor.obj m).map g ≫ (passIso T η a m n').hom =
      (passIso T η a m n).hom ≫ (T.toFunctor.obj m).map ((G.obj a).1 ⊴ₗ g) := by
  have h₁ : (F.obj a).1 ◁ (T.toFunctor.obj m).map g ≫ (T.leftIso (F.obj a).1 m n').hom =
      (T.leftIso (F.obj a).1 m n).hom ≫ (T.toFunctor.obj ((F.obj a).1 ⊙ₗ m)).map g :=
    T.leftIso_naturality_right _ m g
  simp only [passIso_hom, Category.assoc, reassoc_of% h₁, NatTrans.naturality_assoc,
    T.balance_naturality_right]

/-- Passing is natural in the central object. -/
theorem passIso_naturality_left {a a' : Z} (f : a ⟶ a') (m : M.carrier) (n : N.carrier) :
    (F.map f).f ▷ (T.toFunctor.obj m).obj n ≫ (passIso T η a' m n).hom =
      (passIso T η a m n).hom ≫ (T.toFunctor.obj m).map ((G.map f).f ⊵ₗ n) := by
  have h₁ : (F.map f).f ▷ (T.toFunctor.obj m).obj n ≫ (T.leftIso (F.obj a').1 m n).hom =
      (T.leftIso (F.obj a).1 m n).hom ≫ (T.toFunctor.map ((F.map f).f ⊵ₗ m)).app n :=
    T.leftIso_naturality_left _ m n
  simp only [passIso_hom, Category.assoc, reassoc_of% h₁, ← T.balance_naturality_middle]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, η.naturality_left f m]
  simp

/-- Passing meets the left action through the half-braiding. -/
theorem passIso_leftIso (a : Z) (c : C.carrier) (m : M.carrier) (n : N.carrier) :
    (F.obj a).1 ◁ (T.leftIso c m n).hom ≫ (passIso T η a (c ⊙ₗ m) n).hom =
      (α_ _ c _).inv ≫ ((F.obj a).2.β c).hom ▷ _ ≫ (α_ c _ _).hom ≫
        c ◁ (passIso T η a m n).hom ≫ (T.leftIso c m ((G.obj a).1 ⊙ₗ n)).hom := by
  have e₁ : (F.obj a).1 ◁ (T.leftIso c m n).hom ≫ (T.leftIso (F.obj a).1 (c ⊙ₗ m) n).hom =
      (α_ (F.obj a).1 c ((T.toFunctor.obj m).obj n)).inv ≫ (T.leftIso ((F.obj a).1 ⊗ c) m n).hom ≫
          (T.toFunctor.map (αₗ (F.obj a).1 c m).hom).app n := by
    rw [Iso.eq_inv_comp]
    exact (T.leftIso_assoc (F.obj a).1 c m n).symm
  have e₂ : (T.leftIso (c ⊗ (F.obj a).1) m n).hom ≫
      (T.toFunctor.map (αₗ c (F.obj a).1 m).hom).app n =
      (α_ c (F.obj a).1 ((T.toFunctor.obj m).obj n)).hom ≫ c ◁ (T.leftIso (F.obj a).1 m n).hom ≫
          (T.leftIso c ((F.obj a).1 ⊙ₗ m) n).hom :=
    T.leftIso_assoc c (F.obj a).1 m n
  have e₃ : ((F.obj a).2.β c).hom ▷ ((T.toFunctor.obj m).obj n) ≫
      (T.leftIso (c ⊗ (F.obj a).1) m n).hom =
      (T.leftIso ((F.obj a).1 ⊗ c) m n).hom ≫
          (T.toFunctor.map (((F.obj a).2.β c).hom ⊵ₗ m)).app n :=
    T.leftIso_naturality_left _ m n
  have e₄ : c ◁ (T.toFunctor.map (η.iso a m).hom).app n ≫
        (T.leftIso c (m ⊙ᵣ (G.obj a).1) n).hom =
      (T.leftIso c ((F.obj a).1 ⊙ₗ m) n).hom ≫ (T.toFunctor.map (c ⊴ₗ (η.iso a m).hom)).app n :=
    T.leftIso_naturality_middle c _ n
  have e₅ : c ◁ (T.balance m (G.obj a).1 n).hom ≫ (T.leftIso c m ((G.obj a).1 ⊙ₗ n)).hom =
      (T.leftIso c (m ⊙ᵣ (G.obj a).1) n).hom ≫
        (T.toFunctor.map (BimoduleCategory.middle k c m (G.obj a).1).inv).app n ≫
          (T.balance (c ⊙ₗ m) (G.obj a).1 n).hom :=
    T.leftIso_balance c m _ n
  simp only [passIso_hom, η.iso_left_action a c m, Functor.map_comp, NatTrans.comp_app,
    Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% e₁, e₅, reassoc_of% e₄, ← reassoc_of% e₂, reassoc_of% e₃]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]

/-- Passing commutes with the right action. -/
theorem passIso_rightIso (a : Z) (m : M.carrier) (n : N.carrier) (c : C.carrier) :
    (F.obj a).1 ◁ (T.rightIso m n c).hom ≫ (passIso T η a m (n ⊙ᵣ c)).hom ≫
        (T.toFunctor.obj m).map (BimoduleCategory.middle k (G.obj a).1 n c).inv =
      (α_ _ _ c).inv ≫ (passIso T η a m n).hom ▷ c ≫
        (T.rightIso m ((G.obj a).1 ⊙ₗ n) c).hom := by
  have e₁ : (T.leftIso (F.obj a).1 m n).hom ▷ c ≫ (T.rightIso ((F.obj a).1 ⊙ₗ m) n c).hom =
      (α_ (F.obj a).1 ((T.toFunctor.obj m).obj n) c).hom ≫ (F.obj a).1 ◁ (T.rightIso m n c).hom ≫
          (T.leftIso (F.obj a).1 m (n ⊙ᵣ c)).hom :=
    T.leftIso_rightIso (F.obj a).1 m n c
  have e₂ : (T.toFunctor.map (η.iso a m).hom).app n ▷ c ≫
        (T.rightIso (m ⊙ᵣ (G.obj a).1) n c).hom =
      (T.rightIso ((F.obj a).1 ⊙ₗ m) n c).hom ≫ (T.toFunctor.map (η.iso a m).hom).app (n ⊙ᵣ c) :=
    T.rightIso_naturality_left _ n c
  have e₃ : (T.balance m (G.obj a).1 n).hom ▷ c ≫ (T.rightIso m ((G.obj a).1 ⊙ₗ n) c).hom =
      (T.rightIso (m ⊙ᵣ (G.obj a).1) n c).hom ≫ (T.balance m (G.obj a).1 (n ⊙ᵣ c)).hom ≫
        (T.toFunctor.obj m).map (BimoduleCategory.middle k (G.obj a).1 n c).inv :=
    T.rightIso_balance m _ n c
  simp only [passIso_hom, comp_whiskerRight, Category.assoc]
  rw [e₃, reassoc_of% e₂, reassoc_of% e₁, Iso.inv_hom_id_assoc]

/-- Passing a tensor product is passing its factors in turn, for given comparisons. -/
theorem passIso_tensor_of_hom (a b : Z) {ab : Z} (m : M.carrier) (n : N.carrier)
    (δF : (F.obj ab).1 ⟶ (F.obj a).1 ⊗ (F.obj b).1)
    (μG : (G.obj a).1 ⊗ (G.obj b).1 ⟶ (G.obj ab).1)
    (δG : (G.obj ab).1 ⟶ (G.obj a).1 ⊗ (G.obj b).1) (hμδ : μG ≫ δG = 𝟙 _)
    (hη : (η.iso ab m).hom = δF ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫
      (F.obj a).1 ⊴ₗ (η.iso b m).hom ≫ (BimoduleCategory.middle k (F.obj a).1 m (G.obj b).1).inv ≫
        (η.iso a m).hom ⊵ᵣ (G.obj b).1 ≫ (αᵣ m (G.obj a).1 (G.obj b).1).inv ≫ m ⊴ᵣ μG) :
    (passIso T η ab m n).hom ≫ (T.toFunctor.obj m).map
        (δG ⊵ₗ n ≫ (αₗ (G.obj a).1 (G.obj b).1 n).hom) =
      δF ▷ _ ≫ (α_ _ _ _).hom ≫ (F.obj a).1 ◁ (passIso T η b m n).hom ≫
        (passIso T η a m ((G.obj b).1 ⊙ₗ n)).hom := by
  have e₁ : δF ▷ (T.toFunctor.obj m).obj n ≫
        (T.leftIso ((F.obj a).1 ⊗ (F.obj b).1) m n).hom =
      (T.leftIso (F.obj ab).1 m n).hom ≫ (T.toFunctor.map (δF ⊵ₗ m)).app n :=
    T.leftIso_naturality_left _ m n
  have e₂ : (T.leftIso ((F.obj a).1 ⊗ (F.obj b).1) m n).hom ≫
      (T.toFunctor.map (αₗ (F.obj a).1 (F.obj b).1 m).hom).app n =
      (α_ (F.obj a).1 (F.obj b).1 ((T.toFunctor.obj m).obj n)).hom ≫
          (F.obj a).1 ◁ (T.leftIso (F.obj b).1 m n).hom ≫
          (T.leftIso (F.obj a).1 ((F.obj b).1 ⊙ₗ m) n).hom :=
    T.leftIso_assoc (F.obj a).1 (F.obj b).1 m n
  have e₃ : (F.obj a).1 ◁ (T.toFunctor.map (η.iso b m).hom).app n ≫
        (T.leftIso (F.obj a).1 (m ⊙ᵣ (G.obj b).1) n).hom =
      (T.leftIso (F.obj a).1 ((F.obj b).1 ⊙ₗ m) n).hom ≫
          (T.toFunctor.map ((F.obj a).1 ⊴ₗ (η.iso b m).hom)).app n :=
    T.leftIso_naturality_middle (F.obj a).1 _ n
  have e₄ : (F.obj a).1 ◁ (T.balance m (G.obj b).1 n).hom ≫
      (T.leftIso (F.obj a).1 m ((G.obj b).1 ⊙ₗ n)).hom =
      (T.leftIso (F.obj a).1 (m ⊙ᵣ (G.obj b).1) n).hom ≫
        (T.toFunctor.map (BimoduleCategory.middle k (F.obj a).1 m (G.obj b).1).inv).app n ≫
          (T.balance ((F.obj a).1 ⊙ₗ m) (G.obj b).1 n).hom :=
    T.leftIso_balance (F.obj a).1 m _ n
  have e₅ := T.balance_naturality_left (η.iso a m).hom (G.obj b).1 n
  have e₆ := T.pentagon m (G.obj a).1 (G.obj b).1 n
  have e₇ : μG ⊵ₗ n ≫ δG ⊵ₗ n = 𝟙 _ := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, hμδ, MonoidalLeftAction.id_actionHomLeft]
  simp only [passIso_hom, hη, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% e₄, reassoc_of% e₃, ← reassoc_of% e₂, reassoc_of% e₁,
    reassoc_of% T.balance_naturality_middle m μG n,
    ← Functor.map_comp_assoc, e₇, CategoryTheory.Functor.map_id, Category.id_comp, e₆,
    ← reassoc_of% e₅]
  simp

/-- Passing a tensor product is passing its factors in turn. -/
theorem passIso_tensor (a b : Z) (m : M.carrier) (n : N.carrier) :
    (passIso T η (a ⊗ b) m n).hom ≫ (T.toFunctor.obj m).map
        ((δ G a b).f ⊵ₗ n ≫ (αₗ (G.obj a).1 (G.obj b).1 n).hom) =
      (δ F a b).f ▷ _ ≫ (α_ _ _ _).hom ≫ (F.obj a).1 ◁ (passIso T η b m n).hom ≫
        (passIso T η a m ((G.obj b).1 ⊙ₗ n)).hom :=
  passIso_tensor_of_hom T η a b m n _ _ _ (congrArg Center.Hom.f (Functor.Monoidal.μ_δ G a b))
    (η.iso_tensor a b m)

/-- Passing two factors followed by their crossings is passing their tensor product. -/
theorem passIso_comp_tensor (a b : Z) {ab : Z} (m : M.carrier) (n : N.carrier)
    {wa wb : C.carrier} (βa : (F.obj a).1 ⊗ (T.toFunctor.obj m).obj n ≅
      (T.toFunctor.obj m).obj n ⊗ wa)
    (βb : (F.obj b).1 ⊗ (T.toFunctor.obj m).obj n ≅ (T.toFunctor.obj m).obj n ⊗ wb)
    {δG : (G.obj ab).1 ⟶ (G.obj a).1 ⊗ (G.obj b).1}
    (δF : (F.obj ab).1 ⟶ (F.obj a).1 ⊗ (F.obj b).1) {wab : C.carrier}
    (κ : (F.obj ab).1 ⊗ (T.toFunctor.obj m).obj n ⟶ (T.toFunctor.obj m).obj ((G.obj ab).1 ⊙ₗ n))
    (eb : (G.obj b).1 ⊙ₗ n ≅ n ⊙ᵣ wb) (ea : (G.obj a).1 ⊙ₗ n ≅ n ⊙ᵣ wa)
    (ha : (passIso T η a m n).hom ≫ (T.toFunctor.obj m).map ea.hom =
      βa.hom ≫ (T.rightIso m n wa).hom)
    (hb : (passIso T η b m n).hom ≫ (T.toFunctor.obj m).map eb.hom =
      βb.hom ≫ (T.rightIso m n wb).hom)
    (hκ : κ ≫ (T.toFunctor.obj m).map (δG ⊵ₗ n ≫ (αₗ (G.obj a).1 (G.obj b).1 n).hom) =
      δF ▷ _ ≫ (α_ _ _ _).hom ≫ (F.obj a).1 ◁ (passIso T η b m n).hom ≫
        (passIso T η a m ((G.obj b).1 ⊙ₗ n)).hom)
    (μF : wa ⊗ wb ⟶ wab) :
    κ ≫ (T.toFunctor.obj m).map (δG ⊵ₗ n ≫ (αₗ (G.obj a).1 (G.obj b).1 n).hom ≫
        (G.obj a).1 ⊴ₗ eb.hom ≫ (BimoduleCategory.middle k (G.obj a).1 n wb).inv ≫
          ea.hom ⊵ᵣ wb ≫ (αᵣ n wa wb).inv ≫ n ⊴ᵣ μF) =
      (δF ▷ _ ≫ (α_ _ _ _).hom ≫ (F.obj a).1 ◁ βb.hom ≫ (α_ _ _ _).inv ≫ βa.hom ▷ wb ≫
        (α_ _ _ _).hom ≫ (T.toFunctor.obj m).obj n ◁ μF) ≫ (T.rightIso m n wab).hom := by
  have e₁ : (F.obj a).1 ◁ (T.rightIso m n wb).hom ≫ (passIso T η a m (n ⊙ᵣ wb)).hom ≫
      (T.toFunctor.obj m).map (BimoduleCategory.middle k (G.obj a).1 n wb).inv =
        (α_ _ _ wb).inv ≫ (passIso T η a m n).hom ▷ wb ≫
          (T.rightIso m ((G.obj a).1 ⊙ₗ n) wb).hom :=
    passIso_rightIso T η a m n wb
  have e₂ : (T.toFunctor.obj m).map ea.hom ▷ wb ≫ (T.rightIso m (n ⊙ᵣ wa) wb).hom =
      (T.rightIso m ((G.obj a).1 ⊙ₗ n) wb).hom ≫ (T.toFunctor.obj m).map (ea.hom ⊵ᵣ wb) :=
    T.rightIso_naturality_middle m ea.hom wb
  have e₃ : (T.rightIso m n (wa ⊗ wb)).hom ≫ (T.toFunctor.obj m).map (αᵣ n wa wb).hom =
      (α_ _ wa wb).inv ≫ (T.rightIso m n wa).hom ▷ wb ≫ (T.rightIso m (n ⊙ᵣ wa) wb).hom :=
    T.rightIso_assoc m n wa wb
  have e₄ : (T.toFunctor.obj m).obj n ◁ μF ≫ (T.rightIso m n wab).hom =
      (T.rightIso m n (wa ⊗ wb)).hom ≫ (T.toFunctor.obj m).map (n ⊴ᵣ μF) :=
    T.rightIso_naturality_right m n μF
  rw [← Category.assoc (δG ⊵ₗ n), Functor.map_comp, reassoc_of% hκ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% passIso_naturality_right T η a m eb.hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hb, MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% e₁, ← reassoc_of% e₂, ← comp_whiskerRight_assoc, ha, comp_whiskerRight_assoc, e₄]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (congrArg (_ ≫ ·) ?_))))
  rw [← Iso.inv_comp_eq, ← reassoc_of% e₃]
  simp only [← Functor.map_comp, Iso.hom_inv_id_assoc]

variable {T} (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct)
include hT

/-- If the object of `C` translates the central object of `D` along `N`, it is isomorphic to the
central object of `C`, and on pure tensors the translation passes the latter. -/
theorem exists_passIso_eq (a : Z) (t : Translation N (G.obj a)) :
    ∃ g : (F.obj a).1 ≅ t.obj, ∀ m n,
      (passIso T η a m n).hom ≫
          (T.toFunctor.obj m).map ((t.iso n).hom ≫ n ⊴ᵣ g.inv) =
        ((F.obj a).2.β ((T.toFunctor.obj m).obj n)).hom ≫ (T.rightIso m n (F.obj a).1).hom := by
  have := C.isLocallyPresentable
  let W := (F.obj a).1
  let φ : ∀ m n, W ⊗ (T.toFunctor.obj m).obj n ⟶ (T.toFunctor.obj m).obj n ⊗ t.obj := fun m n =>
    (passIso T η a m n).hom ≫ (T.toFunctor.obj m).map (t.iso n).hom ≫ (T.rightIso m n t.obj).inv
  obtain ⟨α, hα⟩ := hT.exists_natIso (C.isCocontinuousLinear_tensorLeft W)
    (C.isCocontinuousLinear_tensorRight t.obj) φ
    (fun {m m'} f n => by
      refine (cancel_mono (T.rightIso m' n t.obj).hom).1 ?_
      change (W ◁ (T.toFunctor.map f).app n ≫ _) ≫ _ =
        (_ ≫ (T.toFunctor.map f).app n ⊵ᵣ t.obj) ≫ _
      simp only [φ, W, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% passIso_naturality_middle T η a f n, T.rightIso_naturality_left f n t.obj,
        Iso.inv_hom_id_assoc, ← NatTrans.naturality])
    (fun m {n n'} h => by
      refine (cancel_mono (T.rightIso m n' t.obj).hom).1 ?_
      change (W ◁ (T.toFunctor.obj m).map h ≫ _) ≫ _ =
        (_ ≫ (T.toFunctor.obj m).map h ⊵ᵣ t.obj) ≫ _
      simp only [φ, W, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% passIso_naturality_right T η a m h, T.rightIso_naturality_middle m h t.obj,
        Iso.inv_hom_id_assoc, ← Functor.map_comp, t.naturality])
    (fun m d n => by
      refine (cancel_mono (T.rightIso m (d ⊙ₗ n) t.obj).hom).1 ?_
      change (W ◁ (T.balance m d n).hom ≫ _) ≫ _ = (_ ≫ (T.balance m d n).hom ⊵ᵣ t.obj) ≫ _
      simp only [φ, W, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        T.rightIso_balance m d n t.obj, Iso.inv_hom_id_assoc, passIso_hom]
      have e₁ : (F.obj a).1 ◁ (T.balance m d n).hom ≫ (T.leftIso (F.obj a).1 m (d ⊙ₗ n)).hom =
          (T.leftIso (F.obj a).1 (m ⊙ᵣ d) n).hom ≫
            (T.toFunctor.map (BimoduleCategory.middle k (F.obj a).1 m d).inv).app n ≫
              (T.balance ((F.obj a).1 ⊙ₗ m) d n).hom :=
        T.leftIso_balance _ m d n
      simp only [reassoc_of% e₁, η.iso_right_action a m d, Functor.map_comp, NatTrans.comp_app,
        Category.assoc]
      rw [← reassoc_of% T.balance_naturality_left (η.iso a m).hom d n,
        reassoc_of% T.balance_naturality_right m d (t.iso n).hom,
        ← Functor.map_comp (T.toFunctor.obj m), t.iso_left_action d n, centreCross_hom]
      simp only [Functor.map_comp, Category.assoc]
      congr 3
      rw [← cancel_epi ((T.toFunctor.map (αᵣ m (G.obj a).1 d).hom).app n)]
      simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc]
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [← reassoc_of% T.pentagon m (G.obj a).1 d n,
        ← reassoc_of% T.pentagon m d (G.obj a).1 n,
        reassoc_of% T.balance_naturality_middle m ((G.obj a).2.β d).hom n]
      simp [← Functor.map_comp])
    (fun m n => inferInstance)
  have hl : ∀ c x : C.carrier, α.hom.app (c ⊗ x) =
      (α_ W c x).inv ≫ ((F.obj a).2.β c).hom ▷ x ≫ (α_ c W x).hom ≫ c ◁ α.hom.app x ≫
        (α_ c x t.obj).inv := fun c =>
    hT.hom_ext ((C.isCocontinuousLinear_tensorLeft c).comp (C.isCocontinuousLinear_tensorLeft W))
      ((C.isCocontinuousLinear_tensorLeft c).comp (C.isCocontinuousLinear_tensorRight t.obj))
      (fun x => α.hom.app (c ⊗ x))
      (fun x => (α_ W c x).inv ≫ ((F.obj a).2.β c).hom ▷ x ≫ (α_ c W x).hom ≫
        c ◁ α.hom.app x ≫ (α_ c x t.obj).inv)
      (fun u => α.hom.naturality (c ◁ u))
      (fun {x x'} u => by
        have hu : W ◁ u ≫ α.hom.app x' = α.hom.app x ≫ u ▷ t.obj := α.hom.naturality u
        change W ◁ (c ◁ u) ≫ _ = _ ≫ (c ◁ u) ▷ t.obj
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hu]
        simp [W])
      fun m n => by
        have h := α.hom.naturality (T.leftIso c m n).hom
        change W ◁ (T.leftIso c m n).hom ≫ α.hom.app _ =
          α.hom.app (c ⊗ (T.toFunctor.obj m).obj n) ≫ (T.leftIso c m n).hom ▷ t.obj at h
        simp only [hα] at h ⊢
        have e₁ : (T.leftIso c m n).hom ▷ t.obj ≫ (T.rightIso (c ⊙ₗ m) n t.obj).hom =
            (α_ c ((T.toFunctor.obj m).obj n) t.obj).hom ≫
              c ◁ (T.rightIso m n t.obj).hom ≫ (T.leftIso c m (n ⊙ᵣ t.obj)).hom :=
          T.leftIso_rightIso c m n t.obj
        have e₂ : c ◁ (T.toFunctor.obj m).map (t.iso n).hom ≫
              (T.leftIso c m (n ⊙ᵣ t.obj)).hom =
            (T.leftIso c m ((G.obj a).1 ⊙ₗ n)).hom ≫
              (T.toFunctor.obj (c ⊙ₗ m)).map (t.iso n).hom :=
          T.leftIso_naturality_right c m _
        refine (cancel_mono ((T.leftIso c m n).hom ▷ t.obj)).1 (h.symm.trans ?_)
        refine (cancel_mono (T.rightIso (c ⊙ₗ m) n t.obj).hom).1 ?_
        simp only [φ, W, Category.assoc, Iso.inv_hom_id, Category.comp_id, e₁,
          reassoc_of% passIso_leftIso T η a c m n, MonoidalCategory.whiskerLeft_comp,
          Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, e₂]
  let g : W ≅ t.obj := (ρ_ W).symm ≪≫ α.app (𝟙_ C.carrier) ≪≫ λ_ t.obj
  refine ⟨g, fun m n => ?_⟩
  have key : ∀ x, α.hom.app x = ((F.obj a).2.β x).hom ≫ x ◁ g.hom := fun x => by
    have h : W ◁ (ρ_ x).hom ≫ α.hom.app x =
        α.hom.app (x ⊗ 𝟙_ C.carrier) ≫ (ρ_ x).hom ▷ t.obj := α.hom.naturality (ρ_ x).hom
    rw [hl x] at h
    rw [← cancel_epi (W ◁ (ρ_ x).hom), h]
    simp [g, W]
  rw [Functor.map_comp]
  have h := key ((T.toFunctor.obj m).obj n)
  rw [hα] at h
  simp only [φ, ← Category.assoc, Iso.comp_inv_eq] at h
  rw [← Category.assoc, h, Category.assoc, ← T.rightIso_naturality_right m n g.inv]
  simp [W, MonoidalRightAction.actionHomRight]

variable {T₂ : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier
    D.carrier} (hT₂ : T₂.toBalancedFunctor.IsBalancedDeligneKellyProduct)
include hT₂

/-- The inverse of an invertible centred bimodule is centred, and the composite carries the two
centred structures to the half-braidings. -/
theorem exists_inverseCentring : ∃ η' : CenteredStructure k G F N.carrier,
    T.CarriesCentering η η' (CenteredStructure.regular k F) := by
  let t := fun a => (nonempty_translation hT₂ hT (G.obj a)).some
  choose g hg using fun a => exists_passIso_eq η hT a (t a)
  let e : ∀ a n, (G.obj a).1 ⊙ₗ n ≅ n ⊙ᵣ (F.obj a).1 := fun a n =>
    (t a).iso n ≪≫ (MonoidalRightAction.actionLeft C.carrier n).mapIso (g a).symm
  have hk : ∀ a m n, (passIso T η a m n).hom ≫ (T.toFunctor.obj m).map (e a n).hom =
      ((F.obj a).2.β ((T.toFunctor.obj m).obj n)).hom ≫ (T.rightIso m n (F.obj a).1).hom := hg
  have he : ∀ a n, (e a n).hom = ((t a).iso n).hom ≫ n ⊴ᵣ (g a).inv := fun _ _ => rfl
  let η' : CenteredStructure k G F N.carrier :=
    { iso := e
      naturality_left := fun {a a'} f n => eq_of_whisker hT₂ hT fun m => by
        refine (cancel_epi (passIso T η a m n).hom).1 ?_
        simp only [Functor.map_comp]
        rw [← reassoc_of% passIso_naturality_left T η f m n, hk a' m n, reassoc_of% hk a m n,
          ← T.rightIso_naturality_right m n (F.map f).f]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (T.rightIso m n (F.obj a').1).hom) ((F.map f).comm _)).trans
            (Category.assoc _ _ _))
      naturality_right := fun a {n n'} u => by
        simp only [he, Category.assoc, reassoc_of% (t a).naturality u,
          MonoidalRightAction.action_exchange]
      iso_left_action := fun a d n => by
        have h₁ : ((t a).iso (d ⊙ₗ n)).hom = (centreCross N (G.obj a) d n).inv ≫
            d ⊴ₗ ((t a).iso n).hom ≫ (BimoduleCategory.middle k d n (t a).obj).inv := by
          rw [(t a).iso_left_action d n, Iso.inv_hom_id_assoc]
        have h₂ : d ⊴ₗ (n ⊴ᵣ (g a).inv) ≫ (BimoduleCategory.middle k d n (F.obj a).1).inv =
            (BimoduleCategory.middle k d n (t a).obj).inv ≫ (d ⊙ₗ n) ⊴ᵣ (g a).inv := by
          rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
          exact (BimoduleCategory.middle_naturality_right d n _).symm
        have h₀ : (centreCross N (G.obj a) d n).inv =
            ((αₗ (G.obj a).1 d n).inv ≫ ((G.obj a).2.β d).hom ⊵ₗ n) ≫
              (αₗ d (G.obj a).1 n).hom :=
          rfl
        simp only [he, MonoidalLeftAction.actionHomRight_comp, h₁, h₀, Category.assoc, h₂]
      iso_right_action := fun a n c => eq_of_whisker hT₂ hT fun m => by
        let x := (T.toFunctor.obj m).obj n
        refine (cancel_epi ((F.obj a).1 ◁ (T.rightIso m n c).hom ≫
          (passIso T η a m (n ⊙ᵣ c)).hom)).1 ?_
        simp only [Category.assoc, hk a m (n ⊙ᵣ c), Functor.map_comp,
          reassoc_of% passIso_rightIso T η a m n c]
        rw [← reassoc_of% T.rightIso_naturality_middle m (e a n).hom c]
        have h₁ : (passIso T η a m n).hom ▷ c ≫ ((T.toFunctor.obj m).map (e a n).hom) ▷ c =
            (((F.obj a).2.β x).hom ≫ (T.rightIso m n (F.obj a).1).hom) ▷ c := by
          rw [← MonoidalCategory.comp_whiskerRight, hk a m n]
        have h₂ : (F.obj a).1 ◁ (T.rightIso m n c).hom ≫
              ((F.obj a).2.β ((T.toFunctor.obj m).obj (n ⊙ᵣ c))).hom =
            ((F.obj a).2.β (x ⊗ c)).hom ≫ (T.rightIso m n c).hom ▷ (F.obj a).1 :=
          (F.obj a).2.naturality (T.rightIso m n c).hom
        have h₃ : ∀ y z : C.carrier, (T.rightIso m n (y ⊗ z)).hom ≫
            (T.toFunctor.obj m).map (αᵣ n y z).hom = (α_ x y z).inv ≫
              (T.rightIso m n y).hom ▷ z ≫ (T.rightIso m (n ⊙ᵣ y) z).hom :=
          fun y z => T.rightIso_assoc m n y z
        have h₄ : x ◁ ((F.obj a).2.β c).hom ≫ (T.rightIso m n (c ⊗ (F.obj a).1)).hom =
            (T.rightIso m n ((F.obj a).1 ⊗ c)).hom ≫
              (T.toFunctor.obj m).map (n ⊴ᵣ ((F.obj a).2.β c).hom) :=
          T.rightIso_naturality_right m n _
        rw [reassoc_of% h₂, (F.obj a).2.monoidal x c]
        simp only [Category.assoc]
        change _ = (α_ _ _ c).inv ≫ _ ▷ c ≫ (T.toFunctor.obj m).map (e a n).hom ▷ c ≫ _
        rw [← h₃, reassoc_of% h₄, reassoc_of% h₁, comp_whiskerRight_assoc]
        refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
        rw [← Iso.eq_inv_comp, ← reassoc_of% h₃]
        simp only [← Functor.map_comp, Iso.hom_inv_id_assoc]
      iso_tensor := fun a b n => eq_of_whisker hT₂ hT fun m => by
        refine (cancel_epi (passIso T η (a ⊗ b) m n).hom).1 ?_
        rw [hk (a ⊗ b) m n]
        refine Eq.trans ?_ (passIso_comp_tensor T η a b m n _ _ _ _ (e b n) (e a n) (hk a m n)
          (hk b m n) (passIso_tensor T η a b m n) (μ F a b).f).symm
        exact congrArg (· ≫ (T.rightIso m n _).hom)
          ((CenteredStructure.regular k F).iso_tensor a b ((T.toFunctor.obj m).obj n)) }
  exact ⟨η', fun a m n => by
    simpa [passIso, e, η', CenteredStructure.regular] using (hk a m n).symm⟩

end BraidedDualizability.BrTensModel.Duals
