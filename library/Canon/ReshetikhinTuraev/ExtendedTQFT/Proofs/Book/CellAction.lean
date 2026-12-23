/-
The framed pure braids on the product of simple objects.
-/
import Canon.BraidRep.Basic
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Powers
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PureTensor
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Word

/-!
# Framed pure braids on tensor products

In the data of a category the product of `n` factors takes a pure tensor of objects to their tensor
product.  Morphisms of the objects to one object `W` give a morphism to the power of `W`, on which
the braid group acts.  The action of a framed pure braid on the product is the restriction of this
action, up to the scalars of the twists.

## Main definitions

* `PlanarBook.productHom K n`: the product of `n` factors.
* `PlanarBook.toPow K X i a`: its value at a pure tensor of members of a family, mapped to the
  power of `W`.
* `PlanarBook.Monodromy.operator Y b`: the operator of a monodromy on a power.

## Main results

* `PlanarBook.exists_app_halfTwist`, `PlanarBook.app_pairTwist`, `PlanarBook.app_factorTwist`: the
  half twists and the twists.
* `PlanarBook.app_cell`: the framed pure braids.
-/

universe w v u

open CategoryTheory
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

open FinSemisimpleLinCat DeligneSymMonBicat BordismPresentation ModularObjectOfCategory

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A) {P Q : FinSemisimpleLinCat.{w, v, u} k}

open MonoidalCategory in
/-- A product of invertible 2-cells, followed by morphisms of the factors. -/
theorem app_times_comp {F F' : P ⟶ A} (e₁ : 𝟙 A ≅ 𝟙 A) (e₂ : F ≅ F') {x : A} {p : P} {Y Z : A}
    (f : x ⟶ Y) (g : F'.functor.obj p ⟶ Z) :
    NatTrans.app (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso e₁ e₂) K.m).hom
        (V.box.pure x p) ≫ (timesIso K F' x p).hom ≫ (f ⊗ₘ g) =
      (timesIso K F x p).hom ≫ ((NatTrans.app e₁.hom x ≫ f) ⊗ₘ (NatTrans.app e₂.hom p ≫ g)) := by
  have h := congrArg Iso.hom (appIso_tensorHomIso_whiskerRight K e₁ e₂ x p)
  refine (congrArg (· ≫ _) h).trans ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  refine congrArg _ ((congrArg _ (Iso.inv_hom_id_assoc (timesIso K F' x p) (f ⊗ₘ g))).trans ?_)
  exact tensorHom_comp_tensorHom _ _ _ _

open MonoidalCategory in
/-- The product with an object is natural at pure tensors. -/
theorem times_map_comp (F : P ⟶ A) {x x' : A} {p p' : P} (u : x ⟶ x') (v : p ⟶ p') :
    (times K F).functor.map (V.box.pureHom u v) ≫ (timesIso K F x' p').hom =
      (timesIso K F x p).hom ≫ (u ⊗ₘ F.functor.map v) := by
  have h := congrArg K.m.functor.map (V.mapPure_natural (𝟙 A) F u v)
  rw [Functor.map_comp, Functor.map_comp] at h
  have hμ : K.m.functor.map (V.box.pureHom u (F.functor.map v)) ≫ (K.μ x' (F.functor.obj p')).inv =
      (K.μ x (F.functor.obj p)).inv ≫ (u ⊗ₘ F.functor.map v) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, K.μ_natural]
  simp only [timesIso, pairIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  refine ((reassoc_of% h) _).trans ?_
  exact congrArg _ hμ

open MonoidalCategory in
/-- The comparison of the product with a composite at a pure tensor. -/
theorem times_comp (s : P ⟶ P) (F : P ⟶ A) (x : A) (p : P) :
    K.m.functor.map (NatTrans.app (V.monoidal.tensorCompLeft A s F).hom (V.box.pure x p)) ≫
        (times K F).functor.map (V.box.mapPure (𝟙 A) s x p).hom ≫
          (timesIso K F x (s.functor.obj p)).hom =
      (timesIso K (s ≫ F) x p).hom := by
  have h := congrArg (fun e => K.m.functor.map (Iso.hom e)) (V.appIso_tensorCompLeft_pure s F x p)
  refine (congrArg (· ≫ _) h).trans ?_
  simp only [timesIso, pairIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Functor.mapIso_inv]
  have h1 : K.m.functor.map ((V.monoidal.tensorHom (𝟙 A) F).functor.map
      (V.box.mapPure (𝟙 A) s x p).inv) ≫ (times K F).functor.map (V.box.mapPure (𝟙 A) s x p).hom =
        𝟙 _ :=
    ((times K F).functor.map_comp _ _).symm.trans
      ((congrArg _ (Iso.inv_hom_id _)).trans ((times K F).functor.map_id _))
  rw [reassoc_of% h1, ← Functor.map_comp_assoc K.m.functor (V.box.mapPure (𝟙 A) F x _).inv,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

open MonoidalCategory in
/-- The half twist of two later factors. -/
theorem app_times_swap {s : P ⟶ P} {F : P ⟶ A} (h : F ≅ s ≫ F) {x : A} {p p' : P}
    (e : s.functor.obj p ≅ p') {Y Z : A} (f : x ⟶ Y) (g : F.functor.obj p' ⟶ Z) :
    NatTrans.app (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) h ≪≫
          V.monoidal.tensorCompLeft A s F) K.m ≪≫ Bicategory.associator _ _ _).hom
        (V.box.pure x p) ≫
      (times K F).functor.map (V.box.mapPure (𝟙 A) s x p ≪≫ V.pureIso (Iso.refl x) e).hom ≫
        (timesIso K F x p').hom ≫ (f ⊗ₘ g) =
      (timesIso K F x p).hom ≫
        (f ⊗ₘ (NatTrans.app h.hom p ≫ F.functor.map e.hom ≫ g)) := by
  have h1 := app_times_comp K (Iso.refl (𝟙 A)) h f (F.functor.map e.hom ≫ g) (x := x) (p := p)
  have h2 : (times K F).functor.map
      (V.box.mapPure (𝟙 A) s x p ≪≫ V.pureIso (Iso.refl x) e).hom ≫ (timesIso K F x p').hom =
      (times K F).functor.map (V.box.mapPure (𝟙 A) s x p).hom ≫
        (timesIso K F x (s.functor.obj p)).hom ≫ x ◁ F.functor.map e.hom := by
    rw [← id_tensorHom, ← times_map_comp, ← Functor.map_comp_assoc]
    rfl
  have h3 : NatTrans.app (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) h ≪≫
          V.monoidal.tensorCompLeft A s F) K.m ≪≫ Bicategory.associator _ _ _).hom
        (V.box.pure x p) =
      NatTrans.app (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) h) K.m).hom
        (V.box.pure x p) ≫
          K.m.functor.map (NatTrans.app (V.monoidal.tensorCompLeft A s F).hom (V.box.pure x p)) :=
    (Category.comp_id _).trans (K.m.functor.map_comp _ _)
  rw [reassoc_of% h2, h3, Category.assoc, reassoc_of% (times_comp K s F x p)]
  have h4 : x ◁ F.functor.map e.hom ≫ (f ⊗ₘ g) = (f ⊗ₘ (F.functor.map e.hom ≫ g)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h4]
  exact h1.trans (congrArg (fun u => (timesIso K F x p).hom ≫ (u ⊗ₘ _)) (Category.id_comp f))

open MonoidalCategory in
/-- The braiding of the first two factors is natural. -/
theorem braiding_comp_braidFirst {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {x y z W Z : C} (f : x ⟶ W) (g : y ⟶ W) (t : z ⟶ Z) :
    (α_ x y z).inv ≫ (β_ x y).hom ▷ z ≫ (α_ y x z).hom ≫ (g ⊗ₘ (f ⊗ₘ t)) =
      (f ⊗ₘ (g ⊗ₘ t)) ≫ (BraidRep.braidFirst W Z).hom := by
  have h : (β_ x y).hom ▷ z ≫ ((g ⊗ₘ f) ⊗ₘ t) = ((f ⊗ₘ g) ⊗ₘ t) ≫ (β_ W W).hom ▷ Z := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]
  rw [BraidRep.braidFirst_hom, ← associator_naturality, reassoc_of% h,
    associator_inv_naturality_assoc]

variable (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The product of `n` factors in the data of a category. -/
abbrev productHom (n : ℕ) : powerCat V A n ⟶ A :=
  product (data K θ adjm adje tA t₂ t₁) n

open MonoidalCategory in
/-- The value of the product at a pure tensor of members of a family, mapped to the power of an
object by morphisms of the members. -/
def toPow {J : Type*} (X : J → A) {W : A} (i : ∀ a, X a ⟶ W) : ∀ {n : ℕ} (a : Fin n → J),
    (productHom K θ adjm adje tA t₂ t₁ n).functor.obj (powerPure V fun j => X (a j)) ⟶
      BraidRep.tensorPow W n
  | 0, _ => K.ν.inv
  | n + 1, a => (timesIso K (productHom K θ adjm adje tA t₂ t₁ n) (X (a 0))
      (powerPure V fun j => X (a j.succ))).hom ≫ (i (a 0) ⊗ₘ toPow X i fun j => a j.succ)

variable {J : Type*} {X : J → A} {W : A} (i : ∀ a, X a ⟶ W) {c : J → k}
  (hc : ∀ a, θ.hom.app (X a) = c a • 𝟙 (X a))

open MonoidalCategory in
/-- A 2-cell on the last factors at a pure tensor. -/
theorem app_lift {n : ℕ} (a : Fin (n + 1) → J) :
    let F := productHom K θ adjm adje tA t₂ t₁ n
    let F' := productHom K θ adjm adje tA t₂ t₁ (n + 1)
    ∀ b : F ≅ F,
      let b' : F' ≅ F' := lift (data K θ adjm adje tA t₂ t₁) b
      NatTrans.app b'.hom (powerPure V fun j => X (a j)) ≫ toPow K θ adjm adje tA t₂ t₁ X i a =
        (timesIso K F (X (a 0)) (powerPure V fun j => X (a j.succ))).hom ≫ (i (a 0) ⊗ₘ
          (NatTrans.app b.hom (powerPure V fun j => X (a j.succ)) ≫
            toPow K θ adjm adje tA t₂ t₁ X i fun j => a j.succ)) := by
  intro F F' b b'
  refine (app_times_comp K (Iso.refl (𝟙 A)) b (i (a 0)) _).trans ?_
  exact congrArg (fun u => (timesIso K F (X (a 0)) (powerPure V fun j => X (a j.succ))).hom ≫
    (u ⊗ₘ _)) (Category.id_comp (i (a 0)))

include hc in
/-- The twist of a factor at a pure tensor. -/
theorem app_factorTwist [MonoidalPreadditive A] [MonoidalLinear k A] :
    ∀ {n : ℕ} (j : Fin n) (a : Fin n → J),
      let F := productHom K θ adjm adje tA t₂ t₁ n
      let b : F ≅ F := factorTwist (data K θ adjm adje tA t₂ t₁) n j
      NatTrans.app b.hom (powerPure V fun j => X (a j)) ≫ toPow K θ adjm adje tA t₂ t₁ X i a =
        c (a j) • toPow K θ adjm adje tA t₂ t₁ X i a
  | n + 1, j, a => by
    intro F b
    let F' := productHom K θ adjm adje tA t₂ t₁ n
    induction j using Fin.cases with
    | zero =>
      refine (app_times_comp K (twistCell θ) (Iso.refl F') (i (a 0)) _).trans ?_
      have h1 : NatTrans.app (twistCell θ).hom (X (a 0)) ≫ i (a 0) = c (a 0) • i (a 0) :=
        (congrArg (· ≫ i (a 0)) (hc (a 0))).trans
          ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _)))
      rw [h1, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        Linear.comp_smul, ← MonoidalCategory.tensorHom_def]
      refine congrArg (fun u => c (a 0) • ((timesIso K F' (X (a 0)) _).hom ≫
        MonoidalCategory.tensorHom (i (a 0)) u)) ?_
      exact Category.id_comp _
    | succ j =>
      refine (app_lift K θ adjm adje tA t₂ t₁ i a _).trans ?_
      rw [app_factorTwist j fun j => a j.succ, MonoidalCategory.tensorHom_def,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def]
      rfl

open MonoidalCategory in
/-- The map to the power of an object, with two factors taken off. -/
theorem toPow_eq {n : ℕ} (a : Fin (n + 2) → J) :
    toPow K θ adjm adje tA t₂ t₁ X i a =
      (timesIso₂ K (productHom K θ adjm adje tA t₂ t₁ n) (X (a 0)) (X (a 1))
        (powerPure V fun j => X (a j.succ.succ))).hom ≫ (i (a 0) ⊗ₘ (i (a 1) ⊗ₘ
          toPow K θ adjm adje tA t₂ t₁ X i fun j => a j.succ.succ)) := by
  simp only [timesIso₂, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rfl

/-- The half twist of two neighbours at a pure tensor. -/
theorem exists_app_halfTwist : ∀ {n : ℕ} (j : Fin n) (a a' : Fin (n + 1) → J)
    (_ : a' = a ∘ Equiv.swap j.castSucc j.succ),
    let F := productHom K θ adjm adje tA t₂ t₁ (n + 1)
    let s : powerCat V A (n + 1) ⟶ powerCat V A (n + 1) := swap (data K θ adjm adje tA t₂ t₁) n j
    let h : F ≅ s ≫ F := halfTwist (data K θ adjm adje tA t₂ t₁) n j
    ∃ e : s.functor.obj (powerPure V fun j => X (a j)) ≅ powerPure V fun j => X (a' j),
      NatTrans.app h.hom (powerPure V fun j => X (a j)) ≫ F.functor.map e.hom ≫
        toPow K θ adjm adje tA t₂ t₁ X i a' =
      toPow K θ adjm adje tA t₂ t₁ X i a ≫ (BraidRep.gen W n j).hom
  | n + 1, j, a, a', ha => by
    intro F s h
    induction j using Fin.cases with
    | zero =>
      obtain rfl : a' = Fin.cons (a 1) (Fin.cons (a 0) fun j => a j.succ.succ) := by
        subst ha
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · refine Fin.cases ?_ (fun j => ?_) j
          · simp
          · exact congrArg a (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
              fun e => Fin.succ_ne_zero j (Fin.succ_injective _ e))
      let F' := productHom K θ adjm adje tA t₂ t₁ n
      let p := powerPure V fun j => X (a j.succ.succ)
      let e := swapPure V (X (a 0)) (X (a 1)) p
      refine ⟨e, ?_⟩
      have h1 := congrArg Iso.hom
        (appIso_halfTwistFirst K θ adjm adje tA t₂ t₁ F' (X (a 0)) (X (a 1)) p)
      have h2 : F.functor.map e.hom ≫ toPow K θ adjm adje tA t₂ t₁ X i
            (Fin.cons (a 1) (Fin.cons (a 0) fun j => a j.succ.succ) : Fin (n + 2) → J) =
          (times K (times K F')).functor.map (swapPure V (X (a 0)) (X (a 1)) p).hom ≫
            (timesIso₂ K F' (X (a 1)) (X (a 0)) p).hom ≫
              MonoidalCategory.tensorHom (i (a 1)) (MonoidalCategory.tensorHom (i (a 0))
                (toPow K θ adjm adje tA t₂ t₁ X i fun j => a j.succ.succ)) :=
        congrArg _ (toPow_eq K θ adjm adje tA t₂ t₁ i _)
      refine (congrArg₂ (· ≫ ·) h1 h2).trans ?_
      have h3 {a b b' b'' c d e z : A} (T : a ≅ b) (u : b ⟶ b') (v : b' ⟶ b'') (w : b'' ⟶ c)
          (T' : d ≅ c) (S : e ≅ d) (f : c ⟶ z) :
          (T.hom ≫ u ≫ v ≫ w ≫ T'.inv ≫ S.inv) ≫ S.hom ≫ T'.hom ≫ f = T.hom ≫ u ≫ v ≫ w ≫ f := by
        simp
      refine (h3 (timesIso₂ K F' (X (a 0)) (X (a 1)) p) _ _ _ (timesIso₂ K F' (X (a 1)) (X (a 0)) p)
        ((times K (times K F')).functor.mapIso (swapPure V (X (a 0)) (X (a 1)) p)) _).trans ?_
      rw [toPow_eq]
      exact (congrArg _ (braiding_comp_braidFirst _ _ _)).trans (Category.assoc _ _ _).symm
    | succ j =>
      let b : Fin (n + 1) → J := (fun j => a j.succ) ∘ Equiv.swap j.castSucc j.succ
      obtain rfl : a' = Fin.cons (a 0) b := by
        subst ha
        funext l
        refine Fin.cases ?_ (fun l => ?_) l
        · exact congrArg a (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j.castSucc).symm
            (Fin.succ_ne_zero _).symm)
        · exact congrArg a ((Fin.succ_injective _).swap_apply j.castSucc j.succ l)
      let F' := productHom K θ adjm adje tA t₂ t₁ (n + 1)
      let s' : powerCat V A (n + 1) ⟶ powerCat V A (n + 1) :=
        swap (data K θ adjm adje tA t₂ t₁) n j
      let h' : F' ≅ s' ≫ F' := halfTwist (data K θ adjm adje tA t₂ t₁) n j
      obtain ⟨e, he⟩ := exists_app_halfTwist j (fun j => a j.succ) b rfl
      refine ⟨V.box.mapPure (𝟙 A) s' (X (a 0)) (powerPure V fun j => X (a j.succ)) ≪≫
        V.pureIso (Iso.refl (X (a 0))) e, ?_⟩
      refine (app_times_swap K h' e (i (a 0)) (toPow K θ adjm adje tA t₂ t₁ X i b)).trans ?_
      refine (congrArg (fun u => (timesIso K F' (X (a 0)) _).hom ≫
        MonoidalCategory.tensorHom (i (a 0)) u) he).trans ?_
      rw [← MonoidalCategory.tensorHom_comp_whiskerLeft]
      exact (Category.assoc _ _ _).symm

open MonoidalCategory in
include hc in
/-- The twist of the tensor product of two members, before the maps to the object. -/
theorem twist_comp_braidFirst [MonoidalPreadditive A] [MonoidalLinear k A]
    (hθ : TensorCat.IsTwist θ) (a b : J) {z Z : A} (t : z ⟶ Z) :
    (α_ (X a) (X b) z).inv ≫ θ.hom.app (X a ⊗ X b) ▷ z ≫ (α_ (X a) (X b) z).hom ≫
        (i a ⊗ₘ (i b ⊗ₘ t)) =
      (c a * c b) • ((i a ⊗ₘ (i b ⊗ₘ t)) ≫ (BraidRep.braidFirst W Z).hom ≫
        (BraidRep.braidFirst W Z).hom) := by
  have h : θ.hom.app (X a ⊗ X b) = (c a * c b) • ((β_ (X a) (X b)).hom ≫ (β_ (X b) (X a)).hom) := by
    rw [hθ, hc, hc, MonoidalCategory.tensorHom_def]
    simp [smul_smul, mul_comm]
  have h1 := braiding_comp_braidFirst (i a) (i b) t
  have h2 := braiding_comp_braidFirst (i b) (i a) t
  rw [h]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    comp_whiskerRight, Category.assoc]
  congr 1
  rw [← Iso.hom_inv_id_assoc (α_ (X b) (X a) z) ((β_ (X b) (X a)).hom ▷ z ≫ _), h2, reassoc_of% h1]

include hc in
/-- The twist of the product of two neighbours at a pure tensor. -/
theorem app_pairTwist [MonoidalPreadditive A] [MonoidalLinear k A] (hθ : TensorCat.IsTwist θ) :
    ∀ {n : ℕ} (j : Fin n) (a : Fin (n + 1) → J),
      let F := productHom K θ adjm adje tA t₂ t₁ (n + 1)
      let b : F ≅ F := pairTwist (data K θ adjm adje tA t₂ t₁) n j
      NatTrans.app b.hom (powerPure V fun j => X (a j)) ≫ toPow K θ adjm adje tA t₂ t₁ X i a =
        (c (a j.castSucc) * c (a j.succ)) • (toPow K θ adjm adje tA t₂ t₁ X i a ≫
          (BraidRep.gen W n j).hom ≫ (BraidRep.gen W n j).hom)
  | n + 1, j, a => by
    intro F b
    induction j using Fin.cases with
    | zero =>
      let F' := productHom K θ adjm adje tA t₂ t₁ n
      let p := powerPure V fun j => X (a j.succ.succ)
      have h1 := congrArg Iso.hom
        (appIso_pairTwistFirst K θ adjm adje tA t₂ t₁ F' (X (a 0)) (X (a 1)) p)
      rw [toPow_eq]
      refine (congrArg (· ≫ _) h1).trans ?_
      have h3 {a b b' b'' z : A} (T : a ≅ b) (u : b ⟶ b') (v : b' ⟶ b'') (w : b'' ⟶ b)
          (f : b ⟶ z) :
          (T.hom ≫ u ≫ v ≫ w ≫ T.inv) ≫ T.hom ≫ f = T.hom ≫ u ≫ v ≫ w ≫ f := by
        simp
      refine (h3 (timesIso₂ K F' (X (a 0)) (X (a 1)) p) _ _ _ _).trans ?_
      refine (congrArg _ (twist_comp_braidFirst θ i hc hθ (a 0) (a 1) _)).trans ?_
      refine (Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ ?_)
      exact (Category.assoc _ _ _).symm
    | succ j =>
      refine (app_lift K θ adjm adje tA t₂ t₁ i a _).trans ?_
      rw [app_pairTwist hθ j fun j => a j.succ, MonoidalCategory.tensorHom_def,
        MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def, ← MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.whiskerLeft_comp]
      exact congrArg _ (Category.assoc _ _ _).symm

section Monodromy

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] (Y : C) {n : ℕ}

/-- The operator on the power of an object of the word of a monodromy read backwards. -/
def Monodromy.operator (b : Monodromy n) :
    BraidRep.tensorPow Y (n + 1) ≅ BraidRep.tensorPow Y (n + 1) :=
  BraidRep.rep Y (n + 1) (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk b.word.reverse))

/-- The operator of a word of one positive letter is the half twist. -/
theorem rep_letter (j : Fin n) : BraidRep.rep Y (n + 1) (Braid.BraidGroup.mk (n + 1)
    (FreeGroup.mk [Monodromy.letter j true])) = BraidRep.gen Y n j :=
  Braid.BraidGroup.lift_σ (n := n + 1) (BraidRep.gen Y n) (BraidRep.gen_comm Y n)
    (BraidRep.gen_braid Y n) j

/-- A twist of one factor has no crossings. -/
theorem operator_twist (j : Fin (n + 1)) :
    (Monodromy.twist j).operator Y = Iso.refl (BraidRep.tensorPow Y (n + 1)) := by
  rw [Monodromy.operator, Monodromy.word, List.reverse_nil, ← FreeGroup.one_eq_mk, map_one, map_one]
  rfl

/-- The operator of a full turn of two neighbours is the square of the half twist. -/
theorem operator_pair (j : Fin n) :
    (Monodromy.pair j).operator Y = BraidRep.gen Y n j ≪≫ BraidRep.gen Y n j := by
  rw [Monodromy.operator, Monodromy.word, List.reverse_cons, List.reverse_singleton,
    ← FreeGroup.mul_mk, map_mul, map_mul, rep_letter]
  rfl

/-- The operators of monodromies compose in the order of the 2-cells. -/
theorem operator_comp (b b' : Monodromy n) :
    (Monodromy.comp b b').operator Y = b.operator Y ≪≫ b'.operator Y := by
  rw [Monodromy.operator, Monodromy.word, List.reverse_append, ← FreeGroup.mul_mk, map_mul, map_mul]
  rfl

/-- The operator of the inverse. -/
theorem operator_inv (b : Monodromy n) : (Monodromy.inv b).operator Y = (b.operator Y).symm := by
  have h : (FreeGroup.invRev b.word).reverse = FreeGroup.invRev b.word.reverse := by
    simp [FreeGroup.invRev]
  rw [Monodromy.operator, Monodromy.word, h, ← FreeGroup.inv_mk, map_inv, map_inv]
  rfl

/-- The operator of a conjugate. -/
theorem operator_conj (j : Fin n) (b : Monodromy n) :
    (Monodromy.conj j b).operator Y =
      BraidRep.gen Y n j ≪≫ b.operator Y ≪≫ (BraidRep.gen Y n j).symm := by
  have h : FreeGroup.mk [Monodromy.letter j false] =
      (FreeGroup.mk [Monodromy.letter j true])⁻¹ := by
    rw [FreeGroup.inv_mk]
    rfl
  rw [Monodromy.operator, Monodromy.word, List.reverse_cons, List.reverse_append,
    List.reverse_singleton, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, map_mul,
    map_mul, h, map_inv, map_inv, rep_letter]
  rfl

end Monodromy

/-- A conjugate, followed by a morphism through which the conjugating isomorphism passes. -/
theorem conj_comp {C : Type*} [Category* C] [Preadditive C] [Linear k C] {x y z w : C} (H : x ≅ y)
    {B : y ⟶ y} {E : y ⟶ z} {B' : z ⟶ z} {T : x ⟶ w} {T' : z ⟶ w} {G R : w ≅ w} {s : k}
    (he : H.hom ≫ E ≫ T' = T ≫ G.hom) (hn : B ≫ E = E ≫ B') (h : B' ≫ T' = s • (T' ≫ R.hom)) :
    (H.hom ≫ B ≫ H.inv) ≫ T = s • (T ≫ (G ≪≫ R ≪≫ G.symm).hom) := by
  have hT : H.inv ≫ T = E ≫ T' ≫ G.inv := by
    rw [Iso.inv_comp_eq, reassoc_of% he, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, hT, reassoc_of% hn, reassoc_of% h]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% he]

include hc in
/-- **A framed pure braid at a pure tensor** acts by the operator of its word and by the twists of
its framings. -/
theorem app_cell [MonoidalPreadditive A] [MonoidalLinear k A] (hθ : TensorCat.IsTwist θ)
    (h0 : ∀ a, c a ≠ 0) {n : ℕ} (b : Monodromy n) (a : Fin (n + 1) → J) :
    let F := productHom K θ adjm adje tA t₂ t₁ (n + 1)
    let f : F ≅ F := b.cell (data K θ adjm adje tA t₂ t₁)
    NatTrans.app f.hom (powerPure V fun j => X (a j)) ≫ toPow K θ adjm adje tA t₂ t₁ X i a =
      (∏ j, c (a j) ^ b.framing j) • (toPow K θ adjm adje tA t₂ t₁ X i a ≫ (b.operator W).hom) := by
  intro F f
  have hs (a : Fin (n + 1) → J) (j) : ∏ l, c (a l) ^ (Pi.single j (1 : ℤ) : Fin (n + 1) → ℤ) l =
      c (a j) := by
    rw [Finset.prod_eq_single j (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zpow_zero])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, zpow_one]
  have hm (a : Fin (n + 1) → J) (f g : Fin (n + 1) → ℤ) : ∏ l, c (a l) ^ (f + g) l =
      (∏ l, c (a l) ^ f l) * ∏ l, c (a l) ^ g l := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ => zpow_add₀ (h0 _) _ _
  induction b generalizing a with
  | twist j =>
    refine (app_factorTwist K θ adjm adje tA t₂ t₁ i hc j a).trans ?_
    rw [Monodromy.framing, hs, operator_twist, Iso.refl_hom, Category.comp_id]
  | pair j =>
    refine (app_pairTwist K θ adjm adje tA t₂ t₁ i hc hθ j a).trans ?_
    rw [Monodromy.framing, hm, hs, hs, operator_pair]
    rfl
  | comp b b' hb hb' =>
    let g : F ≅ F := b.cell (data K θ adjm adje tA t₂ t₁)
    let g' : F ≅ F := b'.cell (data K θ adjm adje tA t₂ t₁)
    have h : NatTrans.app g.hom (powerPure V fun j => X (a j)) ≫
        toPow K θ adjm adje tA t₂ t₁ X i a = _ := hb a
    have h' : NatTrans.app g'.hom (powerPure V fun j => X (a j)) ≫
        toPow K θ adjm adje tA t₂ t₁ X i a = _ := hb' a
    refine (Category.assoc (NatTrans.app g.hom (powerPure V fun j => X (a j))) _ _).trans ?_
    rw [h', Linear.comp_smul, reassoc_of% h, Monodromy.framing, hm, operator_comp, Iso.trans_hom,
      Linear.smul_comp, smul_smul, mul_comm, Category.assoc]
  | inv b hb =>
    let g : F ≅ F := b.cell (data K θ adjm adje tA t₂ t₁)
    have h : NatTrans.app g.hom (powerPure V fun j => X (a j)) ≫
        toPow K θ adjm adje tA t₂ t₁ X i a = _ := hb a
    have hf : ∏ l, c (a l) ^ (-b.framing) l = (∏ l, c (a l) ^ b.framing l)⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun l _ => zpow_neg _ _
    have hne : ∏ l, c (a l) ^ b.framing l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (h0 _)
    refine (Iso.inv_comp_eq (appIso g (powerPure V fun j => X (a j)))).2 ?_
    rw [Linear.comp_smul, Monodromy.framing, hf, operator_inv, Iso.symm_hom]
    refine Eq.trans ?_ (congrArg (fun u => (∏ l, c (a l) ^ b.framing l)⁻¹ • u)
      ((congrArg (· ≫ (b.operator W).inv) h).symm.trans (Category.assoc _ _ _)))
    rw [Linear.smul_comp, smul_smul, inv_mul_cancel₀ hne, one_smul, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  | conj j b hb =>
    let g : F ≅ F := b.cell (data K θ adjm adje tA t₂ t₁)
    obtain ⟨e, he⟩ := exists_app_halfTwist K θ adjm adje tA t₂ t₁ i j a
      (a ∘ Equiv.swap j.castSucc j.succ) rfl
    have h : NatTrans.app g.hom (powerPure V fun l => X ((a ∘ Equiv.swap j.castSucc j.succ) l)) ≫
        toPow K θ adjm adje tA t₂ t₁ X i (a ∘ Equiv.swap j.castSucc j.succ) = _ :=
      hb (a ∘ Equiv.swap j.castSucc j.succ)
    let s : powerCat V A (n + 1) ⟶ powerCat V A (n + 1) := swap (data K θ adjm adje tA t₂ t₁) n j
    let t : F ≅ s ≫ F := halfTwist (data K θ adjm adje tA t₂ t₁) n j
    have hn : NatTrans.app g.hom (s.functor.obj (powerPure V fun l => X (a l))) ≫
        F.functor.map e.hom = F.functor.map e.hom ≫ NatTrans.app g.hom _ :=
      (NatTrans.naturality g.hom e.hom).symm
    have hf : ∏ l, c ((a ∘ Equiv.swap j.castSucc j.succ) l) ^ b.framing l =
        ∏ l, c (a l) ^ (Monodromy.conj j b).framing l := by
      rw [← Equiv.prod_comp (Equiv.swap j.castSucc j.succ)]
      exact Finset.prod_congr rfl fun l _ => by
        rw [Function.comp_apply, Equiv.swap_apply_self, Monodromy.framing, Function.comp_apply]
    rw [← hf, operator_conj]
    exact conj_comp (appIso t (powerPure V fun l => X (a l))) he hn h

end FurtherProofs.PlanarBook

end
