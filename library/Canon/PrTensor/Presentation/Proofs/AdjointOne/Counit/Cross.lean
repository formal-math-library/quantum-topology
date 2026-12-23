/-
Crossing the first algebra past a horizontal composite with its identity bimodule.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.InducedTarget
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Restriction

/-!
# Crossing past the pairings of the unit

In a horizontal composite of the identity bimodule of `C₁` with `N`, the images of `C₁` in the two
composites act on the pairings of the unit by pairing, so they cross them.

* `BraidedDualizability.AdjointOne.cross`: the crossing.
* `BraidedDualizability.AdjointOne.cross_objLeftIso`,
  `BraidedDualizability.AdjointOne.cross_objRightIso`: it commutes with the second algebras.
* `BraidedDualizability.AdjointOne.cross_tensor`: the crossing of a product.
* `BraidedDualizability.AdjointOne.cross_middle`: it respects the middle isomorphisms.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}
  {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}

section Pair

variable {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (n : HorizontalComposition γ γ' M N Z)

/-- The comparison at a product is that of the factors, one after the other. -/
theorem rightIso_product (m : M.carrier) (x : N.carrier) {q q' r : D₁.carrier × D₂.carrier}
    (f : q ⊗ q' ⟶ r) :
    (αᵣ _ _ _).hom ≫ (n.rightIso m x q).hom ⊵ᵣ γ'.proj.obj q' ≫
        (n.rightIso (m ⊙ᵣ q.1) (x ⊙ᵣ q.2) q').hom ≫
          (n.toFunctor.map ((αᵣ m q.1 q'.1).inv ≫ m ⊴ᵣ f.1)).app _ ≫
            (n.toFunctor.obj _).map ((αᵣ x q.2 q'.2).inv ≫ x ⊴ᵣ f.2) =
      (n.toFunctor.obj m).obj x ⊴ᵣ (μ γ'.proj q q' ≫ γ'.proj.map f) ≫
        (n.rightIso m x r).hom := by
  have hn := n.rightIso_naturality (𝟙 m) (𝟙 x) f
  simp at hn
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, hn,
    ← cancel_epi ((n.toFunctor.obj m).obj x ⊴ᵣ δ γ'.proj q q'),
    ← MonoidalRightAction.actionHomRight_comp_assoc _ (δ γ'.proj q q'),
    Functor.Monoidal.δ_μ, MonoidalRightAction.actionHomRight_id, Category.id_comp,
    ← reassoc_of% (n.rightIso_assoc m x q q')]
  refine congrArg (_ ≫ ·) ?_
  have key : ∀ {F G H : N.carrier ⥤ Z.carrier} (t : F ≅ G) (s : F ⟶ H) {a b c : N.carrier}
      (e : a ≅ b) (h : a ⟶ c),
      t.hom.app a ≫ G.map e.hom ≫ (t.inv ≫ s).app b ≫ H.map (e.inv ≫ h) =
        s.app a ≫ H.map h := by
    intro F G H t s a b c e h
    simp only [← NatTrans.naturality_assoc]
    simp
  rw [Functor.map_comp]
  exact key (n.toFunctor.mapIso (αᵣ m q.1 q'.1)) _ (αᵣ x q.2 q'.2) _

/-- The right comparison is natural in both paired objects at once. -/
theorem rightIso_naturality_both {m m' : M.carrier} (g : m ⟶ m') {x x' : N.carrier} (h : x ⟶ x')
    (q : D₁.carrier × D₂.carrier) :
    ((n.toFunctor.map g).app x ≫ (n.toFunctor.obj m').map h) ⊵ᵣ γ'.proj.obj q ≫
        (n.rightIso m' x' q).hom =
      (n.rightIso m x q).hom ≫ (n.toFunctor.map (g ⊵ᵣ q.1)).app _ ≫
        (n.toFunctor.obj _).map (h ⊵ᵣ q.2) := by
  have hn := n.rightIso_naturality g h (𝟙 q)
  simp at hn
  simpa using hn

/-- The comparison at a product is that of the factors, one after the other, on the source. -/
theorem leftIso_product (m : M.carrier) (x : N.carrier) {p p' r : C₁.carrier × C₂.carrier}
    (f : p ⊗ p' ⟶ r) :
    (αₗ _ _ _).inv ≫ (μ γ.proj p p' ≫ γ.proj.map f) ⊵ₗ (n.toFunctor.obj m).obj x ≫
        (n.leftIso r m x).hom =
      γ.proj.obj p ⊴ₗ (n.leftIso p' m x).hom ≫ (n.leftIso p (p'.1 ⊙ₗ m) (p'.2 ⊙ₗ x)).hom ≫
        (n.toFunctor.map ((αₗ p.1 p'.1 m).inv ≫ f.1 ⊵ₗ m)).app _ ≫
          (n.toFunctor.obj _).map ((αₗ p.2 p'.2 x).inv ≫ f.2 ⊵ₗ x) := by
  let z := (n.toFunctor.obj m).obj x
  have hn := n.leftIso_naturality f (𝟙 m) (𝟙 x)
  simp at hn
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, hn,
    ← cancel_epi (αₗ (γ.proj.obj p) (γ.proj.obj p') z).hom, Iso.hom_inv_id_assoc,
    ← cancel_epi (δ γ.proj p p' ⊵ₗ z),
    ← MonoidalLeftAction.comp_actionHomLeft_assoc (δ γ.proj p p'),
    Functor.Monoidal.δ_μ, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
    ← reassoc_of% (n.leftIso_assoc p p' m x)]
  refine congrArg (_ ≫ ·) ?_
  have key : ∀ {F G H : N.carrier ⥤ Z.carrier} (t : F ≅ G) (s : F ⟶ H) {a b c : N.carrier}
      (e : a ≅ b) (h : a ⟶ c),
      t.hom.app a ≫ G.map e.hom ≫ (t.inv ≫ s).app b ≫ H.map (e.inv ≫ h) =
        s.app a ≫ H.map h := by
    intro F G H t s a b c e h
    simp only [← NatTrans.naturality_assoc]
    simp
  rw [Functor.map_comp]
  exact (key (n.toFunctor.mapIso (αₗ p.1 p'.1 m)) _ (αₗ p.2 p'.2 x) _).symm

/-- The left comparison is natural in both paired objects at once. -/
theorem leftIso_naturality_both (p : C₁.carrier × C₂.carrier) {m m' : M.carrier} (g : m ⟶ m')
    {x x' : N.carrier} (h : x ⟶ x') :
    γ.proj.obj p ⊴ₗ ((n.toFunctor.map g).app x ≫ (n.toFunctor.obj m').map h) ≫
        (n.leftIso p m' x').hom =
      (n.leftIso p m x).hom ≫ (n.toFunctor.map (p.1 ⊴ₗ g)).app _ ≫
        (n.toFunctor.obj _).map (p.2 ⊴ₗ h) := by
  have hn := n.leftIso_naturality (𝟙 p) g h
  simp at hn
  simpa using hn

/-- Acting by the image of the first algebra on a pairing, on the source. -/
def leftAt (c : C₁.carrier) (m : M.carrier) (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊙ₗ (n.toFunctor.obj m).obj x ≅
      (n.toFunctor.obj (c ⊙ₗ m)).obj x :=
  n.leftIso (c, 𝟙_ C₂.carrier) m x ≪≫ (n.toFunctor.obj _).mapIso (λₗ x)

/-- Acting by the image of the first algebra on a pairing, on the target. -/
def rightAt (m : M.carrier) (x : N.carrier) (c : D₁.carrier) :
    (n.toFunctor.obj m).obj x ⊙ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≅
      (n.toFunctor.obj (m ⊙ᵣ c)).obj x :=
  n.rightIso m x (c, 𝟙_ D₂.carrier) ≪≫ (n.toFunctor.obj _).mapIso (ρᵣ x)

/-- The action of the first source algebra on a pairing, unfolded. -/
theorem leftAt_hom (c : C₁.carrier) (m : M.carrier) (x : N.carrier) :
    (leftAt n c m x).hom =
      (n.leftIso (c, 𝟙_ C₂.carrier) m x).hom ≫ (n.toFunctor.obj _).map (λₗ x).hom :=
  rfl

/-- The action of the first target algebra on a pairing, unfolded. -/
theorem rightAt_hom (m : M.carrier) (x : N.carrier) (c : D₁.carrier) :
    (rightAt n m x c).hom =
      (n.rightIso m x (c, 𝟙_ D₂.carrier)).hom ≫ (n.toFunctor.obj _).map (ρᵣ x).hom :=
  rfl

/-- The action of the first source algebra is natural in the first paired object. -/
theorem leftAt_naturality_fst (c : C₁.carrier) {m m' : M.carrier} (g : m ⟶ m') (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (n.toFunctor.map g).app x ≫ (leftAt n c m' x).hom =
      (leftAt n c m x).hom ≫ (n.toFunctor.map (c ⊴ₗ g)).app x := by
  have h := leftIso_naturality_both n (c, 𝟙_ C₂.carrier) g (𝟙 x)
  simp at h
  rw [leftAt_hom, leftAt_hom, reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The action of the first target algebra is natural in the first paired object. -/
theorem rightAt_naturality_fst {m m' : M.carrier} (g : m ⟶ m') (x : N.carrier) (c : D₁.carrier) :
    (n.toFunctor.map g).app x ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫ (rightAt n m' x c).hom =
      (rightAt n m x c).hom ≫ (n.toFunctor.map (g ⊵ᵣ c)).app x := by
  have h := rightIso_naturality_both n g (𝟙 x) (c, 𝟙_ D₂.carrier)
  simp at h
  rw [rightAt_hom, rightAt_hom, reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The two orders of acting on the target by the first and the second algebra. -/
theorem rightAt_exchange (m : M.carrier) (x : N.carrier) (c : D₁.carrier) (d : D₂.carrier) :
    (n.toFunctor.obj m).obj x ⊴ᵣ (factorExchange γ' c d).hom ≫ (αᵣ _ _ _).hom ≫
        (objRightIso n m x d).hom ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫
          (rightAt n m (x ⊙ᵣ d) c).hom =
      (αᵣ _ _ _).hom ≫ (rightAt n m x c).hom ⊵ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d) ≫
        (objRightIso n (m ⊙ᵣ c) x d).hom := by
  let q : D₁.carrier × D₂.carrier := (c, 𝟙_ D₂.carrier)
  let q' : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, d)
  let f₁ : q ⊗ q' ⟶ ((c, d) : D₁.carrier × D₂.carrier) := (ρ_ c).hom ×ₘ (λ_ d).hom
  let f₂ : q' ⊗ q ⟶ ((c, d) : D₁.carrier × D₂.carrier) := (λ_ c).hom ×ₘ (ρ_ d).hom
  have h₁ := rightIso_product n m x f₁
  have h₂ := rightIso_product n m x f₂
  have hs : (factorExchange γ' c d).hom ≫ μ γ'.proj q' q ≫ γ'.proj.map f₂ =
      μ γ'.proj q q' ≫ γ'.proj.map f₁ := by
    simp only [factorExchange, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.μIso_inv, Functor.mapIso_hom, Category.assoc]
    erw [Functor.Monoidal.δ_μ_assoc]
    rw [← Functor.map_comp]
    refine congrArg (_ ≫ γ'.proj.map ·) (Prod.ext ?_ ?_) <;>
      simp [f₁, f₂, q, q', pairSwap, Iso.prod]
  let z := (n.toFunctor.obj m).obj x
  have hA : (αᵣ z _ _).hom ≫ (objRightIso n m x d).hom ⊵ᵣ γ'.proj.obj q ≫
      (rightAt n m (x ⊙ᵣ d) c).hom =
        z ⊴ᵣ (μ γ'.proj q' q ≫ γ'.proj.map f₂) ≫ (n.rightIso m x (c, d)).hom := by
    rw [← h₂]
    refine congrArg (_ ≫ ·) ?_
    have hρ := rightIso_naturality_both n (ρᵣ[D₁.carrier] m).hom (𝟙 (x ⊙ᵣ d)) q
    simp at hρ
    rw [objRightIso_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [rightAt_hom, reassoc_of% hρ]
    refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
      (congrArg (fun t ↦ (n.toFunctor.map t).app _) ?_) (congrArg (n.toFunctor.obj _).map ?_))
    · simp [f₂, q, q']
    · simp [f₂, q, q']
  have hB : (αᵣ z _ _).hom ≫ (rightAt n m x c).hom ⊵ᵣ γ'.proj.obj q' ≫
      (objRightIso n (m ⊙ᵣ c) x d).hom =
        z ⊴ᵣ (μ γ'.proj q q' ≫ γ'.proj.map f₁) ≫ (n.rightIso m x (c, d)).hom := by
    rw [← h₁]
    refine congrArg (_ ≫ ·) ?_
    have hρ := rightIso_naturality_both n (𝟙 (m ⊙ᵣ c)) (ρᵣ[D₂.carrier] x).hom q'
    simp at hρ
    rw [objRightIso_hom, rightAt_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [reassoc_of% hρ, NatTrans.naturality]
    refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
      (congrArg (fun t ↦ (n.toFunctor.map t).app _) ?_) (congrArg (n.toFunctor.obj _).map ?_))
    · simp [f₁, q, q']
    · simp [f₁, q, q']
  refine (congrArg (_ ≫ ·) hA).trans (Eq.trans ?_ hB.symm)
  rw [← hs, MonoidalRightAction.actionHomRight_comp _ (factorExchange γ' c d).hom, Category.assoc]

/-- Acting by the image of the second algebra on a pairing, on the source. -/
def objLeftIso (d : C₂.carrier) (m : M.carrier) (x : N.carrier) :
    γ.proj.obj (𝟙_ C₁.carrier, d) ⊙ₗ (n.toFunctor.obj m).obj x ≅
      (n.toFunctor.obj m).obj (d ⊙ₗ x) :=
  n.leftIso (𝟙_ C₁.carrier, d) m x ≪≫ (n.toFunctor.mapIso (λₗ m)).app _

/-- The action of the second source algebra on a pairing, unfolded. -/
theorem objLeftIso_hom (d : C₂.carrier) (m : M.carrier) (x : N.carrier) :
    (objLeftIso n d m x).hom =
      (n.leftIso (𝟙_ C₁.carrier, d) m x).hom ≫ (n.toFunctor.map (λₗ m).hom).app _ :=
  rfl

/-- The two orders of acting on the source by the first and the second algebra. -/
theorem leftAt_exchange (c : C₁.carrier) (d : C₂.carrier) (m : M.carrier) (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (objLeftIso n d m x).hom ≫
        (leftAt n c m (d ⊙ₗ x)).hom =
      (αₗ _ _ _).inv ≫ (factorExchange γ c d).hom ⊵ₗ (n.toFunctor.obj m).obj x ≫
        (αₗ _ _ _).hom ≫ γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (leftAt n c m x).hom ≫
          (objLeftIso n d (c ⊙ₗ m) x).hom := by
  let p : C₁.carrier × C₂.carrier := (c, 𝟙_ C₂.carrier)
  let p' : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, d)
  let f₁ : p ⊗ p' ⟶ ((c, d) : C₁.carrier × C₂.carrier) := (ρ_ c).hom ×ₘ (λ_ d).hom
  let f₂ : p' ⊗ p ⟶ ((c, d) : C₁.carrier × C₂.carrier) := (λ_ c).hom ×ₘ (ρ_ d).hom
  have h₁ := leftIso_product n m x f₁
  have h₂ := leftIso_product n m x f₂
  have hs : (factorExchange γ c d).hom ≫ μ γ.proj p' p ≫ γ.proj.map f₂ =
      μ γ.proj p p' ≫ γ.proj.map f₁ := by
    simp only [factorExchange, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_hom,
      Functor.Monoidal.μIso_inv, Functor.mapIso_hom, Category.assoc]
    erw [Functor.Monoidal.δ_μ_assoc]
    rw [← Functor.map_comp]
    refine congrArg (_ ≫ γ.proj.map ·) (Prod.ext ?_ ?_) <;>
      simp [f₁, f₂, p, p', pairSwap, Iso.prod]
  let z := (n.toFunctor.obj m).obj x
  have hA : γ.proj.obj p ⊴ₗ (objLeftIso n d m x).hom ≫ (leftAt n c m (d ⊙ₗ x)).hom =
      (αₗ _ _ z).inv ≫ (μ γ.proj p p' ≫ γ.proj.map f₁) ⊵ₗ z ≫ (n.leftIso (c, d) m x).hom := by
    rw [h₁]
    have hρ := leftIso_naturality_both n p (λₗ[C₁.carrier] m).hom (𝟙 (d ⊙ₗ x))
    simp at hρ
    rw [objLeftIso_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [leftAt_hom, reassoc_of% hρ]
    refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
      (congrArg (fun t ↦ (n.toFunctor.map t).app _) ?_) (congrArg (n.toFunctor.obj _).map ?_))
    · simp [f₁, p, p']
    · simp [f₁, p, p']
  have hB : γ.proj.obj p' ⊴ₗ (leftAt n c m x).hom ≫ (objLeftIso n d (c ⊙ₗ m) x).hom =
      (αₗ _ _ z).inv ≫ (μ γ.proj p' p ≫ γ.proj.map f₂) ⊵ₗ z ≫ (n.leftIso (c, d) m x).hom := by
    rw [h₂]
    have hρ := leftIso_naturality_both n p' (𝟙 (c ⊙ₗ m)) (λₗ[C₂.carrier] x).hom
    simp at hρ
    rw [objLeftIso_hom, leftAt_hom, MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [reassoc_of% hρ, NatTrans.naturality]
    refine congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·)
      (congrArg (fun t ↦ (n.toFunctor.map t).app _) ?_) (congrArg (n.toFunctor.obj _).map ?_))
    · simp [f₂, p, p']
    · simp [f₂, p, p']
  rw [hA, hB]
  refine congrArg (_ ≫ ·) ?_
  rw [← hs, MonoidalLeftAction.comp_actionHomLeft (factorExchange γ c d).hom, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Acting by the first algebra on the source commutes with the second algebra on the target. -/
theorem leftAt_objRightIso (c : C₁.carrier) (m : M.carrier) (x : N.carrier) (d : D₂.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (objRightIso n m x d).hom ≫
        (leftAt n c m (x ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k _ _ _).inv ≫
        (leftAt n c m x).hom ⊵ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d) ≫
          (objRightIso n (c ⊙ₗ m) x d).hom := by
  let p : C₁.carrier × C₂.carrier := (c, 𝟙_ C₂.carrier)
  let q : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, d)
  have h₁ := leftIso_naturality_both n p (ρᵣ[D₁.carrier] m).hom (𝟙 (x ⊙ᵣ d))
  have h₂ := rightIso_naturality_both n (𝟙 (c ⊙ₗ m)) (λₗ[C₂.carrier] x).hom q
  simp at h₁ h₂
  rw [Iso.eq_inv_comp, objRightIso_hom, objRightIso_hom, leftAt_hom, leftAt_hom,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% (n.actions_commute p m x q)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have key : ∀ {F G H : N.carrier ⥤ Z.carrier} (t : F ⟶ G) (s : G ⟶ H) (s' : F ⟶ H)
      {a b e : N.carrier} (f : a ⟶ b) (g : b ⟶ e) (f' : a ⟶ e), t ≫ s = s' → f ≫ g = f' →
      t.app a ≫ G.map f ≫ s.app b ≫ H.map g = F.map f' ≫ s'.app e := by
    intros
    subst_vars
    simp
  exact key _ _ _ _ _ _
    ((n.toFunctor.map_comp _ _).symm.trans (congrArg _
      (BimoduleCategory.triangle_right (k := k) c m)))
    (BimoduleCategory.triangle_left (k := k) x d)

/-- Acting by the second algebra on the source commutes with the second algebra on the target. -/
theorem objLeftIso_objRightIso (b : C₂.carrier) (m : M.carrier) (x : N.carrier)
    (d : D₂.carrier) :
    (objLeftIso n b m x).hom ⊵ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d) ≫
        (objRightIso n m (b ⊙ₗ x) d).hom ≫
          (n.toFunctor.obj m).map (BimoduleCategory.middle k b x d).hom =
      (BimoduleCategory.middle k _ _ _).hom ≫
        γ.proj.obj (𝟙_ C₁.carrier, b) ⊴ₗ (objRightIso n m x d).hom ≫
          (objLeftIso n b m (x ⊙ᵣ d)).hom := by
  let p : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, b)
  let q : D₁.carrier × D₂.carrier := (𝟙_ D₁.carrier, d)
  have h₁ := leftIso_naturality_both n p (ρᵣ[D₁.carrier] m).hom (𝟙 (x ⊙ᵣ d))
  have h₂ := rightIso_naturality_both n (λₗ[C₁.carrier] m).hom (𝟙 (b ⊙ₗ x)) q
  simp at h₁ h₂
  rw [objRightIso_hom, objRightIso_hom, objLeftIso_hom, objLeftIso_hom,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% (n.actions_commute p m x q)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have key : ∀ {F F' G G' H : N.carrier ⥤ Z.carrier} (t : F ⟶ G) (s : G ⟶ H) (t' : F ⟶ F')
      (u : F' ⟶ G') (s' : G' ⟶ H) {a e : N.carrier} (f : a ⟶ e),
      t ≫ s = t' ≫ u ≫ s' →
      t.app a ≫ s.app a ≫ H.map f = t'.app a ≫ F'.map f ≫ u.app e ≫ s'.app e := by
    intro F F' G G' H t s t' u s' a e f h
    rw [← NatTrans.comp_app_assoc, h]
    simp
  refine key _ _ _ _ _ _ ?_
  simp only [← Functor.map_comp]
  refine congrArg n.toFunctor.map ?_
  change (λₗ m).hom ⊵ᵣ 𝟙_ D₁.carrier ≫ (ρᵣ m).hom =
    (BimoduleCategory.middle k (𝟙_ C₁.carrier) m (𝟙_ D₁.carrier)).hom ≫
      𝟙_ C₁.carrier ⊴ₗ (ρᵣ m).hom ≫ (λₗ m).hom
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, ← Category.assoc,
    BimoduleCategory.triangle_left]

/-- The two actions of the first algebra commute. -/
theorem leftAt_rightAt (c : C₁.carrier) (m : M.carrier) (x : N.carrier) (c' : D₁.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (rightAt n m x c').hom ≫
        (leftAt n c (m ⊙ᵣ c') x).hom =
      (BimoduleCategory.middle k _ _ _).inv ≫
        (leftAt n c m x).hom ⊵ᵣ γ'.proj.obj (c', 𝟙_ D₂.carrier) ≫
          (rightAt n (c ⊙ₗ m) x c').hom ≫
            (n.toFunctor.map (BimoduleCategory.middle k c m c').hom).app x := by
  let p : C₁.carrier × C₂.carrier := (c, 𝟙_ C₂.carrier)
  let q : D₁.carrier × D₂.carrier := (c', 𝟙_ D₂.carrier)
  have h₁ := leftIso_naturality_both n p (𝟙 (m ⊙ᵣ c')) (ρᵣ[D₂.carrier] x).hom
  have h₂ := rightIso_naturality_both n (𝟙 (c ⊙ₗ m)) (λₗ[C₂.carrier] x).hom q
  simp at h₁ h₂
  rw [Iso.eq_inv_comp, rightAt_hom, rightAt_hom, leftAt_hom, leftAt_hom,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% (n.actions_commute p m x q)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have key : ∀ {F G : N.carrier ⥤ Z.carrier} (t : F ⟶ G) {a₀ a₁ a₂ a₃ a₄ a₅ : N.carrier}
      (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (h : a₂ ⟶ a₃) (f' : a₀ ⟶ a₄) (g' : a₄ ⟶ a₃),
      f ≫ g ≫ h = f' ≫ g' →
      t.app a₀ ≫ G.map f ≫ G.map g ≫ G.map h = F.map f' ≫ F.map g' ≫ t.app a₃ := by
    intro F G t a₀ a₁ a₂ a₃ a₄ a₅ f g h f' g' e
    rw [← G.map_comp, ← G.map_comp, e, ← t.naturality, F.map_comp, Category.assoc]
  refine key (a₅ := x) _ _ _ _ _ _ ?_
  change (BimoduleCategory.middle k (𝟙_ C₂.carrier) x (𝟙_ D₂.carrier)).hom ≫
      𝟙_ C₂.carrier ⊴ₗ (ρᵣ x).hom ≫ (λₗ x).hom = _
  rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, ← Category.assoc,
    BimoduleCategory.triangle_left]

/-- The comparison on the target at a product of objects of the first algebra. -/
theorem rightAt_tensor (m : M.carrier) (x : N.carrier) (c c' : D₁.carrier) :
    (αᵣ _ _ _).hom ≫ (rightAt n m x c).hom ⊵ᵣ γ'.proj.obj (c', 𝟙_ D₂.carrier) ≫
        (rightAt n (m ⊙ᵣ c) x c').hom =
      (n.toFunctor.obj m).obj x ⊴ᵣ μ (inclLeft D₁.carrier D₂.carrier ⋙ γ'.proj) c c' ≫
        (rightAt n m x (c ⊗ c')).hom ≫ (n.toFunctor.map (αᵣ m c c').hom).app x := by
  let q : D₁.carrier × D₂.carrier := (c, 𝟙_ D₂.carrier)
  let q' : D₁.carrier × D₂.carrier := (c', 𝟙_ D₂.carrier)
  let f : q ⊗ q' ⟶ ((c ⊗ c', 𝟙_ D₂.carrier) : D₁.carrier × D₂.carrier) :=
    𝟙 _ ×ₘ (λ_ (𝟙_ D₂.carrier)).hom
  have hμ : μ (inclLeft D₁.carrier D₂.carrier ⋙ γ'.proj) c c' =
      μ γ'.proj q q' ≫ γ'.proj.map f := by
    rw [comp_μ]
    exact congrArg (_ ≫ γ'.proj.map ·) (Prod.ext (by simp [f]; rfl) (by simp [f]; rfl))
  have hρ := rightIso_naturality_both n (𝟙 (m ⊙ᵣ c)) (ρᵣ[D₂.carrier] x).hom q'
  simp at hρ
  have h := reassoc_of% (rightIso_product n m x f)
  rw [hμ, rightAt_hom, rightAt_hom, rightAt_hom, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  refine Eq.trans ?_ ((h _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))
  rw [reassoc_of% hρ]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  have key : ∀ {F G : N.carrier ⥤ Z.carrier} (t : F ≅ G) {u : F ⟶ G} {a₀ a₁ a₂ a₃ : N.carrier}
      (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (f' : a₀ ⟶ a₃) (g' : a₃ ⟶ a₂),
      f ≫ g = f' ≫ g' → u = t.hom →
      F.map f ≫ F.map g = u.app a₀ ≫ G.map f' ≫ G.map g' ≫ t.inv.app a₂ := by
    intro F G t u a₀ a₁ a₂ a₃ f g f' g' e hu
    subst hu
    rw [← G.map_comp_assoc, ← e, ← Functor.map_comp, ← t.hom.naturality_assoc]
    simp
  refine key (n.toFunctor.mapIso (αᵣ m c c').symm) _ _ _ _ ?_ ?_
  · simp [f, q, q']
  · simp [f, q, q']

/-- The comparison on the source at a product of objects of the first algebra. -/
theorem leftAt_tensor (c c' : C₁.carrier) (m : M.carrier) (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (leftAt n c' m x).hom ≫
        (leftAt n c (c' ⊙ₗ m) x).hom =
      (αₗ _ _ _).inv ≫
        μ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c c' ⊵ₗ (n.toFunctor.obj m).obj x ≫
          (leftAt n (c ⊗ c') m x).hom ≫ (n.toFunctor.map (αₗ c c' m).hom).app x := by
  let p : C₁.carrier × C₂.carrier := (c, 𝟙_ C₂.carrier)
  let p' : C₁.carrier × C₂.carrier := (c', 𝟙_ C₂.carrier)
  let f : p ⊗ p' ⟶ ((c ⊗ c', 𝟙_ C₂.carrier) : C₁.carrier × C₂.carrier) :=
    𝟙 _ ×ₘ (λ_ (𝟙_ C₂.carrier)).hom
  have hμ : μ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c c' =
      μ γ.proj p p' ≫ γ.proj.map f := by
    rw [comp_μ]
    exact congrArg (_ ≫ γ.proj.map ·) (Prod.ext (by simp [f]; rfl) (by simp [f]; rfl))
  have hl := leftIso_naturality_both n p (𝟙 (c' ⊙ₗ m)) (λₗ[C₂.carrier] x).hom
  simp at hl
  have h := reassoc_of% (leftIso_product n m x f)
  rw [hμ, leftAt_hom, leftAt_hom, leftAt_hom, MonoidalLeftAction.actionHomRight_comp]
  simp only [Category.assoc]
  refine Eq.trans ?_ ((h _).symm.trans
    (congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _).symm))
  rw [reassoc_of% hl]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have key : ∀ {F G : N.carrier ⥤ Z.carrier} (t : F ≅ G) {u : F ⟶ G} {a₀ a₁ a₂ a₃ : N.carrier}
      (f : a₀ ⟶ a₁) (g : a₁ ⟶ a₂) (f' : a₀ ⟶ a₃) (g' : a₃ ⟶ a₂),
      f ≫ g = f' ≫ g' → u = t.hom →
      F.map f ≫ F.map g = u.app a₀ ≫ G.map f' ≫ G.map g' ≫ t.inv.app a₂ := by
    intro F G t u a₀ a₁ a₂ a₃ f g f' g' e hu
    subst hu
    rw [← G.map_comp_assoc, ← e, ← Functor.map_comp, ← t.hom.naturality_assoc]
    simp
  refine key (n.toFunctor.mapIso (αₗ c c' m).symm) _ _ _ _ ?_ ?_
  · simp [f, p, p']
  · simp [f, p, p']

/-- Acting by the second algebra on the source commutes with the first algebra on the target. -/
theorem objLeftIso_rightAt (d : C₂.carrier) (m : M.carrier) (x : N.carrier) (c : D₁.carrier) :
    (objLeftIso n d m x).hom ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫
        (rightAt n m (d ⊙ₗ x) c).hom =
      (BimoduleCategory.middle k _ _ _).hom ≫
        γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (rightAt n m x c).hom ≫
          (objLeftIso n d (m ⊙ᵣ c) x).hom := by
  let p : C₁.carrier × C₂.carrier := (𝟙_ C₁.carrier, d)
  let q : D₁.carrier × D₂.carrier := (c, 𝟙_ D₂.carrier)
  have h₁ := leftIso_naturality_both n p (𝟙 (m ⊙ᵣ c)) (ρᵣ[D₂.carrier] x).hom
  have h₂ := rightIso_naturality_both n (λₗ[C₁.carrier] m).hom (𝟙 (d ⊙ₗ x)) q
  simp at h₁ h₂
  rw [rightAt_hom, rightAt_hom, objLeftIso_hom, objLeftIso_hom,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← reassoc_of% (n.actions_commute p m x q)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  have key : ∀ {F G H : N.carrier ⥤ Z.carrier} (t : F ⟶ H) (u : F ⟶ G) (s : G ⟶ H)
      {a b e : N.carrier} (f : a ⟶ e) (m' : a ⟶ b) (f' : b ⟶ e), t = u ≫ s → f = m' ≫ f' →
      t.app a ≫ H.map f = u.app a ≫ G.map m' ≫ G.map f' ≫ s.app e := by
    intros
    subst_vars
    simp
  refine key _ _ _ _ _ _ ((congrArg n.toFunctor.map ?_).trans (n.toFunctor.map_comp _ _))
    (BimoduleCategory.triangle_right (k := k) d x).symm
  exact (BimoduleCategory.triangle_left (k := k) m c).symm

/-- The action of the first target algebra is natural in the algebra. -/
theorem rightIso_naturality_fst (m : M.carrier) (x : N.carrier) {c c' : D₁.carrier} (f : c ⟶ c') :
    (n.toFunctor.obj m).obj x ⊴ᵣ γ'.proj.map ((f ×ₘ 𝟙 (𝟙_ D₂.carrier)) :
          (c, 𝟙_ D₂.carrier) ⟶ (c', 𝟙_ D₂.carrier)) ≫ (rightAt n m x c').hom =
      (rightAt n m x c).hom ≫ (n.toFunctor.map (m ⊴ᵣ f)).app x := by
  have h := n.rightIso_naturality (𝟙 m) (𝟙 x) ((f ×ₘ 𝟙 (𝟙_ D₂.carrier)) :
    (c, 𝟙_ D₂.carrier) ⟶ (c', 𝟙_ D₂.carrier))
  simp at h
  rw [rightAt_hom, rightAt_hom, reassoc_of% h, Category.assoc, NatTrans.naturality]

/-- The action of the first target algebra is natural in the second paired object. -/
theorem rightAt_naturality_snd (m : M.carrier) {x x' : N.carrier} (g : x ⟶ x') (c : D₁.carrier) :
    (n.toFunctor.obj m).map g ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫ (rightAt n m x' c).hom =
      (rightAt n m x c).hom ≫ (n.toFunctor.obj (m ⊙ᵣ c)).map g := by
  have h := rightIso_naturality_both n (𝟙 m) g (c, 𝟙_ D₂.carrier)
  simp at h
  rw [rightAt_hom, rightAt_hom, reassoc_of% h, Category.assoc]
  simp

/-- The action of the second target algebra is natural in the first paired object. -/
theorem objRightIso_naturality_fst {m m' : M.carrier} (g : m ⟶ m') (x : N.carrier)
    (d : D₂.carrier) :
    (n.toFunctor.map g).app x ⊵ᵣ γ'.proj.obj (𝟙_ D₁.carrier, d) ≫
        (objRightIso n m' x d).hom =
      (objRightIso n m x d).hom ≫ (n.toFunctor.map g).app (x ⊙ᵣ d) := by
  have h := rightIso_naturality_both n g (𝟙 x) (𝟙_ D₁.carrier, d)
  simp at h
  rw [objRightIso_hom, objRightIso_hom, reassoc_of% h, Category.assoc]
  simp [← NatTrans.comp_app, ← Functor.map_comp]

/-- The unit of the first target algebra acts trivially on pairings. -/
theorem rightAt_unit (m : M.carrier) (x : N.carrier) :
    (rightAt n m x (𝟙_ D₁.carrier)).hom ≫ (n.toFunctor.map (ρᵣ[D₁.carrier] m).hom).app x =
      (n.toFunctor.obj m).obj x ⊴ᵣ η (inclLeft D₁.carrier D₂.carrier ⋙ γ'.proj) ≫
        (ρᵣ _).hom := by
  have hη : η (inclLeft D₁.carrier D₂.carrier) = 𝟙 _ := Prod.ext (by simp) (by simp; rfl)
  rw [comp_η, hη]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, ← n.rightIso_unit m x]
  rw [rightAt_hom, Category.assoc, NatTrans.naturality]
  rfl

/-- The unit of the first source algebra acts trivially on pairings. -/
theorem leftAt_unit (m : M.carrier) (x : N.carrier) :
    (leftAt n (𝟙_ C₁.carrier) m x).hom ≫ (n.toFunctor.map (λₗ[C₁.carrier] m).hom).app x =
      η (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) ⊵ₗ (n.toFunctor.obj m).obj x ≫
        (λₗ _).hom := by
  have hη : η (inclLeft C₁.carrier C₂.carrier) = 𝟙 _ := Prod.ext (by simp) (by simp; rfl)
  rw [comp_η, hη]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, ← n.leftIso_unit m x]
  rw [leftAt_hom, Category.assoc, NatTrans.naturality]
  rfl

/-- The action of the second source algebra is natural in the first paired object. -/
theorem objLeftIso_naturality_fst (d : C₂.carrier) {m m' : M.carrier} (g : m ⟶ m')
    (x : N.carrier) :
    γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (n.toFunctor.map g).app x ≫
        (objLeftIso n d m' x).hom =
      (objLeftIso n d m x).hom ≫ (n.toFunctor.map g).app (d ⊙ₗ x) := by
  have h := leftIso_naturality_both n (𝟙_ C₁.carrier, d) g (𝟙 x)
  simp at h
  rw [objLeftIso_hom, objLeftIso_hom, reassoc_of% h, Category.assoc]
  simp [← NatTrans.comp_app, ← Functor.map_comp]

end Pair

section Identity

private theorem square {V : Type*} [Category V] {a a' b b' d d' : V} {t : a ⟶ a'} {r : a ⟶ b}
    {r' : a' ⟶ b'} {u : b ⟶ b'} {s : b ⟶ d} {s' : b' ⟶ d'} {t' : d ⟶ d'}
    (h₁ : t ≫ r' = r ≫ u) (h₂ : u ≫ s' = s ≫ t') : t ≫ r' ≫ s' = (r ≫ s) ≫ t' := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

private theorem assoc₃ {V : Type*} [Category V] {a b c d e : V} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (r : d ⟶ e) : (f ≫ g ≫ h) ≫ r = f ≫ g ≫ h ≫ r := by
  simp

private theorem solve_square {V : Type*} [Category V] {o o' w w' r₁ r₂ : V} {A : o ≅ o'}
    {p : o' ⟶ r₁} {q : r₁ ⟶ r₂} {m : o ⟶ w} {r : w ⟶ w'} {a : w' ≅ r₂}
    (h : A.hom ≫ p ≫ q = m ≫ r ≫ a.hom) : (A.inv ≫ m) ≫ r = p ≫ q ≫ a.inv := by
  rw [← cancel_mono a.hom, Category.assoc, Category.assoc, ← h]
  simp

private theorem map_app_square {U : Type*} [Category U] {V : Type*} [Category V] {W : Type*}
    [Category W] (T : U ⥤ V ⥤ W) {a b b' c : U} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'}
    {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g') (y : V) :
    (T.map f).app y ≫ (T.map g).app y = (T.map f').app y ≫ (T.map g').app y := by
  rw [← NatTrans.comp_app, ← Functor.map_comp, h, Functor.map_comp, NatTrans.comp_app]

private theorem map_app_triangle {U : Type*} [Category U] {V : Type*} [Category V] {W : Type*}
    [Category W] (T : U ⥤ V ⥤ W) {a b c : U} {f : a ⟶ b} {g : b ⟶ c} {r : a ⟶ c} (h : f ≫ g = r)
    (y : V) : (T.map f).app y ≫ (T.map g).app y = (T.map r).app y := by
  rw [← NatTrans.comp_app, ← Functor.map_comp, h]

/-- The pasting of a crossing with an action commuting with both comparisons. -/
private theorem crossing_square {V W : Type*} [Category V] [Category W] (P : V ⥤ W)
    {a₀ a₁ a₂ a₃ a₄ : V}
    {z z' w₀ w₁ w₂ w₃ w₄ : W} {o : z ⟶ w₀} {cr : a₀ ⟶ a₁} {rA : a₁ ⟶ a₂} {tU : a₂ ⟶ a₃}
    {lA : a₀ ⟶ a₄} {sU : a₄ ⟶ a₃} {cr' : w₀ ⟶ w₁} {rA' : w₁ ≅ w₂} {tU' : w₂ ≅ w₃}
    {lA' : w₀ ⟶ w₄} {sU' : w₄ ⟶ w₃} {pre : z ⟶ P.obj a₀} {m : P.obj a₁ ⟶ z'}
    {m' : z' ⟶ P.obj a₁} {o' : z' ⟶ w₁} {oL : P.obj a₄ ⟶ w₄} {oR : P.obj a₂ ⟶ w₂}
    {oS : P.obj a₃ ⟶ w₃} (hL : o ≫ lA' = pre ≫ P.map lA ≫ oL)
    (hR : o' ≫ rA'.hom = m' ≫ P.map rA ≫ oR) (nS : P.map sU ≫ oS = oL ≫ sU')
    (nT : P.map tU ≫ oS = oR ≫ tU'.hom) (hm : m ≫ m' = 𝟙 _)
    (hc : cr ≫ rA ≫ tU = lA ≫ sU) (hc' : cr' ≫ rA'.hom ≫ tU'.hom = lA' ≫ sU') :
    o ≫ cr' = pre ≫ P.map cr ≫ m ≫ o' := by
  rw [← cancel_mono (rA'.hom ≫ tU'.hom)]
  simp only [Category.assoc]
  rw [hc', reassoc_of% hL, ← nS, reassoc_of% hR, ← nT, reassoc_of% hm]
  simp only [← P.map_comp_assoc]
  rw [hc]

/-- The pasting of two crossings along the products of the acting objects. -/
private theorem crossing_product {V W : Type*} [Category V] [Category W] (P Q : V ⥤ W)
    {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : V} {o w₀ w₁ w₂ w₃ r₁ r₃ l₁ l₂ : W}
    {cr' : a₀ ⟶ a₁} {rA' : a₁ ⟶ a₂} {tU' : a₂ ⟶ a₃} {lA' : a₀ ⟶ a₄} {sU' : a₄ ⟶ a₃}
    {cr : b₀ ⟶ b₁} {rA : b₁ ⟶ b₂} {tU : b₂ ⟶ b₃} {lA : b₀ ⟶ b₄} {sU : b₄ ⟶ b₃}
    {cr'' : o ⟶ w₀} {rA'' : w₀ ≅ w₁} {tU'' : w₁ ≅ w₂} {lA'' : o ⟶ w₃} {sU'' : w₃ ⟶ w₂}
    {v : P.obj a₀ ⟶ o} {m : P.obj a₁ ⟶ Q.obj b₀} {w : Q.obj b₁ ⟶ w₀}
    {rAr : Q.obj b₂ ⟶ r₁} {ta : r₁ ⟶ w₁} {rAc : Q.obj b₃ ⟶ w₂}
    {rAs : Q.obj b₄ ⟶ r₃} {sc : r₃ ⟶ w₂} {mm : r₃ ⟶ l₁} {lAt : P.obj a₂ ⟶ l₁}
    {lt : l₁ ⟶ w₂} {lAc : P.obj a₃ ⟶ w₂} {lAs : P.obj a₄ ⟶ l₂} {a : w₃ ⟶ l₂} {ls : l₂ ⟶ w₂}
    {tc' : r₁ ⟶ w₂}
    (hR : w ≫ rA''.hom = Q.map rA ≫ rAr ≫ ta) (hT : ta ≫ tU''.hom = tc')
    (hl : Q.map tU ≫ rAc = rAr ≫ tc') (hc : cr ≫ rA ≫ tU = lA ≫ sU)
    (hr : Q.map sU ≫ rAc = rAs ≫ sc) (hM : mm ≫ lt = sc)
    (hLR : P.map rA' ≫ lAt = m ≫ Q.map lA ≫ rAs ≫ mm) (hlt : P.map tU' ≫ lAc = lAt ≫ lt)
    (hc' : cr' ≫ rA' ≫ tU' = lA' ≫ sU') (hρ : P.map sU' ≫ lAc = lAs ≫ ls)
    (hA : P.map lA' ≫ lAs = v ≫ lA'' ≫ a) (hS : a ≫ ls = sU'')
    (hc'' : cr'' ≫ rA''.hom ≫ tU''.hom = lA'' ≫ sU'') :
    P.map cr' ≫ m ≫ Q.map cr ≫ w = v ≫ cr'' := by
  rw [← cancel_mono (rA''.hom ≫ tU''.hom)]
  simp only [Category.assoc]
  rw [hc'', reassoc_of% hR, hT, ← hl, ← Q.map_comp_assoc, ← Q.map_comp_assoc, Category.assoc, hc,
    Q.map_comp_assoc, hr, ← hM, ← reassoc_of% hLR, ← hlt, ← P.map_comp_assoc, ← P.map_comp_assoc,
    Category.assoc, hc', P.map_comp_assoc, hρ, reassoc_of% hA, hS]

/-- The pasting of a crossing with the comparisons of the middle isomorphisms. -/
private theorem crossing_middle {W : Type*} [Category W] {o o' o'' w₀ w₁ w₂ w₃ w₄ w₅ w₆ : W}
    {mid : o ⟶ o'} {oL : o' ⟶ w₆} {cent : w₆ ⟶ o''} {cr : o ⟶ w₀} {jmid : w₀ ⟶ w₁}
    {oR : w₁ ⟶ o''} {lI : o ⟶ w₂} {nc : w₂ ⟶ w₃} {mlam : w₃ ⟶ w₄} {bal : w₄ ⟶ w₆}
    {rI : w₀ ⟶ w₄} {mlam' : w₂ ⟶ w₅} {nc' : w₅ ⟶ w₄} {w₇ : W} {tU : w₄ ≅ w₇} {sU : w₅ ⟶ w₇}
    (hl : lI ≫ nc ≫ mlam ≫ bal = mid ≫ oL) (hr : rI ≫ bal ≫ cent = jmid ≫ oR)
    (hn : nc ≫ mlam = mlam' ≫ nc') (hn' : nc' ≫ tU.hom = sU)
    (hc : cr ≫ rI ≫ tU.hom = (lI ≫ mlam') ≫ sU) :
    mid ≫ oL ≫ cent = cr ≫ jmid ≫ oR := by
  have h : lI ≫ mlam' ≫ nc' = cr ≫ rI := by
    rw [← cancel_mono tU.hom]
    simp [hn', hc]
  rw [← hr, ← reassoc_of% hl, reassoc_of% hn, reassoc_of% h]

variable {γ' : CentralAlgebraComposition C₁ D₂ Y} {N : CenteredBimodule C₂ D₂}
  {Z : CenteredBimodule X Y} (n : HorizontalComposition γ γ' C₁.identityBimodule N Z)

/-- Acting by the images of the first algebra on a pairing of the unit is pairing, on the
target. -/
def inclLeftTargetIso (c : C₁.carrier) (x : N.carrier) :
    (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊙ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≅
      (n.toFunctor.obj c).obj x :=
  let T : C₁.carrier ⥤ N.carrier ⥤ Z.carrier := n.toFunctor
  n.rightIso (𝟙_ C₁.carrier) x (c, 𝟙_ D₂.carrier) ≪≫
    (T.obj _).mapIso (ρᵣ x) ≪≫ (T.mapIso (λ_ c)).app x

/-- The images of the first algebra cross the pairings of the unit. -/
def cross (c : C₁.carrier) (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊙ₗ (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ≅
      (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊙ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) :=
  (n.inclLeftUnitIso x).app c ≪≫ (inclLeftTargetIso n c x).symm

/-- The crossing followed by the action on the target is the action on the source. -/
theorem cross_hom_comp (c : C₁.carrier) (x : N.carrier) :
    (cross n c x).hom ≫ (inclLeftTargetIso n c x).hom = ((n.inclLeftUnitIso x).app c).hom := by
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- The object of the first algebra paired with its unit on the source, unit removed. -/
def sourceUnit (c : C₁.carrier) :
    c ⊙ₗ (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) ≅ (c : C₁.identityBimodule.carrier) :=
  ρ_ c

/-- The object of the first algebra paired with its unit on the target, unit removed. -/
def targetUnit (c : C₁.carrier) :
    (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) ⊙ᵣ c ≅ (c : C₁.identityBimodule.carrier) :=
  λ_ c

/-- The first source algebra acting on pairings of the unit, unfolded. -/
theorem inclLeftUnitIso_hom (c : C₁.carrier) (x : N.carrier) :
    ((n.inclLeftUnitIso x).app c).hom =
      (leftAt n c (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) x).hom ≫
        (n.toFunctor.map (sourceUnit c).hom).app x :=
  rfl

/-- The first target algebra acting on pairings of the unit, unfolded. -/
theorem inclLeftTargetIso_hom (c : C₁.carrier) (x : N.carrier) :
    (inclLeftTargetIso n c x).hom =
      (rightAt n (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) x c).hom ≫
        (n.toFunctor.map (targetUnit c).hom).app x :=
  (Category.assoc _ _ _).symm

/-- The crossing read on pairings of the unit, unfolded. -/
theorem cross_comp_target (c : C₁.carrier) (x : N.carrier) :
    (cross n c x).hom ≫
        (rightAt n (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) x c).hom ≫
          (n.toFunctor.map (targetUnit c).hom).app x =
      (leftAt n c (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) x).hom ≫
        (n.toFunctor.map (sourceUnit c).hom).app x :=
  (congrArg (_ ≫ ·) (inclLeftTargetIso_hom n c x).symm).trans
    ((cross_hom_comp n c x).trans (inclLeftUnitIso_hom n c x))

/-- The crossing is natural in the algebra. -/
theorem cross_naturality_left {c c' : C₁.carrier} (f : c ⟶ c') (x : N.carrier) :
    γ.proj.map (f ×ₘ 𝟙 (𝟙_ C₂.carrier) : (c, 𝟙_ C₂.carrier) ⟶ (c', 𝟙_ C₂.carrier)) ⊵ₗ
          (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ≫ (cross n c' x).hom =
      (cross n c x).hom ≫ (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊴ᵣ
        γ'.proj.map (f ×ₘ 𝟙 (𝟙_ D₂.carrier) : (c, 𝟙_ D₂.carrier) ⟶ (c', 𝟙_ D₂.carrier)) := by
  have h := rightIso_naturality_fst n (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) x f
  have hT : (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊴ᵣ
        γ'.proj.map (f ×ₘ 𝟙 (𝟙_ D₂.carrier) : (c, 𝟙_ D₂.carrier) ⟶ (c', 𝟙_ D₂.carrier)) ≫
          (inclLeftTargetIso n c' x).hom =
      (inclLeftTargetIso n c x).hom ≫
        (n.toFunctor.map (f : (c : C₁.identityBimodule.carrier) ⟶ c')).app x := by
    rw [inclLeftTargetIso_hom, inclLeftTargetIso_hom]
    exact square h (map_app_square n.toFunctor (leftUnitor_naturality f) x)
  rw [← cancel_mono (inclLeftTargetIso n c' x).hom, Category.assoc, Category.assoc,
    cross_hom_comp, hT, reassoc_of% (cross_hom_comp n c x)]
  exact (n.inclLeftUnitIso x).hom.naturality f

/-- The crossing is natural in the paired object. -/
theorem cross_naturality_right (c : C₁.carrier) {x x' : N.carrier} (g : x ⟶ x') :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (n.toFunctor.obj (𝟙_ C₁.carrier)).map g ≫
        (cross n c x').hom =
      (cross n c x).hom ≫
        (n.toFunctor.obj (𝟙_ C₁.carrier)).map g ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) := by
  have h := rightAt_naturality_snd n (𝟙_ C₁.carrier : C₁.identityBimodule.carrier) g c
  have hT : (n.toFunctor.obj (𝟙_ C₁.carrier)).map g ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) ≫
        (inclLeftTargetIso n c x').hom =
      (inclLeftTargetIso n c x).hom ≫ (n.toFunctor.obj c).map g := by
    rw [inclLeftTargetIso_hom, inclLeftTargetIso_hom]
    exact square h ((n.toFunctor.map (targetUnit c).hom).naturality g)
  rw [← cancel_mono (inclLeftTargetIso n c x').hom, Category.assoc, Category.assoc,
    cross_hom_comp, hT, reassoc_of% (cross_hom_comp n c x)]
  exact n.inclLeftUnitIso_naturality c g

/-- The crossing of the unit is the unit. -/
theorem cross_unit (x : N.carrier) :
    (cross n (𝟙_ C₁.carrier) x).hom ≫ (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊴ᵣ
        η (inclLeft C₁.carrier D₂.carrier ⋙ γ'.proj) ≫ (ρᵣ _).hom =
      η (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) ⊵ₗ
        (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ≫ (λₗ _).hom := by
  let u : C₁.identityBimodule.carrier := 𝟙_ C₁.carrier
  refine (congrArg (_ ≫ ·) (rightAt_unit n u x).symm).trans (Eq.trans ?_ (leftAt_unit n u x))
  refine (congrArg (fun t ↦ _ ≫ _ ≫ (n.toFunctor.map t).app x) ?_).trans
    ((cross_comp_target n _ x).trans (congrArg (fun t ↦ _ ≫ (n.toFunctor.map t).app x) ?_))
  · exact (unitors_equal (C := C₁.carrier)).symm
  · exact (unitors_equal (C := C₁.carrier)).symm

/-- The crossing commutes with the second algebra on the source. -/
theorem cross_objLeftIso (c : C₁.carrier) (d : C₂.carrier) (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (objLeftIso n d (𝟙_ C₁.carrier) x).hom ≫
        (cross n c (d ⊙ₗ x)).hom =
      (αₗ _ _ _).inv ≫ (factorExchange γ c d).hom ⊵ₗ (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ≫
        (αₗ _ _ _).hom ≫ γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (cross n c x).hom ≫
          (BimoduleCategory.middle k _ _ _).inv ≫
            (objLeftIso n d (𝟙_ C₁.carrier) x).hom ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) := by
  let u : C₁.identityBimodule.carrier := 𝟙_ C₁.carrier
  exact (crossing_square (rA' := rightAt n u (d ⊙ₗ x) c)
    (tU' := (n.toFunctor.mapIso (targetUnit c)).app (d ⊙ₗ x))
    ((MonoidalLeftAction.curriedAction X.carrier Z.carrier).obj (γ.proj.obj (𝟙_ C₁.carrier, d)))
    ((leftAt_exchange n c d u x).trans (assoc₃ _ _ _ _).symm)
    (objLeftIso_rightAt n d u x c) (objLeftIso_naturality_fst n d _ x)
    (objLeftIso_naturality_fst n d _ x) (Iso.inv_hom_id _) (cross_comp_target n c x)
    (cross_comp_target n c (d ⊙ₗ x))).trans (assoc₃ _ _ _ _)

/-- The crossing commutes with the second algebra on the target. -/
theorem cross_objRightIso (c : C₁.carrier) (x : N.carrier) (d : D₂.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (objRightIso n (𝟙_ C₁.carrier) x d).hom ≫
        (cross n c (x ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k _ _ _).inv ≫
        (cross n c x).hom ⊵ᵣ γ'.proj.obj (𝟙_ C₁.carrier, d) ≫ (αᵣ _ _ _).inv ≫
          (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊴ᵣ (factorExchange γ' c d).hom ≫
            (αᵣ _ _ _).hom ≫
              (objRightIso n (𝟙_ C₁.carrier) x d).hom ⊵ᵣ γ'.proj.obj (c, 𝟙_ D₂.carrier) := by
  let u : C₁.identityBimodule.carrier := 𝟙_ C₁.carrier
  exact crossing_square (rA' := rightAt n u (x ⊙ᵣ d) c)
    (tU' := (n.toFunctor.mapIso (targetUnit c)).app (x ⊙ᵣ d))
    (MonoidalRightAction.actionRight Z.carrier (γ'.proj.obj (𝟙_ C₁.carrier, d)))
    (leftAt_objRightIso n c u x d)
    ((assoc₃ _ _ _ _).trans (rightAt_exchange n u x c d))
    (objRightIso_naturality_fst n _ x d) (objRightIso_naturality_fst n _ x d) (Iso.inv_hom_id _)
    (cross_comp_target n c x) (cross_comp_target n c (x ⊙ᵣ d))

/-- The crossing of a product is the two crossings, one after the other. -/
theorem cross_tensor (c c' : C₁.carrier) (x : N.carrier) :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (cross n c' x).hom ≫
        (BimoduleCategory.middle k _ _ _).inv ≫
          (cross n c x).hom ⊵ᵣ γ'.proj.obj (c', 𝟙_ D₂.carrier) ≫ (αᵣ _ _ _).inv ≫
            (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊴ᵣ
              μ (inclLeft C₁.carrier D₂.carrier ⋙ γ'.proj) c c' =
      (αₗ _ _ _).inv ≫ μ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c c' ⊵ₗ
          (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ≫ (cross n (c ⊗ c') x).hom := by
  let u : C₁.identityBimodule.carrier := 𝟙_ C₁.carrier
  have hR : ((αᵣ _ _ _).inv ≫ (n.toFunctor.obj u).obj x ⊴ᵣ
      μ (inclLeft C₁.carrier D₂.carrier ⋙ γ'.proj) c c') ≫ (rightAt n u x (c ⊗ c')).hom =
        (rightAt n u x c).hom ⊵ᵣ γ'.proj.obj (c', 𝟙_ D₂.carrier) ≫
          (rightAt n (u ⊙ᵣ c) x c').hom ≫ (n.toFunctor.map (αᵣ u c c').inv).app x :=
    solve_square (a := (n.toFunctor.mapIso (αᵣ u c c')).app x) (rightAt_tensor n u x c c')
  exact (crossing_product
    ((MonoidalLeftAction.curriedAction X.carrier Z.carrier).obj (γ.proj.obj (c, 𝟙_ C₂.carrier)))
    (MonoidalRightAction.actionRight Z.carrier (γ'.proj.obj (c', 𝟙_ D₂.carrier)))
    (rA'' := rightAt n u x (c ⊗ c'))
    (tU'' := (n.toFunctor.mapIso (targetUnit (c ⊗ c'))).app x)
    hR
    (map_app_triangle n.toFunctor (show (α_ _ _ _).hom ≫ (λ_ (c ⊗ c')).hom = (λ_ c).hom ▷ c' by
      simp) x)
    (rightAt_naturality_fst n _ x c') (cross_comp_target n c x)
    (rightAt_naturality_fst n _ x c')
    (map_app_triangle n.toFunctor (show (α_ _ _ _).hom ≫ c ◁ (λ_ c').hom = (ρ_ c).hom ▷ c' by
      simp) x)
    (leftAt_rightAt n c u x c') (leftAt_naturality_fst n c _ x) (cross_comp_target n c' x)
    (leftAt_naturality_fst n c _ x) ((leftAt_tensor n c c' u x).trans (Category.assoc _ _ _).symm)
    (map_app_triangle n.toFunctor (show (α_ _ _ _).hom ≫ c ◁ (ρ_ c').hom = (ρ_ (c ⊗ c')).hom by
      simp) x)
    (cross_comp_target n (c ⊗ c') x)).trans (Category.assoc _ _ _)

/-- The middle isomorphisms of the composites correspond under the crossing. -/
theorem cross_middle (a : A₂.carrier) (x : N.carrier) :
    γ.middle.hom.app a ⊵ₗ (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ≫
        (objLeftIso n (C₂.central.left.obj a).1 (𝟙_ C₁.carrier) x).hom ≫
          (n.toFunctor.obj (𝟙_ C₁.carrier)).map (N.centeredLeft.iso a x).hom =
      (cross n (C₁.central.right.obj a).1 x).hom ≫
        (n.toFunctor.obj (𝟙_ C₁.carrier)).obj x ⊴ᵣ γ'.middle.hom.app a ≫
          (objRightIso n (𝟙_ C₁.carrier) x (D₂.central.left.obj a).1).hom := by
  let u : C₁.identityBimodule.carrier := 𝟙_ C₁.carrier
  exact crossing_middle
    (tU := (n.toFunctor.mapIso (targetUnit (C₁.central.right.obj a).1)).app x)
    (n.leftIso_middle a u x) ((Category.assoc _ _ _).trans (n.rightIso_middle a u x))
    ((n.toFunctor.map (C₁.identityBimodule.centeredRight.iso a u).hom).naturality (λₗ x).hom).symm
    (map_app_triangle n.toFunctor (show ((C₁.central.right.obj a).2.β (𝟙_ C₁.carrier)).hom ≫
      (λ_ _).hom = (ρ_ _).hom by simp [DrinfeldCenter.halfBraiding_unit]) x)
    (cross_comp_target n (C₁.central.right.obj a).1 x)

end Identity

end BraidedDualizability.AdjointOne

end
