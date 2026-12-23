import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower
import Canon.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower.Sanity
import Canon.AlgebraicGeometry.Perverse.Mixed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Bicategory.Strict.Pseudofunctor
import Mathlib.CategoryTheory.Pi.Monoidal

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u v₁ u₁

namespace RT.Witnesses.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower

open CategoryTheory.PullbackTensorFormalism

noncomputable section

/-- `𝟙 ≫ 𝟙 ≫ 𝟙 = 𝟙`. -/
theorem id_comp_id {E : Type*} [Category E] (X : E) : 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X := by
  simp only [Category.id_comp]

/-- `𝟙 ≫ 𝟙 ≫ 𝟙 ≫ 𝟙 ≫ 𝟙 = 𝟙`. -/
theorem id_comp_id_comp_id {E : Type*} [Category E] (X : E) :
    𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≫ 𝟙 X = 𝟙 X := by
  simp only [Category.id_comp]

set_option linter.checkUnivs false in
/-- A Frobenius structure on a pullback–tensor formalism `X ↦ D(X)` over schemes over `F_q`:
for every `s : X_o ⟶ Spec F_q`, a natural isomorphism `F* : Fr_q^* ≅ 𝟭` on `D(X_o)`, where
`Fr_q = Scheme.frobeniusOver p s`, compatible with `f^*` along every `F_q`-morphism `f`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.1. -/
structure FrobeniusStructure (D : PullbackTensorFormalism.{v₁, u₁} Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (F : Type u) [Field F] [Fintype F] [CharP F p] where
  /-- `F* : Fr_q^* ≅ 𝟭` on `D(X_o)`, for `s : X_o ⟶ Spec F_q`. -/
  iso {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) :
    D.inverseImage (Scheme.frobeniusOver p s) ≅ 𝟭 (D.Fiber X)
  /-- Compatibility with `f^*` for an `F_q`-morphism `f` (`f ≫ s = t`), through the comparison
  `Fr_X^* ⋙ f^* ≅ f^* ⋙ Fr_Y^*` of the commutative square `Fr_Y ≫ f = f ≫ Fr_X`. -/
  compat {X Y : Scheme.{u}} (s : X ⟶ Spec (.of F)) (t : Y ⟶ Spec (.of F)) (f : Y ⟶ X)
    (hf : f ≫ s = t) (sq : CommSq (Scheme.frobeniusOver p t) f f (Scheme.frobeniusOver p s)) :
    Functor.isoWhiskerRight (iso s) (D.inverseImage f) ≪≫ Functor.leftUnitor _ =
      Cat.Hom.toNatIso (D.sheaves.isoMapOfCommSq
        (t := (Scheme.frobeniusOver p s).op.toLoc) (r := f.op.toLoc) (l := f.op.toLoc)
        (b := (Scheme.frobeniusOver p t).op.toLoc)
        ⟨congrArg (fun g => g.op.toLoc) sq.w.symm⟩) ≪≫
        Functor.isoWhiskerLeft (D.inverseImage f) (iso t) ≪≫ Functor.rightUnitor _

variable (C : Type u₁) [Category.{v₁} C]

/-- Reindexing a family `K : X → C` along a map `h : Y → X`: `h^* K = K ∘ h`. -/
@[simps]
def reindex {X Y : Type u} (h : Y → X) : (X → C) ⥤ (Y → C) where
  obj K y := K (h y)
  map α y := α (h y)

/-- The pseudofunctor `X ↦ (X → C)`, `f ↦ f^* = reindex f`, on schemes; its comparisons are
identities, since reindexing is strictly functorial. -/
def pointwiseSheaves :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{max u v₁, max u u₁} :=
  LocallyDiscrete.mkPseudofunctor (fun X => Cat.of (X.unop → C))
    (fun f => (reindex C (fun y => f.unop.base y)).toCatHom)
    (fun _ => Iso.refl _) (fun _ _ => Iso.refl _)
    (by intros; ext; exact id_comp_id_comp_id _) (by intros; ext; exact id_comp_id _)
    (by intros; ext; exact id_comp_id _)

variable {C}

/-- The composition comparisons of `pointwiseSheaves` are identities on each point. -/
theorem pointwiseSheaves_mapComp'_hom_app {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (fg : a ⟶ c) (h : f ≫ g = fg) (K : (pointwiseSheaves C).obj a) (y) :
    ((pointwiseSheaves C).mapComp' f g fg h).hom.toNatTrans.app K y =
      eqToHom (by subst h; rfl) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- Reindexing a morphism of families along an equality of points. -/
theorem app_comp_eqToHom {X : Type u} {K L : X → C} (α : K ⟶ L) {a b : X} (e : a = b) :
    α a ≫ eqToHom (congrArg L e) = eqToHom (congrArg K e) ≫ α b := by
  subst e
  simp

/-- Two composites of identifications `a = b = d` agree. -/
theorem eqToHom_comp_id_eq {a b d : C} (h₁ : a = d) (h₂ : a = b) (h₃ : b = d) :
    eqToHom h₁ ≫ 𝟙 d = (𝟙 a ≫ eqToHom h₂) ≫ eqToHom h₃ ≫ 𝟙 d := by
  simp

variable [MonoidalCategory C]

variable (C)

/-- Reindexing is strictly monoidal for the pointwise tensor product. -/
def reindexCoreMonoidal {X Y : Type u} (h : Y → X) : (reindex C h).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left _ _ := by
    ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ _ := by
    ext; exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity A B E := by
    ext i
    change (𝟙 (A (h i) ⊗ B (h i)) ▷ E (h i)) ≫ 𝟙 _ ≫ (α_ (A (h i)) (B (h i)) (E (h i))).hom =
      (α_ _ _ _).hom ≫ (A (h i) ◁ 𝟙 (B (h i) ⊗ E (h i))) ≫ 𝟙 _
    simp
  left_unitality A := by
    ext i
    change (λ_ (A (h i))).hom = (𝟙 (𝟙_ C) ▷ A (h i)) ≫ 𝟙 _ ≫ (λ_ (A (h i))).hom
    simp
  right_unitality A := by
    ext i
    change (ρ_ (A (h i))).hom = (A (h i) ◁ 𝟙 (𝟙_ C)) ≫ 𝟙 _ ≫ (ρ_ (A (h i))).hom
    simp

/-- The pointwise pullback–tensor formalism on schemes: `D(X) = (X → C)` with the pointwise
tensor product, and `f^* K = K ∘ f`. -/
def pointwise : PullbackTensorFormalism.{max u v₁, max u u₁} Scheme.{u} where
  sheaves := pointwiseSheaves C
  monoidal a := inferInstanceAs (MonoidalCategory (a.as.unop → C))
  inverseImageMonoidal φ := (reindexCoreMonoidal C (fun y => φ.as.unop.base y)).toMonoidal

variable {C}

variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [Fintype F] [CharP F p]

/-- The canonical `F* : Fr_q^* K ≅ K` on the pointwise formalism: on the point `x` it is the
identification `K (Fr_q x) = K x`, as `Fr_q` is the identity on points. -/
def canonicalIso {X : Scheme.{u}} (s : X ⟶ Spec (.of F)) :
    (pointwise C).inverseImage (Scheme.frobeniusOver p s) ≅ 𝟭 ((pointwise C).Fiber X) :=
  NatIso.ofComponents
    (fun K => Pi.isoMk fun x => eqToIso (congrArg K ((frobeniusOver_base_appTop p s).1 x)))
    (fun {K L} α => by
      funext x
      exact app_comp_eqToHom α ((frobeniusOver_base_appTop p s).1 x))

/-- The component of `F*` at the point `x` is the identification `K (Fr_q x) = K x`. -/
theorem canonicalIso_hom_app {X : Scheme.{u}} (s : X ⟶ Spec (.of F))
    (K : (pointwise C).Fiber X) (x : X) :
    (canonicalIso (C := C) s).hom.app K x =
      eqToHom (congrArg K ((frobeniusOver_base_appTop p s).1 x)) :=
  rfl

variable (C p F) in
/-- The pointwise formalism `D(X) = (X → C)` over schemes over `F_q` with its canonical
Frobenius structure `F*`, the identification `Fr_q^* K = K ∘ Fr_q = K` (`Fr_q` is the identity
on points); the source's `F*` on the étalé space of a sheaf, read on points.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.1. -/
def pointwiseFrobeniusStructure : FrobeniusStructure (pointwise C) p F where
  iso s := canonicalIso s
  compat s t f hf sq := by
    have hw : f.op.toLoc ≫ (Scheme.frobeniusOver p t).op.toLoc =
        (Scheme.frobeniusOver p s).op.toLoc ≫ f.op.toLoc :=
      congrArg (fun g => g.op.toLoc) sq.w
    ext K
    funext y
    rw [Pseudofunctor.isoMapOfCommSq]
    change (canonicalIso s).hom.app K (f.base y) ≫ 𝟙 _ =
      (𝟙 _ ≫ ((pointwiseSheaves C).mapComp' f.op.toLoc (Scheme.frobeniusOver p t).op.toLoc
        ((Scheme.frobeniusOver p s).op.toLoc ≫ f.op.toLoc) hw).hom.toNatTrans.app K y) ≫
        (canonicalIso t).hom.app (((pointwise C).inverseImage f).obj K) y ≫ 𝟙 _
    erw [pointwiseSheaves_mapComp'_hom_app, canonicalIso_hom_app, canonicalIso_hom_app]
    exact eqToHom_comp_id_eq (C := C) _ _ _

/-- The concrete instance: the pointwise formalism of `ℚ`-vector spaces on schemes over `𝔽_2`, with
its canonical Frobenius structure.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 5.1.1. -/
def frobeniusStructure_pointwise_rat :
    FrobeniusStructure (pointwise (ModuleCat.{0} ℚ) : PullbackTensorFormalism Scheme.{0}) 2
      (ZMod 2) :=
  pointwiseFrobeniusStructure (ModuleCat.{0} ℚ) 2 (ZMod 2)

end

end RT.Witnesses.AlgebraicGeometry.FunctorOfPoints.Frobenius.QPower
