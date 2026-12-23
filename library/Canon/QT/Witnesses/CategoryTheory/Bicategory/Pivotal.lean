import Canon.CategoryTheory.Bicategory.Pivotal
import Canon.CategoryTheory.Bicategory.Pivotal.Sanity

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace QT.Witnesses.CategoryTheory.Bicategory.Pivotal

open _root_.CategoryTheory.Bicategory.PivotalSanity

variable {a b : PtZ4} {f g : a ⟶ b}

theorem val_oneIso_hom (h : f = g) : Cell2.val (oneIso h).hom = 1 := rfl
theorem val_oneIso_inv (h : f = g) : Cell2.val (oneIso h).inv = 1 := rfl

/-- The tensor `(f, g) ↦ f + g`, `(a, b) ↦ a · b`, all constraints `1`. -/
def tensorZ4 : PtZ4 × PtZ4 ⥤ᵖ PtZ4 where
  obj _ := PtZ4.star
  map f := (f.1 + f.2 : Cell1)
  map₂ {_ _ f g} η := Cell2.mk (Cell2.val η.1 * Cell2.val η.2) (fun h => by
    by_cases h1 : f.1 = g.1
    · rw [Cell2.eq_zero η.2 (fun h2 => h (by rw [h1, h2])), mul_zero]
    · rw [Cell2.eq_zero η.1 h1, zero_mul])
  map₂_id := by intros; exact Cell2.ext (one_mul 1)
  map₂_comp := by intros; exact Cell2.ext (mul_mul_mul_comm _ _ _ _)
  mapId _ := oneIso (add_zero _)
  mapComp f g := oneIso (add_add_add_comm f.1 g.1 f.2 g.2)
  map₂_whisker_left := by intros; exact Cell2.ext (eq_one_mul_mul_one' _)
  map₂_whisker_right := by intros; exact Cell2.ext (eq_one_mul_mul_one' _)
  map₂_associator := by intros; exact Cell2.ext rfl
  map₂_left_unitor := by intros; exact Cell2.ext rfl
  map₂_right_unitor := by intros; exact Cell2.ext rfl

theorem val_tensorZ4_map₂ {x y : PtZ4 × PtZ4} {f g : x ⟶ y} (η : f ⟶ g) :
    Cell2.val (tensorZ4.map₂ η) = Cell2.val η.1 * Cell2.val η.2 := rfl
theorem val_tensorZ4_mapId_hom (x : PtZ4 × PtZ4) : Cell2.val (tensorZ4.mapId x).hom = 1 := rfl
theorem val_tensorZ4_mapId_inv (x : PtZ4 × PtZ4) : Cell2.val (tensorZ4.mapId x).inv = 1 := rfl
theorem val_tensorZ4_mapComp_hom {x y z : PtZ4 × PtZ4} (f : x ⟶ y) (g : y ⟶ z) :
    Cell2.val (tensorZ4.mapComp f g).hom = 1 := rfl
theorem val_tensorZ4_mapComp_inv {x y z : PtZ4 × PtZ4} (f : x ⟶ y) (g : y ⟶ z) :
    Cell2.val (tensorZ4.mapComp f g).inv = 1 := rfl

section Scalar

variable {X : Type u} [Bicategory.{w, v} X]

/-- A homomorphism into `Vec_{ℤ/4}` is *scalar* if its unit and composition cells are `1`. -/
structure IsScalar (F : X ⥤ᵖ PtZ4) : Prop where
  mapId (x : X) : Cell2.val (F.mapId x).hom = 1
  mapComp {x y z : X} (f : x ⟶ y) (g : y ⟶ z) : Cell2.val (F.mapComp f g).hom = 1

/-- The strong transformation with identity components and naturality cells `1` between two scalar
homomorphisms agreeing on 1-cells and on the scalars of 2-cells. -/
def scalarTrans (F G : X ⥤ᵖ PtZ4) (hF : IsScalar F) (hG : IsScalar G)
    (hmap : ∀ {x y : X} (f : x ⟶ y), (F.map f : Cell1) = G.map f)
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g), Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ⟶ G where
  app _ := (0 : Cell1)
  naturality f := oneIso (show (F.map f : Cell1) + 0 = 0 + G.map f by rw [add_zero, zero_add, hmap])
  naturality_naturality η := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso_hom, hmap₂, mul_one,
      one_mul])
  naturality_id x := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso_hom, hF.mapId, hG.mapId,
      val_leftUnitor_hom, val_rightUnitor_inv, mul_one])
  naturality_comp f g := Cell2.ext (by
    simp only [val_comp, val_whiskerLeft, val_whiskerRight, val_oneIso_hom, hF.mapComp,
      hG.mapComp, val_associator_hom, val_associator_inv, mul_one])

/-- The adjoint equivalence of `scalarTrans` and its reverse, unit and counit `1`. -/
def scalarEquiv (F G : X ⥤ᵖ PtZ4) (hF : IsScalar F) (hG : IsScalar G)
    (hmap : ∀ {x y : X} (f : x ⟶ y), (F.map f : Cell1) = G.map f)
    (hmap₂ : ∀ {x y : X} {f g : x ⟶ y} (η : f ⟶ g), Cell2.val (F.map₂ η) = Cell2.val (G.map₂ η)) :
    F ≌ G where
  hom := scalarTrans F G hF hG hmap hmap₂
  inv := scalarTrans G F hG hF (fun f => (hmap f).symm) (fun η => (hmap₂ η).symm)
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso rfl) (fun _ => Cell2.ext rfl)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => oneIso rfl) (fun _ => Cell2.ext rfl)
  left_triangle := by ext; exact Cell2.ext rfl

end Scalar

theorem isScalar_tensorZ4 : IsScalar tensorZ4 := ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- The tensor product and associator of `Vec_{ℤ/4}`: `a = 1`. -/
def assocZ4 : TensorAssociator PtZ4 where
  tensor := tensorZ4
  associator := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => add_assoc _ _ _) (fun _ => mul_assoc _ _ _)

/-- The pentagonator `π = 1`. -/
def pentZ4 : Pentagonator assocZ4 where
  app _ _ _ _ := oneIso rfl
  naturality _ _ _ _ := Cell2.ext rfl

theorem associahedron_pentZ4 : pentZ4.Associahedron := fun _ _ _ _ _ => Cell2.ext rfl

/-- The unit `I = ∗` with unitors `l = r = 1`. -/
def unitZ4' : TensorUnit assocZ4 where
  unit := PtZ4.star
  leftUnitor := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => zero_add _) (fun _ => one_mul _)
  rightUnitor := scalarEquiv _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩
    (fun _ => add_zero _) (fun _ => mul_one _)

/-- The 2-unitors `λ = μ = ρ = 1`. -/
def twoUnitorsZ4 : TwoUnitors unitZ4' :=
  TwoUnitors.ofInverse
    (leftApp := fun _ _ => oneIso rfl)
    (left_naturality := fun _ _ => Cell2.ext rfl)
    (middleApp := fun _ _ => oneIso rfl)
    (middle_naturality := fun _ _ => Cell2.ext rfl)
    (rightApp := fun _ _ => oneIso rfl)
    (right_naturality := fun _ _ => Cell2.ext rfl)

/-- `Vec_{ℤ/4}` as a monoidal 2-category: the delooping of the symmetric monoidal category of
`ℤ/4`-graded lines over `ZMod 5`, restricted to the simple objects. -/
def monZ4 : MonoidalBicategory PtZ4 where
  toTensorAssociator := assocZ4
  pentagonator := pentZ4
  associahedron := associahedron_pentZ4
  tensorUnit := unitZ4'
  twoUnitors := twoUnitorsZ4
  unitPrism₂ _ _ _ := Cell2.ext rfl
  unitPrism₃ _ _ _ := Cell2.ext rfl

theorem monZ4_tensor : monZ4.tensor = tensorZ4 := rfl

theorem chi_zero_add (f : Cell1) : chi (0 + f) = chi f := congrArg chi (zero_add f)
theorem chi_add_zero (f : Cell1) : chi (f + 0) = chi f := congrArg chi (add_zero f)

/-- `Vec_{ℤ/4}` with `⊗ = +` and the planar pivotal structure `g* = -g`, `η_g = χ(g)`,
`ε_g = χ(g)⁻¹`: a monoidal planar pivotal 2-category. -/
def mp : MonoidalPlanarPivotal PtZ4 monZ4 where
  toPlanarPivotal := pivZ4
  dual_tensorLeft _ _ _ f := by
    show -((0 : Cell1) + f) = 0 + -f
    rw [zero_add, zero_add]
  dual_tensorRight _ _ _ f := by
    show -(f + (0 : Cell1)) = -f + 0
    rw [add_zero, add_zero]
  unit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change chi (0 + f) * 1 = 1 * ((1 * chi f) * 1)
    rw [chi_zero_add]; ring)
  counit_tensorLeft _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change 1 * chi (-(0 + f)) = 1 * ((1 * chi (-f)) * 1)
    rw [zero_add]; ring)
  unit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change chi (f + 0) * 1 = 1 * ((chi f * 1) * 1)
    rw [chi_add_zero]; ring)
  counit_tensorRight _ _ _ f := Cell2.ext (by
    rw [val_comp, val_eqToHom]
    change 1 * chi (-(f + 0)) = 1 * ((chi (-f) * 1) * 1)
    rw [add_zero]; ring)

/-- A 2-cell with non-zero scalar is an endomorphism: `f ⟶ g` is zero unless `f = g`. -/
theorem eq_of_val_eq_one {a b : PtZ4} {f g : a ⟶ b} (x : f ⟶ g) (hx : Cell2.val x = 1) : f = g :=
  by_contra fun h => absurd ((Cell2.eq_zero x h).symm.trans hx) (by decide)

theorem exists_eq_eqToIso {a b : PtZ4} {f g : a ⟶ b} (i : f ≅ g) (hi : Cell2.val i.hom = 1) :
    ∃ e, i = eqToIso e :=
  ⟨eq_of_val_eq_one i.hom hi, Iso.ext (Cell2.ext (by rw [hi, eqToIso.hom, val_eqToHom]))⟩

/-- `(Vec_{ℤ/4}, +)` is a Gray monoid: strict, all constraint cells `1`, and `⊗` cubical. -/
theorem isGrayMonoid_monZ4 :
    IsGrayMonoid monZ4.toTensorAssociator monZ4.pentagonator monZ4.twoUnitors where
  tensorObj_assoc _ _ _ := rfl
  tensorObj_unit_left _ := rfl
  tensorObj_unit_right _ := rfl
  assocApp _ _ _ := rfl
  assocInvApp _ _ _ := rfl
  assocNat _ _ _ := exists_eq_eqToIso _ rfl
  assocInvNat _ _ _ := exists_eq_eqToIso _ rfl
  assocUnit _ _ _ := ⟨rfl, rfl⟩
  assocCounit _ _ _ := ⟨rfl, rfl⟩
  lApp _ := rfl
  rApp _ := rfl
  lInvApp _ := rfl
  rInvApp _ := rfl
  lNat _ := exists_eq_eqToIso _ rfl
  rNat _ := exists_eq_eqToIso _ rfl
  lUnit _ := ⟨rfl, rfl⟩
  lCounit _ := ⟨rfl, rfl⟩
  rUnit _ := ⟨rfl, rfl⟩
  rCounit _ := ⟨rfl, rfl⟩
  pentagonator _ _ _ _ := exists_eq_eqToIso _ rfl
  leftApp _ _ := exists_eq_eqToIso _ rfl
  middleApp _ _ := exists_eq_eqToIso _ rfl
  rightApp _ _ := exists_eq_eqToIso _ rfl
  isCubical := ⟨fun _ => exists_eq_eqToIso _ rfl, fun _ _ _ => exists_eq_eqToIso _ rfl,
    fun _ _ _ => exists_eq_eqToIso _ rfl⟩

/-- The dual pair `⟨∗, ∗⟩` of the unit object: `e = c = 1_∗`, cusps `1`. -/
def pairZ4 : monZ4.DualPair where
  left := PtZ4.star
  right := PtZ4.star
  ev := (0 : Cell1)
  coev := (0 : Cell1)
  cuspLeft := oneIso rfl
  cuspRight := oneIso rfl

theorem isCoherent_pairZ4 : pairZ4.IsCoherent := ⟨Cell2.ext rfl, Cell2.ext rfl⟩

/-- `Vec_{ℤ/4}` with `⊗ = +`, the planar pivotal structure `g* = -g`, `η_g = χ(g)`,
`ε_g = χ(g)⁻¹`, and the dual pair `⟨∗, ∗⟩`: a pivotal monoidal 2-category. -/
def piv : MonoidalPivotal PtZ4 monZ4 isGrayMonoid_monZ4 where
  toMonoidalPlanarPivotal := mp
  pair _ := pairZ4
  pair_left _ := rfl
  isCoherent _ := isCoherent_pairZ4
  pair_right_unit := rfl
  pair_right_tensor _ _ := rfl
  pair_right_right _ := rfl
  dual_ev _ := rfl
  coev_unit := ⟨rfl, rfl⟩
  ev_unit := ⟨rfl, rfl⟩
  cuspLeft_unit := ⟨rfl, Cell2.ext rfl⟩
  cuspRight_unit := ⟨rfl, Cell2.ext rfl⟩
  coev_tensor _ _ := ⟨rfl, rfl⟩
  ev_tensor _ _ := ⟨rfl, rfl⟩
  cuspLeft_tensor _ _ := ⟨rfl, rfl, rfl, rfl, Cell2.ext rfl⟩
  cuspRight_tensor _ _ := ⟨rfl, rfl, rfl, rfl, Cell2.ext rfl⟩
  dual_cuspRight _ := ⟨rfl, rfl, Cell2.ext rfl⟩
  surfaceRibbon {A A'} f := by
    rcases A with ⟨⟩; rcases A' with ⟨⟩
    refine ⟨?_, ?_, Cell2.ext ?_⟩
    · revert f; show ∀ f : Cell1, @Eq Cell1 _ _; decide
    · revert f; show ∀ f : Cell1, @Eq Cell1 _ _; decide
    · revert f; show ∀ f : Cell1, _; decide

/-- The pivotal unit of the 1-cell `1` is `χ(1) = 2`, not `1`. -/
theorem mp_unit_one : Cell2.val (mp.adj oneZ4).unit = 2 := rfl

/-- The tensor product of 1-cells is not trivial: `1 ⊗ 1 = 2`. -/
theorem tensorHom_one_one : (monZ4.tensorHom oneZ4 oneZ4 : Cell1) = (2 : ZMod 4) := rfl

end QT.Witnesses.CategoryTheory.Bicategory.Pivotal
