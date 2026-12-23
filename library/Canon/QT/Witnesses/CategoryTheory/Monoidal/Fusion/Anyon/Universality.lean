import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Universality
import Mathlib.Data.ZMod.Defs

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.Anyon.Universality

/-- A line of degree `as`. -/
structure Ln (G : Type) where
  /-- The degree. -/
  as : G

variable {G : Type}

/-- The scalars allowed from `X` to `Y`, zero unless the degrees agree. -/
def homSub (X Y : Ln G) : Submodule ℂ ℂ where
  carrier := {z | X.as ≠ Y.as → z = 0}
  add_mem' {a b} ha hb := by
    change X.as ≠ Y.as → a = 0 at ha
    change X.as ≠ Y.as → b = 0 at hb
    change X.as ≠ Y.as → a + b = 0
    intro h; rw [ha h, hb h, add_zero]
  zero_mem' := by change X.as ≠ Y.as → (0 : ℂ) = 0; exact fun _ => rfl
  smul_mem' c z hz := by
    change X.as ≠ Y.as → z = 0 at hz
    change X.as ≠ Y.as → c • z = 0
    intro h; rw [hz h, smul_zero]

/-- Composition multiplies scalars. -/
def lcomp {X Y Z : Ln G} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, show X.as ≠ Z.as → f.1 * g.1 = 0 from fun h => by
    by_cases hXY : X.as = Y.as
    · rw [(g.2 : Y.as ≠ Z.as → g.1 = 0) (fun e => h (hXY.trans e)), mul_zero]
    · rw [(f.2 : X.as ≠ Y.as → f.1 = 0) hXY, zero_mul]⟩

/-- Graded lines form a category. -/
instance category : Category (Ln G) where
  Hom X Y := homSub X Y
  id X := ⟨1, show X.as ≠ X.as → (1 : ℂ) = 0 from fun h => (h rfl).elim⟩
  comp := lcomp
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def v {X Y : Ln G} (f : X ⟶ Y) : ℂ := Subtype.val (f : homSub X Y)

theorem hom_ext {X Y : Ln G} {f g : X ⟶ Y} (h : v f = v g) : f = g := Subtype.ext h

theorem v_eq_zero {X Y : Ln G} (f : X ⟶ Y) (h : X.as ≠ Y.as) : v f = 0 :=
  ((f : homSub X Y).2 : X.as ≠ Y.as → v f = 0) h

/-- The morphism with scalar `z` between lines of equal degree. -/
def ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : X ⟶ Y :=
  ⟨z, show X.as ≠ Y.as → z = 0 from fun h' => (h' h).elim⟩

/-- The morphism with scalar `z`, given that `z = 0` across degrees. -/
def mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : X ⟶ Y := ⟨z, hz⟩

@[simp] theorem v_ofEq {X Y : Ln G} (h : X.as = Y.as) (z : ℂ) : v (ofEq h z) = z := rfl
@[simp] theorem v_mk {X Y : Ln G} (z : ℂ) (hz : X.as ≠ Y.as → z = 0) : v (mk z hz) = z := rfl
@[simp] theorem v_id (X : Ln G) : v (𝟙 X) = 1 := rfl
@[simp] theorem v_comp {X Y Z : Ln G} (f : X ⟶ Y) (g : Y ⟶ Z) : v (f ≫ g) = v f * v g := rfl

/-- A morphism is zero or between equal objects. -/
theorem deg_cases {X Y : Ln G} (f : X ⟶ Y) : X = Y ∨ v f = 0 := by
  by_cases h : X.as = Y.as
  · exact Or.inl (congrArg Ln.mk h)
  · exact Or.inr (v_eq_zero f h)

theorem as_eq_of_iso {X Y : Ln G} (e : X ≅ Y) : X.as = Y.as := by
  by_contra h
  have h1 : v e.hom * v e.inv = 1 := congrArg v e.hom_inv_id
  rw [v_eq_zero e.hom h, zero_mul] at h1
  exact zero_ne_one h1

/-- Graded lines are preadditive. -/
instance preadditive : Preadditive (Ln G) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := hom_ext (add_mul (v f) (v f') (v g))
  comp_add _ _ _ f g g' := hom_ext (mul_add (v f) (v g) (v g'))

/-- The isomorphism with scalar `1` between lines of equal degree. -/
def isoOfEq {X Y : Ln G} (h : X.as = Y.as) : X ≅ Y :=
  ⟨ofEq h 1, ofEq h.symm 1, hom_ext (mul_one 1), hom_ext (mul_one 1)⟩

/-- Every line is simple. -/
instance simple (X : Ln G) : Simple X where
  mono_isIso_iff_nonzero f _ := by
    constructor
    · intro _ h0
      have h1 : v f * v (inv f) = 1 := congrArg v (IsIso.hom_inv_id f)
      have h2 : v f = 0 := by rw [h0]; rfl
      rw [h2, zero_mul] at h1
      exact zero_ne_one h1
    · intro h0
      have hv : v f ≠ 0 := fun h => h0 (hom_ext h)
      have hd := not_not.1 (fun hd => hv (v_eq_zero f hd))
      exact ⟨⟨ofEq hd.symm (v f)⁻¹, hom_ext (mul_inv_cancel₀ hv), hom_ext (inv_mul_cancel₀ hv)⟩⟩

/-- Simple classes of graded lines are the degrees. -/
theorem out_as (g : G) :
    (_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out.as = g := by
  have h : Nonempty ((_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨g⟩ : Ln G)).out ≅ ⟨g⟩) :=
    _root_.Quotient.mk_out (s := isIsomorphicSetoid (Ln G)) _
  exact as_eq_of_iso h.some

/-- Simple classes of graded lines are the degrees. -/
def simpleClassEquiv : G ≃ SimpleClass (Ln G) where
  toFun g := ⟨_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) ⟨g⟩, simple _⟩
  invFun i := i.1.out.as
  left_inv g := out_as g
  right_inv i := Subtype.ext (_root_.Quotient.out_eq (s := isIsomorphicSetoid (Ln G)) i.1)

variable [AddCommGroup G]

/-- The tensor product adds degrees and multiplies scalars. -/
instance monoidalStruct : MonoidalCategoryStruct (Ln G) where
  tensorObj X Y := ⟨X.as + Y.as⟩
  whiskerLeft X _ _ f := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (X.as + ·) e)))
  whiskerRight f Y := mk (v f) (fun h => v_eq_zero f (fun e => h (congrArg (· + Y.as) e)))
  tensorHom f g := mk (v f * v g) (fun h => by
    rcases deg_cases f with rfl | hf
    · rw [v_eq_zero g (fun e => h (congrArg (_ + ·) e)), mul_zero]
    · rw [hf, zero_mul])
  tensorUnit := ⟨0⟩
  associator X Y Z := isoOfEq (add_assoc X.as Y.as Z.as)
  leftUnitor X := isoOfEq (zero_add X.as)
  rightUnitor X := isoOfEq (add_zero X.as)

@[simp] theorem v_whiskerLeft (X : Ln G) {Y Z : Ln G} (f : Y ⟶ Z) : v (X ◁ f) = v f := rfl
@[simp] theorem v_whiskerRight {X Y : Ln G} (f : X ⟶ Y) (Z : Ln G) : v (f ▷ Z) = v f := rfl
@[simp] theorem v_tensorHom {X₁ Y₁ X₂ Y₂ : Ln G} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    v (f ⊗ₘ g) = v f * v g := rfl
@[simp] theorem v_associator_hom (X Y Z : Ln G) : v (α_ X Y Z).hom = 1 := rfl
@[simp] theorem v_associator_inv (X Y Z : Ln G) : v (α_ X Y Z).inv = 1 := rfl
@[simp] theorem v_leftUnitor_hom (X : Ln G) : v (λ_ X).hom = 1 := rfl
@[simp] theorem v_leftUnitor_inv (X : Ln G) : v (λ_ X).inv = 1 := rfl
@[simp] theorem v_rightUnitor_hom (X : Ln G) : v (ρ_ X).hom = 1 := rfl
@[simp] theorem v_rightUnitor_inv (X : Ln G) : v (ρ_ X).inv = 1 := rfl

/-- Graded lines form a monoidal category. -/
instance monoidal : MonoidalCategory (Ln G) where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_left_comm, mul_assoc])
  whiskerLeft_id _ _ := hom_ext (by simp)
  id_whiskerRight _ _ := hom_ext (by simp)
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- Lines of opposite degrees are dual, unit and counit of scalar `1`. -/
@[instance_reducible] def pair (X Y : Ln G) (h : X.as + Y.as = 0) : ExactPairing X Y where
  coevaluation' := ofEq h.symm 1
  evaluation' := ofEq ((add_comm Y.as X.as).trans h) 1
  coevaluation_evaluation' := hom_ext (by simp)
  evaluation_coevaluation' := hom_ext (by simp)

/-- Right duals `⟨a⟩ᘁ = ⟨-a⟩`. -/
instance rightRigid : RightRigidCategory (Ln G) where
  rightDual X := { rightDual := ⟨-X.as⟩, exact := pair X ⟨-X.as⟩ (add_neg_cancel X.as) }

/-- The class of `⟨a⟩ᘁ` is the class of `⟨-a⟩`. -/
theorem dualClass_mk (a : G) :
    dualClass (_root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨a⟩ : Ln G)) =
      _root_.Quotient.mk (isIsomorphicSetoid (Ln G)) (⟨-a⟩ : Ln G) :=
  rfl

/-- The antiparticle involution on the classes of graded lines, `[⟨a⟩] ↦ [⟨-a⟩]`. -/
theorem dualClass_involutive :
    Function.Involutive (dualClass : _root_.Quotient (isIsomorphicSetoid (Ln G)) → _) := by
  intro q
  induction q using _root_.Quotient.inductionOn with
  | h X => exact _root_.Quotient.sound ⟨isoOfEq (neg_neg X.as)⟩

/-- A finite grading group gives finitely many anyon types. -/
instance finite_simpleClass [Finite G] : Finite (SimpleClass (Ln G)) :=
  Finite.of_equiv G simpleClassEquiv

/-- The label set of the anyon model `Ln G` of a finite abelian group `G`: anyon types the
degrees, vacuum `[⟨0⟩]`, antiparticle `[⟨a⟩] ↦ [⟨-a⟩]`. -/
def anyonLabelSet [Finite G] : AnyonLabelSet (Ln G) :=
  { unit := SimpleClass.unit
    dual := fun i => ⟨dualClass i.1, simple _⟩
    dual_involutive := fun i => Subtype.ext (dualClass_involutive i.1)
    dual_unit := Subtype.ext (_root_.Quotient.sound ⟨isoOfEq neg_zero⟩)
    unit_eq := rfl
    dual_eq := fun _ => rfl }

/-- The `ℤ/3` Abelian anyon model `Vec_{ℤ/3}` (`ℤ/3`-graded complex lines): its label set
`{0, 1, 2}`, vacuum `0`, antiparticles `0̂ = 0`, `1̂ = 2`, `2̂ = 1` (Rowell–Wang, Mathematics of
topological quantum computing, §2.3, p. 7, in this anyon model).
Catalogue: qt-con-label-set-representative-anyons-vacuum-antiparticles-and-ran. -/
def anyonLabelSetZMod3 : AnyonLabelSet (Ln (ZMod 3)) := anyonLabelSet

/-- Non-degeneracy: the model has rank `3`. -/
theorem rank_zmod3 : SimpleClass.rank (Ln (ZMod 3)) = 3 := by
  rw [SimpleClass.rank, ← Nat.card_congr simpleClassEquiv, Nat.card_eq_fintype_card,
    ZMod.card]

/-- Non-degeneracy: the antiparticle of the anyon of degree `1` has degree `2`, so the
involution of `anyonLabelSetZMod3` is not the identity. -/
theorem anyonLabelSetZMod3_dual_one :
    anyonLabelSetZMod3.dual (simpleClassEquiv (1 : ZMod 3)) = simpleClassEquiv (2 : ZMod 3) :=
  Subtype.ext (_root_.Quotient.sound ⟨isoOfEq (G := ZMod 3) (by decide)⟩)

theorem anyonLabelSetZMod3_dual_ne :
    anyonLabelSetZMod3.dual (simpleClassEquiv (1 : ZMod 3)) ≠ simpleClassEquiv (1 : ZMod 3) := by
  rw [anyonLabelSetZMod3_dual_one, Ne, simpleClassEquiv.apply_eq_iff_eq]
  decide

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.Anyon.Universality
