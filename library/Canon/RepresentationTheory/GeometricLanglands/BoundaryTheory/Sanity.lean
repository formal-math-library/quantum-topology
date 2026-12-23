/-
Tests and examples of factorization objects.
-/
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory
import Canon.RepresentationTheory.GeometricLanglands.BoundaryTheory.FactorizationAlgebra.Sanity

/-!
# Tests of factorization objects

In the factorization algebra `Z_I = ∏_{x ∈ I} A_x` of preorders `A_x` with chosen elements `a_x`, a
factorization object is the same as a family of elements `t_x ≥ a_x`.
-/

namespace ComplementaryLemmas.FactorizationTests

open CategoryTheory Bicategory CatCartesian LocallyDiscrete
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

section Laws

universe w v u u₁

theorem isIso_of_comp_eq {D : Type*} [Category D] {x y z : D} {f : x ⟶ y} {g : y ≅ z} {h : x ⟶ z}
    (hh : IsIso h) (e : f ≫ g.hom = h) : IsIso f := by
  rw [← Iso.eq_comp_inv] at e
  rw [e]
  infer_instance

theorem isIso_whiskerLeft {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f f' : a ⟶ b}
    (e : f ≅ f') {g h : b ⟶ c} (η : g ⟶ h) (hη : IsIso (f ◁ η)) : IsIso (f' ◁ η) :=
  isIso_of_comp_eq (g := (whiskerRightIso e h).symm) (h := (whiskerRightIso e g).inv ≫ f ◁ η)
    inferInstance (whisker_exchange e.inv η)

theorem isIso_of_square {B : Type u} [Bicategory.{w, v} B] {a b c d : B} {i : a ⟶ b} {p : b ⟶ b}
    (e : p ≅ 𝟙 b) {q : c ⟶ d} {x y : b ⟶ c} {x' y' : b ⟶ d} {φ : x ⟶ y} {φ' : x' ⟶ y'}
    (m : p ≫ x' ≅ x ≫ q) (n : p ≫ y' ≅ y ≫ q) (h : p ◁ φ' ≫ n.hom = m.hom ≫ φ ▷ q)
    (hφ : IsIso (i ◁ φ)) : IsIso (i ◁ φ') := by
  have h₁ : IsIso (i ◁ φ ▷ q) := by
    rw [whisker_assoc_symm]
    infer_instance
  have h₂ : IsIso (i ◁ p ◁ φ') :=
    isIso_of_comp_eq (g := whiskerLeftIso i n) (h := i ◁ m.hom ≫ i ◁ φ ▷ q) inferInstance (by
      rw [whiskerLeftIso_hom, ← whiskerLeft_comp, h, whiskerLeft_comp])
  refine isIso_whiskerLeft (whiskerLeftIso i e ≪≫ ρ_ i) φ' ?_
  rw [comp_whiskerLeft]
  infer_instance

variable {C : SymMonBicat.{w, v, u}} {P : Type u₁} {Z : UnitalFactorizationAlgebra C P}

variable (Z) in
/-- The unit of `Z` is a factorization object, with the identity as unit morphism. -/
def unitObject : Z.FactorizationObject where
  toTransformation := Z.unit
  fromUnit := (SymMonBicat.homCategory _ _).id Z.unit

theorem unitObject_app (F : FinsetFamily P) : (unitObject Z).app F = Z.vacuum F := rfl

/-- Joining the values at three families gives the same in either order of bracketing. -/
theorem join_assoc (Θ : Z.FactorizationObject) :
    TensorComparison.MBTA1 Θ.values Θ.join Z.emptyValue.ω Z.exactValues.ω :=
  Θ.toTransformation.mbta1

/-- The unit morphism of a factorization object is invertible where there is no point. -/
theorem isIso_unitMap_empty (Θ : Z.FactorizationObject) : IsIso (Θ.unitMap (.single ∅)) := by
  let f : (⟨⟨.empty P⟩⟩ : LocallyDiscrete (WideSubcategory (FinsetFamily.exact P))) ⟶
      ⟨⟨.single ∅⟩⟩ := Quiver.Hom.toLoc ⟨(FinsetFamily.fromEmpty P).app ⟨.single ∅⟩,
        fun _ x hx => (Finset.notMem_empty x hx).elim⟩
  exact isIso_of_square (i := Z.toHomomorphism.ι.hom) (Z.toHomomorphism.mapId _)
    (Z.unit.naturality f) (Θ.toTransformation.naturality f) (Θ.fromUnit.naturality f)
    (isIso_whiskerLeft (whiskerLeftIso _ (Z.toHomomorphism.mapId _) ≪≫ ρ_ _) _
      (isIso_of_comp_eq (g := Θ.toTransformation.unitMod) Z.unit.unitMod.isIso_hom
        Θ.fromUnit.unit_comm))

end Laws

open FinsetFamily

variable {P : Type} {A : P → Type} [∀ x, Preorder (A x)] (a : ∀ x, A x)

/-- The family with the members `t_x`. -/
def constSections (t : ∀ x, A x) (F : FinsetFamily P) : Sections A F := fun _ x => t x

omit [∀ x, Preorder (A x)] in
theorem extend_constSections (t : ∀ x, A x) {F G : FinsetFamily P} (f : F ⟶ G)
    (hf : FinsetFamily.exact P f) : extend a f (constSections t F) = constSections t G :=
  extend_restrict a f hf (constSections t G)

omit [∀ x, Preorder (A x)] in
theorem extend_join_constSections (t : ∀ x, A x) (F G : FinsetFamily P) :
    extend a (𝟙 (F.sum G)) (join (constSections t F, constSections t G)) =
      constSections t (F.sum G) :=
  (extend_id a _ (join (constSections t F, constSections t G))).trans
    (join_split (constSections t (F.sum G)))

theorem extend_le_constSections {t : ∀ x, A x} (h : ∀ x, a x ≤ t x) (F : FinsetFamily P)
    (s : Sections A (FinsetFamily.empty P)) :
    extend a ((fromEmpty P).app ⟨F⟩) s ≤ constSections t F := fun k ⟨x, hx⟩ =>
  (extend_new a ((fromEmpty P).app ⟨F⟩) s k x hx fun k => k.elim).trans_le (h x)

variable {a} {t : ∀ x, A x} (h : ∀ x, a x ≤ t x)

/-- The factorization algebra object `Θ_I = (t_x)_{x ∈ I}` of elements `t_x ≥ a_x`. -/
noncomputable def preorderObject : (preorderAlgebra a).FactorizationObject where
  toTransformation :=
    { app := fun F => ((Functor.const (Sections A (FinsetFamily.empty P))).obj
        (constSections t F.as.obj)).toCatHom
      naturality := fun f => @isoOfObj _ _ (isThin_sections a _) _ _ fun _ =>
        (extend_constSections a t f.as.1 f.as.2).symm
      naturality_naturality := by intros; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      naturality_id := by intros; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      naturality_comp := by intros; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      tensorMod := fun F G => @isoOfObj _ _ (isThin_sections a _) _ _ fun _ =>
        extend_join_constSections a t F.as.obj G.as.obj
      tensorMod_naturality := by
        intro _ _ _ _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      unitMod := @isoOfObj _ _ (isThin_sections a _) _ _ fun _ => funext fun k => k.elim
      mbta1 := by intro _ _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      mbta2 := by intro _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      mbta3 := by intro _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      bta1 := by intro _ _; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _ }
  fromUnit :=
    { app := fun F => @homOfObj _ _ (isThin_sections a _) _ _ fun s =>
        homOfLE (X := Sections A F.as.obj) (extend_le_constSections a h F.as.obj s)
      naturality := by intros; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      tensor_comm := by intros; exact @thin_ext _ _ (isThin_sections a _) _ _ _ _
      unit_comm := by exact @thin_ext _ _ (isThin_sections a _) _ _ _ _ }

variable (a) in
/-- The family of elements that is the value `Θ_F` of a factorization object. -/
noncomputable def valueAt (Θ : (preorderAlgebra a).FactorizationObject) (F : FinsetFamily P) :
    Sections A F :=
  (Θ.app F).toFunctor.obj unitPoint

theorem valueAt_preorderObject (F : FinsetFamily P) :
    valueAt a (preorderObject h) F = constSections t F := rfl

/-- The value of a factorization object at a point `x` is at least `a_x`. -/
theorem le_valueAt (Θ : (preorderAlgebra a).FactorizationObject) (I : Finset P) {x : P}
    (hx : x ∈ I) : a x ≤ valueAt a Θ (.single I) () ⟨x, hx⟩ := by
  have h := leOfHom (X := Sections A (.single I)) ((Θ.unitMap (.single I)).toNatTrans.app unitPoint)
  exact (extend_new a ((fromEmpty P).app ⟨.single I⟩) (emptySection A) () x hx
    fun k => k.elim).symm.trans_le (h () ⟨x, hx⟩)

/-- The value `Θ_F` at the unique element of `Z_()`. -/
theorem valueAt_eq (Θ : (preorderAlgebra a).FactorizationObject) (F : FinsetFamily P)
    (s : Sections A (FinsetFamily.empty P)) :
    valueAt a Θ F = (show Sections A F from (Θ.values.app ⟨⟨F⟩⟩).toFunctor.obj s) :=
  congrArg (Θ.values.app ⟨⟨F⟩⟩).toFunctor.obj (funext fun k => k.elim : emptySection A = s)

/-- The values of a factorization object at two families with the same points agree. -/
theorem valueAt_antisymm (Θ : (preorderAlgebra a).FactorizationObject) {F G : FinsetFamily P}
    (f : F ⟶ G) (hf : exact P f) :
    valueAt a Θ G ≤ extend a f (valueAt a Θ F) ∧ extend a f (valueAt a Θ F) ≤ valueAt a Θ G :=
  let e := Θ.values.naturality (a := ⟨⟨F⟩⟩) (b := ⟨⟨G⟩⟩) (Quiver.Hom.toLoc ⟨f, hf⟩)
  ⟨(valueAt_eq Θ G _).trans_le
      (leOfHom (X := Sections A G) (e.hom.toNatTrans.app (emptySection A))),
    (leOfHom (X := Sections A G) (e.inv.toNatTrans.app (emptySection A))).trans_eq
      (valueAt_eq Θ G _).symm⟩

/-- The value of a factorization object at two families together is made up of the two values. -/
theorem valueAt_sum_antisymm (Θ : (preorderAlgebra a).FactorizationObject) (F G : FinsetFamily P) :
    valueAt a Θ (F.sum G) ≤ join (valueAt a Θ F, valueAt a Θ G) ∧
      join (valueAt a Θ F, valueAt a Θ G) ≤ valueAt a Θ (F.sum G) :=
  let e := Θ.join ⟨⟨F⟩⟩ ⟨⟨G⟩⟩
  let s := (emptySection A, emptySection A)
  have h := extend_id a _ (join (valueAt a Θ F, valueAt a Θ G))
  ⟨(valueAt_eq Θ (F.sum G) _).trans_le ((leOfHom (X := Sections A (F.sum G))
      (e.inv.toNatTrans.app s)).trans h.le), h.ge.trans ((leOfHom (X := Sections A (F.sum G))
      (e.hom.toNatTrans.app s)).trans_eq (valueAt_eq Θ (F.sum G) _).symm)⟩

/-- A factorization object is determined by its values at the points: at a finite set `I` and
`x ∈ I`, it has the value that it has at `x`. -/
theorem valueAt_point_antisymm [DecidableEq P] (Θ : (preorderAlgebra a).FactorizationObject)
    (I : Finset P) {x : P} (hx : x ∈ I) :
    valueAt a Θ (.single I) () ⟨x, hx⟩ ≤
        valueAt a Θ (.single {x}) () ⟨x, Finset.mem_singleton_self x⟩ ∧
      valueAt a Θ (.single {x}) () ⟨x, Finset.mem_singleton_self x⟩ ≤
        valueAt a Θ (.single I) () ⟨x, hx⟩ := by
  have hI : {x} ∪ I.erase x = I := by rw [← Finset.insert_eq, Finset.insert_erase hx]
  obtain ⟨f⟩ : Nonempty ((single {x}).sum (single (I.erase x)) ⟶ single I) := by
    have := (nonempty_hom_union_iff {x} (I.erase x)).2
      (Finset.disjoint_singleton_left.2 (Finset.notMem_erase x I))
    rwa [hI] at this
  have hf : exact P f := fun _ y hy => by
    obtain h | h := Finset.mem_union.1 (hI.symm ▸ hy)
    exacts [⟨Sum.inl (), rfl, h⟩, ⟨Sum.inr (), rfl, h⟩]
  have h₁ := valueAt_antisymm Θ f hf
  have h₂ := extend_apply a f (valueAt a Θ _) (Sum.inl ()) x (Finset.mem_singleton_self x) hx
  have h₃ := valueAt_sum_antisymm Θ (.single {x}) (.single (I.erase x))
  exact ⟨(h₁.1 () _).trans (h₂.trans_le (h₃.1 (Sum.inl ()) _)),
    (h₃.2 (Sum.inl ()) _).trans (h₂.symm.trans_le (h₁.2 () _))⟩

end ComplementaryLemmas.FactorizationTests
