import Canon.CategoryTheory.Tricategory.Gray
import Canon.CategoryTheory.Tricategory.Gray.Sanity

universe u

namespace QT.Witnesses.CategoryTheory.Tricategory.Gray

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory
open _root_.CategoryTheory.GrayCategory.Sanity
open scoped _root_.CategoryTheory.Pseudofunctor.StrongTrans _root_.CategoryTheory.Prod

/-- The two objects of the Gray category. -/
inductive Two : Type
  | a : Two
  | b : Two
  deriving DecidableEq

/-- The two objects are distinct. -/
theorem a_ne_b : Two.a ≠ Two.b := by decide

/-- The object swap `a ↔ b`. -/
def Two.swap : Two → Two
  | .a => .b
  | .b => .a

/-- `Scal k` has one object (the single 1-morphism of each hom-2-category). -/
instance (k : Type) : Subsingleton (Scal k) := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩

/-- `ScalHom k` has one element (the single 2-morphism of each hom-2-category). -/
instance (k : Type) : Subsingleton (ScalHom k) := ⟨fun ⟨⟩ ⟨⟩ => rfl⟩

section
variable (k : Type) [Field k]

/-- The two-object Gray category with hom-2-categories `Scal k` (one 1-morphism, one 2-morphism,
3-morphisms `k`) and composition `scalMul k` (multiplication of 3-morphisms): CMS §4.1's `T_D̂`
for two labels. The laws are those of the one-object `scalGray k`, which do not depend on the
objects. -/
abbrev twoScalGray : GrayCategory.{0, 0, 0, 0} where
  Obj := Two
  Hom _ _ := Scal k
  id _ := ⟨⟩
  comp _ _ _ := scalMul k
  comp_isCubical _ _ _ := (scalGray k).comp_isCubical () () ()
  id_comp _ _ := (scalGray k).id_comp () ()
  comp_id _ _ := (scalGray k).comp_id () ()
  assoc _ _ _ _ := (scalGray k).assoc () () () ()

/-- The 3-morphisms between any two parallel 2-morphisms form the field `k` (CMS Lemma 4.2's
hypothesis: one-dimensional 3-morphism spaces). -/
theorem threeCell_eq {x y : Two} {f g : (twoScalGray k).Hom x y} (X Y : f ⟶ g) :
    (X ⟶ Y) = k := rfl

/-- The unique isomorphism between two parallel 1-cells of `Scal k` (2-morphisms of the Gray
category): there is one 1-cell, so this is `eqToIso` of the equality of the two. -/
def scalIso {a b : Scal k} (X Y : a ⟶ b) : X ≅ Y :=
  eqToIso (Subsingleton.elim (α := ScalHom k) X Y)

/-- The forward 2-cell of `scalIso` is `1`. -/
theorem scalIso_hom {a b : Scal k} (X Y : a ⟶ b) : ((scalIso k X Y).hom : k) = 1 := by
  simp [scalIso, scal_eqToHom, scal_id_eq']

/-- The backward 2-cell of `scalIso` is `1`. -/
theorem scalIso_inv {a b : Scal k} (X Y : a ⟶ b) : ((scalIso k X Y).inv : k) = 1 := by
  simp [scalIso, scal_eqToHom, scal_id_eq']

/-- Every 1-morphism of `twoScalGray k` is a biequivalence (CMS Lemma 4.2's conclusion): its
inverse is the unique 1-morphism back, and the composites are the identity 1-morphisms. -/
theorem twoScal_isBiequivalence {x y : Two} (f : (twoScalGray k).Hom x y) :
    (twoScalGray k).IsBiequivalence f :=
  ⟨⟨⟩, ⟨⟨⟩, ⟨⟩, ⟨scalIso k _ _⟩, ⟨scalIso k _ _⟩⟩, ⟨⟨⟩, ⟨⟩, ⟨scalIso k _ _⟩, ⟨scalIso k _ _⟩⟩⟩

/-- Any two objects of `twoScalGray k` are biequivalent. -/
theorem twoScal_biequivalent (x y : Two) : (twoScalGray k).Biequivalent x y :=
  ⟨⟨⟩, twoScal_isBiequivalence k _⟩

/-- Inverses of the comparison cells of `scalMul k` are `1`. -/
theorem scalMul_mapId_inv (x : Scal k × Scal k) : ((scalMul k).mapId x).inv = (1 : k) := rfl

/-- See `scalMul_mapId_inv`. -/
theorem scalMul_mapComp_inv {x y z : Scal k × Scal k} (f : x ⟶ y) (g : y ⟶ z) :
    ((scalMul k).mapComp f g).inv = (1 : k) := rfl

end

/-- The identity equivalence `F ≌ F` of homomorphisms, transported to `F ≌ G` along `h : F = G`
(the associator and unitors of the tricategory of a Gray category). -/
def equivOfEq {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] {F G : B ⥤ᵖ C} (h : F = G) :
    Bicategory.Equivalence F G :=
  h ▸ Bicategory.Equivalence.id _

/-- The naturality 2-cells of a transported identity equivalence into `Scal k` are `1`. -/
theorem equivOfEq_naturality_hom {k : Type} [Field k] {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Scal k} (h : F = G) {x y : B} (f : x ⟶ y) :
    (((equivOfEq h).hom.naturality f).hom : k) = 1 := by
  subst h
  exact mul_one (1 : k)

/-- See `equivOfEq_naturality_hom`. -/
theorem equivOfEq_naturality_inv {k : Type} [Field k] {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Scal k} (h : F = G) {x y : B} (f : x ⟶ y) :
    (((equivOfEq h).hom.naturality f).inv : k) = 1 := by
  subst h
  exact mul_one (1 : k)

/-- Normalises an equation of 3-morphisms of a Gray category with hom-2-categories `Scal k` to an
identity in the field `k`: composition is multiplication, whiskering is the identity, and every
structural, comparison, duality and transported naturality cell is `1`. -/
local macro "scal_norm" : tactic => `(tactic| (
  simp [TricategoryData.compHom, TricategoryData.compHomIso, TricategoryData.compIdIso,
    TricategoryData.compTensorator, TricategoryData.compNat, TricategoryData.compIso3,
    TricategoryData.assocNat, TricategoryData.pentagonSourceNat,
    TricategoryData.pentagonTargetNat, TricategoryData.lNat, TricategoryData.rNat,
    pasteNat, idNat, bicategoricalComp, GrayCategory.tensorator, RightDuals.mate,
    RightDuals.dualCompIso, RightDuals.dualIdIso, conjugateEquiv_symm_apply',
    Bicategory.Adjunction.id, Bicategory.leftZigzag, Bicategory.rightZigzag,
    scal_comp_eq', scal_id_eq', scal_whiskerLeft, scal_whiskerRight, scal_associator_hom,
    scal_leftUnitor_hom, scal_rightUnitor_hom, scal_associator_inv, scal_leftUnitor_inv,
    scal_rightUnitor_inv, scalMul_map₂, scalMul_mapId_hom, scalMul_mapComp_hom,
    scalMul_mapId_inv, scalMul_mapComp_inv, scal_eqToHom, scalIso_hom, scalIso_inv,
    equivOfEq_naturality_hom, equivOfEq_naturality_inv, pfProd_mapId_hom_fst,
    pfProd_mapId_hom_snd, pfProd_mapComp_hom_fst, pfProd_mapComp_hom_snd, pfProd_map₂_fst,
    pfProd_map₂_snd, prodAssociator_mapId_hom, prodAssociator_mapComp_hom]))

section
variable (k : Type) [Field k]

/-- The tricategory data of `twoScalGray k`: its hom-2-categories, composition and identities,
with the identity associator and unitors transported along the strict laws (`equivOfEq`). -/
abbrev twoScalTricategoryData : TricategoryData.{0, 0, 0, 0} where
  Obj := Two
  Hom _ _ := Scal k
  comp _ _ _ := scalMul k
  id _ := ⟨⟩
  associator a b c d := equivOfEq ((twoScalGray k).assoc a b c d)
  leftUnitor a b := equivOfEq ((twoScalGray k).id_comp a b)
  rightUnitor a b := equivOfEq ((twoScalGray k).comp_id a b)

/-- The two objects of the tricategory data are distinct and its 3-morphisms form `k`. -/
theorem twoScalTricategoryData_obj_ne : (Two.a : (twoScalTricategoryData k).Obj) ≠ Two.b :=
  a_ne_b

/-- The pentagonator of the tricategory of `twoScalGray k`: identity components (as for every
Gray category, CMS §3.1); the modification law is an identity in `k`. -/
def twoScalPentagonator : (twoScalTricategoryData k).Pentagonator where
  app _ _ _ _ := scalIso k _ _
  naturality _ _ _ _ := by
    try simp only [twoScalTricategoryData]
    scal_norm

/-- The 2-unitors of the tricategory of `twoScalGray k`: identity components, modification laws
identities in `k`. -/
def twoScalTwoUnitors : (twoScalTricategoryData k).TwoUnitors where
  leftApp _ _ := scalIso k _ _
  left_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    scal_norm
  middleApp _ _ := scalIso k _ _
  middle_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    scal_norm
  rightApp _ _ := scalIso k _ _
  right_naturality _ _ := by
    try simp only [twoScalTricategoryData]
    scal_norm

set_option maxHeartbeats 1600000 in
/-- The associahedron for the identity pentagonator of the two-object Gray category
`twoScalGray k` (CMS §3.1: every Gray category is a tricategory with identity associator,
unitors, pentagonator and 2-unitors): an equation in `k` all of whose factors are `1`. -/
theorem twoScalPentagonator_associahedron : (twoScalPentagonator k).Associahedron := by
  intro a b c d e o A B C D E
  try simp only [twoScalTricategoryData, twoScalPentagonator]
  scal_norm

set_option maxHeartbeats 1600000 in
/-- The second unit prism for the identity 2-unitors of `twoScalGray k` against its identity
pentagonator: an equation in `k` all of whose factors are `1`. -/
theorem twoScalTwoUnitors_unitPrism₂ :
    (twoScalTwoUnitors k).UnitPrism₂ (twoScalPentagonator k) := by
  intro a b c d A C D
  try simp only [twoScalTricategoryData, twoScalPentagonator, twoScalTwoUnitors]
  scal_norm

set_option maxHeartbeats 1600000 in
/-- The third unit prism for the identity 2-unitors of `twoScalGray k` against its identity
pentagonator: an equation in `k` all of whose factors are `1`. -/
theorem twoScalTwoUnitors_unitPrism₃ :
    (twoScalTwoUnitors k).UnitPrism₃ (twoScalPentagonator k) := by
  intro a b c d A A' D
  try simp only [twoScalTricategoryData, twoScalPentagonator, twoScalTwoUnitors]
  scal_norm

/-- `twoScalGray k` is `k`-linear: whiskering is the identity on 3-morphisms and `f ⊙ -`,
`- ⊙ g` multiply by `1` (as for the one-object `scalGray k`). -/
theorem twoScalGray_isLinear : (twoScalGray k).IsLinear k where
  whiskerLeft _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  whiskerRight _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  compLeft := by intros; exact ⟨fun _ _ => mul_add _ _ _, fun _ _ => mul_left_comm _ _ _⟩
  compRight := by intros; exact ⟨fun _ _ => add_mul _ _ _, fun _ _ => mul_assoc _ _ _⟩

end

section
variable (k : Type) [Field k]

/-- The strictly pivotal structure on `Scal k`: the single 1-cell is its own dual, with unit and
counit `1`; the comparison cells of `(-)†` are `1` and `φ†† = φ`. -/
def scalPivotal : StrictPivotal (Scal k) where
  dual f := f
  adj _ :=
    { unit := (1 : k)
      counit := (1 : k)
      left_triangle := by scal_norm
      right_triangle := by scal_norm }
  dual_id _ := Subsingleton.elim (α := ScalHom k) _ _
  dual_comp _ _ := Subsingleton.elim (α := ScalHom k) _ _
  dualCompIso_eq _ _ := Iso.ext (by scal_norm)
  dualIdIso_eq _ := Iso.ext (by scal_norm)
  dual_dual _ := Subsingleton.elim (α := ScalHom k) _ _
  mate_mate _ := by scal_norm

/-- Duals on `twoScalGray k` (CMS Definition 3.8 at `T_D̂`): the pivotal structure `scalPivotal`
on every hom-2-category, `f# = f` (the unique 1-morphism back), fold `𝟙`, triangulator the
identity; the axioms a)–d) are identities in `k`. -/
def twoScalDuals : (twoScalGray k).Duals where
  pivotal _ _ := scalPivotal k
  compLeft_pivotal := by
    intros; unfold Pseudofunctor.IsStrictPivotal; intros
    exact Subsingleton.elim (α := ScalHom k) _ _
  compRight_pivotal := by
    intros; unfold Pseudofunctor.IsStrictPivotal; intros
    exact Subsingleton.elim (α := ScalHom k) _ _
  sharp f := f
  fold _ := 𝟙 _
  sharp_sharp _ := rfl
  triangulator _ := scalIso k _ _
  sharp_id _ := rfl
  fold_id _ := HEq.rfl
  triangulator_id _ := heq_of_eq (by scal_norm)
  sharp_comp _ _ := Subsingleton.elim (α := Scal k) _ _
  fold_comp _ _ := heq_of_eq (Subsingleton.elim (α := ScalHom k) _ _)
  triangulator_comp _ _ :=
    ⟨Subsingleton.elim (α := ScalHom k) _ _, heq_of_eq (by
      try simp only [twoScalGray, scalPivotal]
      scal_norm)⟩
  untwist _ :=
    ⟨Subsingleton.elim (α := ScalHom k) _ _, Subsingleton.elim (α := ScalHom k) _ _,
      heq_of_eq (by
        try simp only [twoScalGray, scalPivotal]
        scal_norm)⟩

/-- The fold of `twoScalDuals` at the identity is the identity 2-morphism (the unit axiom b)). -/
theorem twoScalDuals_fold_id (x : Two) :
    HEq ((twoScalDuals k).fold ((twoScalGray k).id x)) (𝟙 ((twoScalGray k).id x)) :=
  (twoScalDuals k).fold_id x

end

section
variable (k : Type) [Field k]

/-- The strict automorphism of `twoScalGray k` swapping the two objects, the identity on every
hom-2-category (CMS Definition 3.5(i)); not the identity functor (`swapFunctor_obj_ne`). -/
def swapFunctor : GrayCategory.StrictFunctor (twoScalGray k) (twoScalGray k) where
  obj := Two.swap
  mapHom _ _ := StrictPseudofunctor.id (Scal k)
  map_id _ := Subsingleton.elim (α := Scal k) _ _
  map_comp x y z := (GrayCategory.StrictFunctor.idFunctor (twoScalGray k)).map_comp x y z

/-- `swapFunctor` moves the object `a`. -/
theorem swapFunctor_obj_ne : (swapFunctor k).obj Two.a ≠ Two.a := fun h => a_ne_b h.symm

/-- `swapFunctor k` is a strict equivalence of Gray categories (CMS Definition 3.5): every
`F_{a,b}` is the identity 2-functor and every object is biequivalent to every other. -/
theorem swapFunctor_isEquivalence : (swapFunctor k).IsEquivalence where
  biessSurj _ _ x := ⟨x, 𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
  mapFunctor_isEquivalence _ _ x y := inferInstanceAs (𝟭 (x ⟶ y)).IsEquivalence
  triessSurj x := ⟨Two.a, twoScal_biequivalent k _ x⟩

/-- `swapFunctor k` preserves the duals `twoScalDuals k` (CMS Definition 3.9): on each
hom-2-category it is the identity, and the duality data are the same on both objects. -/
theorem swapFunctor_preservesDuals :
    (swapFunctor k).PreservesDuals (twoScalDuals k) (twoScalDuals k) where
  pivotal _ _ _ _ _ := rfl
  map_sharp _ := rfl
  map_fold _ := HEq.rfl
  map_triangulator _ := HEq.rfl

/-- `swapFunctor k` is a dual equivalence from `twoScalDuals k` to itself: it preserves duals
and is an equivalence of categories. -/
theorem swapFunctor_isDualEquivalence :
    (swapFunctor k).IsDualEquivalence (twoScalDuals k) (twoScalDuals k) :=
  ⟨swapFunctor_preservesDuals k, swapFunctor_isEquivalence k⟩

end

/-- The two-object Gray category `Σ³ℚ ⊗ codisc(2)`: CMS §4.1's `T_D̂` over `ℚ`, two objects. -/
abbrev twoGrayQ : GrayCategory.{0, 0, 0, 0} := twoScalGray ℚ

/-- The tricategory data of `twoGrayQ`. -/
abbrev twoTricategoryDataQ : TricategoryData.{0, 0, 0, 0} := twoScalTricategoryData ℚ

/-- The pentagonator of `twoGrayQ`. -/
def twoPentagonatorQ : twoTricategoryDataQ.Pentagonator := twoScalPentagonator ℚ

/-- The 2-unitors of `twoGrayQ`. -/
def twoTwoUnitorsQ : twoTricategoryDataQ.TwoUnitors := twoScalTwoUnitors ℚ

/-- `twoGrayQ` is `ℚ`-linear. -/
theorem twoGrayQ_isLinear : twoGrayQ.IsLinear ℚ := twoScalGray_isLinear ℚ

/-- Duals on `twoGrayQ`. -/
def twoDualsQ : twoGrayQ.Duals := twoScalDuals ℚ

/-- The object swap of `twoGrayQ`. -/
def swapFunctorQ : GrayCategory.StrictFunctor twoGrayQ twoGrayQ := swapFunctor ℚ

/-- The identity strict functor of `twoGrayQ` (a closed term, second row). -/
def idFunctorQ : GrayCategory.StrictFunctor twoGrayQ twoGrayQ :=
  GrayCategory.StrictFunctor.idFunctor twoGrayQ

/-- `swapFunctorQ` is not the identity on objects. -/
theorem swapFunctorQ_obj_ne : swapFunctorQ.obj Two.a ≠ Two.a := swapFunctor_obj_ne ℚ

/-- `swapFunctorQ` is a strict equivalence. -/
theorem swapFunctorQ_isEquivalence : swapFunctorQ.IsEquivalence := swapFunctor_isEquivalence ℚ

/-- `idFunctorQ` is a strict equivalence (second row). -/
theorem idFunctorQ_isEquivalence : idFunctorQ.IsEquivalence :=
  GrayCategory.StrictFunctor.idFunctor_isEquivalence twoGrayQ

/-- `swapFunctorQ` preserves `twoDualsQ`. -/
theorem swapFunctorQ_preservesDuals : swapFunctorQ.PreservesDuals twoDualsQ twoDualsQ :=
  swapFunctor_preservesDuals ℚ

/-- `idFunctorQ` preserves `twoDualsQ` (second row). -/
theorem idFunctorQ_preservesDuals : idFunctorQ.PreservesDuals twoDualsQ twoDualsQ :=
  GrayCategory.StrictFunctor.idFunctor_preservesDuals twoGrayQ twoDualsQ

/-- `twoGrayQ` is not locally discrete: `2` is a 3-morphism of the identity 2-morphism of the
identity 1-morphism of `a` other than its identity. -/
theorem exists_threeCell_ne_id :
    ∃ φ : 𝟙 (twoGrayQ.id Two.a) ⟶ 𝟙 (twoGrayQ.id Two.a), φ ≠ 𝟙 (𝟙 (twoGrayQ.id Two.a)) :=
  ⟨(2 : ℚ), fun h => absurd h (show ¬ ((2 : ℚ) = 1) by norm_num)⟩

end QT.Witnesses.CategoryTheory.Tricategory.Gray
