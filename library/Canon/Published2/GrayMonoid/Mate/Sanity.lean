/-
Tests for the mates in a pivotal 2-category.
-/
import Canon.Lemmas.Bicategory.ActionDeloopTwist
import Canon.Lemmas.Bicategory.SignDeloopSemistrict
import Canon.Lemmas.Links2.GrayMonoid.ChaoticPivotal
import Canon.Published2.GrayMonoid.Mate

/-!
# Tests for `Published2.GrayMonoid.rightMate` and `Published2.GrayMonoid.leftMate`

* The right mate of the identity 1-morphism of an object is isomorphic to the identity of its dual, by the cusp.
* The right-over twist is a 2-morphism from the left mate of a 1-morphism to its right mate.
* When the pivotal structure is also given on a Gray monoid, the right mate is that of the dual pairs there.
* Values: in a pivotal 2-category whose 1-morphisms are the elements of a group and whose folds of the object `x` are
  `i x`, the right mate of `f : x ⟶ y` is `i x * f * i y`, and the left mate uses the inverses of `i x` and `i y`. They
  differ already for the integers.
* In the 2-category of lines over a group the mate of a 2-morphism is the same scalar.
-/

namespace Published2.GrayMonoid.MateSanity

open CategoryTheory Bicategory

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : SemistrictMonoidal.Pivotal P)

/-- The right mate of an identity 1-morphism is an identity 1-morphism, up to the cusp. -/
theorem nonempty_rightMate_id_iso (A : B) : Nonempty ((rightMate S A A).obj (𝟙 A) ≅ 𝟙 (S.dualObj A)) := by
  refine ⟨eqToIso ?_ ≪≫ (S.cuspD A).symm⟩
  simp [rightMate, SemistrictMonoidal.rightMate, SemistrictMonoidal.dualSnake, M.tensorLeft_id, M.tensorRight_id]

/-- There is a 2-morphism from the left mate to the right mate, the right-over twist. -/
theorem exists_isRightOverTwist {A X : B} (f : A ⟶ X) :
    ∃ θ : (leftMate S A X).obj f ⟶ (rightMate S A X).obj f,
      SemistrictMonoidal.IsRightOverTwist M S.dualObj S.coev S.ev S.dualObj_dualObj P S.cuspC S.cuspD f θ := by
  obtain ⟨θ, -, -, -, h, -⟩ := S.twist_eq f
  exact ⟨θ, h⟩

open scoped CategoryTheory.Prod in
/-- When the strict 2-category also has a monoidal structure `M₀` in the form of a Gray monoid, with the same unit object
and the same tensor products, and `p` and `q` are dual pairs of `M₀` with the same folds, then the right mate of a
1-morphism is the right mate for the two dual pairs. -/
theorem rightMate_heq_dualPair {M₀ : MonoidalBicategory B}
    (hG : IsGrayMonoid M₀.toTensorAssociator M₀.pentagonator M₀.twoUnitors)
    (hU : M.tensorUnit = M₀.tensorUnit.unit) (hO : ∀ A X : B, M.tensorObj A X = M₀.tensorObj A X)
    (hL : ∀ (A : B) {X Y : B} (f : X ⟶ Y), HEq ((M.tensorLeft A).obj f) (M₀.tensorHom (𝟙 A) f))
    (hR : ∀ (A : B) {X Y : B} (f : X ⟶ Y), HEq ((M.tensorRight A).obj f) (M₀.tensorHom f (𝟙 A)))
    (p q : M₀.DualPair) (hp : S.dualObj p.left = p.right) (hq : S.dualObj q.left = q.right)
    (hi : HEq (S.coev p.left) p.coev) (he : HEq (S.ev q.left) q.ev) (f : p.left ⟶ q.left) :
    HEq ((rightMate S p.left q.left).obj f) (p.rightMate q f) := by
  have ht {X Y X' Y' : B} (h : X = Y) (h' : X' = Y') : X = X' → HEq (eqToHom h) (eqToHom h') := by
    rintro rfl
    subst h h'
    rfl
  have hR' {A A' X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} : A = A' → X = X' → Y = Y' → HEq g g' →
      HEq ((M.tensorRight A).obj g) (M₀.tensorHom g' (𝟙 A')) := by
    rintro rfl rfl rfl h
    obtain rfl := eq_of_heq h
    exact hR _ _
  have hL' {A A' X Y X' Y' : B} {g : X ⟶ Y} {g' : X' ⟶ Y'} : A = A' → X = X' → Y = Y' → HEq g g' →
      HEq ((M.tensorLeft A).obj g) (M₀.tensorHom (𝟙 A') g') := by
    rintro rfl rfl rfl h
    obtain rfl := eq_of_heq h
    exact hL _ _
  dsimp only [rightMate, SemistrictMonoidal.rightMate, MonoidalBicategory.DualPair.rightMate, id]
  rw [hG.lInvApp, hG.assocApp, hG.rApp]
  refine heq_comp hq ?_ hp (ht _ _ hq) (heq_comp ?_ ?_ hp (hR' hq hU ?_ hi) (heq_comp ?_ ?_ hp (ht _ _ ?_)
    (heq_comp ?_ ?_ hp (hL' hp ?_ ?_ (hR' hq rfl rfl HEq.rfl)) (heq_comp ?_ ?_ hp (hL' hp ?_ hU he) (ht _ _ ?_)))))
  all_goals simp only [hO, hU, hp, hq]

/-- In the sign 2-category, whose pivotal structure is given in both forms, the right mates are those of its dual pairs. -/
theorem rightMate_heq_dualPair_sign {A X : SignDeloop.Obj} (f : A ⟶ X) :
    HEq ((rightMate SignDeloop.semistrictPivotal A X).obj f)
      ((SignDeloop.pair A).rightMate (SignDeloop.pair X) f) :=
  rightMate_heq_dualPair _ SignDeloop.isGrayMonoid_monoidal rfl (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ HEq.rfl)
    (fun _ _ _ _ ↦ HEq.rfl) (SignDeloop.pair A) (SignDeloop.pair X) rfl rfl HEq.rfl HEq.rfl f

end General

section Chaotic

variable {Q G : Type} [Group Q] [CommGroup G] (i : Q →* G)

/-- The right mate of `f : x ⟶ y` is the product of `f` with the folds of `x` and `y`. -/
theorem rightMate_as {x y : Chaotic Q G} (f : x ⟶ y) :
    ((rightMate (chaoticPivotal i) x y).obj f).as = i x.as * f.as * i y.as := by
  simp [rightMate, SemistrictMonoidal.rightMate, chaoticPivotal, mul_assoc]

/-- The left mate of `f : x ⟶ y` is the product of `f` with the folds of the dual objects. -/
theorem leftMate_as {x y : Chaotic Q G} (f : x ⟶ y) :
    ((leftMate (chaoticPivotal i) x y).obj f).as = (i x.as)⁻¹ * f.as * (i y.as)⁻¹ := by
  simp [leftMate, SemistrictMonoidal.leftMate, chaoticPivotal, mul_assoc]

end Chaotic

/-- With the integers as objects and 1-morphisms and the folds `i n = n`, the right mate of `f : m ⟶ n` is `m + f + n` and
the left mate is `f - m - n`. -/
theorem mate_int (m n f : ℤ) :
    ((rightMate (chaoticPivotal (MonoidHom.id (Multiplicative ℤ))) ⟨.ofAdd m⟩ ⟨.ofAdd n⟩).obj ⟨.ofAdd f⟩).as =
        .ofAdd (m + f + n) ∧
      ((leftMate (chaoticPivotal (MonoidHom.id (Multiplicative ℤ))) ⟨.ofAdd m⟩ ⟨.ofAdd n⟩).obj ⟨.ofAdd f⟩).as =
        .ofAdd (-m + f + -n) :=
  ⟨rightMate_as _ _, leftMate_as _ _⟩

open ActionDeloop in
/-- In the 2-category of lines over a group the mates of a 2-morphism are the same scalar. -/
theorem mate_map_elt {Q : Type} [Group Q] {P : (monoidal (trivialData Q ℤ ℚ)).PlanarPivotal}
    (S : SemistrictMonoidal.Pivotal P) {x y : Obj Q ℤ ℚ} {f g : x ⟶ y} (α : f ⟶ g) :
    Hom₂.elt ((rightMate S x y).map α) = Hom₂.elt α ∧ Hom₂.elt ((leftMate S x y).map α) = Hom₂.elt α := by
  constructor
  · change Hom₂.elt (((monoidal (trivialData Q ℤ ℚ)).tensorLeft (S.dualObj x)).map
      (((monoidal (trivialData Q ℤ ℚ)).tensorRight (S.dualObj y)).map α)) = _
    simp
  · change Hom₂.elt (((monoidal (trivialData Q ℤ ℚ)).tensorLeft (S.dualObj y)).map
      (((monoidal (trivialData Q ℤ ℚ)).tensorRight (S.dualObj x)).map α)) = _
    simp

end Published2.GrayMonoid.MateSanity
