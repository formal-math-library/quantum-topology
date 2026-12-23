import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridHom
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridTranspose
import Canon.PrTensor.Presentation.Proofs.Model4.Core.PlaneLemmas

/-!
# Restriction along identities

Restriction of planes, grids, their morphisms and icons along identity maps changes nothing.
Morphisms and icons over equal grids are compared componentwise, so that the laws of the
structures never have to be compared.

## Main results

* `BraidedDualizability.BrTensModel.GridHom.heq_pullback_id`: restriction along identities.
* `BraidedDualizability.BrTensModel.GridHom.heq_of_heq`,
  `BraidedDualizability.BrTensModel.GridHom.icon_heq`: comparisons over equal grids.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace PlaneHom

variable {A B : Plane k P Q}

/-- Restriction of a morphism of planes along identities changes nothing. -/
theorem heq_restrict_id (F : PlaneHom A B) :
    HEq (F.restrict OrderHom.id OrderHom.id) F := by
  refine heq_of_heq A.restrict_id B.restrict_id (fun p q g ↦ HEq.rfl) ?_ fun p {i j} h ↦ HEq.rfl
  intro p q r g g' i j h X Y X' Y' hX hY
  cases eq_of_heq hX
  cases eq_of_heq hY
  exact HEq.rfl

/-- Icons of morphisms between equal planes are equal if their components are. -/
theorem icon_heq {A' B' : Plane k P Q} (hA : A = A') (hB : B = B') {F G : PlaneHom A B}
    {F' G' : PlaneHom A' B'} (hF : HEq F F') (hG : HEq G G') {η : F ⟶ G} {θ : F' ⟶ G'}
    (w : ∀ {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j) (X : A.Cell i j h p q g)
      (X' : A'.Cell i j h p q g), HEq X X' →
        HEq (Icon.cellApp η g h X) (Icon.cellApp θ g h X')) : HEq η θ := by
  subst hA hB
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (hom_ext_cell fun g _ _ h X ↦ eq_of_heq (w g h X X HEq.rfl))

end PlaneHom

namespace GridHom

variable {L L' M M' : GridData k m P Q}

/-- Morphisms with equal morphisms of planes and equal comparisons are equal. -/
theorem ext_of_comparisons {F G : GridHom L L'} (hom : F.hom = G.hom)
    (hν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j) (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g),
      HEq (F.ν s g h X Y) (G.ν s g h X Y))
    (hone : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j), HEq (F.oneIso hS g h) (G.oneIso hS g h)) : F = G := by
  obtain ⟨Fh, Fν, Fo⟩ := F
  obtain ⟨Gh, Gν, Go⟩ := G
  cases hom
  obtain rfl : @Fν = @Gν := by
    funext T U W s p q g i j h X Y
    exact eq_of_heq (hν s g h X Y)
  obtain rfl : @Fo = @Go := by
    funext S hS p q g i j h
    exact eq_of_heq (hone hS g h)
  rfl

/-- Morphisms between equal grids are equal if their morphisms of planes and comparisons are. -/
theorem heq_of_heq (hL : L = M) (hL' : L' = M') {F : GridHom L L'} {G : GridHom M M'}
    (hom : ∀ S, HEq (F.hom S) (G.hom S))
    (hν : ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j) (X : (L.plane T).Cell i j h p q g) (Y : (L.plane U).Cell i j h p q g)
      (X' : (M.plane T).Cell i j h p q g) (Y' : (M.plane U).Cell i j h p q g),
      HEq X X' → HEq Y Y' → HEq (F.ν s g h X Y) (G.ν s g h X' Y'))
    (hone : ∀ {S : Fin m → Bool} (hS : IsColourEmpty S) {p q : Q} (g : p ≤ q) {i j : P}
      (h : i ≤ j), HEq (F.oneIso hS g h) (G.oneIso hS g h)) : HEq F G := by
  subst hL hL'
  exact heq_of_eq (ext_of_comparisons (funext fun S ↦ eq_of_heq (hom S))
    (fun s _ _ g _ _ h X Y ↦ hν s g h X Y X Y HEq.rfl HEq.rfl) hone)

/-- Icons of morphisms between equal grids are equal if their components are. -/
theorem icon_heq (hL : L = M) (hL' : L' = M') {F G : GridHom L L'} {F' G' : GridHom M M'}
    (hF : HEq F F') (hG : HEq G G') {η : F ⟶ G} {θ : F' ⟶ G'}
    (w : ∀ (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
      (X : (L.plane S).Cell i j h p q g) (X' : (M.plane S).Cell i j h p q g), HEq X X' →
        HEq (Icon.cellApp η S g h X) (Icon.cellApp θ S g h X')) : HEq η θ := by
  subst hL hL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (hom_ext_cell fun S _ _ g _ _ h X ↦ eq_of_heq (w S g h X X HEq.rfl))

/-- Isomorphisms of morphisms between equal grids are equal if their components are. -/
theorem iso_heq (hL : L = M) (hL' : L' = M') {F G : GridHom L L'} {F' G' : GridHom M M'}
    (hF : HEq F F') (hG : HEq G G') {η : F ≅ G} {θ : F' ≅ G'}
    (w : ∀ (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
      (X : (L.plane S).Cell i j h p q g) (X' : (M.plane S).Cell i j h p q g), HEq X X' →
        HEq (Icon.cellApp η.hom S g h X) (Icon.cellApp θ.hom S g h X')) : HEq η θ := by
  subst hL hL'
  cases eq_of_heq hF
  cases eq_of_heq hG
  exact heq_of_eq (Iso.ext (hom_ext_cell fun S _ _ g _ _ h X ↦ eq_of_heq (w S g h X X HEq.rfl)))

/-- Restriction of a morphism of grids along identities changes nothing. -/
theorem heq_pullback_id (F : GridHom L L') :
    HEq (F.pullback (ColourMap.id m) OrderHom.id OrderHom.id) F := by
  refine heq_of_heq L.pullback_id L'.pullback_id (fun S ↦ (F.hom S).heq_restrict_id) ?_
    fun {S} hS {p q} g {i j} h ↦ HEq.rfl
  intro T U W s p q g i j h X Y X' Y' hX hY
  cases eq_of_heq hX
  cases eq_of_heq hY
  exact HEq.rfl

/-- Restriction of an icon along identities changes nothing. -/
theorem heq_pullbackFunctor_id {F G : GridHom L L'} (η : F ⟶ G) :
    HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id OrderHom.id).map η) η := by
  refine icon_heq L.pullback_id L'.pullback_id F.heq_pullback_id G.heq_pullback_id ?_
  intro S p q g i j h X X' hX
  cases eq_of_heq hX
  exact HEq.rfl

end GridHom

end BraidedDualizability.BrTensModel

end
