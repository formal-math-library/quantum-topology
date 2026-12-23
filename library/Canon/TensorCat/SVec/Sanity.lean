import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.TensorCat.SVec

/-!
# Tests for the category of super vector spaces

The tests check that `TensorCat.SVec` is a symmetric fusion category with exactly two simple
objects up to isomorphism, the unit object and the fermion, that the tensor square of the
fermion is the unit object, that the braiding exchanges two vectors with the Koszul sign,
`-1` for two odd vectors and `1` when one of them is even, and that the braiding of the
fermion with itself is `-1`, the sign that tells super vector spaces from the
representations of `ℤ/2`, whose exchange of factors is the identity there.  The category is
braided equivalent to the pointed model of `ℤ/2`-graded vector spaces with the sign braiding,
and it is not Tannakian: it is not braided equivalent to the representations of any group
with the plain exchange of factors.
-/

namespace TensorCat

namespace SVecSanity

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

/-! ### The category -/

/-- Super vector spaces form a fusion category over `ℂ`. -/
theorem isFusion_sVec : IsFusion ℂ SVec.1 :=
  SVec.isFusion

/-- Every super vector space is transparent: the category is symmetric, so its Müger centre
is everything. -/
theorem mugerCenter_sVec : mugerCenter SVec.1 = ⊤ :=
  SVec.mugerCenter_eq_top

/-- A simple super vector space is isomorphic to the unit object or to the fermion. -/
theorem simple_iso_unit_or_fermion (X : SVec.1) (h : Simple X) :
    Nonempty (X ≅ 𝟙_ SVec.1) ∨ Nonempty (X ≅ SVec.fermion) :=
  SVec.nonempty_iso_unit_or_fermion_of_simple X

/-! ### The braiding -/

/-- The braiding on a pure tensor `x ⊗ y`, in terms of the parity involutions `P`: it is
`(y ⊗ x + y ⊗ P x + P y ⊗ x - P y ⊗ P x) / 2`. -/
theorem braiding_tmul (X Y : SVec.1) (x : X.V) (y : Y.V) :
    (β_ X Y).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) =
      (2⁻¹ : ℂ) • (y ⊗ₜ[ℂ] x + y ⊗ₜ[ℂ] (SVec.parity X).hom.hom.hom x +
        (SVec.parity Y).hom.hom.hom y ⊗ₜ[ℂ] x -
        (SVec.parity Y).hom.hom.hom y ⊗ₜ[ℂ] (SVec.parity X).hom.hom.hom x) :=
  SVec.braiding_hom_tmul X Y x y

/-- The Koszul sign: the braiding sends the tensor `x ⊗ y` of two odd vectors to
`-(y ⊗ x)`. -/
theorem braiding_tmul_of_odd (X Y : SVec.1) (x : X.V) (y : Y.V)
    (hx : (SVec.parity X).hom.hom.hom x = -x) (hy : (SVec.parity Y).hom.hom.hom y = -y) :
    (β_ X Y).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) = -(y ⊗ₜ[ℂ] x) := by
  have key : ∀ t : Y.V ⊗[ℂ] X.V, (2⁻¹ : ℂ) • (t + -t + -t - - -t) = -t := fun t => by module
  rw [SVec.braiding_hom_tmul, hx, hy, TensorProduct.tmul_neg, TensorProduct.neg_tmul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg]
  exact key _

/-- The braiding sends the tensor `x ⊗ y` to `y ⊗ x` when `x` is even. -/
theorem braiding_tmul_of_even_left (X Y : SVec.1) (x : X.V) (y : Y.V)
    (hx : (SVec.parity X).hom.hom.hom x = x) :
    (β_ X Y).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x := by
  have key : ∀ t s : Y.V ⊗[ℂ] X.V, (2⁻¹ : ℂ) • (t + t + s - s) = t := fun t s => by module
  rw [SVec.braiding_hom_tmul, hx]
  exact key _ _

/-- The braiding sends the tensor `x ⊗ y` to `y ⊗ x` when `y` is even. -/
theorem braiding_tmul_of_even_right (X Y : SVec.1) (x : X.V) (y : Y.V)
    (hy : (SVec.parity Y).hom.hom.hom y = y) :
    (β_ X Y).hom.hom.hom.hom (x ⊗ₜ[ℂ] y) = y ⊗ₜ[ℂ] x := by
  have key : ∀ t s : Y.V ⊗[ℂ] X.V, (2⁻¹ : ℂ) • (t + s + t - s) = t := fun t s => by module
  rw [SVec.braiding_hom_tmul, hy]
  exact key _ _

/-- The braiding is symmetric. -/
theorem braiding_comp_braiding (X Y : SVec.1) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SVec.braiding_symmetry X Y

/-- The braiding of the fermion with itself is `-1`. -/
theorem braiding_fermion_fermion :
    (β_ SVec.fermion SVec.fermion).hom = -𝟙 (SVec.fermion ⊗ SVec.fermion) :=
  SVec.braiding_fermion_fermion

/-- The exchange of factors of the representations of `ℤ/2`, without sign, is the identity
on the tensor square of the fermion. -/
theorem swap_fermion_fermion :
    (SVec.swap SVec.fermion SVec.fermion).hom = 𝟙 (SVec.fermion ⊗ SVec.fermion) :=
  SVec.swap_fermion_fermion

/-- The braiding of the fermion with itself is not the exchange of factors of the
representations of `ℤ/2`, which is the identity on the tensor square of a line. -/
theorem braiding_fermion_fermion_ne_id :
    (β_ SVec.fermion SVec.fermion).hom ≠ 𝟙 (SVec.fermion ⊗ SVec.fermion) := by
  intro h
  have h2 := SVec.braiding_fermion_fermion
  rw [h] at h2
  have h3 : (2 : ℂ) • 𝟙 (SVec.fermion ⊗ SVec.fermion) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    exact neg_add_cancel _
  have h4 : 𝟙 (SVec.fermion ⊗ SVec.fermion) = 0 :=
    (smul_eq_zero.1 h3).resolve_left two_ne_zero
  obtain ⟨e⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  have h5 : 𝟙 (𝟙_ SVec.1) = 0 := by
    rw [← e.inv_hom_id, ← Category.id_comp e.hom, h4, Limits.zero_comp, Limits.comp_zero]
  exact id_nonzero (𝟙_ SVec.1) h5

/-- The unit object braids with the fermion by the plain exchange of factors. -/
theorem braiding_unit_fermion :
    (β_ (𝟙_ SVec.1) SVec.fermion).hom = (SVec.swap (𝟙_ SVec.1) SVec.fermion).hom :=
  SVec.braiding_hom_of_parity_left SVec.parity_unit SVec.fermion

/-- An object whose parity involution is the identity braids with every object by the plain
exchange of factors. -/
theorem braiding_of_parity_eq_id (X Y : SVec.1) (h : SVec.parity X = 𝟙 X) :
    (β_ X Y).hom = (SVec.swap X Y).hom :=
  SVec.braiding_hom_of_parity_left h Y

/-- Super vector spaces are braided equivalent to the `ℤ/2`-graded vector spaces with trivial
associator and braiding scalar `-1` on the pair of non-trivial degrees. -/
theorem isBraidedEquivalent_vecG :
    IsBraidedEquivalent ℂ
      (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) SVec.1 :=
  VecG.isBraidedEquivalent_sVec

/-- Super vector spaces are not Tannakian: for no group (or monoid) `G` are they braided
equivalent to the finite dimensional complex representations of `G` with the exchange of
factors as braiding. -/
theorem not_isBraidedEquivalent_rep (G : Type u) [Monoid G] :
    ¬ IsBraidedEquivalent ℂ SVec.1 (Action (FGModuleCat.{0} ℂ) G) :=
  SVec.not_isBraidedEquivalent_action G

/-! ### The fermion -/

/-- The fermion is a simple object. -/
theorem simple_fermion : Simple SVec.fermion :=
  SVec.simple_fermion

/-- The parity involution of the fermion is `-1`: the fermion is odd. -/
theorem parity_fermion : SVec.parity SVec.fermion = -𝟙 SVec.fermion :=
  SVec.parity_fermion

/-- The tensor square of the fermion is isomorphic to the unit object. -/
theorem fermion_tensor_fermion : Nonempty (SVec.fermion ⊗ SVec.fermion ≅ 𝟙_ SVec.1) :=
  SVec.nonempty_fermion_tensor_fermion_iso_unit

/-- The fermion is not isomorphic to the unit object. -/
theorem fermion_not_iso_unit : ¬ Nonempty (SVec.fermion ≅ 𝟙_ SVec.1) :=
  SVec.not_nonempty_fermion_iso_unit

end SVecSanity

end TensorCat
