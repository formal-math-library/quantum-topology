/-
Tests for the Kirby colour.
-/
import Canon.Lemmas.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.FDRepSphericalDim
import Canon.Published3.TensorCat.KirbyColour

/-!
# Tests for the Kirby colour

* The coefficient of a simple object is its dimension.  The dimension of the Kirby colour is the sum
  of the squares of these numbers, the global dimension `Dichromatic.kirbyDim`.
* Among the representations of a finite group the Kirby colour is the class of the regular
  representation.  It is the class of the trivial representation only for the trivial group.  For
  the symmetries of a triangle the coefficients are `1`, `1` and `2`.
-/

namespace Published3

open CategoryTheory MonoidalCategory TensorCat Module

universe w v u

section

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

/-- Value. The coefficient of a class is the dimension of the objects in it. -/
theorem kirbyColour_apply (a : SimpleClass C) :
    kirbyColour k C a = PivotalCategoryB.scalarDim k a.out := by
  classical
  simp [kirbyColour, Finsupp.single_apply]

/-- Value. The coefficient of a simple object is its dimension. -/
theorem kirbyColour_mk (X : C) [Simple X] :
    kirbyColour k C (.mk X) = PivotalCategoryB.scalarDim k X := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [kirbyColour_apply, PivotalCategoryB.scalarDim_eq_of_iso k e]

/-- Property. The dimension of the Kirby colour, an element of the fusion algebra, is the global
dimension. -/
theorem sum_kirbyColour : ((kirbyColour k C).sum fun a c => c * PivotalCategoryB.scalarDim k a.out) =
    Dichromatic.kirbyDim k C := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  rw [Finsupp.sum_fintype _ _ fun a => zero_mul _, Dichromatic.kirbyDim,
    finsum_eq_sum_of_fintype]
  simp only [kirbyColour_apply, sq]

end

section Representations

variable (k : Type) [Field k] [CharZero k] (G : Type) [Group G] [Finite G]

/-- Example. Among the representations of a finite group the Kirby colour is the class of the
regular representation: every irreducible representation occurs in it as often as the coefficient
says. -/
theorem kirbyColour_fdRep (a : SimpleClass (FDRep k G)) :
    letI : PivotalCategoryB (FDRep k G) :=
      twistPivotal (Iso.refl (𝟭 (FDRep k G))) isTwist_refl_of_symmetric
    haveI := Dichromatic.isSphericalFusion_fdRep (k := k) (G := G) isTwist_refl_of_symmetric
    kirbyColour k (FDRep k G) a =
      (finrank k (FDRep.of (Representation.leftRegular k G) ⟶ a.out) : k) := by
  rw [kirbyColour_apply, fdRep_scalarDim_twistPivotal_refl, fdRep_finrank_regular_hom]

/-- Non-example. For a group with more than one element it is not the class of the trivial
representation. -/
theorem kirbyColour_fdRep_ne [IsAlgClosed k] [Nontrivial G] :
    letI : PivotalCategoryB (FDRep k G) :=
      twistPivotal (Iso.refl (𝟭 (FDRep k G))) isTwist_refl_of_symmetric
    haveI := Dichromatic.isSphericalFusion_fdRep (k := k) (G := G) isTwist_refl_of_symmetric
    kirbyColour k (FDRep k G) ≠ Finsupp.single (.unit k (FDRep k G)) 1 := by
  let _ : PivotalCategoryB (FDRep k G) :=
    twistPivotal (Iso.refl (𝟭 (FDRep k G))) isTwist_refl_of_symmetric
  have := Dichromatic.isSphericalFusion_fdRep (k := k) (G := G) isTwist_refl_of_symmetric
  intro h
  have h1 := sum_kirbyColour k (FDRep k G)
  rw [h, Finsupp.sum_single_index (zero_mul _), ← kirbyColour_apply, h, Finsupp.single_eq_same,
    one_mul, Dichromatic.kirbyDim_fdRep] at h1
  exact Finite.one_lt_card.ne (by exact_mod_cast h1)

/-- Value. For the symmetries of a triangle the coefficients are `1`, `1` and `2`. -/
theorem finsum_kirbyColour_dihedral (g : ℂ → ℂ) :
    letI : PivotalCategoryB (FDRep ℂ (DihedralGroup 3)) :=
      twistPivotal (Iso.refl (𝟭 (FDRep ℂ (DihedralGroup 3)))) isTwist_refl_of_symmetric
    haveI := Dichromatic.isSphericalFusion_fdRep (k := ℂ) (G := DihedralGroup 3)
      isTwist_refl_of_symmetric
    ∑ᶠ a, g (kirbyColour ℂ (FDRep ℂ (DihedralGroup 3)) a) = g 1 + g 1 + g 2 := by
  simp only [kirbyColour_apply]
  exact fdRep_dihedralThree_finsum_scalarDim g

end Representations

end Published3
