import Canon.Lemmas.TensorCat.ComponentCategoryLink
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PairUnitComponent
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.UnitComponentFamily
import Canon.TensorCat.Component.Sanity
import Canon.TensorCat.FusionMultiplicities.Sanity
import Canon.TensorCat.FusionSpace
import Canon.TensorCat.Witnesses.PairCategory
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tests for the fusion spaces

`TensorCat.fusionSpace k C i j l` is the space `H^l_{ij} = Hom(X_l, X_i ⊗ X_j)`, and
`TensorCat.fusionSpaces k C` is the family of these spaces with the identifications of
`H^p_{pj}` and `H^p_{ip}` with `k` by the unit constraints.

* Its dimension is the fusion multiplicity `N^l_{i,j}`, the notion `TensorCat.fusionRules`; the
  choice of the simple objects does not matter up to a linear isomorphism.
* In a fusion category over an algebraically closed field `X_i ⊗ X_j` is a direct sum of simple
  objects in which `X_l` occurs `dim H^l_{ij}` times, the source's decomposition
  `X_i ⊗ X_j = ⊕ H^l_{ij} ⊗ X_l`; for the class `1` of the unit object the spaces `H^p_{p1}` and
  `H^p_{1p}` are lines spanned by the inverses of the right and the left unit morphisms; the
  spaces `H^l_{i1}` and `H^l_{1i}` with `l ≠ i` are zero.
* In a braided category the braiding identifies `H^l_{ij}` with `H^l_{ji}`.
* The identifications, over an algebraically closed field in a multitensor category: the spaces
  of `fusionSpaces` are the spaces `fusionSpace`; the identification of `H^p_{pj}` sends `f` to
  the scalar of `f ≫ (X_p ◁ ι_j) ≫ ρ` and the inverse of the right unit constraint to `1`, and
  likewise on the left; it is multiplied by `c` when the inclusion of the summand is, and two
  inclusions of a summand with the same idempotent differ by such a scalar; there is none when
  `X_p ⊗ X_j` is zero.
* The setting of the source: for components `1_i` and `1_j` of the unit object, the images of
  primitive idempotents, and `X_p` in the component subcategory `C_{ij}`, the identifications
  send the inverses of the unit constraints to `1`; so they do in a multifusion category for
  `TensorCat.componentCategory`, and in a fusion category for every `p`.
* Values: vector spaces, the pointed category of a monoid, where the order of the two factors
  and the place of the third index matter, the Fibonacci category, and pairs of vector spaces,
  whose unit object has two components.
-/

namespace TensorCat

namespace FusionSpaceSanity

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

/-! ### The space, its dimension, and the choice of the simple objects -/

section Choice

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The elements of `H^l_{ij}` are the morphisms from the chosen simple object of the class `l`
to the tensor product of those of the classes `i` and `j`. -/
theorem coe_fusionSpace (i j l : SimpleClass C) :
    (fusionSpace k C i j l : Type v) = (l.out ⟶ i.out ⊗ j.out) :=
  rfl

/-- Link with `TensorCat.fusionRules`: the dimension of `H^l_{ij}` is the fusion multiplicity
`N^l_{i,j}`. -/
theorem finrank_fusionSpace (i j l : SimpleClass C) :
    finrank k (fusionSpace k C i j l) = fusionRules k C i j l :=
  rfl

/-- The choice of the simple objects does not matter: for simple objects `X`, `Y`, `Z` the
fusion space of their classes is isomorphic to the space of morphisms from `Z` to `X ⊗ Y`. -/
theorem nonempty_linearEquiv_hom (X Y Z : C) [Simple X] [Simple Y] [Simple Z] :
    Nonempty (fusionSpace k C (SimpleClass.mk X) (SimpleClass.mk Y) (SimpleClass.mk Z) ≃ₗ[k]
      (Z ⟶ X ⊗ Y)) := by
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
  obtain ⟨eZ⟩ := SimpleClass.nonempty_out_mk_iso Z
  exact ⟨Linear.homCongr k eZ (eX ⊗ᵢ eY)⟩

/-- The dimension of the fusion space of the classes of simple objects `X`, `Y`, `Z` is the
dimension of the space of morphisms from `Z` to `X ⊗ Y`. -/
theorem finrank_fusionSpace_mk (X Y Z : C) [Simple X] [Simple Y] [Simple Z] :
    finrank k (fusionSpace k C (SimpleClass.mk X) (SimpleClass.mk Y) (SimpleClass.mk Z)) =
      finrank k (Z ⟶ X ⊗ Y) :=
  FusionMultiplicitiesSanity.fusionRules_mk k X Y Z

/-- In a braided category the braiding identifies `H^l_{ij}` with `H^l_{ji}`. -/
theorem nonempty_linearEquiv_swap [BraidedCategory C] (i j l : SimpleClass C) :
    Nonempty (fusionSpace k C i j l ≃ₗ[k] fusionSpace k C j i l) :=
  ⟨Linear.homCongr k (Iso.refl l.out) (β_ i.out j.out)⟩

end Choice

/-! ### Fusion categories -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

open Classical in
/-- The decomposition of the source, `X_i ⊗ X_j = ⊕_l H^l_{ij} ⊗ X_l`: the product `X_i ⊗ X_j`
is a direct sum of simple objects in which the simple object of every class `l` occurs exactly
`dim H^l_{ij}` times. -/
theorem exists_iso_biproduct (i j : SimpleClass C) :
    ∃ (n : ℕ) (c : Fin n → SimpleClass C) (s : Bicone fun m => (c m).out),
      Nonempty s.IsBilimit ∧ Nonempty (i.out ⊗ j.out ≅ s.pt) ∧
        ∀ l : SimpleClass C,
          finrank k (fusionSpace k C i j l) = (Finset.univ.filter fun m => c m = l).card :=
  FusionMultiplicitiesSanity.exists_iso_biproduct k i j

omit [IsAlgClosed k] in
/-- The fusion spaces of a fusion category are finite-dimensional. -/
theorem finite_fusionSpace (i j l : SimpleClass C) :
    Module.Finite k (fusionSpace k C i j l) :=
  IsLocallyFinite.finite_hom l.out (i.out ⊗ j.out)

open Classical in
/-- The dimension of `H^l_{i1}`, for the class `1` of the unit object, is `1` if `l = i` and `0`
otherwise. -/
theorem finrank_fusionSpace_unit_right (i l : SimpleClass C) :
    finrank k (fusionSpace k C i (SimpleClass.unit k C) l) = if i = l then 1 else 0 :=
  FusionMultiplicitiesSanity.fusionRules_unit_right k i l

open Classical in
/-- The dimension of `H^l_{1i}`, for the class `1` of the unit object, is `1` if `l = i` and `0`
otherwise. -/
theorem finrank_fusionSpace_unit_left (i l : SimpleClass C) :
    finrank k (fusionSpace k C (SimpleClass.unit k C) i l) = if i = l then 1 else 0 :=
  FusionMultiplicitiesSanity.fusionRules_unit_left k i l

/-- The source's identification of `H^p_{p1}` with `k` by the right unit morphism: for the class
`1` of the unit object, whose simple object `X_1` is isomorphic to the unit object, the space
`H^p_{p1}` is the line spanned by the inverse `X_p → X_p ⊗ X_1` of the right unit morphism. -/
theorem exists_linearEquiv_unit_right (p : SimpleClass C)
    (e : (SimpleClass.unit k C).out ≅ 𝟙_ C) :
    ∃ φ : k ≃ₗ[k] fusionSpace k C p (SimpleClass.unit k C) p,
      φ 1 = (ρ_ p.out).inv ≫ p.out ◁ e.inv := by
  have h1 : finrank k (fusionSpace k C p (SimpleClass.unit k C) p) = 1 := by
    rw [finrank_fusionSpace_unit_right, if_pos rfl]
  have hg : ((ρ_ p.out).inv ≫ p.out ◁ e.inv : p.out ⟶ p.out ⊗ (SimpleClass.unit k C).out) ≠
      0 := by
    intro h0
    have h2 : 𝟙 p.out = 0 := by
      rw [← cancel_mono ((ρ_ p.out).inv ≫ p.out ◁ e.inv), Category.id_comp, h0, zero_comp]
    exact id_nonzero p.out h2
  have hspan := (finrank_eq_one_iff_of_nonzero'
    (K := k) (V := fusionSpace k C p (SimpleClass.unit k C) p) _ hg).1 h1
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton k
    (fusionSpace k C p (SimpleClass.unit k C) p) ((ρ_ p.out).inv ≫ p.out ◁ e.inv))
    ⟨fun c c' h => smul_left_injective k hg h, hspan⟩, ?_⟩
  exact one_smul k _

/-- The source's identification of `H^p_{1p}` with `k` by the left unit morphism: the space
`H^p_{1p}` is the line spanned by the inverse `X_p → X_1 ⊗ X_p` of the left unit morphism. -/
theorem exists_linearEquiv_unit_left (p : SimpleClass C)
    (e : (SimpleClass.unit k C).out ≅ 𝟙_ C) :
    ∃ φ : k ≃ₗ[k] fusionSpace k C (SimpleClass.unit k C) p p,
      φ 1 = (λ_ p.out).inv ≫ e.inv ▷ p.out := by
  have h1 : finrank k (fusionSpace k C (SimpleClass.unit k C) p p) = 1 := by
    rw [finrank_fusionSpace_unit_left, if_pos rfl]
  have hg : ((λ_ p.out).inv ≫ e.inv ▷ p.out : p.out ⟶ (SimpleClass.unit k C).out ⊗ p.out) ≠
      0 := by
    intro h0
    have h2 : 𝟙 p.out = 0 := by
      rw [← cancel_mono ((λ_ p.out).inv ≫ e.inv ▷ p.out), Category.id_comp, h0, zero_comp]
    exact id_nonzero p.out h2
  have hspan := (finrank_eq_one_iff_of_nonzero'
    (K := k) (V := fusionSpace k C (SimpleClass.unit k C) p p) _ hg).1 h1
  refine ⟨LinearEquiv.ofBijective (LinearMap.toSpanSingleton k
    (fusionSpace k C (SimpleClass.unit k C) p p) ((λ_ p.out).inv ≫ e.inv ▷ p.out))
    ⟨fun c c' h => smul_left_injective k hg h, hspan⟩, ?_⟩
  exact one_smul k _

/-- Frobenius reciprocity: the spaces `H^j_{i^* l}` and `H^l_{ij}` have the same dimension. -/
theorem finrank_fusionSpace_frobenius (i j l : SimpleClass C) :
    finrank k (fusionSpace k C (SimpleClass.dual k i) l j) =
      finrank k (fusionSpace k C i j l) :=
  FusionMultiplicitiesSanity.fusionRules_frobenius k i j l

/-- Both decompositions of a triple product count the same: the dimensions of the fusion spaces
satisfy `∑_e dim H^e_{ij} · dim H^m_{el} = ∑_e dim H^e_{jl} · dim H^m_{ie}`. -/
theorem sum_finrank_mul_finrank [Fintype (SimpleClass C)] (i j l m : SimpleClass C) :
    ∑ e : SimpleClass C, finrank k (fusionSpace k C i j e) * finrank k (fusionSpace k C e l m) =
      ∑ e : SimpleClass C,
        finrank k (fusionSpace k C j l e) * finrank k (fusionSpace k C i e m) :=
  FusionMultiplicitiesSanity.fusionRules_assoc k i j l m

end Fusion

/-! ### The identifications by the unit constraints -/

section Unit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The spaces of `TensorCat.fusionSpaces` are the fusion spaces `TensorCat.fusionSpace`. -/
theorem fusionSpaces_fst (i j l : SimpleClass C) :
    (fusionSpaces k C).1 i j l = fusionSpace k C i j l :=
  rfl

variable {k}
variable [IsAlgClosed k] [IsMultitensor k C]
variable (p i j : SimpleClass C) (ri : Retract i.out (𝟙_ C)) (rj : Retract j.out (𝟙_ C))
  (hp : componentSubcategory (ri.r ≫ ri.i) (rj.r ≫ rj.i) p.out)

/-- The identification of `H^p_{pj}` with `k` sends the inverse of the right unit constraint,
`ρ⁻¹ ≫ (X_p ◁ π_j)`, to `1`. -/
theorem rightUnit_rightUnitor_inv :
    ((fusionSpaces k C).2 p i j ri rj hp).1 ((ρ_ p.out).inv ≫ p.out ◁ rj.r) = 1 := by
  show (LinearEquiv.ofBijective (Algebra.linearMap k (End p.out))
    (IsLocallyFinite.bijective_algebraMap_end k p.out)).symm
    (((ρ_ p.out).inv ≫ p.out ◁ rj.r) ≫ p.out ◁ rj.i ≫ (ρ_ p.out).hom) = 1
  rw [LinearEquiv.symm_apply_eq]
  show _ = algebraMap k (End p.out) 1
  rw [map_one, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hp.2, Category.id_comp,
    Iso.inv_hom_id]
  rfl

/-- The identification of `H^p_{ip}` with `k` sends the inverse of the left unit constraint,
`λ⁻¹ ≫ (π_i ▷ X_p)`, to `1`. -/
theorem leftUnit_leftUnitor_inv :
    ((fusionSpaces k C).2 p i j ri rj hp).2 ((λ_ p.out).inv ≫ ri.r ▷ p.out) = 1 := by
  show (LinearEquiv.ofBijective (Algebra.linearMap k (End p.out))
    (IsLocallyFinite.bijective_algebraMap_end k p.out)).symm
    (((λ_ p.out).inv ≫ ri.r ▷ p.out) ≫ ri.i ▷ p.out ≫ (λ_ p.out).hom) = 1
  rw [LinearEquiv.symm_apply_eq]
  show _ = algebraMap k (End p.out) 1
  rw [map_one, Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hp.1, Category.id_comp,
    Iso.inv_hom_id]
  rfl

/-- The space `H^p_{pj}` is the line spanned by the inverse of the right unit constraint, and
`H^p_{ip}` the line spanned by the inverse of the left unit constraint. -/
theorem symm_apply (c : k) :
    ((fusionSpaces k C).2 p i j ri rj hp).1.symm c = c • ((ρ_ p.out).inv ≫ p.out ◁ rj.r) ∧
      ((fusionSpaces k C).2 p i j ri rj hp).2.symm c =
        c • ((λ_ p.out).inv ≫ ri.r ▷ p.out) := by
  refine ⟨(LinearEquiv.symm_apply_eq _).2 ?_, (LinearEquiv.symm_apply_eq _).2 ?_⟩
  · exact ((LinearEquiv.map_smul _ c _).trans ((congrArg (c • ·)
      (rightUnit_rightUnitor_inv p i j ri rj hp)).trans (mul_one c))).symm
  · exact ((LinearEquiv.map_smul _ c _).trans ((congrArg (c • ·)
      (leftUnit_leftUnitor_inv p i j ri rj hp)).trans (mul_one c))).symm

/-- The identification of `H^p_{pj}` with `k` sends `f` to the scalar of the endomorphism
`f ≫ (X_p ◁ ι_j) ≫ ρ` of `X_p`. -/
theorem rightUnit_smul_id (f : p.out ⟶ p.out ⊗ j.out) :
    ((fusionSpaces k C).2 p i j ri rj hp).1 f • 𝟙 p.out =
      f ≫ p.out ◁ rj.i ≫ (ρ_ p.out).hom := by
  have h := (LinearEquiv.ofBijective (Algebra.linearMap k (End p.out))
    (IsLocallyFinite.bijective_algebraMap_end k p.out)).apply_symm_apply
    (f ≫ p.out ◁ rj.i ≫ (ρ_ p.out).hom)
  rw [← h]
  exact (Algebra.algebraMap_eq_smul_one (A := End p.out) _).symm

/-- The identification of `H^p_{ip}` with `k` sends `f` to the scalar of the endomorphism
`f ≫ (ι_i ▷ X_p) ≫ λ` of `X_p`. -/
theorem leftUnit_smul_id (f : p.out ⟶ i.out ⊗ p.out) :
    ((fusionSpaces k C).2 p i j ri rj hp).2 f • 𝟙 p.out =
      f ≫ ri.i ▷ p.out ≫ (λ_ p.out).hom := by
  have h := (LinearEquiv.ofBijective (Algebra.linearMap k (End p.out))
    (IsLocallyFinite.bijective_algebraMap_end k p.out)).apply_symm_apply
    (f ≫ ri.i ▷ p.out ≫ (λ_ p.out).hom)
  rw [← h]
  exact (Algebra.algebraMap_eq_smul_one (A := End p.out) _).symm

/-- The scalars act faithfully on the identity of `X_p`. -/
theorem smul_id_out_injective : Function.Injective fun c : k => c • 𝟙 p.out := by
  intro a b hab
  apply (IsLocallyFinite.bijective_algebraMap_end k p.out).1
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact hab

include ri rj hp in
/-- When `X_p` lies in a component subcategory `C_{ij}`, the spaces `H^p_{pj}` and `H^p_{ip}`
have dimension one. -/
theorem finrank_eq_one :
    finrank k ((fusionSpaces k C).1 p j p) = 1 ∧ finrank k ((fusionSpaces k C).1 i p p) = 1 :=
  ⟨((fusionSpaces k C).2 p i j ri rj hp).1.finrank_eq.trans (finrank_self k),
    ((fusionSpaces k C).2 p i j ri rj hp).2.finrank_eq.trans (finrank_self k)⟩

/-- The identification depends on the inclusion of the summand `X_j` in the unit object: a
retraction whose inclusion is `c • ι_j` multiplies the identification of `H^p_{pj}` with `k`
by `c`. The source fixes it by taking for `X_j` the summand itself. -/
theorem rightUnit_smul_retract (c : k)
    (rj' : Retract j.out (𝟙_ C)) (hi : rj'.i = c • rj.i)
    (hp' : componentSubcategory (ri.r ≫ ri.i) (rj'.r ≫ rj'.i) p.out)
    (f : p.out ⟶ p.out ⊗ j.out) :
    ((fusionSpaces k C).2 p i j ri rj' hp').1 f =
      c * ((fusionSpaces k C).2 p i j ri rj hp).1 f := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  apply smul_id_out_injective (k := k) p
  show _ • 𝟙 p.out = (c * _) • 𝟙 p.out
  rw [rightUnit_smul_id, mul_smul, rightUnit_smul_id, hi, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

/-- Likewise a retraction whose inclusion is `c • ι_i` multiplies the identification of
`H^p_{ip}` with `k` by `c`. -/
theorem leftUnit_smul_retract (c : k)
    (ri' : Retract i.out (𝟙_ C)) (hi : ri'.i = c • ri.i)
    (hp' : componentSubcategory (ri'.r ≫ ri'.i) (rj.r ≫ rj.i) p.out)
    (f : p.out ⟶ i.out ⊗ p.out) :
    ((fusionSpaces k C).2 p i j ri' rj hp').2 f =
      c * ((fusionSpaces k C).2 p i j ri rj hp).2 f := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  apply smul_id_out_injective (k := k) p
  show _ • 𝟙 p.out = (c * _) • 𝟙 p.out
  rw [leftUnit_smul_id, mul_smul, leftUnit_smul_id, hi, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul]

/-- The summand determines the identification up to the scalar of its inclusion. Let a second
retraction of the unit object onto `X_j` have the same idempotent `π_j ≫ ι_j` of the unit
object, the primitive idempotent of the source. Then its inclusion is `c • ι_j` for a scalar
`c ≠ 0`, and its identification of `H^p_{pj}` with `k` is `c` times the first one. -/
theorem exists_rightUnit_eq_mul_of_idem_eq
    (rj' : Retract j.out (𝟙_ C)) (hrj : rj'.r ≫ rj'.i = rj.r ≫ rj.i) :
    ∃ (c : k) (hp' : componentSubcategory (ri.r ≫ ri.i) (rj'.r ≫ rj'.i) p.out),
      c ≠ 0 ∧ rj'.i = c • rj.i ∧ ∀ f : p.out ⟶ p.out ⊗ j.out,
        ((fusionSpaces k C).2 p i j ri rj' hp').1 f =
          c * ((fusionSpaces k C).2 p i j ri rj hp).1 f := by
  have hj := IsLocallyFinite.bijective_algebraMap_end k j.out
  obtain ⟨c, hc⟩ := hj.2 (rj'.i ≫ rj.r)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hc' : c • 𝟙 j.out = rj'.i ≫ rj.r := hc
  have hi : rj'.i = c • rj.i := calc
    rj'.i = (rj'.i ≫ rj'.r) ≫ rj'.i := by rw [rj'.retract, Category.id_comp]
    _ = (rj'.i ≫ rj.r) ≫ rj.i := by rw [Category.assoc, hrj, Category.assoc]
    _ = c • rj.i := by rw [← hc', Linear.smul_comp, Category.id_comp]
  refine ⟨c, hrj ▸ hp, fun h0 => ?_, hi, fun f => rightUnit_smul_retract p i j ri rj hp c rj'
    hi _ f⟩
  have h1 : 𝟙 j.out = 0 := by rw [← rj'.retract, hi, h0, zero_smul, Limits.zero_comp]
  exact one_ne_zero (α := k) (hj.1 ((map_one _).trans (h1.trans (map_zero _).symm)))

/-- Likewise a second retraction of the unit object onto `X_i` with the same idempotent has
the inclusion `c • ι_i` with `c ≠ 0`, and its identification of `H^p_{ip}` with `k` is `c`
times the first one. -/
theorem exists_leftUnit_eq_mul_of_idem_eq
    (ri' : Retract i.out (𝟙_ C)) (hri : ri'.r ≫ ri'.i = ri.r ≫ ri.i) :
    ∃ (c : k) (hp' : componentSubcategory (ri'.r ≫ ri'.i) (rj.r ≫ rj.i) p.out),
      c ≠ 0 ∧ ri'.i = c • ri.i ∧ ∀ f : p.out ⟶ i.out ⊗ p.out,
        ((fusionSpaces k C).2 p i j ri' rj hp').2 f =
          c * ((fusionSpaces k C).2 p i j ri rj hp).2 f := by
  have hi := IsLocallyFinite.bijective_algebraMap_end k i.out
  obtain ⟨c, hc⟩ := hi.2 (ri'.i ≫ ri.r)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hc' : c • 𝟙 i.out = ri'.i ≫ ri.r := hc
  have hi' : ri'.i = c • ri.i := calc
    ri'.i = (ri'.i ≫ ri'.r) ≫ ri'.i := by rw [ri'.retract, Category.id_comp]
    _ = (ri'.i ≫ ri.r) ≫ ri.i := by rw [Category.assoc, hri, Category.assoc]
    _ = c • ri.i := by rw [← hc', Linear.smul_comp, Category.id_comp]
  refine ⟨c, hri ▸ hp, fun h0 => ?_, hi', fun f => leftUnit_smul_retract p i j ri rj hp c ri'
    hi' _ f⟩
  have h1 : 𝟙 i.out = 0 := by rw [← ri'.retract, hi', h0, zero_smul, Limits.zero_comp]
  exact one_ne_zero (α := k) (hi.1 ((map_one _).trans (h1.trans (map_zero _).symm)))

omit ri rj hp i [IsAlgClosed k] [IsMultitensor k C] in
/-- Outside the component subcategories there is nothing to identify: if `X_p ⊗ X_j` is a zero
object, the space `H^p_{pj}` is zero and is not isomorphic to `k`. -/
theorem isEmpty_linearEquiv_of_isZero (j : SimpleClass C) (h : IsZero (p.out ⊗ j.out)) :
    IsEmpty ((fusionSpaces k C).1 p j p ≃ₗ[k] k) := by
  refine ⟨fun e => one_ne_zero (α := k) ?_⟩
  have h0 : e.symm 1 = 0 := h.eq_of_tgt (e.symm 1 : p.out ⟶ p.out ⊗ j.out) 0
  rw [← e.apply_symm_apply 1, h0, map_zero]

end Unit

/-! ### The setting of the source -/

section Source

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- An object isomorphic to a component `1_i` of the unit object, the image of a primitive
idempotent of the endomorphisms of the unit object, is a direct summand of the unit object. -/
def retractOfUnitComponent (c : UnitComponent C) {X : C} (e : X ≅ c.obj) : Retract X (𝟙_ C) where
  i := e.hom ≫ c.ι
  r := c.π ≫ e.inv
  retract := by
    rw [Category.assoc, ← Category.assoc c.ι, c.ι_comp_π, Category.id_comp, e.hom_inv_id]


omit [IsAlgClosed k] [Linear k C] in
/-- The idempotent of the unit object given by this direct summand is the primitive
idempotent of the component. -/
theorem retractOfUnitComponent_idem (c : UnitComponent C) {X : C} (e : X ≅ c.obj) :
    (retractOfUnitComponent c e).r ≫ (retractOfUnitComponent c e).i = c.idem := by
  show (c.π ≫ e.inv) ≫ e.hom ≫ c.ι = c.idem
  rw [Category.assoc, e.inv_hom_id_assoc, c.π_comp_ι]

/-- The notion of the source is given back. Over an algebraically closed field, in a
multitensor category, such as a semisimple one, let `1_i` and `1_j` be components of the unit
object, the images of primitive idempotents of its endomorphisms, let `X_i` be isomorphic to
`1_i` and `X_j` to `1_j`, and let `X_p` lie in the component subcategory `C_{ij}`. Then
`H^p_{pj}` and `H^p_{ip}` are identified with `k`, and the inverses of the right and of the
left unit constraint correspond to `1`. -/
theorem exists_identifications_of_unitComponent [IsMultitensor k C] (c d : UnitComponent C)
    (p i j : SimpleClass C) (ei : i.out ≅ c.obj) (ej : j.out ≅ d.obj)
    (hp : componentSubcategory c.idem d.idem p.out) :
    ∃ h : componentSubcategory
        ((retractOfUnitComponent c ei).r ≫ (retractOfUnitComponent c ei).i)
        ((retractOfUnitComponent d ej).r ≫ (retractOfUnitComponent d ej).i) p.out,
      ((fusionSpaces k C).2 p i j _ _ h).1 ((ρ_ p.out).inv ≫ p.out ◁ (d.π ≫ ej.inv)) = 1 ∧
        ((fusionSpaces k C).2 p i j _ _ h).2 ((λ_ p.out).inv ≫ (c.π ≫ ei.inv) ▷ p.out) = 1 :=
  ⟨by rwa [retractOfUnitComponent_idem, retractOfUnitComponent_idem],
    rightUnit_rightUnitor_inv p i j _ _ _, leftUnit_leftUnitor_inv p i j _ _ _⟩

/-- Link with `TensorCat.componentCategory`: in a multifusion category over an algebraically
closed field, for a class `p` whose simple object lies in the component category `C_{ij}` of
two components `1_i ≅ X_i` and `1_j ≅ X_j` of the unit object, the spaces `H^p_{pj}` and
`H^p_{ip}` are identified with `k`; in particular they are lines. -/
theorem finrank_eq_one_of_componentCategory [IsMultifusion k C] (c d : UnitComponent C)
    (p i j : SimpleClass C) (ei : i.out ≅ c.obj) (ej : j.out ≅ d.obj)
    (hp : componentCategory k c d p.out) :
    finrank k ((fusionSpaces k C).1 p j p) = 1 ∧ finrank k ((fusionSpaces k C).1 i p p) = 1 := by
  obtain ⟨h, -⟩ := exists_identifications_of_unitComponent k c d p i j ei ej
    ((componentCategory_iff_componentSubcategory k c d p.out).1 hp)
  exact finrank_eq_one p i j _ _ h

/-- In a fusion category over an algebraically closed field the unit object is simple. For
the class `1` of the unit object and an isomorphism `e` of `X_1` with the unit object, every
`X_p` lies in the only component subcategory, and `H^p_{p1}` and `H^p_{1p}` are identified with
`k`: the inverses `ρ⁻¹ ≫ (X_p ◁ e⁻¹)` and `λ⁻¹ ≫ (e⁻¹ ▷ X_p)` of the unit constraints
correspond to `1`. -/
theorem exists_identifications_fusion [IsFusion k C] (p : SimpleClass C)
    (e : (SimpleClass.unit k C).out ≅ 𝟙_ C) :
    ∃ h : componentSubcategory (e.inv ≫ e.hom) (e.inv ≫ e.hom) p.out,
      ((fusionSpaces k C).2 p (SimpleClass.unit k C) (SimpleClass.unit k C)
          ⟨e.hom, e.inv, e.hom_inv_id⟩ ⟨e.hom, e.inv, e.hom_inv_id⟩ h).1
          ((ρ_ p.out).inv ≫ p.out ◁ e.inv) = 1 ∧
        ((fusionSpaces k C).2 p (SimpleClass.unit k C) (SimpleClass.unit k C)
          ⟨e.hom, e.inv, e.hom_inv_id⟩ ⟨e.hom, e.inv, e.hom_inv_id⟩ h).2
          ((λ_ p.out).inv ≫ e.inv ▷ p.out) = 1 := by
  have h : componentSubcategory (e.inv ≫ e.hom) (e.inv ≫ e.hom) p.out := by
    rw [e.inv_hom_id]
    exact ⟨MonoidalCategory.id_whiskerRight _ _, MonoidalCategory.whiskerLeft_id _ _⟩
  exact ⟨h,
    rightUnit_rightUnitor_inv p _ _ ⟨e.hom, e.inv, e.hom_inv_id⟩ ⟨e.hom, e.inv, e.hom_inv_id⟩ h,
    leftUnit_leftUnitor_inv p _ _ ⟨e.hom, e.inv, e.hom_inv_id⟩ ⟨e.hom, e.inv, e.hom_inv_id⟩ h⟩

end Source


/-! ### Pairs of vector spaces -/

section Pairs

variable (k : Type) [Field k] [IsAlgClosed k]

attribute [local instance] pairFGModuleCat_isMultifusion

/-- An example in which the unit object is not simple: pairs of finite-dimensional vector
spaces over an algebraically closed field `k`. The unit object `(k, k)` has the two components
`(k, 0)` and `(0, k)`, with idempotents `e_1 = (1, 0)` and `e_2 = (0, 1)`; let `a` and `b` be
the classes of these simple objects. The object `X_a` lies in the component subcategory
`C_{11}`, and `H^a_{aa}` is a line, identified with `k`. It does not lie in `C_{12}`: the
object `X_a ⊗ X_b` is zero, so that `H^a_{ab}` is zero and cannot be identified with `k`. -/
theorem exists_classes_pairs :
    ∃ (a b : SimpleClass (Discrete WalkingPair ⥤ FGModuleCat.{0} k))
      (_ : a.out ≅ (pairUnitComponent k .left).obj) (_ : b.out ≅ (pairUnitComponent k .right).obj),
      a ≠ b ∧
        componentSubcategory (pairUnitIdempotent .left) (pairUnitIdempotent .left) a.out ∧
        ¬ componentSubcategory (pairUnitIdempotent .left) (pairUnitIdempotent .right) a.out ∧
        finrank k ((fusionSpaces k (Discrete WalkingPair ⥤ FGModuleCat.{0} k)).1 a a a) = 1 ∧
        IsEmpty ((fusionSpaces k (Discrete WalkingPair ⥤ FGModuleCat.{0} k)).1 a b a ≃ₗ[k] k) := by
  have hL : Simple (pairUnitComponent k .left).obj := UnitComponent.simple_obj k _
  have hR : Simple (pairUnitComponent k .right).obj := UnitComponent.simple_obj k _
  have := functorCategory_monoidalPreadditive (C := FGModuleCat.{0} k) (Discrete WalkingPair)
  obtain ⟨ea⟩ := SimpleClass.nonempty_out_mk_iso (pairUnitComponent k .left).obj
  obtain ⟨eb⟩ := SimpleClass.nonempty_out_mk_iso (pairUnitComponent k .right).obj
  generalize SimpleClass.mk (pairUnitComponent k .left).obj = a at ea
  generalize SimpleClass.mk (pairUnitComponent k .right).obj = b at eb
  have hp := componentSubcategory_retract (retractOfUnitComponent (pairUnitComponent k .left) ea)
  have hq := componentSubcategory_retract (retractOfUnitComponent (pairUnitComponent k .right) eb)
  have haa : componentSubcategory (pairUnitIdempotent .left) (pairUnitIdempotent .left) a.out := by
    have h := hp
    rwa [retractOfUnitComponent_idem] at h
  have hbb : componentSubcategory (pairUnitIdempotent .right) (pairUnitIdempotent .right)
      b.out := by
    have h := hq
    rwa [retractOfUnitComponent_idem] at h
  have hz : IsZero (a.out ⊗ b.out) :=
    ComponentSanity.tensor_isZero haa hbb (pairUnitIdempotent_comp_of_ne (by decide))
  have hnz : ∀ h1 : IsZero (a.out.obj ⟨.right⟩), ¬ IsZero (a.out.obj ⟨.left⟩) := fun h1 h2 =>
    Simple.not_isZero a.out (Functor.isZero _ (fun ⟨j⟩ => by cases j <;> assumption))
  have har := ((componentSubcategory_pairUnitIdempotent_iff .left .left a.out).1 haa).1
  have hab : ¬ componentSubcategory (pairUnitIdempotent .left) (pairUnitIdempotent .right)
      a.out := fun h =>
    hnz har ((componentSubcategory_pairUnitIdempotent_iff .left .right a.out).1 h).2
  have hne : a ≠ b := fun h => by
    subst h
    exact hnz har ((componentSubcategory_pairUnitIdempotent_iff .right .right a.out).1 hbb).1
  exact ⟨a, b, ea, eb, hne, haa, hab,
    (finrank_eq_one a a a _ _ hp).1,
    isEmpty_linearEquiv_of_isZero a b hz⟩

end Pairs

/-! ### Values -/

section Values

/-- Finite-dimensional vector spaces: the only fusion space is a line. -/
theorem finrank_fusionSpace_fgModuleCat (k : Type u) [Field k]
    (i j l : SimpleClass (FGModuleCat.{u} k)) :
    finrank k (fusionSpace k (FGModuleCat.{u} k) i j l) = 1 :=
  FusionMultiplicitiesSanity.fusionRules_fgModuleCat k i j l

/-- The skeletal pointed category of a monoid `A`: the fusion space of the classes of `a`, `b`,
`c` is a line if `c = a * b`, and zero otherwise. -/
theorem finrank_fusionSpace_pointedSkel (k : Type w) [Field k] {A : Type u} [Monoid A]
    [DecidableEq A] (a b c : A) :
    finrank k (fusionSpace k (PointedSkel k A) (SimpleClass.mk ⟨a⟩) (SimpleClass.mk ⟨b⟩)
      (SimpleClass.mk ⟨c⟩)) = if c = a * b then 1 else 0 :=
  FusionMultiplicitiesSanity.fusionRules_pointedSkel k a b c

/-- The order of the two lower indices matters: for the transpositions `s = (0 1)` and
`t = (1 2)` of three points, the space `H^{st}_{s,t}` is a line. -/
theorem finrank_fusionSpace_pointedSkel_swap_mul :
    finrank ℚ (fusionSpace ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3)))
      (SimpleClass.mk ⟨Equiv.swap 0 1⟩) (SimpleClass.mk ⟨Equiv.swap 1 2⟩)
      (SimpleClass.mk ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩)) = 1 :=
  FusionMultiplicitiesSanity.fusionRules_pointedSkel_swap_mul

/-- The space `H^{st}_{t,s}`, with the lower indices in the other order, is zero. -/
theorem finrank_fusionSpace_pointedSkel_swap_mul_rev :
    finrank ℚ (fusionSpace ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3)))
      (SimpleClass.mk ⟨Equiv.swap 1 2⟩) (SimpleClass.mk ⟨Equiv.swap 0 1⟩)
      (SimpleClass.mk ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩)) = 0 :=
  FusionMultiplicitiesSanity.fusionRules_pointedSkel_swap_mul_rev

/-- The spaces of `TensorCat.fusionSpaces` keep the order of the two lower indices: for the
transpositions `s = (0 1)` and `t = (1 2)` of three points, its space `H^{st}_{s,t}` is a
line. -/
theorem finrank_fusionSpaces_pointedSkel_swap_mul :
    finrank ℚ ((fusionSpaces ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3)))).1
      (SimpleClass.mk ⟨Equiv.swap 0 1⟩) (SimpleClass.mk ⟨Equiv.swap 1 2⟩)
      (SimpleClass.mk ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩)) = 1 :=
  finrank_fusionSpace_pointedSkel_swap_mul

/-- Its space `H^{st}_{t,s}`, with the lower indices in the other order, is zero. -/
theorem finrank_fusionSpaces_pointedSkel_swap_mul_rev :
    finrank ℚ ((fusionSpaces ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3)))).1
      (SimpleClass.mk ⟨Equiv.swap 1 2⟩) (SimpleClass.mk ⟨Equiv.swap 0 1⟩)
      (SimpleClass.mk ⟨Equiv.swap 0 1 * Equiv.swap 1 2⟩)) = 0 :=
  finrank_fusionSpace_pointedSkel_swap_mul_rev

/-- The upper index is the summand: for the rotation `r` of three points, the space
`H^{rr}_{r,r}` is a line. -/
theorem finrank_fusionSpace_pointedSkel_rotate_sq :
    finrank ℚ (fusionSpace ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3)))
      (SimpleClass.mk ⟨finRotate 3⟩) (SimpleClass.mk ⟨finRotate 3⟩)
      (SimpleClass.mk ⟨finRotate 3 * finRotate 3⟩)) = 1 :=
  FusionMultiplicitiesSanity.fusionRules_pointedSkel_rotate_sq

/-- The space `H^{r}_{r,rr}` is zero: the product of the classes of `r` and `r * r` is the
class of the unit object. -/
theorem finrank_fusionSpace_pointedSkel_rotate_cube :
    finrank ℚ (fusionSpace ℚ (PointedSkel ℚ (Equiv.Perm (Fin 3)))
      (SimpleClass.mk ⟨finRotate 3⟩) (SimpleClass.mk ⟨finRotate 3 * finRotate 3⟩)
      (SimpleClass.mk ⟨finRotate 3⟩)) = 0 :=
  FusionMultiplicitiesSanity.fusionRules_pointedSkel_rotate_cube

open FSymbol.Fibonacci in
/-- The Fibonacci category over the complex numbers, with the classes `1` and `τ` of simple
objects and `τ ⊗ τ = 1 ⊕ τ`: the spaces `H^1_{ττ}`, `H^τ_{ττ}` and `H^τ_{1τ}` are lines and
`H^1_{1τ}` is zero. -/
theorem exists_equiv_fib :
    ∃ e : Fin 2 ≃ SimpleClass (Fib complexDatum),
      (∀ i, Nonempty ((e i).out ≅ Fib.obj complexDatum i)) ∧
        finrank ℂ (fusionSpace ℂ (Fib complexDatum) (e 1) (e 1) (e 0)) = 1 ∧
        finrank ℂ (fusionSpace ℂ (Fib complexDatum) (e 1) (e 1) (e 1)) = 1 ∧
        finrank ℂ (fusionSpace ℂ (Fib complexDatum) (e 0) (e 1) (e 0)) = 0 ∧
        finrank ℂ (fusionSpace ℂ (Fib complexDatum) (e 0) (e 1) (e 1)) = 1 :=
  FusionMultiplicitiesSanity.exists_equiv_fib

end Values

end FusionSpaceSanity

end TensorCat
