/-
Tests for the trace of an endomorphism in a spherical category.
-/
import Canon.TensorCat.SphericalTrace
import Canon.TensorCat.TwistPivotal
import Canon.Lemmas.TambaraYamagami.Categorification
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalCyclic
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.VecSpherical
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.PointedSymmetric

/-!
# Tests for the trace in a spherical category

* Link: in a spherical category the trace is the right trace and the left trace of the
  pivotal category (`sphericalTrace_eq_rightTrace`, `sphericalTrace_eq_leftTrace`); for the
  spherical structure of a ribbon structure `θ` it is the trace with respect to `θ`
  (`sphericalTrace_twistPivotal`).
* The identity of the source: the trace of `f` is the left quantum trace of `ψ_X ∘ f` and
  the right quantum trace of `f ∘ ψ_X⁻¹`.
* The examples of the source, on the super vector spaces (the lines graded by `ℤ/2` with
  braiding `(-1)^(xy)`): for the spherical structure of the trivial twist the trace of the
  identity of the odd line is `-1`, the super-dimension; for that of the parity it is `1`.
* Values: on finite-dimensional vector spaces the trace is the trace of linear maps; on the
  lines graded by `ℤ/3` over `ℤ/7` the trace of the scalar `3` on the line of degree `1` is
  `3`; on the unit object the trace of `w` is `w`.
* Values beyond lines: in a Tambara-Yamagami category with a spherical structure in which
  the simple object `m` has dimension `δ`, the trace of the endomorphism `c` of `m` is `c δ`;
  for the Klein four-group the trace of the identity of `m` is `2`.
* Something to which the notion does not apply: a pivotal structure that is not spherical,
  whose two traces of an identity differ.
* Properties: the trace is cyclic, invariant under conjugation and under passing to the dual
  morphism, and additive.
-/

namespace TensorCat

namespace SphericalTraceSanity

open CategoryTheory MonoidalCategory Pointed

universe v u

/-! ### The right quantum trace -/

section QuantumTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The right quantum trace `Tr_R(h) = ev_X ∘ (id_{X*} ⊗ h) ∘ coev_{X*}` of a morphism
`h : X** → X`.  The left quantum trace `Tr_L(g) = ev_{X*} ∘ (g ⊗ id_{X*}) ∘ coev_X` of a
morphism `g : X → X**` is `CategoryTheory.quantumTraceB g`. -/
def rightQuantumTrace {X : C} (h : ((Xᘁ : C)ᘁ : C) ⟶ X) : End (𝟙_ C) :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ h ≫ ε_ X (Xᘁ : C)

end QuantumTrace

/-! ### Links and the identity of the source -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C]

/-- The trace is the right trace of the pivotal category. -/
theorem sphericalTrace_eq_rightTrace {X : C} (f : X ⟶ X) :
    sphericalTrace f = PivotalCategoryB.rightTrace f :=
  rfl

/-- The trace is the left trace of the pivotal category: the category is spherical. -/
theorem sphericalTrace_eq_leftTrace {X : C} (f : X ⟶ X) :
    sphericalTrace f = PivotalCategoryB.leftTrace f :=
  (IsSpherical.leftTrace_eq_rightTrace f).symm

/-- The trace of `f` is the left quantum trace of `ψ_X ∘ f`. -/
theorem sphericalTrace_eq_quantumTraceB {X : C} (f : X ⟶ X) :
    sphericalTrace f = quantumTraceB (f ≫ (PivotalCategoryB.pivotalIso X).hom) :=
  rfl

/-- The trace of `f` is the right quantum trace of `f ∘ ψ_X⁻¹`. -/
theorem sphericalTrace_eq_rightQuantumTrace {X : C} (f : X ⟶ X) :
    sphericalTrace f = rightQuantumTrace ((PivotalCategoryB.pivotalIso X).inv ≫ f) :=
  sphericalTrace_eq_leftTrace f

/-! ### Properties -/

/-- The trace is cyclic. -/
theorem sphericalTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    sphericalTrace (f ≫ g) = sphericalTrace (g ≫ f) :=
  PivotalCategoryB.rightTrace_comp_comm f g

/-- The trace is invariant under conjugation by an isomorphism. -/
theorem sphericalTrace_conj {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    sphericalTrace (e.inv ≫ f ≫ e.hom) = sphericalTrace f := by
  rw [sphericalTrace_comp_comm, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- The dual morphism has the same trace. -/
theorem sphericalTrace_rightAdjointMate {X : C} (f : X ⟶ X) :
    sphericalTrace (fᘁ) = sphericalTrace f :=
  (PivotalCategoryB.leftTrace_eq_rightTrace_rightAdjointMate f).symm.trans
    (IsSpherical.leftTrace_eq_rightTrace f)

/-- The trace of an endomorphism of the unit object is that endomorphism. -/
theorem sphericalTrace_unit (w : 𝟙_ C ⟶ 𝟙_ C) : sphericalTrace w = w := by
  rw [sphericalTrace_eq_leftTrace, PivotalCategoryB.leftTrace_unit, PivotalCategoryB.dim_unit,
    Category.id_comp]

/-- The trace is additive. -/
theorem sphericalTrace_add [Preadditive C] [MonoidalPreadditive C] {X : C} (f g : X ⟶ X) :
    sphericalTrace (f + g) = PivotalCategoryB.rightTrace f + PivotalCategoryB.rightTrace g :=
  PivotalCategoryB.rightTrace_add f g

end General

/-! ### Vector spaces -/

section Vec

variable {K : Type u} [Field K] [PivotalCategoryB (FGModuleCat.{u} K)]
  [IsSpherical (FGModuleCat.{u} K)]

/-- On finite-dimensional vector spaces, with their pivotal structure (there is only one, and
it is spherical), the trace of an endomorphism is its trace as a linear map. -/
theorem sphericalTrace_fgModuleCat {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    sphericalTrace f = LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) :=
  fgModuleCat_pivotal_rightTrace f

end Vec

/-- Finite-dimensional vector spaces are a spherical category. -/
theorem exists_isSpherical_fgModuleCat (K : Type u) [Field K] :
    ∃ P : PivotalCategoryB (FGModuleCat.{u} K), @IsSpherical (FGModuleCat.{u} K) _ _ _ P := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  exact ⟨P, @fgModuleCat_isSpherical K _ P⟩

/-- Finite-dimensional vector spaces have a spherical structure, and for it the trace of an
endomorphism is its trace as a linear map: on the line the trace of the scalar `c` is `c`,
and the trace of the identity of a space of dimension `n` is `n`. -/
theorem exists_sphericalTrace_fgModuleCat (K : Type u) [Field K] :
    ∃ (P : PivotalCategoryB (FGModuleCat.{u} K))
      (S : @IsSpherical (FGModuleCat.{u} K) _ _ _ P),
      ∀ (V : FGModuleCat.{u} K) (f : V ⟶ V),
        @sphericalTrace (FGModuleCat.{u} K) _ _ _ P S V f =
          LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  obtain ⟨P, -⟩ := fgModuleCat_exists_pivotalCategory (K := K)
  exact ⟨P, @fgModuleCat_isSpherical K _ P, fun V f =>
    @sphericalTrace_fgModuleCat K _ P (@fgModuleCat_isSpherical K _ P) V f⟩

/-! ### Ribbon structures -/

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- For the spherical structure `u ∘ θ` of a ribbon structure `θ`, the trace is the trace with
respect to `θ`. -/
theorem sphericalTrace_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) {X : C} (f : X ⟶ X) :
    @sphericalTrace C _ _ _ (twistPivotal θ h.1) (isSpherical_twistPivotal h) X f =
      ribbonTrace θ f :=
  rfl

end Ribbon

/-! ### Graded lines -/

section PointedThree

/-- The quadratic form is a ribbon structure on the lines graded by `ℤ/3` over `ℤ/7` with
braiding `2^(xy)`. -/
theorem isRibbon_twistThree : IsRibbon twistThree :=
  Pointed.isRibbon_quadraticTwist bicharThree

/-- On the lines graded by `ℤ/3` over `ℤ/7`, with braiding `2^(xy)`, the quadratic form is
a ribbon structure, and for its spherical structure the trace of the scalar `3` on the line
of degree `1` is `3`. -/
theorem scalar_sphericalTrace_twistThree :
    ∃ h : IsRibbon twistThree,
      scalar (@sphericalTrace (Pointed bicharThree) _ _ _ (twistPivotal twistThree h.1)
        (isSpherical_twistPivotal h) ⟨1⟩ (ofScalar 3 rfl)) = 3 := by
  refine ⟨isRibbon_twistThree, ?_⟩
  rw [sphericalTrace_twistPivotal isRibbon_twistThree, scalar_ribbonTrace]
  decide

/-- The quadratic form multiplied by the character `2^x` is a twist. -/
theorem isTwist_charTwistThree : IsTwist charTwistThree :=
  (isTwist_autOfUnits_iff _).2 (by decide)

/-- A pivotal structure that is not spherical, so that the trace is not defined for it: on
the same lines, the quadratic form multiplied by the character `2^x` is a twist, and its
pivotal structure is not spherical.  The right trace of the identity of the line of degree
`1` is `2` and its left trace is `4`. -/
theorem not_isSpherical_twistPivotal_charTwistThree :
    ∃ h : IsTwist charTwistThree,
      ¬ @IsSpherical (Pointed bicharThree) _ _ _ (twistPivotal charTwistThree h) := by
  refine ⟨isTwist_charTwistThree, fun hs => ?_⟩
  have h1 := @IsSpherical.leftTrace_eq_rightTrace _ _ _ _
    (twistPivotal charTwistThree isTwist_charTwistThree) hs
    (⟨1⟩ : Pointed bicharThree) (𝟙 _)
  rw [leftTrace_twistPivotal, rightTrace_twistPivotal] at h1
  have h2 := congrArg scalar h1
  rw [scalar_ribbonTrace, scalar_ribbonTrace, charTwistThree, scalar_autOfUnits_hom_app,
    scalar_autOfUnits_hom_app] at h2
  simp only [scalar_rightAdjointMate, scalar_id] at h2
  revert h2
  decide

end PointedThree

/-! ### Super vector spaces -/

section Super

/-- On the super vector spaces the identity is a ribbon structure. -/
theorem isRibbon_refl_signTwo : IsRibbon (Iso.refl (𝟭 (Pointed signTwo))) := by
  have h : Iso.refl (𝟭 (Pointed signTwo)) = autOfUnits (b := signTwo) fun _ => 1 := by
    ext x
    rfl
  rw [h, isRibbon_autOfUnits_iff, isTwist_autOfUnits_iff]
  exact ⟨fun x y => by rw [signTwo_symm, one_mul, one_mul], fun _ => rfl⟩

/-- On the super vector spaces the parity is a ribbon structure. -/
theorem isRibbon_parity_signTwo :
    IsRibbon (autOfUnits (b := signTwo) fun x => (-1) ^ x.val) := by
  rw [isRibbon_autOfUnits_iff, isTwist_autOfUnits_iff]
  have hx : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h0 : ZMod.val (0 : ZMod 2) = 0 := rfl
  have h1 : ZMod.val (1 : ZMod 2) = 1 := rfl
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [signTwo_symm, one_mul]
    rcases hx x with rfl | rfl <;> rcases hx y with rfl | rfl
    · rw [add_zero, h0, pow_zero, one_mul]
    · rw [zero_add, h0, pow_zero, one_mul]
    · rw [add_zero, h0, pow_zero, mul_one]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, h0, h1, pow_zero, pow_one, neg_mul_neg, one_mul]
  · rcases hx x with rfl | rfl
    · rw [neg_zero]
    · rw [show -(1 : ZMod 2) = 1 by decide]

/-- The first example of the source: on the super vector spaces the trivial twist is a ribbon
structure, and for its spherical structure the trace of the identity of the odd line is
`-1`, its super-dimension, and the trace of the scalar `2` on it is `-2`. -/
theorem scalar_sphericalTrace_refl_signTwo :
    ∃ h : IsRibbon (Iso.refl (𝟭 (Pointed signTwo))),
      scalar (@sphericalTrace (Pointed signTwo) _ _ _ (twistPivotal (Iso.refl _) h.1)
        (isSpherical_twistPivotal h) ⟨1⟩ (𝟙 _)) = -1 ∧
      scalar (@sphericalTrace (Pointed signTwo) _ _ _ (twistPivotal (Iso.refl _) h.1)
        (isSpherical_twistPivotal h) ⟨1⟩ (ofScalar 2 rfl)) = -2 := by
  refine ⟨isRibbon_refl_signTwo, ?_⟩
  rw [sphericalTrace_twistPivotal isRibbon_refl_signTwo,
    sphericalTrace_twistPivotal isRibbon_refl_signTwo, scalar_ribbonTrace, scalar_ribbonTrace]
  have hb : ((signTwo.toFun (1 : ZMod 2) (-1) : ℚˣ) : ℚ) = -1 := by
    rw [show (-1 : ZMod 2) = 1 by decide]
    exact signTwo_one_one
  constructor
  · show (1 : ℚ) * 1 * _ = -1
    rw [hb]
    norm_num
  · show (2 : ℚ) * 1 * _ = -2
    rw [hb]
    norm_num

/-- The second example of the source: on the super vector spaces the parity is a ribbon
structure, and for its spherical structure the trace of the identity of the odd line is
`1`. -/
theorem scalar_sphericalTrace_parity_signTwo :
    ∃ h : IsRibbon (autOfUnits (b := signTwo) fun x => (-1) ^ x.val),
      scalar (@sphericalTrace (Pointed signTwo) _ _ _ (twistPivotal _ h.1)
        (isSpherical_twistPivotal h) ⟨1⟩ (𝟙 _)) = 1 := by
  refine ⟨isRibbon_parity_signTwo, ?_⟩
  rw [sphericalTrace_twistPivotal isRibbon_parity_signTwo, scalar_ribbonTrace,
    scalar_autOfUnits_hom_app]
  have hb : ((signTwo.toFun (1 : ZMod 2) (-1) : ℚˣ) : ℚ) = -1 := by
    rw [show (-1 : ZMod 2) = 1 by decide]
    exact signTwo_one_one
  show (1 : ℚ) * _ * _ = 1
  rw [hb, show ZMod.val (1 : ZMod 2) = 1 by decide]
  norm_num

end Super

/-! ### A Tambara-Yamagami category -/

section TambaraYamagami

open TambaraYamagami

/-- Value beyond lines. Let `TY(A, χ, τ)` be the Tambara-Yamagami category of a finite abelian
group `A`, with the simple objects `a` of `A` and the simple object `m`, `m ⊗ m = ⨁ a`.  For
every square root `δ` of the order of `A` it has a spherical structure in which the trace of
the endomorphism `c` of `a` is `c` and the trace of the endomorphism `c` of `m` is `c δ`. -/
theorem exists_sphericalTrace_tambaraYamagami {k : Type v} [Field k] {A : Type u}
    [CommGroup A] [Fintype A] [DecidableEq A] (d : Datum k A) (δ : k)
    (hδ : δ ^ 2 = (Fintype.card A : k)) :
    ∃ (_ : RightRigidCategory (TY d).1) (_ : PivotalCategoryB (TY d).1)
      (_ : IsSpherical (TY d).1),
      (∀ (a : A) (c : k), sphericalTrace (c • 𝟙 ((realization d).X (some a))) =
        c • 𝟙 (𝟙_ (TY d).1)) ∧
      ∀ c : k, sphericalTrace (c • 𝟙 ((realization d).X none)) = (c * δ) • 𝟙 (𝟙_ (TY d).1) := by
  obtain ⟨hR, hP, hS, ha, hm⟩ := exists_isSpherical_dim_TY d δ hδ
  refine ⟨hR, hP, hS, fun a c => ?_, fun c => ?_⟩
  · have h1 : sphericalTrace (c • 𝟙 ((realization d).X (some a))) =
        PivotalCategoryB.leftTrace (c • 𝟙 ((realization d).X (some a))) :=
      (IsSpherical.leftTrace_eq_rightTrace _).symm
    rw [h1, PivotalCategoryB.leftTrace_smul]
    exact congrArg (c • ·) (ha a)
  · have h1 : sphericalTrace (c • 𝟙 ((realization d).X none)) =
        PivotalCategoryB.leftTrace (c • 𝟙 ((realization d).X none)) :=
      (IsSpherical.leftTrace_eq_rightTrace _).symm
    rw [h1, PivotalCategoryB.leftTrace_smul, mul_smul]
    exact congrArg (c • ·) hm

/-- Value beyond lines. The Tambara-Yamagami category of the Klein four-group over the
rational numbers has a spherical structure in which the trace of the identity of the simple
object `m` is `2`, and `2` is not the identity of the unit object: `m` is not a line. -/
theorem exists_sphericalTrace_tambaraYamagami_klein :
    ∃ (_ : RightRigidCategory (TY (kleinDatum (k := ℚ) two_ne_zero)).1)
      (_ : PivotalCategoryB (TY (kleinDatum (k := ℚ) two_ne_zero)).1)
      (_ : IsSpherical (TY (kleinDatum (k := ℚ) two_ne_zero)).1),
      sphericalTrace (𝟙 ((realization (kleinDatum (k := ℚ) two_ne_zero)).X none)) =
        (2 : ℚ) • 𝟙 (𝟙_ (TY (kleinDatum (k := ℚ) two_ne_zero)).1) ∧
      (2 : ℚ) • 𝟙 (𝟙_ (TY (kleinDatum (k := ℚ) two_ne_zero)).1) ≠ 𝟙 _ := by
  have h4 : ((2 : ℚ)) ^ 2 = (Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) : ℚ) := by
    have h : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    rw [h]
    norm_num
  obtain ⟨hR, hP, hS, -, hm⟩ :=
    exists_sphericalTrace_tambaraYamagami (kleinDatum (k := ℚ) two_ne_zero) 2 h4
  refine ⟨hR, hP, hS, ?_, fun h => ?_⟩
  · have h1 := hm 1
    rwa [one_smul, one_mul] at h1
  · have hunit : Function.Bijective
        (algebraMap ℚ (End (𝟙_ (TY (kleinDatum (k := ℚ) two_ne_zero)).1))) :=
      (isFusion (kleinDatum (k := ℚ) two_ne_zero)).unit_end
    have hne : 𝟙 (𝟙_ (TY (kleinDatum (k := ℚ) two_ne_zero)).1) ≠ 0 :=
      id_ne_zero_of_bijective_algebraMap hunit
    have h2 := smul_id_injective ℚ hne (h.trans (one_smul ℚ _).symm)
    norm_num at h2

end TambaraYamagami

end SphericalTraceSanity

end TensorCat
