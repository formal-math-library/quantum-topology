import Canon.TensorCat.ModularGraded
import Canon.TensorCat.GRibbon.Sanity
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Lines
import Canon.Lemmas.FurtherTheory.CrossedRibbon.SMatrix

/-!
# Tests for modular graded categories

* A modular graded category is spherical, and one representative set is enough to test its
  S-matrix, which is symmetric and has the dimensions of the simple objects in the row of the unit.
* An additive ribbon fusion graded category is modular exactly when its neutral component is a
  modular category, and then the product of its two Gauss sums is the dimension of the neutral
  component, which is not zero.
* The lines of a group `A` graded along `d : A →* G`, with a crossed action of `G`, form a modular
  graded category exactly when `d` is surjective with finite kernel, the weights of the pivotal
  structure are signs and invariant, and the matrix `c(a,b) c(b,a)` of the kernel is invertible. So
  the lines of any group, graded by the group itself and permuted by conjugation, are modular.
* `Vec_G^(ω,c)` graded along a surjection: super vector spaces graded by parity, the toric code and
  the semion category are modular, the symmetric super vector spaces in degree `1` are not.
-/

namespace FurtherTheory.ModularGradedSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- A modular graded category is spherical. -/
theorem isSpherical_of_isModularGraded (h : IsModularGraded S) : IsSpherical C :=
  CrossedRibbon.isSpherical h.isGRibbon

/-- One representative set of simple objects of degree `1` is enough to test the S-matrix. -/
theorem isModularGraded_iff_of_isRepresentativeSimples {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    IsModularGraded S ↔
      IsFusionGraded k S.grading ∧ S.IsGRibbon ∧ (gradedSMatrix S I hI.mem).det ≠ 0 :=
  ⟨fun h => ⟨h.isFusionGraded, h.isGRibbon, (h.isUnit_det_sMatrix n I hI).ne_zero⟩,
    fun h => ⟨h.1, h.2.1, fun _ _ hJ => isUnit_iff_ne_zero.2 (det_gradedSMatrix_eq hJ hI ▸ h.2.2)⟩⟩

/-- The S-matrix is symmetric, and its row at the unit object consists of the dimensions. -/
theorem gradedSMatrix_symm_and_unit {n : ℕ} {I : Fin n → C}
    (hI : ∀ i, S.grading.component 1 (I i)) (i j : Fin n) :
    gradedSMatrix S I hI i j = gradedSMatrix S I hI j i ∧
      (I i = 𝟙_ C → gradedSMatrix S I hI i j = PivotalCategoryB.scalarDim k (I j)) := by
  refine ⟨gradedSMatrix_symm I hI i j, fun h => ?_⟩
  exact (scalarTrace_trivialBraiding_congr (hI i) S.grading.unit_mem (hI j) (hI j) (eqToIso h)
    (Iso.refl _)).trans (scalarTrace_trivialBraiding_unit (hI j))

/-- An additive `G`-ribbon `G`-fusion category is `G`-modular exactly when its neutral component,
with the restricted braiding and twist, is a modular category. -/
theorem isModularGraded_iff_isModular_neutral [MonoidalPreadditive C] [MonoidalLinear k C]
    [HasFiniteBiproducts C] (hF : IsFusionGraded k S.grading) (hR : S.IsGRibbon) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    IsModularGraded S ↔ IsModular k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) :=
  FurtherTheory.isModularGraded_iff_isModular_neutral hF hR

/-- In an additive modular graded category the product of the two Gauss sums, with the scalars of
the twist and with their inverses, is the dimension of the neutral component, and this is not
zero. -/
theorem gaussSum_mul_gaussSum [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    [HasFiniteBiproducts C] (h : IsModularGraded S) {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    (∑ i, neutralTwistScalar S (I i) (hI.mem i) * PivotalCategoryB.scalarDim k (I i) ^ 2) *
        (∑ i, (neutralTwistScalar S (I i) (hI.mem i))⁻¹ *
          PivotalCategoryB.scalarDim k (I i) ^ 2) =
      ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ∧
    ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ≠ 0 :=
  DefectTQFT.GModular.gaussSum_mul_gaussSum h.isGModular hI

end General

section Lines

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
  (hP : ∀ a b : A, Φ (d a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (χ : A →* kˣ)

/-- The S-matrix entry of the lines of labels `a` and `b` of degree `1` is `c(a,b) c(b,a)` times the
dimensions `χ(a)⁻¹` and `χ(b)⁻¹` of the two lines. -/
theorem gradedSMatrix_lines {n : ℕ} (I : Fin n → PointedSkel k A)
    (hI : ∀ i, (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).grading.component 1 (I i))
    (i j : Fin n) :
    letI := PointedSkel.charPivotal χ
    gradedSMatrix (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃) I hI i j =
      ((χ (I i).as)⁻¹ : kˣ) * ((c (I i).as (I j).as : k) * c (I j).as (I i).as) *
        ((χ (I j).as)⁻¹ : kˣ) := by
  let := PointedSkel.charPivotal χ
  let S := PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃
  have hu : ∀ Y, (S.action.unitIso.hom.app Y).1 = 1 := fun Y => by
    have h := congrArg Subtype.val (S.action.map_unitIso_hom_app Y)
    have hγ : ∀ X, ((S.action.γ 1 1).hom.app X).1 = 1 := fun _ => rfl
    have hmap : ∀ {X Y : PointedSkel k A} (f : X ⟶ Y), ((S.action.F 1).map f).1 = f.1 :=
      fun {_ _} _ => rfl
    rw [hmap, NatTrans.comp_app, PointedSkel.comp_val, hγ, one_mul, GroupAction.congrIso_hom_app,
      PointedSkel.eqToHom_val] at h
    exact h
  have hb : ∀ X (hX : S.grading.component 1 X) Y,
      (S.trivialBraiding X hX Y).hom.1 = (c X.as Y.as : k) := fun X hX Y => by
    have h0 : (S.braiding 1 X hX Y).hom.1 = (c X.as Y.as : k) := rfl
    simp [BraidedGCrossed.trivialBraiding_hom, h0, hu]
  have hs : ∀ {X : PointedSkel k A} (f : X ⟶ X),
      PivotalCategoryB.scalarTrace k f = ((χ X.as)⁻¹ : kˣ) * f.1 := fun {X} f => by
    have h : PivotalCategoryB.leftTrace f = (((χ X.as)⁻¹ : kˣ) * f.1) • 𝟙 _ :=
      PointedSkel.hom_ext (by
        rw [PointedSkel.leftTrace_val, PointedSkel.charPivotal_inv_val, PointedSkel.smul_val,
          PointedSkel.id_val, mul_one])
    rw [PivotalCategoryB.scalarTrace, h, endScalar_smul_id k (PointedSkel.id_ne_zero _)]
  change PivotalCategoryB.scalarTrace k ((S.trivialBraiding (I i) (hI i) (I j)).hom ≫
    (S.trivialBraiding (I j) (hI j) (I i)).hom) = _
  rw [hs, PointedSkel.comp_val, hb, hb, PointedSkel.tensorObj_as, map_mul, mul_inv, Units.val_mul]
  ring

/-- The lines of a group, graded along `d`, with a crossed action, are modular exactly when `d` is
surjective (its kernel being finite), the weights of the pivotal structure are signs and invariant
under the action, and the matrix `c(a,b) c(b,a)` of the kernel is invertible. -/
theorem isModularGraded_lines_iff [Fintype d.ker] [DecidableEq d.ker] :
    (letI := PointedSkel.charPivotal χ
    IsModularGraded (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃)) ↔
      Function.Surjective d ∧ ((∀ g a, χ (Φ g a) = χ a) ∧ ∀ a, χ a * χ a = 1) ∧
        (Matrix.of fun a b : d.ker => (c a b : k) * c b a).det ≠ 0 := by
  let := PointedSkel.charPivotal χ
  have hribbon := GRibbonSanity.isGRibbon_pointed_iff d Φ c hd hP hc₁ hc₂ hc₃ χ rfl
  have hfusion : IsFusionGraded k (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).grading ↔
      Function.Surjective d :=
    isFusionGraded_lines_iff.trans (and_iff_left inferInstance)
  have key : ∀ {n : ℕ} {I : Fin n → PointedSkel k A}
      (hI : (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).grading.IsRepresentativeSimples k 1 I),
      (gradedSMatrix (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃) I hI.mem).det ≠ 0 ↔
        (Matrix.of fun a b : d.ker => (c a b : k) * c b a).det ≠ 0 := fun {n I} hI => by
    obtain ⟨e, he⟩ := exists_equiv_fibre_lines hI
    let e' : Fin n ≃ d.ker := e.trans (Equiv.subtypeEquivRight fun a => MonoidHom.mem_ker.symm)
    have he' : ∀ i, (I i).as = (e' i : A) := he
    have hM : gradedSMatrix (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃) I hI.mem =
        Matrix.diagonal (fun i => (((χ (I i).as)⁻¹ : kˣ) : k)) *
          (Matrix.of fun a b : d.ker => (c a b : k) * c b a).submatrix e' e' *
            Matrix.diagonal (fun i => (((χ (I i).as)⁻¹ : kˣ) : k)) := by
      ext i j
      rw [gradedSMatrix_lines, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
        Matrix.of_apply, he', he']
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_diagonal]
    simp [Finset.prod_ne_zero_iff]
  constructor
  · intro h
    obtain ⟨n, I, hI⟩ := h.isFusionGraded.exists_representativeSet
    have hI₁ := hI.isRepresentativeSimples 1
    exact ⟨hfusion.1 h.isFusionGraded, hribbon.1 h.isGRibbon,
      (key hI₁).1 (h.isUnit_det_sMatrix _ _ hI₁).ne_zero⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hfusion.2 h1, hribbon.2 h2, fun n I hI => isUnit_iff_ne_zero.2 ((key hI).2 h3)⟩

end Lines

section LineExamples

/-- The lines of any group, graded by the group itself and permuted by conjugation, are modular,
although two of them have no direct sum. -/
theorem isModularGraded_conj (k : Type w) [Field k] (G : Type u) [Group G] :
    letI := PointedSkel.charPivotal (1 : G →* kˣ)
    IsModularGraded (PointedSkel.crossed (MonoidHom.id G) MulAut.conj (fun _ _ => (1 : kˣ))
      (fun _ _ => rfl) (fun a b => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      fun _ _ _ => rfl) := by
  have : Subsingleton (MonoidHom.id G).ker := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  let : Fintype (MonoidHom.id G).ker := Fintype.ofSubsingleton 1
  classical
  refine (isModularGraded_lines_iff _ _ _ _ _ _ _ _ _).2
    ⟨Function.surjective_id, ⟨fun _ _ => rfl, fun _ => mul_one 1⟩, ?_⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ 1]
  exact mul_ne_zero (Units.ne_zero 1) (Units.ne_zero 1)

/-- The integral lines graded by themselves are not modular for the pivotal structure of weights
`2 ^ a`, which is not spherical. -/
theorem not_isModularGraded_two :
    ¬ (letI := PointedSkel.charPivotal (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))
    IsModularGraded (BraidedGCrossed.SelfGraded.selfGraded ℚ (Multiplicative ℤ))) := fun h => by
  let := PointedSkel.charPivotal (k := ℚ) (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))
  exact GRibbonSanity.not_isGRibbon_two rfl h.isGRibbon

/-- The line of the trivial group is not modular as a category graded by two signs: there is no
simple object of degree `-1`. -/
theorem not_isModularGraded_of_missing_degree :
    ¬ (letI := PointedSkel.charPivotal (1 : Unit →* ℚˣ)
    IsModularGraded (PointedSkel.crossed (1 : Unit →* ℤˣ) 1 (fun _ _ => (1 : ℚˣ))
      (fun _ _ => by simp) (fun _ _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      fun _ _ _ => rfl)) := fun h => by
  let := PointedSkel.charPivotal (1 : Unit →* ℚˣ)
  obtain ⟨a, ha⟩ := (isFusionGraded_lines_iff.1 h.isFusionGraded).1 (-1)
  exact absurd ((MonoidHom.one_apply a).symm.trans ha) (by decide)

end LineExamples

section VecG

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- With finite direct sums the predicate that also asks for sphericity says the same. -/
theorem isModularGraded_iff_isGModular {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [HasFiniteBiproducts C] {S : BraidedGCrossed k G C} :
    IsModularGraded S ↔ S.IsGModular :=
  ⟨fun h => h.isGModular, fun h => h.isModularGraded⟩

/-- `Vec_G^(ω,c)` graded along a surjection is modular exactly when the double braiding scalars
on the kernel form an invertible matrix. -/
theorem isModularGraded_vecG_iff {k : Type w} [Field k] {A : Type u} [CommGroup A] [Finite A]
    (ζ : mulAbelianCocycles₃ A kˣ) {Z : Type w'} [CommGroup Z] (φ : A →* Z)
    (hφ : Function.Surjective φ) [Fintype {g : A // φ g = 1}] [DecidableEq {g : A // φ g = 1}] :
    IsModularGraded (crossedOfHom ζ φ) ↔
      IsUnit (Matrix.of fun g h : {g : A // φ g = 1} =>
        (ζ.1.2 g.1 h.1 : k) * (ζ.1.2 h.1 g.1 : k)).det := by
  have : HasFiniteBiproducts (VecG k (toCocycle ζ)) :=
    (isGFusion_gradingOfHom (k := k) (ω := toCocycle ζ) φ hφ).hasFiniteBiproducts
  exact isModularGraded_iff_isGModular.trans (GRibbonSanity.isGModular_vecG_iff ζ φ hφ)

/-- Super vector spaces graded by parity, with trivial action, are modular. -/
theorem isModularGraded_parity :
    IsModularGraded (crossedOfHom (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (MonoidHom.id ℤˣ)) :=
  GRibbonSanity.isGModular_parity.isModularGraded

/-- The symmetric super vector spaces in degree `1` are not modular. -/
theorem not_isModularGraded_symmetric :
    ¬ IsModularGraded (crossedOfHom (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (1 : ℤˣ →* Unit)) := by
  rw [isModularGraded_vecG_iff _ _ (fun x => ⟨1, Subsingleton.elim _ _⟩),
    Matrix.det_zero_of_row_eq (i := ⟨1, rfl⟩) (j := ⟨-1, rfl⟩) (by simp) (by ext; simp)]
  exact not_isUnit_zero

/-- The toric code, in degree `1`, is modular. -/
theorem isModularGraded_toric :
    IsModularGraded (crossedOfHom (ofBicharacter
      (fun a b : ℤˣ × ℤˣ => PointedSkel.signTwist ℚ (-1) a.1 b.2)
      (fun a b d => PointedSkel.signTwist_mul_left ℚ (-1) a.1 b.1 d.2)
      (fun a b d => PointedSkel.signTwist_mul_right ℚ (-1) a.1 b.2 d.2))
      (1 : ℤˣ × ℤˣ →* Unit)) :=
  GRibbonSanity.isGModular_toric.isModularGraded

/-- The semion category, whose twist scalar is `i` and whose associator is not trivial, is modular in
degree `1`. -/
theorem isModularGraded_semion : ∃ (ξ : ℂˣ) (h₁ : ξ ^ (2 * 2) = 1), (ξ : ℂ) = Complex.I ∧
    IsModularGraded (crossedOfHom (cyclic (n := 2) ξ h₁ h₁)
      (1 : Multiplicative (ZMod 2) →* Unit)) := by
  obtain ⟨ξ, h₁, hξ, h⟩ := GRibbonSanity.isGModular_semion
  exact ⟨ξ, h₁, hξ, h.isModularGraded⟩

end VecG

end FurtherTheory.ModularGradedSanity
