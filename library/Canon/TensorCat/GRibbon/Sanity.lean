import Canon.TensorCat.GRibbon
import Canon.Lemmas.FurtherTheory.CrossedRibbon.CentralQuotient
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Examples
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Modular
import Canon.Lemmas.FurtherTheory.CrossedRibbon.SMatrix
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedVecG
import Canon.Lemmas.TensorCat.GCrossed.SelfGraded
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.Lemmas.TensorCat.PointedSkelPivotal
import Canon.Lemmas.TensorCat.VecG.RepresentativeFamily
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for ribbon and modular crossed categories

* The crossed twist on the pointed category of a crossed module has scalar `c(a,a) χ(a)`, and
  for a braided category with trivial action it is the twist of the pivotal structure.
* The duals of the objects of degree `g` have degree `g⁻¹` in every grading of a preadditive
  rigid category, so that this clause follows from the others.
* A braided category with trivial action is `G`-ribbon exactly when it is a ribbon category with the
  twist of its pivotal structure.
* Every `G`-ribbon category is spherical, and its neutral component is a ribbon category.
* `G`-modularity is `FurtherTheory.IsModularGraded` for the categories with finite direct sums; it
  is enough that the S-matrix of one representative family is invertible.
* A `G`-ribbon `G`-fusion category is `G`-modular exactly when its neutral component is a modular
  category; then `Δ₊ Δ₋` is the dimension of the neutral component and not zero.
* A pointed crossed category is ribbon exactly when the character of the pivotal structure is
  invariant under the action and squares to `1`.
* `Vec_G^(ω,c)` graded along a surjection is modular exactly when the matrix `c(g,h) c(h,g)` on
  the kernel is invertible: super vector spaces graded by parity and the toric code are modular,
  super vector spaces with trivial grading are not, nor is a pointed category without sums.
* With the trivial grading, `Vec_G^(ω,c)` is `G`-modular exactly when it is modular with the
  twist `c(g,g)`; so the semion category, whose associator is not trivial, is.
* The vector spaces graded by a finite group, which permutes them by conjugation, are modular; those
  of a central extension, graded by the quotient, are not.
-/

namespace TensorCat.GRibbonSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory FurtherTheory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w w' v u

section Duals

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- In a graded rigid category the dual of an object of degree `g` has degree `g⁻¹`. -/
theorem dual_mem_of_grading (γ : Grading G C) (g : G) (X : C) (hX : γ.component g X) :
    γ.component g⁻¹ (Xᘁ : C) :=
  CrossedRibbon.dual_mem_of_grading γ g X hX

end Duals

section Braided

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (γ : Grading G C)
  (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X)

/-- For a braided category with trivial action the crossed twist is the twist of the pivotal
structure. -/
theorem crossedTwist_ofBraided (g : G) (X : C) (hX : γ.component g X) :
    (BraidedGCrossed.ofBraided k γ hγ).crossedTwist g X hX =
      (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X :=
  CrossedRibbon.crossedTwist_ofBraided γ hγ g X hX

/-- A braided category with any grading and trivial action is `G`-ribbon exactly when it is a ribbon
category with the twist of its pivotal structure. -/
theorem isGRibbon_ofBraided_iff :
    (BraidedGCrossed.ofBraided k γ hγ).IsGRibbon ↔
      IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) :=
  CrossedRibbon.isGRibbon_ofBraided_iff γ hγ

end Braided

section Ribbon

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- All `G`-ribbon categories are spherical: the left and the right trace of every endomorphism
agree. -/
theorem isSpherical_of_isGRibbon (hS : S.IsGRibbon) : IsSpherical C :=
  hS.isSpherical

/-- A crossed category is `G`-modular exactly when it has finite direct sums and is modular in the form
`FurtherTheory.IsModularGraded`, which asks for neither direct sums nor sphericity. -/
theorem isGModular_iff_isModularGraded :
    S.IsGModular ↔ HasFiniteBiproducts C ∧ IsModularGraded S :=
  isGModular_iff

/-- The choice of the representative family does not matter: a `G`-ribbon `G`-fusion category is
modular exactly when the S-matrix of one such family is invertible. -/
theorem isGModular_iff_of_isRepresentativeSimples {n : ℕ} {I : Fin n → C}
    (hI : S.grading.IsRepresentativeSimples k 1 I) :
    S.IsGModular ↔
      S.grading.IsGFusion k ∧ S.IsGRibbon ∧ IsUnit (gradedSMatrix S I hI.mem).det :=
  ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2 n I hI⟩, fun h => ⟨h.1, isSpherical_of_isGRibbon h.2.1, h.2.1,
    fun _ _ hJ => det_gradedSMatrix_eq hI hJ ▸ h.2.2⟩⟩

open DefectTQFT.GModular in
/-- A `G`-ribbon `G`-fusion category is `G`-modular exactly when its neutral component, with the
restricted braiding and the twist of the pivotal structure, is a modular category. -/
theorem isGModular_iff_isModular_neutral [MonoidalPreadditive C] [MonoidalLinear k C]
    (hF : S.grading.IsGFusion k) (hR : S.IsGRibbon) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    S.IsGModular ↔ IsModular k (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
      pivotalIso_naturality) := by
  have := hF.hasFiniteBiproducts
  exact isGModular_iff.trans <| (and_iff_right this).trans <|
    isModularGraded_iff_isModular_neutral (isGFusion_iff.1 hF).2 hR

open DefectTQFT.GModular in
/-- In a `G`-modular category the product of the sums `Δ₊` and `Δ₋`, of the squared dimensions of the
simple objects of degree `1` with their twist scalars and with the inverses of these, is the
dimension of the neutral component, and this is not zero. -/
theorem gaussSum_mul_gaussSum [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C]
    (h : S.IsGModular) {n : ℕ} {I : Fin n → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    (∑ i, neutralTwistScalar S (I i) (hI.mem i) * PivotalCategoryB.scalarDim k (I i) ^ 2) *
        (∑ i, (neutralTwistScalar S (I i) (hI.mem i))⁻¹ *
          PivotalCategoryB.scalarDim k (I i) ^ 2) =
      ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ∧
    ∑ i, PivotalCategoryB.scalarDim k (I i) ^ 2 ≠ 0 :=
  DefectTQFT.GModular.gaussSum_mul_gaussSum h hI

open DefectTQFT.GModular in
/-- The neutral component of a `G`-ribbon category is a ribbon category in the usual sense: its
braiding is the crossed braiding and its twist the crossed twist, each followed by the isomorphism
from the action of the unit element to the identity. -/
theorem isRibbon_neutral [MonoidalPreadditive C] (hS : S.IsGRibbon) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    ∃ θ : 𝟭 (S.grading.component 1).FullSubcategory ≅ 𝟭 _, IsRibbon θ ∧
      ∀ X, (θ.hom.app X).hom =
        S.crossedTwist 1 X.obj X.property ≫ S.action.unitIso.hom.app X.obj :=
  CrossedRibbon.isRibbon_neutral hS

end Ribbon

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
  (hP : ∀ a b : A, Φ (d a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (χ : A →* kˣ)

/-- The crossed twist of the line of label `a` has scalar `c(a,a) χ(a)`, when the pivotal structure
is that of the character `χ`. -/
theorem crossedTwist_pointed [P : PivotalCategoryB (PointedSkel k A)]
    (hχ : P = PointedSkel.charPivotal χ) (g : G) (X : PointedSkel k A)
    (hX : (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).grading.component g X) :
    ((PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).crossedTwist g X hX).1 =
      (c X.as X.as : k) * (χ X.as : k) := by
  subst hχ
  exact CrossedRibbon.crossedTwist_pointed d Φ c hd hP hc₁ hc₂ hc₃ χ g X hX

/-- A pointed crossed category is ribbon exactly when the character of the pivotal structure is
invariant under the action and squares to `1`. -/
theorem isGRibbon_pointed_iff [P : PivotalCategoryB (PointedSkel k A)]
    (hχ : P = PointedSkel.charPivotal χ) :
    (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).IsGRibbon ↔
      (∀ g a, χ (Φ g a) = χ a) ∧ ∀ a, χ a * χ a = 1 := by
  subst hχ
  exact CrossedRibbon.isGRibbon_pointed_iff d Φ c hd hP hc₁ hc₂ hc₃ χ

end Pointed

/-- The integral lines graded by themselves, with pivotal character `2 ^ a`, are not ribbon:
the twist is not self-dual. -/
theorem not_isGRibbon_two [P : PivotalCategoryB (PointedSkel ℚ (Multiplicative ℤ))]
    (hP : P = PointedSkel.charPivotal (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero))) :
    ¬ (BraidedGCrossed.SelfGraded.selfGraded ℚ (Multiplicative ℤ)).IsGRibbon := fun h => by
  have h' := congrArg Units.val (((isGRibbon_pointed_iff _ _ _ _ _ _ _ _ _ hP).1 h).2
    (Multiplicative.ofAdd 1))
  norm_num [zpowersHom_apply] at h'

/-- The automorphisms of the group with four elements acting on its lines, with the first sign as
pivotal character, do not form a ribbon category: the action is not by pivotal functors. -/
theorem not_isGRibbon_permuted [P : PivotalCategoryB (PointedSkel ℚ (ℤˣ × ℤˣ))]
    (hP : P = PointedSkel.charPivotal ((Units.map (Int.castRingHom ℚ).toMonoidHom).comp
      (MonoidHom.fst ℤˣ ℤˣ))) :
    ¬ (PointedSkel.crossed (1 : ℤˣ × ℤˣ →* MulAut (ℤˣ × ℤˣ)) (MonoidHom.id _)
      (fun _ _ => (1 : ℚˣ)) (fun g a => by simp) (fun a b => by simp [mul_comm])
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => rfl)).IsGRibbon := fun h => by
  have h' := congrArg Units.val
    (((isGRibbon_pointed_iff _ _ _ _ _ _ _ _ _ hP).1 h).1 MulEquiv.prodComm ((-1 : ℤˣ), 1))
  norm_num at h'

/-- The lines of a group graded by themselves are not modular: there are no direct sums. -/
theorem not_isGModular_selfGraded (k : Type w) [Field k] (G : Type u) [CommGroup G]
    [PivotalCategoryB (PointedSkel k G)] :
    ¬ (BraidedGCrossed.SelfGraded.selfGraded k G).IsGModular :=
  fun h => by
    have := h.1.hasFiniteBiproducts
    have := hasZeroObject_of_hasFiniteBiproducts (PointedSkel k G)
    exact PointedSkel.not_isZero _ (isZero_zero (PointedSkel k G))

section VecG

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

variable {k : Type w} [Field k] {A : Type u} [CommGroup A] [Finite A]
  (ζ : mulAbelianCocycles₃ A kˣ) {Z : Type w'} [CommGroup Z] (φ : A →* Z)

omit [Finite A] in
/-- The S-matrix entry of two objects of degree `1`, each with one basis vector, is the double
braiding scalar of their degrees. -/
theorem scalarTrace_doubleBraiding (X Y : VecG k (toCocycle ζ))
    (hX : (crossedOfHom ζ φ).grading.component 1 X) (hY : (crossedOfHom ζ φ).grading.component 1 Y)
    (a : X.ι) (ha : ∀ b, b = a) (a' : Y.ι) (ha' : ∀ b, b = a') :
    PivotalCategoryB.scalarTrace k (((crossedOfHom ζ φ).trivialBraiding X hX Y).hom ≫
        ((crossedOfHom ζ φ).trivialBraiding Y hY X).hom) =
      (ζ.1.2 (X.deg a) (Y.deg a') : k) * (ζ.1.2 (Y.deg a') (X.deg a) : k) := by
  have hu : ∀ W : VecG k (toCocycle ζ),
      ((crossedOfHom ζ φ).action.unitIso.hom.app W : W ⟶ W) = 𝟙 W :=
    fun W => BraidedGCrossed.ofBraided_unitIso_hom_app (gradingOfHom φ) _ W
  rw [BraidedGCrossed.trivialBraiding_hom, BraidedGCrossed.trivialBraiding_hom, hu, hu]
  change PivotalCategoryB.scalarTrace k
    (((β_ X Y).hom ≫ 𝟙 Y ▷ X) ≫ (β_ Y X).hom ≫ 𝟙 X ▷ Y) = _
  simp only [id_whiskerRight, Category.comp_id]
  rw [scalarTrace_eq, double_braiding_eq, Matrix.trace]
  have hs : ∀ p : X.ι × Y.ι, p = (a, a') := fun p => Prod.ext (ha _) (ha' _)
  refine (Fintype.sum_eq_single (a, a') fun p hp => absurd (hs p) hp).trans ?_
  rw [Matrix.diag_apply, mat_mono_apply]
  exact (if_pos rfl).trans (Units.val_mul _ _)

/-- `Vec_G^(ω,c)` graded along a surjection is modular exactly when the double braiding scalars
on the kernel form an invertible matrix. -/
theorem isGModular_vecG_iff (hφ : Function.Surjective φ) [Fintype {g : A // φ g = 1}]
    [DecidableEq {g : A // φ g = 1}] :
    (crossedOfHom ζ φ).IsGModular ↔
      IsUnit (Matrix.of fun g h : {g : A // φ g = 1} =>
        (ζ.1.2 g.1 h.1 : k) * (ζ.1.2 h.1 g.1 : k)).det := by
  have hfusion : (crossedOfHom ζ φ).grading.IsGFusion k := isGFusion_gradingOfHom φ hφ
  have hribbon : (crossedOfHom ζ φ).IsGRibbon :=
    (isGRibbon_ofBraided_iff (gradingOfHom φ) _).2 (by
      rw [pivotalTwist_eq_twist]
      exact isRibbon_twist ζ)
  constructor
  · intro h
    obtain ⟨n, S, hS⟩ := hfusion.exists_simples 1
    obtain ⟨e, he⟩ := exists_equiv_fibre φ 1 hS
    have hdet := h.2.2.2 n S hS
    rw [← Matrix.det_submatrix_equiv_self e]
    convert hdet using 3
    ext i j
    obtain ⟨⟨a, ha⟩, hda⟩ := he i
    obtain ⟨⟨a', ha'⟩, hda'⟩ := he j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply,
      scalarTrace_doubleBraiding ζ φ _ _ _ _ a ha a' ha', hda, hda']
  · intro h
    refine ⟨hfusion, inferInstance, hribbon, fun n S hS => ?_⟩
    obtain ⟨e, he⟩ := exists_equiv_fibre φ 1 hS
    rw [← Matrix.det_submatrix_equiv_self e] at h
    convert h using 3
    ext i j
    obtain ⟨⟨a, ha⟩, hda⟩ := he i
    obtain ⟨⟨a', ha'⟩, hda'⟩ := he j
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply,
      scalarTrace_doubleBraiding ζ φ _ _ _ _ a ha a' ha', hda, hda']

/-- With the trivial grading, `G`-modularity is modularity: `Vec_G^(ω,c)` in degree `1` is
`G`-modular exactly when it is modular with the twist `c(g,g)`. -/
theorem isGModular_trivial_iff_isModular [DecidableEq A] :
    (crossedOfHom ζ (1 : A →* Unit)).IsGModular ↔ IsModular k (twist ζ) := by
  have : Fintype A := Fintype.ofFinite A
  let b : A → A → kˣ := fun g h => ζ.1.2 g h * ζ.1.2 h g
  let e : {g : A // (1 : A →* Unit) g = 1} ≃ A := Equiv.subtypeUnivEquiv fun _ => rfl
  rw [isModular_twist_iff, isGModular_vecG_iff _ _ (fun x => ⟨1, Subsingleton.elim _ _⟩),
    isUnit_iff_ne_zero, ← Matrix.det_submatrix_equiv_self e.symm]
  refine Iff.trans (iff_of_eq ?_) (PairingMatrix.det_matrix_ne_zero_iff b
    (IsAbelianMulCocycle₃.pairing_mul_left ζ.2) (IsAbelianMulCocycle₃.pairing_mul_right ζ.2))
  congr 2

end VecG

section Examples

open VecG groupCohomology groupCohomology.mulAbelianCocycles₃

/-- Super vector spaces graded by parity, with trivial action, are modular. -/
theorem isGModular_parity :
    (crossedOfHom (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (MonoidHom.id ℤˣ)).IsGModular := by
  let : Fintype {g : ℤˣ // (MonoidHom.id ℤˣ) g = 1} := Fintype.ofFinite _
  rw [isGModular_vecG_iff _ _ Function.surjective_id]
  have : Subsingleton {g : ℤˣ // (MonoidHom.id ℤˣ) g = 1} :=
    ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨1, rfl⟩]
  simp

/-- Super vector spaces with the symmetric braiding of scalars `1` and trivial grading are not
modular. -/
theorem not_isGModular_symmetric :
    ¬ (crossedOfHom (1 : mulAbelianCocycles₃ ℤˣ ℚˣ) (1 : ℤˣ →* Unit)).IsGModular := by
  rw [isGModular_vecG_iff _ _ (fun x => ⟨1, Subsingleton.elim _ _⟩)]
  rw [Matrix.det_zero_of_row_eq (i := ⟨1, rfl⟩) (j := ⟨-1, rfl⟩) (by simp) (by ext; simp)]
  exact not_isUnit_zero

/-- The toric code, with trivial grading, is modular. -/
theorem isGModular_toric :
    (crossedOfHom (ofBicharacter
      (fun a b : ℤˣ × ℤˣ => PointedSkel.signTwist ℚ (-1) a.1 b.2)
      (fun a b d => PointedSkel.signTwist_mul_left ℚ (-1) a.1 b.1 d.2)
      (fun a b d => PointedSkel.signTwist_mul_right ℚ (-1) a.1 b.2 d.2))
      (1 : ℤˣ × ℤˣ →* Unit)).IsGModular := by
  rw [isGModular_vecG_iff _ _ (fun x => ⟨1, Subsingleton.elim _ _⟩), isUnit_iff_ne_zero]
  let b : ℤˣ × ℤˣ → ℤˣ × ℤˣ → ℚˣ := fun x y =>
    PointedSkel.signTwist ℚ (-1) x.1 y.2 * PointedSkel.signTwist ℚ (-1) y.1 x.2
  have hb : (PairingMatrix.matrix b).det ≠ 0 := by
    refine (PairingMatrix.det_matrix_ne_zero_iff b (fun x y z => ?_) (fun x y z => ?_)).2
      fun g hg => ?_
    · simp only [b, Prod.fst_mul, Prod.snd_mul, PointedSkel.signTwist_mul_left,
        PointedSkel.signTwist_mul_right]
      exact mul_mul_mul_comm _ _ _ _
    · simp only [b, Prod.fst_mul, Prod.snd_mul, PointedSkel.signTwist_mul_left,
        PointedSkel.signTwist_mul_right]
      exact mul_mul_mul_comm _ _ _ _
    · obtain ⟨g₁, g₂⟩ := g
      have h1 := congrArg Units.val (hg (-1, 1))
      have h2 := congrArg Units.val (hg (1, -1))
      rcases Int.units_eq_one_or g₁ with rfl | rfl <;>
        rcases Int.units_eq_one_or g₂ with rfl | rfl <;>
          simp [b, PointedSkel.signTwist, PointedSkel.signTwistInt] at h1 h2 ⊢
      · norm_num at h1
      · norm_num at h2
      · norm_num at h1
  let e : {g : ℤˣ × ℤˣ // (1 : ℤˣ × ℤˣ →* Unit) g = 1} ≃ ℤˣ × ℤˣ :=
    Equiv.subtypeUnivEquiv fun _ => rfl
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  exact hb

/-- The semion category, whose twist scalar is `i` and whose associator is not trivial, is
modular as a crossed category with trivial grading. -/
theorem isGModular_semion : ∃ (ξ : ℂˣ) (h₁ : ξ ^ (2 * 2) = 1), (ξ : ℂ) = Complex.I ∧
    (crossedOfHom (cyclic (n := 2) ξ h₁ h₁) (1 : Multiplicative (ZMod 2) →* Unit)).IsGModular := by
  refine ⟨Units.mk0 Complex.I Complex.I_ne_zero, Units.ext (by simp), rfl, ?_⟩
  have : Fintype {g : Multiplicative (ZMod 2) //
      (1 : Multiplicative (ZMod 2) →* Unit) g = 1} := Fintype.ofFinite _
  refine (isGModular_trivial_iff_isModular _).2 ((isModular_twist_cyclic_iff _ _ _).2 ?_)
  have h : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 := Units.ext (by simp)
  rw [h, orderOf_eq_prime_iff]
  refine ⟨by simp, fun e => ?_⟩
  have h2 := congrArg Units.val e
  norm_num at h2

/-- The vector spaces graded by a finite group, which permutes them by conjugation, are modular. -/
theorem isGModular_conj (k : Type w) [Field k] (G : Type u) [Group G] [Finite G] :
    (centralQuotient (k := k) (CrossedRibbon.selfSection G)).IsGModular :=
  CrossedRibbon.isGModular_conj k G

/-- The vector spaces graded by a finite central extension of `G`, taken as a crossed category over
`G`, are modular exactly when the kernel is trivial. -/
theorem isGModular_centralQuotient_iff {k : Type w} [Field k] {B : Type v} [Group B] [Finite B]
    {G : Type u} [Group G] (q : CentralSection B G) :
    (centralQuotient (k := k) q).IsGModular ↔ Function.Injective q.toMonoidHom :=
  CrossedRibbon.isGModular_centralQuotient_iff q

end Examples

end TensorCat.GRibbonSanity
