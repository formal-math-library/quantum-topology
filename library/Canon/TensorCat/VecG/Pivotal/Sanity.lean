import Canon.TensorCat.VecG.Pivotal
import Canon.TensorCat.PivotalTwist
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.Pivotal.RigidDuals
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Tests for the pivotal structure of graded vector spaces

General facts, for every group `G`, every commutative ring of scalars and every 3-cocycle `ω`:

* the pivotal isomorphism `X ≅ X**` closes with the evaluation of `X*` to the pairing of the
  basis of `X` with the dual basis, and its matrix is diagonal, with the inverse of the scalar
  of that evaluation on the diagonal;
* the right and the left trace of an endomorphism are the trace of its matrix; the structure
  is spherical, the dimension of an object is the number of its basis vectors and every `δ_g`
  has dimension `1`; the dimension is `1` on the unit object, multiplicative on tensor
  products, additive on direct sums, invariant under isomorphism and the same on an object,
  its dual and its double dual;
* the pivotal isomorphism of `X*` is the inverse of the dual of that of `X`, and the pivotal
  isomorphism of `X**` is the double dual of that of `X`;
* for the trivial cocycle, the case of Example 4.7.10 of Etingof–Gelaki–Nikshych–Ostrik,
  *Tensor categories*, the matrix of `X ≅ X**` is the identity matrix;
* it is the only pivotal structure for which the right trace of the identity of every `δ_g`
  is the identity of the unit object;
* in the braided category of an abelian 3-cocycle `(ω, c)` the twist that it determines
  multiplies a basis vector of degree `g` by `c g g`;
* the Drinfeld centre of `Vec_G^ω`, with the twist of the pivotal structure that it inherits,
  is modular over an algebraically closed field in which the order of the finite group `G` is
  invertible; for the group with two elements and the trivial cocycle it has the modular data
  of the toric code: twists `1, 1, 1, -1`, dimensions `1` and the matrix of signs
  `(-1)^(s₁ t₂ + s₂ t₁)`.

A pivotal structure that it is not: the pivotal isomorphisms multiplied by the values of a
character `χ` of `G` form another pivotal structure, for which `δ_g` has right dimension `χ g`.

Examples, over the field `ZMod 5` and the group with two elements: the non-trivial associator
(the pivotal isomorphism of the non-trivial line is `-1`, its dimension is `1`); the sign
character (right dimension `-1`); super vector spaces (twist `-1` on the odd line); an object
of dimension `3`.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace VecGPivotalSanity

open CategoryTheory MonoidalCategory groupCohomology VecG

universe u v

section General

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The pivotal isomorphism `X ≅ X**` followed by the evaluation `X** ⊗ X* ⟶ 𝟙` is the pairing
of the basis of `X` with the dual basis: its entries are `1` on the diagonal pairs and `0`
elsewhere, for every 3-cocycle. -/
theorem mat_pivotalIso_comp_evaluation (X : VecG k ω) (p : X.ι × X.ι) (u : PUnit) :
    mat ((PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : VecG k ω) ≫
        ε_ (Xᘁ : VecG k ω) ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) p u =
      if p.1 = p.2 then 1 else 0 := by
  have h : (PivotalCategoryB.pivotalIso X).hom ▷ (Xᘁ : VecG k ω) ≫
      ε_ (Xᘁ : VecG k ω) ((Xᘁ : VecG k ω)ᘁ : VecG k ω) = pivotalEv X :=
    PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation (pivotalPairing X)
  rw [h]
  rfl

/-- The double dual of an object has the basis of the object, with the same degrees. -/
theorem degPreserving_doubleDual (X : VecG k ω) :
    Obj.DegPreserving X ((Xᘁ : VecG k ω)ᘁ : VecG k ω) (Equiv.refl X.ι) :=
  fun i => inv_inv (X.deg i)

/-- The pivotal isomorphism `X ≅ X**` is diagonal in the basis of `X`, which is also the basis
of `X**`; its entry on a basis vector of degree `g` is the inverse of the scalar of the
evaluation `X** ⊗ X* ⟶ 𝟙` at degree `g⁻¹`. -/
theorem mat_pivotalIso_hom (X : VecG k ω) (i j : X.ι) :
    mat (PivotalCategoryB.pivotalIso X).hom i j =
      if i = j then (((evScalar ω (X.deg i)⁻¹)⁻¹ : kˣ) : k) else 0 := by
  have h : (PivotalCategoryB.pivotalIso X).hom =
      mono (Y := ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) (Equiv.refl X.ι) (degPreserving_doubleDual X)
        (fun i => (((evScalar ω (X.deg i)⁻¹)⁻¹ : kˣ) : k)) := by
    refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq (B := (Xᘁ : VecG k ω))
      (B' := ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) ?_
    rw [mono_whiskerRight]
    apply hom_ext
    rintro ⟨a, b⟩ ⟨⟩
    rw [mat_pivotalIso_comp_evaluation, mat_mono_comp]
    change _ = (((evScalar ω (X.deg a)⁻¹)⁻¹ : kˣ) : k) *
      mat (ε_ (Xᘁ : VecG k ω) ((Xᘁ : VecG k ω)ᘁ : VecG k ω)) (a, b) PUnit.unit
    rw [mat_rightEv]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos hab]
      change _ = (((evScalar ω (X.deg a)⁻¹)⁻¹ : kˣ) : k) * ((evScalar ω (X.deg a)⁻¹ : kˣ) : k)
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    · rw [if_neg hab, if_neg hab, mul_zero]
  rw [h]
  rfl

/-- The right trace of an endomorphism is the trace of its matrix, for every 3-cocycle. -/
theorem rightTrace_eq_trace {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = (mat f).trace • 𝟙 (𝟙_ (VecG k ω)) := by
  have h0 : PivotalCategoryB.rightTrace f =
      η_ X (Xᘁ : VecG k ω) ≫ f ▷ (Xᘁ : VecG k ω) ≫ pivotalEv X :=
    PivotalCategoryB.rightTrace_ofLeftDualPairings pivotalPairing
      (fun f => whiskerRight_comp_pivotalEv f)
      whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv f
  refine hom_ext (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) ?_
  rintro ⟨⟩ ⟨⟩
  rw [h0, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (η_ X (Xᘁ : VecG k ω)) PUnit.unit p *
          mat (f ▷ (Xᘁ : VecG k ω) ≫ pivotalEv X) p PUnit.unit =
        if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_rightCoev, mat_whiskerRight_comp]
    simp only [mat_pivotalEv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    by_cases hp : p.1 = p.2
    · rw [if_pos hp, if_pos hp, one_mul, hp]
    · rw [if_neg hp, if_neg hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The scalars of the evaluations of the two dualities of `Vec_G^ω` are inverse to each
other. -/
theorem evLScalar_mul_evScalar (g : G) : evLScalar ω g * evScalar ω g = 1 := by
  have h1 := mul_evScalar (ω := ω) g
  have h2 := inv_mul_evLScalar (ω := ω) g
  apply Additive.ofMul.injective
  have h1 := congrArg Additive.ofMul h1
  have h2 := congrArg Additive.ofMul h2
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h1 h2 ⊢
  linear_combination (norm := abel) h1 + h2

/-- The left trace of an endomorphism is the trace of its matrix, for every 3-cocycle. -/
theorem leftTrace_eq_trace {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = (mat f).trace • 𝟙 (𝟙_ (VecG k ω)) := by
  have h0 : PivotalCategoryB.leftTrace f =
      pivotalCoev X ≫ (Xᘁ : VecG k ω) ◁ f ≫ ε_ X (Xᘁ : VecG k ω) :=
    PivotalCategoryB.leftTrace_ofLeftDualPairings pivotalPairing
      (fun f => whiskerRight_comp_pivotalEv f)
      whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv f
  refine hom_ext (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) ?_
  rintro ⟨⟩ ⟨⟩
  rw [h0, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (pivotalCoev X) PUnit.unit p *
          mat ((Xᘁ : VecG k ω) ◁ f ≫ ε_ X (Xᘁ : VecG k ω)) p PUnit.unit =
        if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_pivotalCoev, mat_whiskerLeft_comp]
    simp only [mat_rightEv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hp : p.1 = p.2
    · have he := congrArg Units.val (evLScalar_mul_evScalar (ω := ω) (X.deg p.1))
      rw [Units.val_mul, Units.val_one] at he
      rw [if_pos hp, if_pos hp, ← hp, mul_left_comm, he, mul_one]
    · rw [if_neg hp, if_neg hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

/-- The pivotal structure is spherical: the left and the right trace of every endomorphism
agree. -/
theorem isSpherical : IsSpherical (VecG k ω) :=
  ⟨fun f => (leftTrace_eq_trace f).trans (rightTrace_eq_trace f).symm⟩

/-- The dimension of an object is the number of its basis vectors. -/
theorem dim_eq_card (X : VecG k ω) :
    PivotalCategoryB.dim X = (Fintype.card X.ι : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [PivotalCategoryB.dim, leftTrace_eq_trace, mat_id, Matrix.trace_one]

/-- Every one-dimensional object `δ_g` has dimension `1`, whatever the 3-cocycle. -/
theorem dim_single (g : G) : PivotalCategoryB.dim (single k ω g) = 𝟙 (𝟙_ (VecG k ω)) := by
  rw [dim_eq_card, Fintype.card_unique, Nat.cast_one, one_smul]

/-- The right trace of the identity of `δ_g` is the identity of the unit object as well. -/
theorem rightTrace_id_single (g : G) :
    PivotalCategoryB.rightTrace (𝟙 (single k ω g)) = 𝟙 (𝟙_ (VecG k ω)) := by
  rw [rightTrace_eq_trace, mat_id, Matrix.trace_one, Fintype.card_unique, Nat.cast_one,
    one_smul]

/-- The unit object has dimension `1`. -/
theorem dim_unit : PivotalCategoryB.dim (𝟙_ (VecG k ω)) = 𝟙 (𝟙_ (VecG k ω)) := by
  have h : Fintype.card (𝟙_ (VecG k ω)).ι = 1 := Fintype.card_unique (α := PUnit)
  rw [dim_eq_card, h, Nat.cast_one, one_smul]

/-- The dimension is multiplicative: the dimension of a tensor product is the product of the
dimensions, the product of endomorphisms of the unit object being their composite. -/
theorem dim_tensor (X Y : VecG k ω) :
    PivotalCategoryB.dim (X ⊗ Y) = PivotalCategoryB.dim X ≫ PivotalCategoryB.dim Y := by
  rw [dim_eq_card, dim_eq_card, dim_eq_card, Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul]
  refine congrArg (fun a : k => a • 𝟙 (𝟙_ (VecG k ω))) ?_
  rw [← Nat.cast_mul]
  exact congrArg Nat.cast (Fintype.card_prod X.ι Y.ι)

/-- An object and its dual have the same dimension. -/
theorem dim_rightDual (X : VecG k ω) :
    PivotalCategoryB.dim (Xᘁ : VecG k ω) = PivotalCategoryB.dim X := by
  rw [dim_eq_card, dim_eq_card]
  rfl

/-- An object and its double dual have the same dimension. -/
theorem dim_doubleDual (X : VecG k ω) :
    PivotalCategoryB.dim ((Xᘁ : VecG k ω)ᘁ : VecG k ω) = PivotalCategoryB.dim X := by
  rw [dim_eq_card, dim_eq_card]
  rfl

/-- Isomorphic objects have the same dimension: the trace of a product of two matrices does
not depend on their order. -/
theorem dim_eq_of_iso {X Y : VecG k ω} (e : X ≅ Y) :
    PivotalCategoryB.dim X = PivotalCategoryB.dim Y := by
  have hX : PivotalCategoryB.dim X = (mat (e.hom ≫ e.inv)).trace • 𝟙 (𝟙_ (VecG k ω)) := by
    rw [e.hom_inv_id, PivotalCategoryB.dim, leftTrace_eq_trace]
  have hY : PivotalCategoryB.dim Y = (mat (e.inv ≫ e.hom)).trace • 𝟙 (𝟙_ (VecG k ω)) := by
    rw [e.inv_hom_id, PivotalCategoryB.dim, leftTrace_eq_trace]
  rw [hX, hY, mat_comp, mat_comp, Matrix.trace_mul_comm]

/-- The dimension is additive: the dimension of a direct sum of a finite family of objects is
the sum of their dimensions. -/
theorem dim_biproduct {J : Type} [Fintype J] (F : J → VecG k ω) :
    PivotalCategoryB.dim (⨁ F) = ∑ j, PivotalCategoryB.dim (F j) := by
  classical
  have e : sigmaObj F ≅ ⨁ F := Limits.biproduct.uniqueUpToIso F (sigmaIsBilimit F)
  have hcard : Fintype.card (sigmaObj F).ι = ∑ j, Fintype.card (F j).ι := Fintype.card_sigma
  rw [← dim_eq_of_iso e, dim_eq_card, hcard, Nat.cast_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => (dim_eq_card (F j)).symm

/-- The pivotal isomorphism of the dual `X*` is the inverse of the dual morphism of the pivotal
isomorphism `a` of `X`: Exercise 4.7.9 of Etingof–Gelaki–Nikshych–Ostrik. -/
theorem pivotalIso_rightDual_inv (X : VecG k ω) :
    let a := (PivotalCategoryB.pivotalIso X).hom
    (PivotalCategoryB.pivotalIso (Xᘁ : VecG k ω)).inv = rightAdjointMate a :=
  Pivotal.RigidDuals.inv_rightDual (fun X : VecG k ω => PivotalCategoryB.pivotalIso X)
    (fun f => PivotalCategoryB.pivotalIso_naturality f)
    (fun X Y => PivotalCategoryB.pivotalIso_tensor X Y) X

/-- The pivotal isomorphism of the double dual `X**` is the double dual morphism of the
pivotal isomorphism `a` of `X`. -/
theorem pivotalIso_doubleDual_hom (X : VecG k ω) :
    let a := (PivotalCategoryB.pivotalIso X).hom
    (PivotalCategoryB.pivotalIso ((Xᘁ : VecG k ω)ᘁ : VecG k ω)).hom =
      rightAdjointMate (rightAdjointMate a) :=
  (cancel_epi (PivotalCategoryB.pivotalIso X).hom).1
    (PivotalCategoryB.pivotalIso_naturality (PivotalCategoryB.pivotalIso X).hom)

end General

section Trivial

variable {k : Type u} [CommRing k] {G : Type v} [Group G]

/-- The scalar of the evaluation is `1` for the trivial cocycle. -/
theorem evScalar_one (g : G) : evScalar (1 : mulCocycles₃ G kˣ) g = 1 := by
  change (1 : kˣ)⁻¹ * ((1 : kˣ)⁻¹ * (1 : kˣ)⁻¹) = 1
  simp

/-- For the trivial cocycle, the case of the source, the matrix of the pivotal isomorphism
`X ≅ X**` is the identity matrix: it is the canonical isomorphism of a vector space with its
double dual, written in a basis and the double dual basis. -/
theorem mat_pivotalIso_hom_one (X : VecG k (1 : mulCocycles₃ G kˣ)) (i j : X.ι) :
    mat (PivotalCategoryB.pivotalIso X).hom i j = if i = j then 1 else 0 := by
  rw [mat_pivotalIso_hom, evScalar_one, inv_one, Units.val_one]

end Trivial

section Character

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The automorphism of an object that multiplies a basis vector of degree `g` by the value
`χ g` of a character. -/
def charIso (χ : G →* kˣ) (X : VecG k ω) : X ≅ X :=
  monoIso (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun i => χ (X.deg i))

/-- The automorphisms of a character are natural. -/
theorem charIso_naturality (χ : G →* kˣ) {X Y : VecG k ω} (f : X ⟶ Y) :
    f ≫ (charIso χ Y).hom = (charIso χ X).hom ≫ f := by
  apply hom_ext
  intro i j
  simp only [charIso, monoIso_hom]
  rw [mat_comp_mono, mat_mono_comp]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : X.deg i = Y.deg j
  · rw [h, mul_comm]
  · simp [mat_eq_zero f h]

/-- The automorphisms of a character are compatible with the tensor product. -/
theorem charIso_tensor (χ : G →* kˣ) (X Y : VecG k ω) :
    (charIso χ (X ⊗ Y)).hom = (charIso χ X).hom ⊗ₘ (charIso χ Y).hom := by
  simp only [charIso, monoIso_hom]
  rw [tensorHom_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨i, j⟩
  change ((χ (X.deg i * Y.deg j) : kˣ) : k) = (χ (X.deg i) : k) * (χ (Y.deg j) : k)
  rw [map_mul, Units.val_mul]

/-- The pivotal structure twisted by a character `χ` of the group: the pivotal isomorphism of
`X` is multiplied by `χ g` on the basis vectors of degree `g`.  It is a pivotal structure on
the same category, different from the canonical one when `χ` is not trivial. -/
@[reducible] def charPivotal (χ : G →* kˣ) : PivotalCategoryB (VecG k ω) where
  pivotalIso X := charIso χ X ≪≫ PivotalCategoryB.pivotalIso X
  pivotalIso_naturality f := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, charIso_naturality, Category.assoc,
      PivotalCategoryB.pivotalIso_naturality, Category.assoc]
  pivotalIso_tensor X Y := by
    rw [Iso.trans_hom, Category.assoc, PivotalCategoryB.pivotalIso_tensor, charIso_tensor,
      tensorHom_comp_tensorHom]
    rfl

/-- For the pivotal structure twisted by a character `χ`, the right trace of the identity of
`δ_g` is `χ g`, not `1`. -/
theorem charPivotal_rightTrace_id_single (χ : G →* kˣ) (g : G) :
    @PivotalCategoryB.rightTrace _ _ _ _ (charPivotal χ) _ (𝟙 (single k ω g)) =
      (χ g : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  have h : @PivotalCategoryB.rightTrace _ _ _ _ (charPivotal χ) _ (𝟙 (single k ω g)) =
      PivotalCategoryB.rightTrace ((charIso χ (single k ω g)).hom) := by
    change η_ _ _ ≫ (𝟙 (single k ω g) ≫ (charIso χ (single k ω g)).hom ≫
      (PivotalCategoryB.pivotalIso (single k ω g)).hom) ▷ _ ≫ ε_ _ _ = _
    rw [Category.id_comp]
    rfl
  rw [h, rightTrace_eq_trace]
  congr 1
  refine (Fintype.sum_unique _).trans ?_
  change (if (Equiv.refl (single k ω g).ι) default = default then (χ g : k) else 0) = _
  rw [if_pos rfl]

end Character

section Unique

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The inclusion of a basis vector `j` of an object, as a morphism from the one-dimensional
object of the degree of `j`. -/
def basisHom (X : VecG k ω) (j : X.ι) : single k ω (X.deg j) ⟶ X :=
  ofMat (Matrix.of fun _ i => if i = j then 1 else 0) (by
    intro u i h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro rfl
    exact h rfl)

/-- Composing with the inclusion of the basis vector `j` reads off the row `j`. -/
theorem mat_basisHom_comp {X Y : VecG k ω} (j : X.ι) (f : X ⟶ Y) (u : PUnit) (l : Y.ι) :
    mat (basisHom X j ≫ f) u l = mat f j l := by
  rw [mat_comp_apply]
  change ∑ i : X.ι, (if i = j then (1 : k) else 0) * mat f i l = _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The loop that closes a morphism `a : δ_g ⟶ δ_g**` with the coevaluation of `δ_g` and the
evaluation of its dual is the entry of `a` times the scalar of that evaluation. -/
theorem mat_loop_single (g : G)
    (a : single k ω g ⟶ (((single k ω g)ᘁ : VecG k ω)ᘁ : VecG k ω)) :
    mat (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω))
        (η_ (single k ω g) ((single k ω g)ᘁ : VecG k ω) ≫
          (𝟙 (single k ω g) ≫ a) ▷ ((single k ω g)ᘁ : VecG k ω) ≫
          ε_ ((single k ω g)ᘁ : VecG k ω) (((single k ω g)ᘁ : VecG k ω)ᘁ : VecG k ω))
        PUnit.unit PUnit.unit =
      mat a PUnit.unit PUnit.unit * (evScalar ω g⁻¹ : k) := by
  have hW : mat (a ▷ ((single k ω g)ᘁ : VecG k ω) ≫
      ε_ ((single k ω g)ᘁ : VecG k ω) (((single k ω g)ᘁ : VecG k ω)ᘁ : VecG k ω))
      (PUnit.unit, PUnit.unit) PUnit.unit = mat a PUnit.unit PUnit.unit * (evScalar ω g⁻¹ : k) := by
    rw [mat_comp_apply]
    change ∑ q : PUnit × PUnit, _ = _
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, mat_whiskerRight,
      if_pos rfl, mat_rightEv, if_pos rfl]
    rfl
  rw [Category.id_comp, mat_comp_apply]
  change ∑ p : PUnit × PUnit, _ = _
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, mat_rightCoev, if_pos rfl,
    one_mul]
  exact hW

/-- If the loop of `a : δ_g ⟶ δ_g**` is the identity of the unit object, the entry of `a` is
inverse to the scalar of the evaluation. -/
theorem mat_mul_evScalar_of_loop_single (g : G)
    (a : single k ω g ⟶ (((single k ω g)ᘁ : VecG k ω)ᘁ : VecG k ω))
    (h : η_ (single k ω g) ((single k ω g)ᘁ : VecG k ω) ≫
        (𝟙 (single k ω g) ≫ a) ▷ ((single k ω g)ᘁ : VecG k ω) ≫
        ε_ ((single k ω g)ᘁ : VecG k ω) (((single k ω g)ᘁ : VecG k ω)ᘁ : VecG k ω) =
      𝟙 (𝟙_ (VecG k ω))) :
    mat a PUnit.unit PUnit.unit * (evScalar ω g⁻¹ : k) = 1 := by
  rw [← mat_loop_single g a, h]
  exact Matrix.one_apply_eq _

/-- The canonical pivotal structure is the only pivotal structure on `Vec_G^ω` for which the
right trace of the identity of every `δ_g` is the identity of the unit object: a pivotal
structure with this property has the same pivotal isomorphisms. -/
theorem pivotalIso_hom_eq_of_rightTrace_id_single (P : PivotalCategoryB (VecG k ω))
    (h : ∀ g : G, @PivotalCategoryB.rightTrace _ _ _ _ P _ (𝟙 (single k ω g)) =
      𝟙 (𝟙_ (VecG k ω))) (X : VecG k ω) :
    (@PivotalCategoryB.pivotalIso _ _ _ _ P X).hom =
      (@PivotalCategoryB.pivotalIso _ _ _ _ (pivotalCategory ω) X).hom := by
  have h1 : ∀ g : G, (@PivotalCategoryB.pivotalIso _ _ _ _ P (single k ω g)).hom =
      (@PivotalCategoryB.pivotalIso _ _ _ _ (pivotalCategory ω) (single k ω g)).hom := by
    intro g
    apply hom_ext
    rintro ⟨⟩ ⟨⟩
    have hP := mat_mul_evScalar_of_loop_single g
      (@PivotalCategoryB.pivotalIso _ _ _ _ P (single k ω g)).hom (h g)
    have hC : mat (@PivotalCategoryB.pivotalIso _ _ _ _ (pivotalCategory ω) (single k ω g)).hom
        PUnit.unit PUnit.unit * ((evScalar ω g⁻¹ : kˣ) : k) = 1 := by
      rw [@mat_pivotalIso_hom k _ G _ ω (single k ω g) PUnit.unit PUnit.unit, if_pos rfl]
      change (((evScalar ω g⁻¹)⁻¹ : kˣ) : k) * ((evScalar ω g⁻¹ : kˣ) : k) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hu : ((evScalar ω g⁻¹ : kˣ) : k) * (((evScalar ω g⁻¹)⁻¹ : kˣ) : k) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e := congrArg (fun t : k => t * (((evScalar ω g⁻¹)⁻¹ : kˣ) : k)) (hP.trans hC.symm)
    simp only [mul_assoc, hu, mul_one] at e
    exact e
  apply hom_ext
  intro j l
  have e : basisHom X j ≫ (@PivotalCategoryB.pivotalIso _ _ _ _ P X).hom =
      basisHom X j ≫ (@PivotalCategoryB.pivotalIso _ _ _ _ (pivotalCategory ω) X).hom := by
    rw [@PivotalCategoryB.pivotalIso_naturality _ _ _ _ P,
      @PivotalCategoryB.pivotalIso_naturality _ _ _ _ (pivotalCategory ω), h1]
  exact (mat_basisHom_comp j _ PUnit.unit l).symm.trans
    ((congrArg (fun f => mat f PUnit.unit l) e).trans (mat_basisHom_comp j _ PUnit.unit l))

end Unique

section Twist

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- In the braided category `Vec_G^(ω,c)` of an abelian 3-cocycle, the twist that the pivotal
structure determines is the twist by the scalars `c g g`: it multiplies a basis vector of
degree `g` by `c g g`. -/
theorem mat_pivotalTwist_hom_app (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (i j : X.ι) :
    mat ((pivotalTwist (VecG k (mulAbelianCocycles₃.toCocycle ζ))
      pivotalIso pivotalIso_naturality).hom.app X) i j =
      if i = j then (ζ.1.2 (X.deg i) (X.deg i) : k) else 0 := by
  have h : drinfeldMorphism X ▷ (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫
      ε_ (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))
        ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ :
          VecG k (mulAbelianCocycles₃.toCocycle ζ)) =
      (β_ X (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))).hom ≫
        ε_ X (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)) := by
    rw [drinfeldMorphism_eq_isoOfLeftDualPairing_hom]
    exact PivotalCategoryB.isoOfLeftDualPairing_hom_evaluation
      (BraidedCategory.exactPairing_swap X (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)))
  have h2 : (PivotalCategoryB.pivotalIso X).hom = (twist ζ).hom.app X ≫ drinfeldMorphism X := by
    refine PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq
      (B := (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (B' := ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ :
        VecG k (mulAbelianCocycles₃.toCocycle ζ))) ?_
    rw [comp_whiskerRight, Category.assoc]
    refine Eq.trans ?_ (congrArg (fun t =>
      (twist ζ).hom.app X ▷ (Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≫ t) h.symm)
    apply hom_ext
    rintro ⟨a, b⟩ ⟨⟩
    refine Eq.trans ?_
      (mat_whiskerRight_comp_braiding_comp_ev ζ ((twist ζ).hom.app X) (a, b) PUnit.unit).symm
    rw [mat_pivotalIso_comp_evaluation, mat_twist_hom_app]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl]
      exact (quad_mul_braid_mul_evScalar ζ (X.deg a)).symm
    · rw [if_neg hab, if_neg hab, zero_mul]
  have h3 : (pivotalTwist (VecG k (mulAbelianCocycles₃.toCocycle ζ))
    pivotalIso pivotalIso_naturality).hom.app X =
      (twist ζ).hom.app X := by
    change (PivotalCategoryB.pivotalIso X).hom ≫ inv (drinfeldMorphism X) = _
    rw [h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [h3, mat_twist_hom_app]

end Twist

section TwoElements

/-- The generator of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The 3-cocycle on the group with two elements that is `-1` on the triple of generators and
`1` elsewhere; it is not a coboundary. -/
def oddCocycle : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨fun a b c => if a = gen ∧ b = gen ∧ c = gen then -1 else 1, by
    rw [mem_mulCocycles₃]
    unfold IsMulCocycle₃B
    decide⟩

/-- With the non-trivial associator on the group with two elements, the pivotal isomorphism of
the non-trivial line is `-1` in the basis and its double dual basis: the scalar of the
evaluation enters, and the matrix is not the identity matrix. -/
theorem oddCocycle_mat_pivotalIso_gen :
    mat (PivotalCategoryB.pivotalIso (single (ZMod 5) oddCocycle gen)).hom PUnit.unit
      PUnit.unit = -1 := by
  rw [mat_pivotalIso_hom, if_pos rfl]
  decide

/-- With the non-trivial associator on the group with two elements, the non-trivial line still
has dimension `1`. -/
theorem oddCocycle_dim_gen :
    PivotalCategoryB.dim (single (ZMod 5) oddCocycle gen) = 𝟙 (𝟙_ (VecG (ZMod 5) oddCocycle)) :=
  dim_single gen

/-- The sign character of the group with two elements. -/
def signChar : Multiplicative (ZMod 2) →* (ZMod 5)ˣ where
  toFun a := if a = gen then -1 else 1
  map_one' := by decide
  map_mul' := by decide

/-- For the pivotal structure twisted by the sign character, the other pivotal structure of
the vector spaces graded by the group with two elements, the non-trivial line has right
dimension `-1`. -/
theorem signPivotal_rightTrace_gen :
    @PivotalCategoryB.rightTrace _ _ _ _ (charPivotal signChar) _
        (𝟙 (single (ZMod 5) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ) gen)) =
      (-1 : ZMod 5) • 𝟙 (𝟙_ (VecG (ZMod 5) (1 : mulCocycles₃ _ _))) := by
  rw [charPivotal_rightTrace_id_single]
  rfl

/-- The pivotal structure twisted by the sign character is not the canonical one: the two
pivotal isomorphisms of the non-trivial line differ. -/
theorem signPivotal_pivotalIso_ne :
    (@PivotalCategoryB.pivotalIso _ _ _ _ (charPivotal signChar)
        (single (ZMod 5) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ) gen)).hom ≠
      (PivotalCategoryB.pivotalIso (single (ZMod 5) (1 : mulCocycles₃ _ _) gen)).hom := by
  intro h
  have h1 := congrArg (fun f => mat f PUnit.unit PUnit.unit) h
  change mat ((charIso signChar (single (ZMod 5) (1 : mulCocycles₃ _ _) gen)).hom ≫
      (PivotalCategoryB.pivotalIso (single (ZMod 5) (1 : mulCocycles₃ _ _) gen)).hom)
      PUnit.unit PUnit.unit =
    mat (PivotalCategoryB.pivotalIso (single (ZMod 5) (1 : mulCocycles₃ _ _) gen)).hom
      PUnit.unit PUnit.unit at h1
  rw [charIso, monoIso_hom, mat_mono_comp, mat_pivotalIso_hom_one, if_pos rfl] at h1
  revert h1
  decide

/-- The abelian 3-cocycle of super vector spaces: trivial associator, and braiding scalar `-1`
on the pair of generators. -/
def superCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨(1, fun a b => if a = gen ∧ b = gen then -1 else 1), by
    change IsAbelianMulCocycle₃ _ _
    unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
    decide⟩

/-- In super vector spaces with the canonical pivotal structure, the twist of the odd line is
`-1`: the odd line has dimension `1` and braids with itself by `-1`. -/
theorem super_mat_pivotalTwist_gen :
    mat ((pivotalTwist (VecG (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle))
      pivotalIso pivotalIso_naturality).hom.app
      (single (ZMod 5) (mulAbelianCocycles₃.toCocycle superCocycle) gen)) PUnit.unit PUnit.unit =
      -1 := by
  rw [mat_pivotalTwist_hom_app, if_pos rfl]
  rfl

/-- The object with three basis vectors, of degrees the identity, the generator and the
generator, has dimension `3` for the trivial associator. -/
theorem dim_three :
    PivotalCategoryB.dim (Obj.of (ZMod 5) (1 : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ)
        (Fin 3) ![1, gen, gen] : VecG (ZMod 5) (1 : mulCocycles₃ _ _)) =
      (3 : ZMod 5) • 𝟙 (𝟙_ (VecG (ZMod 5) (1 : mulCocycles₃ _ _))) := by
  rw [dim_eq_card]
  rfl

end TwoElements

section Centre

/-- The twisted quantum double of a finite group: over an algebraically closed field in which
the order of `G` is invertible, the Drinfeld centre of `Vec_G^ω`, with the twist of the pivotal
structure that it inherits from the canonical one, is a modular category. -/
theorem drinfeldCenter_isModular (k : Type u) [Field k] [IsAlgClosed k] {G : Type v} [Group G]
    [Finite G] (ω : mulCocycles₃ G kˣ) (hG : (Nat.card G : k) ≠ 0) :
    IsModular k (pivotalTwist (DrinfeldCenter (VecG k ω)) pivotalIso pivotalIso_naturality) :=
  VecG.isModular_pivotalTwist_drinfeldCenter k ω hG

/-- The toric code.  In the Drinfeld centre of the vector spaces graded by the group with two
elements, with trivial associator, over a field in which `2` is invertible, there are four
simple objects indexed by `ZMod 2 × ZMod 2`, every simple object being isomorphic to exactly
one of them, with tensor product the sum of the indices and unit the index `0`, such that for
the twist of the pivotal structure inherited from the canonical one: the twist of the object
of index `t` is `(-1)^(t₁ t₂)`, that is `1, 1, 1, -1`; the double braiding of the objects of
indices `s` and `t` is `(-1)^(s₁ t₂ + s₂ t₁)`; every one of them has dimension `1`; and the
entry of the S-matrix at `s`, `t` is `(-1)^(s₁ t₂ + s₂ t₁)`. -/
theorem drinfeldCenter_toric_modular_data (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ (DrinfeldCenter
        (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))) ∧
      (∀ t, (pivotalTwist (DrinfeldCenter
            (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality).hom.app (X t) =
          ((-1 : k) ^ (t.1.val * t.2.val)) • 𝟙 (X t)) ∧
      (∀ s t, (β_ (X s) (X t)).hom ≫ (β_ (X t) (X s)).hom =
          ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) • 𝟙 (X s ⊗ X t)) ∧
      (∀ t, ribbonDim (pivotalTwist (DrinfeldCenter
            (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality) (X t) =
          𝟙 (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))))) ∧
      (∀ s t, sPairing (pivotalTwist (DrinfeldCenter
            (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)))
              pivotalIso pivotalIso_naturality) (X s) (X t) =
          ((-1 : k) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) •
            𝟙 (𝟙_ (DrinfeldCenter (VecG k (1 : mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))))) :=
  VecG.exists_toric_modular_data k h2

end Centre

end VecGPivotalSanity

end TensorCat
