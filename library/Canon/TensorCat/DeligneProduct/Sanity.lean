import Canon.Lemmas.GradedLines.Basic
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.VecTensor
import Canon.TensorCat.Deligne
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.ProdBraided

/-!
# Tests for the constructed Deligne tensor product

* The braiding of the completion: its entries on two families, its value `c ⊗ c` and its
  square on the pairs, and its symmetry when both factors are symmetric.
* The `k`-linear product: composition and identities on the tensors `f ⊗ g`, bilinearity,
  the dimension of the morphism spaces, the vanishing of `f ⊗ g`, and the fact that every
  morphism is a finite sum of tensors.
* The completion: the functor `(X, Y) ↦ (X, Y)` from `K × L` has the universal property
  `TensorCat.IsDeligneProduct`; the completion has a zero object where the linear product of
  the graded lines has none.
* The example `ℚ² ⊠ ℚ³` of finite-dimensional rational vector spaces, whose endomorphism
  algebra has dimension `36` and whose braiding with itself is an involution.
* The tensor product on the pairs and on the families; the functor `(X, Y) ↦ (X, Y)` is
  monoidal, and braided for the product braiding in the sense of `TensorCat.IsProdBraided`.
* The graded lines over `ℚ` with braiding `2 ^ (a * b)`: the braiding of the pair of lines of
  degree one with itself is `4`, and its square is `16`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u₁ u₂

section Box

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The functor from the product category to `K ⊠ L` that sends a pair `(X, Y)` to the
one-member family of `(X, Y)` and a pair of morphisms `(f, g)` to the one-by-one matrix of
the tensor `f ⊗ g`. -/
abbrev box : K × L ⥤ DeligneProduct k K L where
  obj Z := ⟨PUnit, fun _ => Z⟩
  map {Z Z'} f := fun _ _ => LinearProduct.homMk (p := Z) (q := Z') f.1 f.2
  map_id Z := (Mat_.embedding (LinearProduct k K L)).map_id Z
  map_comp {Z₁ Z₂ Z₃} f g :=
    (Mat_.embedding (LinearProduct k K L)).map_comp
      (LinearProduct.homMk (p := Z₁) (q := Z₂) f.1 f.2)
      (LinearProduct.homMk (p := Z₂) (q := Z₃) g.1 g.2)

end Box

section Braided

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- The braiding of two families has the braiding of the members `i` and `j` as its entry
from the member `(i, j)` to the member `(j, i)`. -/
theorem deligneProduct_braiding_apply (M N : DeligneProduct k K L) (i : M.ι) (j : N.ι) :
    (β_ M N).hom (i, j) (j, i) = (β_ (M.X i) (N.X j)).hom := by
  rw [Mat_.braiding_def, Mat_.braiding_hom_def]
  exact Mat_.mono_apply_self (M := Mat_.tensorObj M N) (N := Mat_.tensorObj N M) _ _ (i, j)

/-- The other entries of the braiding of two families vanish. -/
theorem deligneProduct_braiding_apply_of_ne (M N : DeligneProduct k K L) (i : M.ι) (j : N.ι)
    (j' : N.ι) (i' : M.ι) (h : (j, i) ≠ (j', i')) : (β_ M N).hom (i, j) (j', i') = 0 := by
  rw [Mat_.braiding_def, Mat_.braiding_hom_def]
  exact Mat_.mono_apply_of_ne (M := Mat_.tensorObj M N) (N := Mat_.tensorObj N M) _ _ h

/-- On two pairs the braiding is `c_{(X, Y), (X', Y')} = c_{X, X'} ⊗ c_{Y, Y'}`. -/
theorem braiding_box (X X' : K) (Y Y' : L) :
    (β_ ((box k K L).obj (X, Y)) ((box k K L).obj (X', Y'))).hom (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) =
      LinearProduct.homMk (p := ((X, Y) : LinearProduct k K L) ⊗ (X', Y'))
        (q := ((X', Y') : LinearProduct k K L) ⊗ (X, Y)) (β_ X X').hom (β_ Y Y').hom :=
  deligneProduct_braiding_apply ((box k K L).obj (X, Y)) ((box k K L).obj (X', Y')) PUnit.unit
    PUnit.unit

/-- On two pairs the double braiding is the tensor of the double braidings of the two
factors. -/
theorem braiding_comp_braiding_box (X X' : K) (Y Y' : L) :
    ((β_ ((box k K L).obj (X, Y)) ((box k K L).obj (X', Y'))).hom ≫
        (β_ ((box k K L).obj (X', Y')) ((box k K L).obj (X, Y))).hom) (PUnit.unit, PUnit.unit)
        (PUnit.unit, PUnit.unit) =
      LinearProduct.homMk (p := ((X, Y) : LinearProduct k K L) ⊗ (X', Y'))
        (q := ((X, Y) : LinearProduct k K L) ⊗ (X', Y')) ((β_ X X').hom ≫ (β_ X' X).hom)
        ((β_ Y Y').hom ≫ (β_ Y' Y).hom) := by
  rw [Mat_.braiding_def, Mat_.braiding_def, Mat_.braiding_hom_def, Mat_.braiding_hom_def,
    Mat_.mono_comp_mono]
  exact Mat_.mono_apply_self
    (M := Mat_.tensorObj ((box k K L).obj (X, Y)) ((box k K L).obj (X', Y')))
    (N := Mat_.tensorObj ((box k K L).obj (X, Y)) ((box k K L).obj (X', Y'))) _ _
    (PUnit.unit, PUnit.unit)

end Braided

section Symmetric

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [SymmetricCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [SymmetricCategory L]

/-- When the braidings of `K` and `L` are symmetries, so is the braiding of `K ⊠ L`. -/
theorem braiding_comp_braiding_of_symmetric (M N : DeligneProduct k K L) :
    (β_ M N).hom ≫ (β_ N M).hom = 𝟙 (M ⊗ N) := by
  rw [Mat_.braiding_def, Mat_.braiding_def, Mat_.braiding_hom_def, Mat_.braiding_hom_def,
    Mat_.mono_comp_mono, Mat_.id_eq_mono]
  refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
  erw [Category.comp_id]
  exact congrArg₂ LinearProduct.homMk (SymmetricCategory.symmetry _ _)
    (SymmetricCategory.symmetry _ _)

end Symmetric

section Linear

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Composition in the linear product is factorwise on the tensors `f ⊗ g`, and the identity
of `(X, Y)` is `𝟙 X ⊗ 𝟙 Y`. -/
theorem linearProduct_comp_homMk {p q r : LinearProduct k K L} (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2)
    (f' : q.1 ⟶ r.1) (g' : q.2 ⟶ r.2) :
    LinearProduct.homMk f g ≫ LinearProduct.homMk f' g' =
        LinearProduct.homMk (f ≫ f') (g ≫ g') ∧
      𝟙 p = LinearProduct.homMk (𝟙 p.1) (𝟙 p.2) :=
  ⟨rfl, rfl⟩

/-- The tensor `f ⊗ g` is bilinear: a scalar passes from one factor to the other, and the
tensor is additive in each factor. -/
theorem linearProduct_homMk_bilinear {p q : LinearProduct k K L} (a : k) (f f' : p.1 ⟶ q.1)
    (g g' : p.2 ⟶ q.2) :
    LinearProduct.homMk (a • f) g = LinearProduct.homMk f (a • g) ∧
      LinearProduct.homMk (f + f') g = LinearProduct.homMk f g + LinearProduct.homMk f' g ∧
      LinearProduct.homMk f (g + g') = LinearProduct.homMk f g + LinearProduct.homMk f g' :=
  ⟨(LinearProduct.homMk_smul_left a f g).trans (LinearProduct.homMk_smul_right a f g).symm,
    LinearProduct.homMk_add_left f f' g, LinearProduct.homMk_add_right f g g'⟩

/-- The space of morphisms from `(X, Y)` to `(X', Y')` has the dimension of `Hom(X, X')`
times the dimension of `Hom(Y, Y')`. -/
theorem linearProduct_finrank_hom (p q : LinearProduct k K L) :
    Module.finrank k (p ⟶ q) = Module.finrank k (p.1 ⟶ q.1) * Module.finrank k (p.2 ⟶ q.2) :=
  Module.finrank_tensorProduct

/-- Over a field a tensor `f ⊗ g` vanishes exactly when `f` or `g` does. -/
theorem linearProduct_homMk_eq_zero_iff {p q : LinearProduct k K L} (f : p.1 ⟶ q.1)
    (g : p.2 ⟶ q.2) : LinearProduct.homMk f g = 0 ↔ f = 0 ∨ g = 0 :=
  tmul_eq_zero_iff f g

/-- Every morphism of the linear product is a finite sum of tensors `f ⊗ g`. -/
theorem linearProduct_exists_sum_homMk {p q : LinearProduct k K L} (s : p ⟶ q) :
    ∃ S : Finset ((p.1 ⟶ q.1) × (p.2 ⟶ q.2)), s = ∑ i ∈ S, LinearProduct.homMk i.1 i.2 :=
  TensorProduct.exists_finset s

attribute [local instance] matCompletionLinear

variable (k K L) in
/-- The constructed product has the universal property of `TensorCat.IsDeligneProduct`: the
functor `box` induces isomorphisms on the tensor products of morphism spaces, the target has
finite direct sums, and every object of the target is a finite direct sum of pairs. -/
theorem isDeligneProduct_box : IsDeligneProduct k (box k K L) where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' :=
    ⟨embeddingHomLinearEquiv k (LinearProduct k K L) (X, Y) (X', Y'), fun _ _ => rfl⟩
  exists_biproduct M := by
    obtain ⟨n, a, b, hb, hM⟩ := exists_bicone_embedding M
    exact ⟨n, fun i => (a i).1, fun i => (a i).2, b, hb, hM⟩

variable (k K L) in
/-- The completion has a zero object, the empty family, whatever `K` and `L` are. -/
theorem hasZeroObject_deligneProduct : HasZeroObject (DeligneProduct k K L) :=
  hasZeroObject_of_hasFiniteBiproducts (DeligneProduct k K L)

end Linear

section Lines

open GradedLines

/-- The linear product of the graded lines over `ℚ` with themselves has no zero object: the
identity of a pair of lines is the tensor of two non-zero morphisms.  So the linear product
is not closed under finite direct sums, and the completion is needed. -/
theorem not_hasZeroObject_linearProduct_lines :
    ¬ HasZeroObject (LinearProduct ℚ (Lines (intBichar ratTwo)) (Lines (intBichar ratTwo))) := by
  intro h
  obtain ⟨Z, hZ⟩ := h.zero
  have h0 : 𝟙 Z = 0 := (IsZero.iff_id_eq_zero Z).1 hZ
  rw [LinearProduct.id_eq, linearProduct_homMk_eq_zero_iff] at h0
  have h1 : ∀ X : Lines (intBichar ratTwo), 𝟙 X ≠ 0 := fun X h =>
    one_ne_zero (α := ℚ) ((Lines.scalar_id X).symm.trans (congrArg Lines.scalar h))
  exact h0.elim (h1 _) (h1 _)

end Lines

section Vec

/-- The pair `(ℚ², ℚ³)` of finite-dimensional rational vector spaces. -/
noncomputable def pairTwoThree : LinearProduct ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ))

/-- The endomorphism algebra of `ℚ² ⊠ ℚ³` in the linear product has dimension
`36 = 2² · 3²`, the dimension of `End(ℚ²) ⊗ End(ℚ³)`; in the product category it would be
`13 = 2² + 3²`. -/
theorem finrank_end_pairTwoThree : Module.finrank ℚ (pairTwoThree ⟶ pairTwoThree) = 36 := by
  rw [linearProduct_finrank_hom, (fgHomLinearEquiv ℚ _ _).finrank_eq,
    (fgHomLinearEquiv ℚ _ _).finrank_eq, Module.finrank_linearMap, Module.finrank_linearMap]
  change Module.finrank ℚ (Fin 2 → ℚ) * Module.finrank ℚ (Fin 2 → ℚ) *
    (Module.finrank ℚ (Fin 3 → ℚ) * Module.finrank ℚ (Fin 3 → ℚ)) = 36
  simp

attribute [local instance] matCompletionLinear

/-- The object `ℚ² ⊠ ℚ³` of the completion of `Vec_ℚ ⊗ Vec_ℚ`: its endomorphism algebra has
dimension `36` as well, and its braiding with itself, the tensor of the two flips, is an
involution. -/
theorem box_pairTwoThree :
    Module.finrank ℚ
        ((box ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
            (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)) ⟶
          (box ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
            (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ))) = 36 ∧
      (β_ ((box ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
            (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)))
          ((box ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
            (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)))).hom ≫
        (β_ ((box ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
            (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)))
          ((box ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj
            (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ (Fin 3 → ℚ)))).hom = 𝟙 _ :=
  ⟨(embeddingHomLinearEquiv ℚ (LinearProduct ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ))
      pairTwoThree pairTwoThree).finrank_eq.symm.trans finrank_end_pairTwoThree,
    braiding_comp_braiding_of_symmetric _ _⟩

end Vec

section Monoidal

variable {k : Type w} [Field k]
  {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product of the linear product is factorwise on the objects, and its unit is
the pair of the units. -/
theorem linearProduct_tensorObj (p q : LinearProduct k K L) :
    p ⊗ q = (p.1 ⊗ q.1, p.2 ⊗ q.2) ∧ 𝟙_ (LinearProduct k K L) = (𝟙_ K, 𝟙_ L) :=
  ⟨rfl, rfl⟩

/-- The tensor product of the linear product is factorwise on the tensors:
`(f ⊗ g) ⊗ (f' ⊗ g') = (f ⊗ f') ⊗ (g ⊗ g')`. -/
theorem linearProduct_tensorHom_homMk {p q p' q' : LinearProduct k K L} (f : p.1 ⟶ q.1)
    (g : p.2 ⟶ q.2) (f' : p'.1 ⟶ q'.1) (g' : p'.2 ⟶ q'.2) :
    LinearProduct.homMk f g ⊗ₘ LinearProduct.homMk f' g' =
      LinearProduct.homMk (p := p ⊗ p') (q := q ⊗ q') (f ⊗ₘ f') (g ⊗ₘ g') :=
  rfl

/-- The associator and the unitors of the linear product are the tensors of those of the two
factors. -/
theorem linearProduct_associator (p q r : LinearProduct k K L) :
    (α_ p q r).hom =
        LinearProduct.homMk (p := (p ⊗ q) ⊗ r) (q := p ⊗ (q ⊗ r)) (α_ p.1 q.1 r.1).hom
          (α_ p.2 q.2 r.2).hom ∧
      (λ_ p).hom = LinearProduct.homMk (p := 𝟙_ _ ⊗ p) (λ_ p.1).hom (λ_ p.2).hom ∧
      (ρ_ p).hom = LinearProduct.homMk (p := p ⊗ 𝟙_ _) (ρ_ p.1).hom (ρ_ p.2).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The tensor product of two families is the family of the tensor products of their members,
indexed by the pairs of indices, and the unit is the pair of the units. -/
theorem deligneProduct_tensorObj (M N : DeligneProduct k K L) (i : M.ι) (j : N.ι) :
    (M ⊗ N).X (i, j) = M.X i ⊗ N.X j ∧
      𝟙_ (DeligneProduct k K L) = (box k K L).obj (𝟙_ K, 𝟙_ L) :=
  ⟨rfl, rfl⟩

/-- The tensor product of two matrices is taken entry by entry. -/
theorem deligneProduct_tensorHom_apply {M M' N N' : DeligneProduct k K L} (F : M ⟶ M')
    (G : N ⟶ N') (i : M.ι) (j : N.ι) (i' : M'.ι) (j' : N'.ι) :
    (F ⊗ₘ G) (i, j) (i', j') = F i i' ⊗ₘ G j j' :=
  rfl

/-- The associator of three families has the associators of their members as entries. -/
theorem deligneProduct_associator_apply (M N P : DeligneProduct k K L) (i : M.ι) (j : N.ι)
    (l : P.ι) : (α_ M N P).hom ((i, j), l) (i, (j, l)) = (α_ (M.X i) (N.X j) (P.X l)).hom := by
  rw [Mat_.associator_hom_def]
  exact Mat_.mono_apply_self (M := Mat_.tensorObj (Mat_.tensorObj M N) P)
    (N := Mat_.tensorObj M (Mat_.tensorObj N P)) _ _ ((i, j), l)

omit [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear k L] in
/-- The image under `box` of a pair of morphisms is the matrix with the single entry `f ⊗ g`,
along the identity of the index. -/
theorem box_map_eq_mono {Z Z' : K × L} (f : Z ⟶ Z') :
    (box k K L).map f = Mat_.mono (M := (box k K L).obj Z) (N := (box k K L).obj Z') id
      fun _ => LinearProduct.homMk (p := Z) (q := Z') f.1 f.2 := by
  ext ⟨⟩ ⟨⟩
  exact (Mat_.mono_apply_self (M := (box k K L).obj Z) (N := (box k K L).obj Z') id
    (fun _ => LinearProduct.homMk (p := Z) (q := Z') f.1 f.2) PUnit.unit).symm

variable (k K L)

/-- The tensor product of the one-member families of two pairs is the one-member
family of their factorwise tensor product: the isomorphism whose only entry is the
identity. -/
noncomputable def boxTensorIso (Z Z' : K × L) :
    (box k K L).obj Z ⊗ (box k K L).obj Z' ≅ (box k K L).obj (Z ⊗ Z') :=
  Mat_.monoIso (M := (box k K L).obj Z ⊗ (box k K L).obj Z') (N := (box k K L).obj (Z ⊗ Z'))
    (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit))
    (fun _ => 𝟙 (LinearProduct.tensorObj (k := k) Z Z'))
    (fun _ => 𝟙 (LinearProduct.tensorObj (k := k) Z Z'))
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)

/-- The functor `box` is monoidal for the factorwise tensor product of `K × L`, with
the isomorphisms `boxTensorIso` and the identity of the unit. -/
noncomputable def boxCoreMonoidal : (box k K L).CoreMonoidal where
  εIso := Iso.refl _
  μIso := boxTensorIso k K L
  μIso_hom_natural_left {Z₁ Z₂} f Z' := by
    rw [box_map_eq_mono, box_map_eq_mono, Mat_.whiskerRight_def, Mat_.id_eq_mono,
      Mat_.tensorHom_mono]
    change Mat_.mono _ _ ≫ Mat_.mono _ _ = Mat_.mono _ _ ≫ Mat_.mono _ _
    rw [Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    refine ((Category.comp_id _).trans (Category.comp_id _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg₂ (LinearProduct.homMk (p := LinearProduct.tensorObj (k := k) Z₁ Z')
      (q := LinearProduct.tensorObj (k := k) Z₂ Z'))
      (MonoidalCategory.tensorHom_id f.1 Z'.1) (MonoidalCategory.tensorHom_id f.2 Z'.2)
  μIso_hom_natural_right {Z₁ Z₂} Z' f := by
    rw [box_map_eq_mono, box_map_eq_mono, Mat_.whiskerLeft_def, Mat_.id_eq_mono,
      Mat_.tensorHom_mono]
    change Mat_.mono _ _ ≫ Mat_.mono _ _ = Mat_.mono _ _ ≫ Mat_.mono _ _
    rw [Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    refine ((Category.comp_id _).trans (Category.comp_id _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg₂ (LinearProduct.homMk (p := LinearProduct.tensorObj (k := k) Z' Z₁)
      (q := LinearProduct.tensorObj (k := k) Z' Z₂))
      (MonoidalCategory.id_tensorHom Z'.1 f.1) (MonoidalCategory.id_tensorHom Z'.2 f.2)
  associativity Z₁ Z₂ Z₃ := by
    rw [box_map_eq_mono, Mat_.whiskerRight_def, Mat_.whiskerLeft_def, Mat_.id_eq_mono,
      Mat_.id_eq_mono, Mat_.associator_hom_def]
    change Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _ ≫ Mat_.mono _ _ =
      Mat_.mono _ _ ≫ Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _
    rw [Mat_.tensorHom_mono, Mat_.tensorHom_mono, Mat_.mono_comp_mono, Mat_.mono_comp_mono,
      Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    erw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl
  left_unitality Z := by
    rw [box_map_eq_mono, Mat_.whiskerRight_def, Mat_.leftUnitor_hom_def, Iso.refl_hom,
      Mat_.id_eq_mono, Mat_.id_eq_mono]
    change Mat_.mono _ _ = Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _ ≫
      Mat_.mono _ _
    rw [Mat_.tensorHom_mono, Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    erw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  right_unitality Z := by
    rw [box_map_eq_mono, Mat_.whiskerLeft_def, Mat_.rightUnitor_hom_def, Iso.refl_hom,
      Mat_.id_eq_mono, Mat_.id_eq_mono]
    change Mat_.mono _ _ = Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _ ≫
      Mat_.mono _ _
    rw [Mat_.tensorHom_mono, Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    erw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl

/-- The monoidal structure of the functor `box`. -/
noncomputable abbrev boxMonoidal : (box k K L).Monoidal :=
  (boxCoreMonoidal k K L).toMonoidal

end Monoidal

section BraidedFunctor

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

attribute [local instance] matCompletionLinear boxMonoidal

/-- The functor `box` exhibits the constructed category as the Deligne product of `K` and `L`
in the sense of `TensorCat.IsDeligneProduct`, and with its monoidal structure `boxMonoidal`
it is braided for the product braiding of `K × L` in the sense of
`TensorCat.IsProdBraided`: the image of the pair `(c_{X, X'}, c_{Y, Y'})` is the braiding of
the images of `(X, Y)` and `(X', Y')`. -/
theorem isDeligneProduct_isProdBraided_box :
    IsDeligneProduct k (box k K L) ∧ IsProdBraided (box k K L) := by
  refine ⟨isDeligneProduct_box k K L, fun X X' Y Y' => ?_⟩
  change (boxTensorIso k K L (X, Y) (X', Y')).hom ≫ _ =
    _ ≫ (boxTensorIso k K L (X', Y') (X, Y)).hom
  rw [box_map_eq_mono, Mat_.braiding_def, Mat_.braiding_hom_def]
  change Mat_.mono _ _ ≫ Mat_.mono _ _ = Mat_.mono _ _ ≫ Mat_.mono _ _
  rw [Mat_.mono_comp_mono, Mat_.mono_comp_mono]
  refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
  erw [Category.id_comp, Category.comp_id]

end BraidedFunctor

section BraidedLines

open GradedLines

/-- The scalar of a morphism of the linear product of the graded lines over `ℚ` with
themselves: the linear functional with the value `scalar f * scalar g` on the tensor
`f ⊗ g`. -/
noncomputable def pairScalar
    (p q : LinearProduct ℚ (Lines (intBichar ratTwo)) (Lines (intBichar ratTwo))) :
    (p ⟶ q) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (homSubmodule ℚ p.1.deg q.1.deg).subtype
    (homSubmodule ℚ p.2.deg q.2.deg).subtype)

/-- The pair of the lines of degree one, as an object of the completion. -/
noncomputable def linePair :
    DeligneProduct ℚ (Lines (intBichar ratTwo)) (Lines (intBichar ratTwo)) :=
  (box ℚ (Lines (intBichar ratTwo)) (Lines (intBichar ratTwo))).obj
    (Lines.of (intBichar ratTwo) 1, Lines.of (intBichar ratTwo) 1)

/-- The scalar of a tensor `f ⊗ g` of morphisms of graded lines is the product of the scalars
of `f` and of `g`. -/
theorem pairScalar_homMk
    {p q : LinearProduct ℚ (Lines (intBichar ratTwo)) (Lines (intBichar ratTwo))}
    (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) :
    pairScalar p q (LinearProduct.homMk f g) = Lines.scalar f * Lines.scalar g :=
  rfl

/-- For the graded lines over `ℚ` with braiding `2 ^ (a * b)`, the braiding of the pair of
lines of degree one with itself is `2 · 2 = 4`: both factors contribute the braiding `2`,
neither its inverse. -/
theorem pairScalar_braiding_linePair :
    pairScalar _ _ ((β_ linePair linePair).hom (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit)) = 4 := by
  refine (congrArg (pairScalar _ _) (braiding_box (k := ℚ) (Lines.of (intBichar ratTwo) 1)
    (Lines.of (intBichar ratTwo) 1) (Lines.of (intBichar ratTwo) 1)
    (Lines.of (intBichar ratTwo) 1))).trans ?_
  change ((ratTwo ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) * ((ratTwo ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) = 4
  rw [mul_one, zpow_one, ratTwo_val]
  norm_num

/-- The square of that entry is `16`, not `1`: the braiding of the completion is not a
symmetry. -/
theorem pairScalar_braiding_comp_braiding_linePair :
    pairScalar _ _ ((β_ linePair linePair).hom (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) ≫
      (β_ linePair linePair).hom (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) = 16 := by
  have h := braiding_box (k := ℚ) (Lines.of (intBichar ratTwo) 1)
    (Lines.of (intBichar ratTwo) 1) (Lines.of (intBichar ratTwo) 1)
    (Lines.of (intBichar ratTwo) 1)
  refine (congrArg (pairScalar _ _) (congrArg₂ (· ≫ ·) h h)).trans ?_
  change ((ratTwo ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) * ((ratTwo ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) *
    (((ratTwo ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ) * ((ratTwo ^ ((1 : ℤ) * 1) : ℚˣ) : ℚ)) = 16
  rw [mul_one, zpow_one, ratTwo_val]
  norm_num

end BraidedLines

end TensorCat
