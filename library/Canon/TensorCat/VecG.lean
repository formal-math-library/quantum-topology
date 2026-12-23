/-
Graded vector spaces with associator twisted by a 3-cocycle, in the matrix model.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The category `Vec_G^ω` of graded vector spaces with twisted associator

For a group `G`, a commutative ring `k` and a 3-cocycle `ω` on `G` with values in the units
of `k`, `TensorCat.VecG k ω` is the `k`-linear monoidal category of finite-dimensional
`G`-graded vector spaces whose associator is twisted by `ω`, in the matrix model: an object
is a finite direct sum of the one-dimensional objects `δ_g`, given by a finite index type of
basis vectors with a degree in `G` for each; a morphism is a matrix whose entries vanish
unless row and column have the same degree.

The objects are finite `G`-graded sets (`TensorCat.FinGradedSet G`), the bases. The model is
built on the type `VecG.Obj k ω` of objects and then packed with its category, linear and
monoidal structures into `VecG.bundle`; `VecG k ω` is the underlying type of that bundle, so
the two types are the same and every lemma stated for `VecG.Obj k ω` applies to `VecG k ω`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- A finite `G`-graded set: a finite type with decidable equality together with a map to
`G`, the degree of each element.

See more: standard textbooks -/
structure FinGradedSet (G : Type v) : Type (max 1 v) where
  /-- The underlying type. -/
  ι : Type
  /-- The underlying type is finite. -/
  [fintype : Fintype ι]
  /-- Equality in the underlying type is decidable. -/
  [decEq : DecidableEq ι]
  /-- The degree of an element. -/
  deg : ι → G

namespace FinGradedSet

variable {G : Type v}

instance instFintypeι (S : FinGradedSet G) : Fintype S.ι := S.fintype

instance instDecidableEqι (S : FinGradedSet G) : DecidableEq S.ι := S.decEq

end FinGradedSet

namespace VecG

/-! ### Degree-preserving matrices -/

section Matrices

variable {k : Type u} {G : Type v} {ι κ μ ι' κ' : Type}

/-- A matrix preserves degrees: its entry at `(i, j)` vanishes unless `i` and `j` have the
same degree. -/
def PreservesDeg [Zero k] (d : ι → G) (d' : κ → G) (M : Matrix ι κ k) : Prop :=
  ∀ i j, d i ≠ d' j → M i j = 0

variable [CommRing k]

theorem preservesDeg_zero (d : ι → G) (d' : κ → G) :
    PreservesDeg d d' (0 : Matrix ι κ k) :=
  fun _ _ _ => rfl

theorem preservesDeg_add {d : ι → G} {d' : κ → G} {M N : Matrix ι κ k}
    (hM : PreservesDeg d d' M) (hN : PreservesDeg d d' N) : PreservesDeg d d' (M + N) := by
  intro i j h
  simp [hM i j h, hN i j h]

theorem preservesDeg_smul {d : ι → G} {d' : κ → G} (c : k) {M : Matrix ι κ k}
    (hM : PreservesDeg d d' M) : PreservesDeg d d' (c • M) := by
  intro i j h
  simp [hM i j h]

theorem preservesDeg_one [DecidableEq ι] (d : ι → G) :
    PreservesDeg d d (1 : Matrix ι ι k) := by
  intro i j h
  exact Matrix.one_apply_ne (fun hij => h (hij ▸ rfl))

theorem preservesDeg_mul [Fintype κ] {d : ι → G} {d' : κ → G} {d'' : μ → G}
    {M : Matrix ι κ k} {N : Matrix κ μ k} (hM : PreservesDeg d d' M)
    (hN : PreservesDeg d' d'' N) : PreservesDeg d d'' (M * N) := by
  intro i l h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hij : d i = d' j
  · rw [hN j l (fun hjl => h (hij.trans hjl)), mul_zero]
  · rw [hM i j hij, zero_mul]

theorem preservesDeg_kronecker [Mul G] {d₁ : ι → G} {d₁' : κ → G} {d₂ : ι' → G}
    {d₂' : κ' → G} {M : Matrix ι κ k} {N : Matrix ι' κ' k} (hM : PreservesDeg d₁ d₁' M)
    (hN : PreservesDeg d₂ d₂' N) :
    PreservesDeg (fun p : ι × ι' => d₁ p.1 * d₂ p.2) (fun q : κ × κ' => d₁' q.1 * d₂' q.2)
      (Matrix.kroneckerMap (fun a b => a * b) M N) := by
  intro p q h
  change M p.1 q.1 * N p.2 q.2 = 0
  by_cases h1 : d₁ p.1 = d₁' q.1
  · have h2 : d₂ p.2 ≠ d₂' q.2 := fun h2 => h (by
      change d₁ p.1 * d₂ p.2 = d₁' q.1 * d₂' q.2
      rw [h1, h2])
    rw [hN _ _ h2, mul_zero]
  · rw [hM _ _ h1, zero_mul]

theorem preservesDeg_monomial [DecidableEq κ] {d : ι → G} {d' : κ → G} (e : ι ≃ κ)
    (he : ∀ i, d' (e i) = d i) (s : ι → k) :
    PreservesDeg d d' (Matrix.of fun i j => if e i = j then s i else 0) := by
  intro i j h
  simp only [Matrix.of_apply]
  rw [if_neg]
  rintro rfl
  exact h (he i).symm

/-- The matrices that preserve degrees, as a submodule of all matrices. -/
def homSubmodule (k : Type u) [CommRing k] (d : ι → G) (d' : κ → G) :
    Submodule k (Matrix ι κ k) where
  carrier := {M | PreservesDeg d d' M}
  add_mem' := preservesDeg_add
  zero_mem' := preservesDeg_zero d d'
  smul_mem' := preservesDeg_smul

end Matrices

/-! ### Objects -/

/-- A one-point type that records the ground ring and the cocycle in the type of objects. -/
def Tag (k : Type u) [CommRing k] {G : Type v} [Group G]
    (_ω : groupCohomology.mulCocycles₃ G kˣ) : Type :=
  PUnit

/-- The point of `Tag k ω`. -/
def Tag.mk (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : Tag k ω :=
  PUnit.unit

/-- The objects of the matrix model of `Vec_G^ω`: finite `G`-graded sets, each the basis of
a finite direct sum of the one-dimensional objects `δ_g`. The second component has one point
and only records the ground ring and the cocycle, which fix the morphisms and the
associator. -/
abbrev Obj (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : Type (max 1 v) :=
  FinGradedSet G × Tag k ω

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

namespace Obj

/-- The index type of the basis of an object. -/
abbrev ι (X : Obj k ω) : Type := X.1.ι

/-- The degree of a basis vector. -/
abbrev deg (X : Obj k ω) : X.ι → G := X.1.deg

/-- The object with a given index type and degree map. -/
abbrev of (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (deg : ι → G) : Obj k ω :=
  (⟨ι, deg⟩, Tag.mk k ω)

/-- A bijection of index types preserves degrees. -/
def DegPreserving (X Y : Obj k ω) (e : X.ι ≃ Y.ι) : Prop := ∀ i, Y.deg (e i) = X.deg i

theorem DegPreserving.refl (X : Obj k ω) : DegPreserving X X (Equiv.refl X.ι) :=
  fun _ => rfl

theorem DegPreserving.symm {X Y : Obj k ω} {e : X.ι ≃ Y.ι} (he : DegPreserving X Y e) :
    DegPreserving Y X e.symm := fun j => by
  rw [← he (e.symm j), Equiv.apply_symm_apply]

theorem DegPreserving.trans {X Y Z : Obj k ω} {e : X.ι ≃ Y.ι} {e' : Y.ι ≃ Z.ι}
    (he : DegPreserving X Y e) (he' : DegPreserving Y Z e') :
    DegPreserving X Z (e.trans e') :=
  fun i => (he' (e i)).trans (he i)

end Obj

/-! ### The category -/

/-- The identity morphism: the identity matrix. -/
def idHom (X : Obj k ω) : homSubmodule k X.deg X.deg :=
  ⟨1, preservesDeg_one X.deg⟩

/-- Composition of morphisms: the matrix product, in diagram order. -/
def compHom {X Y Z : Obj k ω} (f : homSubmodule k X.deg Y.deg)
    (g : homSubmodule k Y.deg Z.deg) : homSubmodule k X.deg Z.deg :=
  ⟨f.1 * g.1, preservesDeg_mul f.2 g.2⟩

theorem idHom_compHom {X Y : Obj k ω} (f : homSubmodule k X.deg Y.deg) :
    compHom (idHom X) f = f :=
  Subtype.ext (Matrix.one_mul _)

theorem compHom_idHom {X Y : Obj k ω} (f : homSubmodule k X.deg Y.deg) :
    compHom f (idHom Y) = f :=
  Subtype.ext (Matrix.mul_one _)

theorem compHom_assoc {W X Y Z : Obj k ω} (f : homSubmodule k W.deg X.deg)
    (g : homSubmodule k X.deg Y.deg) (h : homSubmodule k Y.deg Z.deg) :
    compHom (compHom f g) h = compHom f (compHom g h) :=
  Subtype.ext (Matrix.mul_assoc _ _ _)

instance Obj.instCategory : Category.{u} (Obj k ω) where
  Hom X Y := homSubmodule k X.deg Y.deg
  id := idHom
  comp := compHom
  id_comp := idHom_compHom
  comp_id := compHom_idHom
  assoc := compHom_assoc

/-- The matrix of a morphism. -/
def mat {X Y : Obj k ω} (f : X ⟶ Y) : Matrix X.ι Y.ι k := f.1

/-- The morphism with a given degree-preserving matrix. -/
def ofMat {X Y : Obj k ω} (M : Matrix X.ι Y.ι k) (hM : PreservesDeg X.deg Y.deg M) :
    X ⟶ Y := ⟨M, hM⟩

section

variable {X Y Z : Obj k ω}

theorem mat_ofMat (M : Matrix X.ι Y.ι k) (hM : PreservesDeg X.deg Y.deg M) :
    mat (ofMat M hM : X ⟶ Y) = M := rfl

theorem preservesDeg_mat (f : X ⟶ Y) : PreservesDeg X.deg Y.deg (mat f) := f.2

theorem mat_eq_zero (f : X ⟶ Y) {i : X.ι} {j : Y.ι} (h : X.deg i ≠ Y.deg j) :
    mat f i j = 0 := f.2 i j h

theorem hom_ext {f g : X ⟶ Y} (h : ∀ i j, mat f i j = mat g i j) : f = g :=
  Subtype.ext (Matrix.ext h)

theorem mat_injective : Function.Injective (mat : (X ⟶ Y) → Matrix X.ι Y.ι k) :=
  Subtype.val_injective

theorem mat_id (X : Obj k ω) : mat (𝟙 X) = 1 := rfl

theorem mat_comp (f : X ⟶ Y) (g : Y ⟶ Z) : mat (f ≫ g) = mat f * mat g := rfl

theorem mat_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι) (l : Z.ι) :
    mat (f ≫ g) i l = ∑ j, mat f i j * mat g j l := by
  rw [mat_comp, Matrix.mul_apply]

end

instance Obj.instAddCommGroupHom (X Y : Obj k ω) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (homSubmodule k X.deg Y.deg))

instance Obj.instModuleHom (X Y : Obj k ω) : Module k (X ⟶ Y) :=
  inferInstanceAs (Module k (homSubmodule k X.deg Y.deg))

section

variable {X Y Z : Obj k ω}

theorem mat_zero : mat (0 : X ⟶ Y) = 0 := rfl

theorem mat_add (f g : X ⟶ Y) : mat (f + g) = mat f + mat g := rfl

theorem mat_neg (f : X ⟶ Y) : mat (-f) = -mat f := rfl

theorem mat_sub (f g : X ⟶ Y) : mat (f - g) = mat f - mat g := rfl

theorem mat_smul (a : k) (f : X ⟶ Y) : mat (a • f) = a • mat f := rfl

theorem add_comp' (f f' : X ⟶ Y) (g : Y ⟶ Z) : (f + f') ≫ g = f ≫ g + f' ≫ g := by
  apply mat_injective
  simp [mat_comp, mat_add, Matrix.add_mul]

theorem comp_add' (f : X ⟶ Y) (g g' : Y ⟶ Z) : f ≫ (g + g') = f ≫ g + f ≫ g' := by
  apply mat_injective
  simp [mat_comp, mat_add, Matrix.mul_add]

theorem smul_comp' (r : k) (f : X ⟶ Y) (g : Y ⟶ Z) : (r • f) ≫ g = r • f ≫ g := by
  apply mat_injective
  simp [mat_comp, mat_smul]

theorem comp_smul' (f : X ⟶ Y) (r : k) (g : Y ⟶ Z) : f ≫ (r • g) = r • f ≫ g := by
  apply mat_injective
  simp [mat_comp, mat_smul]

end

instance Obj.instPreadditive : Preadditive (Obj k ω) where
  homGroup := Obj.instAddCommGroupHom
  add_comp _ _ _ := add_comp'
  comp_add _ _ _ := comp_add'

instance Obj.instLinear : Linear k (Obj k ω) where
  homModule := Obj.instModuleHom
  smul_comp _ _ _ := smul_comp'
  comp_smul _ _ _ := comp_smul'

/-! ### Monomial morphisms -/

section Monomial

variable {X Y Z : Obj k ω}

/-- The monomial morphism of a degree-preserving bijection `e` of index types and a family
of scalars `s`: it sends the basis vector `i` to `s i` times the basis vector `e i`. -/
def mono (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k) : X ⟶ Y :=
  ofMat (Matrix.of fun i j => if e i = j then s i else 0) (preservesDeg_monomial e he s)

theorem mat_mono_apply (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k)
    (i : X.ι) (j : Y.ι) : mat (mono e he s) i j = if e i = j then s i else 0 := rfl

theorem mat_mono_comp (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k)
    (f : Y ⟶ Z) (i : X.ι) (l : Z.ι) : mat (mono e he s ≫ f) i l = s i * mat f (e i) l := by
  rw [mat_comp_apply]
  simp [mat_mono_apply]

theorem mat_comp_mono (f : X ⟶ Y) (e : Y.ι ≃ Z.ι) (he : Obj.DegPreserving Y Z e)
    (s : Y.ι → k) (i : X.ι) (l : Z.ι) :
    mat (f ≫ mono e he s) i l = mat f i (e.symm l) * s (e.symm l) := by
  rw [mat_comp_apply, Finset.sum_eq_single (e.symm l)]
  · simp [mat_mono_apply]
  · intro j _ hj
    have : e j ≠ l := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [mat_mono_apply, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mono_congr {e e' : X.ι ≃ Y.ι} {he : Obj.DegPreserving X Y e}
    {he' : Obj.DegPreserving X Y e'} {s s' : X.ι → k} (h : ∀ i, e i = e' i)
    (hs : ∀ i, s i = s' i) : mono e he s = mono e' he' s' := by
  apply hom_ext
  intro i j
  simp [mat_mono_apply, h i, hs i]

theorem mono_comp_mono (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k)
    (e' : Y.ι ≃ Z.ι) (he' : Obj.DegPreserving Y Z e') (s' : Y.ι → k) :
    mono e he s ≫ mono e' he' s' =
      mono (e.trans e') (he.trans he') (fun i => s i * s' (e i)) := by
  apply hom_ext
  intro i l
  rw [mat_mono_comp, mat_mono_apply, mat_mono_apply]
  simp only [Equiv.trans_apply, mul_ite, mul_zero]
  rfl

theorem id_eq_mono (X : Obj k ω) :
    𝟙 X = mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) (fun _ => 1) := by
  apply hom_ext
  intro i j
  rw [mat_mono_apply, mat_id, Matrix.one_apply]
  rfl

theorem mono_hom_inv_id (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → kˣ) :
    mono e he (fun i => (s i : k)) ≫
      mono e.symm he.symm (fun j => ((s (e.symm j))⁻¹ : kˣ)) = 𝟙 X := by
  rw [mono_comp_mono, id_eq_mono]
  exact mono_congr (fun i => by simp) (fun i => by simp)

theorem mono_inv_hom_id (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → kˣ) :
    mono e.symm he.symm (fun j => ((s (e.symm j))⁻¹ : kˣ)) ≫
      mono e he (fun i => (s i : k)) = 𝟙 Y := by
  rw [mono_comp_mono, id_eq_mono]
  exact mono_congr (fun i => by simp) (fun i => by simp)

/-- The monomial isomorphism of a degree-preserving bijection and a family of units. -/
def monoIso (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → kˣ) : X ≅ Y where
  hom := mono e he (fun i => (s i : k))
  inv := mono e.symm he.symm (fun j => ((s (e.symm j))⁻¹ : kˣ))
  hom_inv_id := mono_hom_inv_id e he s
  inv_hom_id := mono_inv_hom_id e he s

theorem monoIso_hom (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → kˣ) :
    (monoIso e he s).hom = mono e he (fun i => (s i : k)) := rfl

theorem monoIso_inv (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → kˣ) :
    (monoIso e he s).inv = mono e.symm he.symm (fun j => ((s (e.symm j))⁻¹ : kˣ)) := rfl

end Monomial

/-! ### The tensor product -/

section Tensor

/-- The tensor product of two objects: pairs of basis vectors, with the product of the
degrees. -/
abbrev tensorObj (X Y : Obj k ω) : Obj k ω :=
  Obj.of k ω (X.ι × Y.ι) fun p => X.deg p.1 * Y.deg p.2

/-- The unit object: one basis vector, of degree `1`. -/
abbrev tensorUnit : Obj k ω :=
  Obj.of k ω PUnit fun _ => 1

theorem degPreserving_prodCongr {X₁ Y₁ X₂ Y₂ : Obj k ω} {e : X₁.ι ≃ Y₁.ι}
    {e' : X₂.ι ≃ Y₂.ι} (he : Obj.DegPreserving X₁ Y₁ e)
    (he' : Obj.DegPreserving X₂ Y₂ e') :
    Obj.DegPreserving (tensorObj X₁ X₂) (tensorObj Y₁ Y₂) (Equiv.prodCongr e e') :=
  fun p => by
    change Y₁.deg (e p.1) * Y₂.deg (e' p.2) = X₁.deg p.1 * X₂.deg p.2
    rw [he p.1, he' p.2]

theorem degPreserving_prodAssoc (X Y Z : Obj k ω) :
    Obj.DegPreserving (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
      (Equiv.prodAssoc X.ι Y.ι Z.ι) :=
  fun _ => (mul_assoc _ _ _).symm

theorem degPreserving_punitProd (X : Obj k ω) :
    Obj.DegPreserving (tensorObj tensorUnit X) X (Equiv.punitProd X.ι) :=
  fun _ => (one_mul _).symm

theorem degPreserving_prodPUnit (X : Obj k ω) :
    Obj.DegPreserving (tensorObj X tensorUnit) X (Equiv.prodPUnit X.ι) :=
  fun _ => (mul_one _).symm

/-- The tensor product of two morphisms: the Kronecker product of their matrices. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : Obj k ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  ofMat (Matrix.kroneckerMap (fun a b => a * b) (mat f) (mat g))
    (preservesDeg_kronecker (preservesDeg_mat f) (preservesDeg_mat g))

theorem mat_tensorHom_apply {X₁ Y₁ X₂ Y₂ : Obj k ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁.ι × X₂.ι) (q : Y₁.ι × Y₂.ι) :
    mat (tensorHom f g) p q = mat f p.1 q.1 * mat g p.2 q.2 := rfl

theorem tensorHom_mono_mono {X₁ Y₁ X₂ Y₂ : Obj k ω} (e : X₁.ι ≃ Y₁.ι)
    (he : Obj.DegPreserving X₁ Y₁ e) (s : X₁.ι → k) (e' : X₂.ι ≃ Y₂.ι)
    (he' : Obj.DegPreserving X₂ Y₂ e') (s' : X₂.ι → k) :
    tensorHom (mono e he s) (mono e' he' s') =
      mono (Equiv.prodCongr e e') (degPreserving_prodCongr he he')
        (fun p : X₁.ι × X₂.ι => s p.1 * s' p.2) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  change (if e i = i' then s i else 0) * (if e' j = j' then s' j else 0) =
    if (e i, e' j) = (i', j') then s i * s' j else 0
  simp only [Prod.mk.injEq]
  by_cases h1 : e i = i' <;> by_cases h2 : e' j = j' <;> simp [h1, h2]

theorem tensorHom_comp_tensorHom' {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj k ω} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  apply mat_injective
  exact (Matrix.mul_kronecker_mul (mat f₁) (mat g₁) (mat f₂) (mat g₂)).symm

theorem tensorHom_id_id (X Y : Obj k ω) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  rw [id_eq_mono, id_eq_mono, tensorHom_mono_mono, id_eq_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

/-- The associator: reassociation of index triples, scaled on the basis vector `(i, j, l)`
by the cocycle at the three degrees. -/
def associator (X Y Z : Obj k ω) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  monoIso (Equiv.prodAssoc X.ι Y.ι Z.ι) (degPreserving_prodAssoc X Y Z)
    (fun p : (X.ι × Y.ι) × Z.ι => ω.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2))

/-- The left unitor: forgetting the basis vector of the unit object, scaled on a basis
vector of degree `g` by the inverse of the cocycle at `(1, 1, g)`. -/
def leftUnitor (X : Obj k ω) : tensorObj tensorUnit X ≅ X :=
  monoIso (Equiv.punitProd X.ι) (degPreserving_punitProd X)
    (fun p : PUnit × X.ι => (ω.1 1 1 (X.deg p.2))⁻¹)

/-- The right unitor: forgetting the basis vector of the unit object, scaled on a basis
vector of degree `g` by the cocycle at `(g, 1, 1)`. -/
def rightUnitor (X : Obj k ω) : tensorObj X tensorUnit ≅ X :=
  monoIso (Equiv.prodPUnit X.ι) (degPreserving_prodPUnit X)
    (fun p : X.ι × PUnit => ω.1 (X.deg p.1) 1 1)

theorem associator_naturality' {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj k ω} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  apply hom_ext
  rintro ⟨⟨i, j⟩, l⟩ ⟨i', j', l'⟩
  simp only [associator, monoIso_hom]
  rw [mat_comp_mono, mat_mono_comp]
  change mat f₁ i i' * mat f₂ j j' * mat f₃ l l' *
      (ω.1 (Y₁.deg i') (Y₂.deg j') (Y₃.deg l') : k) =
    (ω.1 (X₁.deg i) (X₂.deg j) (X₃.deg l) : k) * (mat f₁ i i' * (mat f₂ j j' * mat f₃ l l'))
  by_cases h1 : X₁.deg i = Y₁.deg i'
  · by_cases h2 : X₂.deg j = Y₂.deg j'
    · by_cases h3 : X₃.deg l = Y₃.deg l'
      · rw [h1, h2, h3]
        ring
      · simp [mat_eq_zero f₃ h3]
    · simp [mat_eq_zero f₂ h2]
  · simp [mat_eq_zero f₁ h1]

theorem leftUnitor_naturality' {X Y : Obj k ω} (f : X ⟶ Y) :
    tensorHom (𝟙 tensorUnit) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  apply hom_ext
  rintro ⟨u, i⟩ j
  simp only [leftUnitor, monoIso_hom]
  rw [mat_comp_mono, mat_mono_comp]
  change (1 : Matrix PUnit PUnit k) u PUnit.unit * mat f i j *
      (((ω.1 1 1 (Y.deg j))⁻¹ : kˣ) : k) = (((ω.1 1 1 (X.deg i))⁻¹ : kˣ) : k) * mat f i j
  rw [Matrix.one_apply_eq, one_mul]
  by_cases h : X.deg i = Y.deg j
  · rw [h, mul_comm]
  · simp [mat_eq_zero f h]

theorem rightUnitor_naturality' {X Y : Obj k ω} (f : X ⟶ Y) :
    tensorHom f (𝟙 tensorUnit) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  apply hom_ext
  rintro ⟨i, u⟩ j
  simp only [rightUnitor, monoIso_hom]
  rw [mat_comp_mono, mat_mono_comp]
  change mat f i j * (1 : Matrix PUnit PUnit k) u PUnit.unit *
      ((ω.1 (Y.deg j) 1 1 : kˣ) : k) = ((ω.1 (X.deg i) 1 1 : kˣ) : k) * mat f i j
  rw [Matrix.one_apply_eq, mul_one]
  by_cases h : X.deg i = Y.deg j
  · rw [h, mul_comm]
  · simp [mat_eq_zero f h]

theorem pentagon' (W X Y Z : Obj k ω) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫
        (associator W (tensorObj X Y) Z).hom ≫ tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  simp only [associator, monoIso_hom, id_eq_mono, tensorHom_mono_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨⟨w, x⟩, y⟩, z⟩
  have h := congrArg Units.val (groupCohomology.mem_mulCocycles₃.1 ω.2 (W.deg w) (X.deg x) (Y.deg y) (Z.deg z))
  simp only [Units.val_mul] at h
  change (ω.1 (W.deg w) (X.deg x) (Y.deg y) : k) * 1 *
      ((ω.1 (W.deg w) (X.deg x * Y.deg y) (Z.deg z) : k) *
        (1 * (ω.1 (X.deg x) (Y.deg y) (Z.deg z) : k))) =
    (ω.1 (W.deg w * X.deg x) (Y.deg y) (Z.deg z) : k) *
      (ω.1 (W.deg w) (X.deg x) (Y.deg y * Z.deg z) : k)
  rw [h]
  ring

theorem triangle' (X Y : Obj k ω) :
    (associator X tensorUnit Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) := by
  simp only [associator, leftUnitor, rightUnitor, monoIso_hom, id_eq_mono,
    tensorHom_mono_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, u⟩, y⟩
  have h := congrArg Units.val
    (groupCohomology.IsMulCocycle₃B.map_one_mid ω.2 (X.deg x) (Y.deg y))
  simp only [Units.val_mul] at h
  change (ω.1 (X.deg x) 1 (Y.deg y) : k) * (1 * (((ω.1 1 1 (Y.deg y))⁻¹ : kˣ) : k)) =
    (ω.1 (X.deg x) 1 1 : k) * 1
  rw [h]
  simp [mul_assoc]

instance Obj.instMonoidalCategoryStruct : MonoidalCategoryStruct (Obj k ω) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

instance Obj.instMonoidalCategory : MonoidalCategory (Obj k ω) :=
  MonoidalCategory.ofTensorHom (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_comp_tensorHom')
    (associator_naturality := associator_naturality')
    (leftUnitor_naturality := leftUnitor_naturality')
    (rightUnitor_naturality := rightUnitor_naturality')
    (pentagon := pentagon') (triangle := triangle')

end Tensor

/-! ### Additivity and linearity of the tensor product -/

section Linear

variable {X Y Z : Obj k ω}

theorem mat_whiskerLeft (X : Obj k ω) (f : Y ⟶ Z) (p : X.ι × Y.ι) (q : X.ι × Z.ι) :
    mat (X ◁ f) p q = if p.1 = q.1 then mat f p.2 q.2 else 0 := by
  change mat (𝟙 X) p.1 q.1 * mat f p.2 q.2 = _
  rw [mat_id, Matrix.one_apply]
  split_ifs <;> simp

theorem mat_whiskerRight (f : X ⟶ Y) (Z : Obj k ω) (p : X.ι × Z.ι) (q : Y.ι × Z.ι) :
    mat (f ▷ Z) p q = if p.2 = q.2 then mat f p.1 q.1 else 0 := by
  change mat f p.1 q.1 * mat (𝟙 Z) p.2 q.2 = _
  rw [mat_id, Matrix.one_apply]
  split_ifs <;> simp

theorem whiskerLeft_zero' (X : Obj k ω) : X ◁ (0 : Y ⟶ Z) = 0 := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', l⟩
  rw [mat_whiskerLeft]
  simp [mat_zero]

theorem zero_whiskerRight' (Z : Obj k ω) : (0 : X ⟶ Y) ▷ Z = 0 := by
  apply hom_ext
  rintro ⟨i, l⟩ ⟨j, l'⟩
  rw [mat_whiskerRight]
  simp [mat_zero]

theorem whiskerLeft_add' (X : Obj k ω) (f g : Y ⟶ Z) : X ◁ (f + g) = X ◁ f + X ◁ g := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', l⟩
  rw [mat_add, Matrix.add_apply, mat_whiskerLeft, mat_whiskerLeft, mat_whiskerLeft, mat_add,
    Matrix.add_apply]
  split_ifs <;> simp

theorem add_whiskerRight' (f g : X ⟶ Y) (Z : Obj k ω) : (f + g) ▷ Z = f ▷ Z + g ▷ Z := by
  apply hom_ext
  rintro ⟨i, l⟩ ⟨j, l'⟩
  rw [mat_add, Matrix.add_apply, mat_whiskerRight, mat_whiskerRight, mat_whiskerRight, mat_add,
    Matrix.add_apply]
  split_ifs <;> simp

theorem whiskerLeft_smul' (X : Obj k ω) (r : k) (f : Y ⟶ Z) : X ◁ (r • f) = r • X ◁ f := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', l⟩
  rw [mat_smul, Matrix.smul_apply, mat_whiskerLeft, mat_whiskerLeft, mat_smul,
    Matrix.smul_apply]
  split_ifs <;> simp

theorem smul_whiskerRight' (r : k) (f : X ⟶ Y) (Z : Obj k ω) : (r • f) ▷ Z = r • f ▷ Z := by
  apply hom_ext
  rintro ⟨i, l⟩ ⟨j, l'⟩
  rw [mat_smul, Matrix.smul_apply, mat_whiskerRight, mat_whiskerRight, mat_smul,
    Matrix.smul_apply]
  split_ifs <;> simp

end Linear

instance Obj.instMonoidalPreadditive : MonoidalPreadditive (Obj k ω) where
  whiskerLeft_zero := whiskerLeft_zero' _
  zero_whiskerRight := zero_whiskerRight' _
  whiskerLeft_add := whiskerLeft_add' _
  add_whiskerRight _ _ := add_whiskerRight' _ _ _

instance Obj.instMonoidalLinear : MonoidalLinear k (Obj k ω) where
  whiskerLeft_smul X _ _ r f := whiskerLeft_smul' X r f
  smul_whiskerRight r _ _ f X := smul_whiskerRight' r f X

/-! ### The bundle and the category `Vec_G^ω` -/

/-- The matrix model with all its structures: the type of objects, the category structure,
the additive and `k`-linear structures on morphisms, and the monoidal structure with
associator given by `ω`. -/
@[reducible]
def bundle (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) :
    (C : Type (max 1 v)) × (_ : Category.{u} C) × (_ : Preadditive C) × (_ : Linear k C) ×
      MonoidalCategory C :=
  ⟨Obj k ω, Obj.instCategory, Obj.instPreadditive, Obj.instLinear,
    Obj.instMonoidalCategory⟩

end VecG

/-- The category `Vec_G^ω` of finite-dimensional `G`-graded vector spaces over `k` with
associator twisted by the 3-cocycle `ω`, in the matrix model.

An object is a finite `G`-graded set, the basis of the direct sum of the objects `δ_g` over
the degrees `g` of its elements; a morphism is a matrix over `k` whose `(i, j)` entry
vanishes unless `i` and `j` have the same degree, and composition is the matrix product. The
tensor product takes pairs of basis vectors with the product of the degrees, so
`δ_g ⊗ δ_h = δ_{gh}`, and Kronecker products of matrices; the unit is `δ_1`. The associator
multiplies the basis vector of `(δ_g ⊗ δ_h) ⊗ δ_m` by `ω g h m`, and the left and right
unitors multiply the basis vector of `δ_g` by `(ω 1 1 g)⁻¹` and by `ω g 1 1`.

Here `k` is any commutative ring, `G` any group and `ω` any 3-cocycle, not necessarily
normalized.

`VecG k ω` is the type of objects of the package `VecG.bundle k ω`, and the instances
`VecG.instCategory`, `VecG.instPreadditive`, `VecG.instLinear` and `VecG.instMonoidalCategory`
declared after it are, in this order, the other components of that package.

Convention: the category is the package `VecG.bundle`: objects, morphisms, linear and monoidal structure; a graded space is given by a homogeneous basis, a finite `G`-graded set, a linear map by its matrix; the unitors on `δ_g` are `(ω 1 1 g)⁻¹` and `ω g 1 1`, as in Exercise 2.3.9.

See more: egno-tensor-categories p.45 -/
abbrev VecG (k : Type u) [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) : Type (max 1 v) :=
  (VecG.bundle k ω).1

namespace VecG

variable (k : Type u) [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

instance instCategory : Category.{u} (VecG k ω) := (bundle k ω).2.1

instance instPreadditive : Preadditive (VecG k ω) := (bundle k ω).2.2.1

instance instLinear : Linear k (VecG k ω) := (bundle k ω).2.2.2.1

instance instMonoidalCategory : MonoidalCategory (VecG k ω) := (bundle k ω).2.2.2.2

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (VecG k ω) :=
  (bundle k ω).2.2.2.2.toMonoidalCategoryStruct

instance instMonoidalPreadditive : MonoidalPreadditive (VecG k ω) :=
  Obj.instMonoidalPreadditive

instance instMonoidalLinear : MonoidalLinear k (VecG k ω) := Obj.instMonoidalLinear

/-- The one-dimensional object `δ_g`: one basis vector, of degree `g`. -/
abbrev single (g : G) : VecG k ω := Obj.of k ω PUnit fun _ => g

variable {k} {ω}

/-! ### Entries of the structure morphisms -/

section Entries

variable {W X Y Z : VecG k ω}

theorem tensor_ι (X Y : VecG k ω) : (X ⊗ Y).ι = (X.ι × Y.ι) := rfl

theorem tensor_deg (X Y : VecG k ω) (p : X.ι × Y.ι) :
    (X ⊗ Y).deg p = X.deg p.1 * Y.deg p.2 := rfl

theorem unit_ι : (𝟙_ (VecG k ω)).ι = PUnit := rfl

theorem unit_deg (u : PUnit) : (𝟙_ (VecG k ω)).deg u = 1 := rfl

theorem mat_tensorHom {X₁ Y₁ X₂ Y₂ : VecG k ω} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁.ι × X₂.ι) (q : Y₁.ι × Y₂.ι) :
    mat (f ⊗ₘ g) p q = mat f p.1 q.1 * mat g p.2 q.2 := rfl

theorem associator_hom_eq (X Y Z : VecG k ω) :
    (α_ X Y Z).hom = mono (Equiv.prodAssoc X.ι Y.ι Z.ι) (degPreserving_prodAssoc X Y Z)
      (fun p : (X.ι × Y.ι) × Z.ι => (ω.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k)) := rfl

theorem associator_inv_eq (X Y Z : VecG k ω) :
    (α_ X Y Z).inv = mono (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (degPreserving_prodAssoc X Y Z).symm
      (fun p : X.ι × Y.ι × Z.ι =>
        (((ω.1 (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2))⁻¹ : kˣ) : k)) := rfl

theorem leftUnitor_hom_eq (X : VecG k ω) :
    (λ_ X).hom = mono (Equiv.punitProd X.ι) (degPreserving_punitProd X)
      (fun p : PUnit × X.ι => (((ω.1 1 1 (X.deg p.2))⁻¹ : kˣ) : k)) := rfl

theorem leftUnitor_inv_eq (X : VecG k ω) :
    (λ_ X).inv = mono (Equiv.punitProd X.ι).symm (degPreserving_punitProd X).symm
      (fun i : X.ι => (ω.1 1 1 (X.deg i) : k)) :=
  mono_congr (he := (degPreserving_punitProd X).symm) (fun _ => rfl) (fun _ => by
    simp only [inv_inv]
    rfl)

theorem rightUnitor_hom_eq (X : VecG k ω) :
    (ρ_ X).hom = mono (Equiv.prodPUnit X.ι) (degPreserving_prodPUnit X)
      (fun p : X.ι × PUnit => (ω.1 (X.deg p.1) 1 1 : k)) := rfl

theorem rightUnitor_inv_eq (X : VecG k ω) :
    (ρ_ X).inv = mono (Equiv.prodPUnit X.ι).symm (degPreserving_prodPUnit X).symm
      (fun i : X.ι => (((ω.1 (X.deg i) 1 1)⁻¹ : kˣ) : k)) := rfl

theorem mat_associator_hom (X Y Z : VecG k ω) (p : (X.ι × Y.ι) × Z.ι)
    (q : X.ι × Y.ι × Z.ι) :
    mat (α_ X Y Z).hom p q =
      if (p.1.1, p.1.2, p.2) = q then (ω.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k)
      else 0 := rfl

theorem mat_associator_inv (X Y Z : VecG k ω) (p : X.ι × Y.ι × Z.ι)
    (q : (X.ι × Y.ι) × Z.ι) :
    mat (α_ X Y Z).inv p q =
      if ((p.1, p.2.1), p.2.2) = q then
        (((ω.1 (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2))⁻¹ : kˣ) : k)
      else 0 := rfl

theorem mat_associator_hom_comp (X Y Z : VecG k ω) (f : X ⊗ Y ⊗ Z ⟶ W)
    (p : (X.ι × Y.ι) × Z.ι) (w : W.ι) :
    mat ((α_ X Y Z).hom ≫ f) p w =
      (ω.1 (X.deg p.1.1) (Y.deg p.1.2) (Z.deg p.2) : k) * mat f (p.1.1, p.1.2, p.2) w := by
  rw [associator_hom_eq, mat_mono_comp]
  rfl

theorem mat_comp_associator_hom (X Y Z : VecG k ω) (f : W ⟶ (X ⊗ Y) ⊗ Z) (w : W.ι)
    (q : X.ι × Y.ι × Z.ι) :
    mat (f ≫ (α_ X Y Z).hom) w q =
      mat f w ((q.1, q.2.1), q.2.2) * (ω.1 (X.deg q.1) (Y.deg q.2.1) (Z.deg q.2.2) : k) := by
  rw [associator_hom_eq, mat_comp_mono]
  rfl

theorem mat_associator_inv_comp (X Y Z : VecG k ω) (f : (X ⊗ Y) ⊗ Z ⟶ W)
    (p : X.ι × Y.ι × Z.ι) (w : W.ι) :
    mat ((α_ X Y Z).inv ≫ f) p w =
      (((ω.1 (X.deg p.1) (Y.deg p.2.1) (Z.deg p.2.2))⁻¹ : kˣ) : k) *
        mat f ((p.1, p.2.1), p.2.2) w := by
  rw [associator_inv_eq, mat_mono_comp]
  rfl

theorem mat_comp_associator_inv (X Y Z : VecG k ω) (f : W ⟶ X ⊗ Y ⊗ Z) (w : W.ι)
    (q : (X.ι × Y.ι) × Z.ι) :
    mat (f ≫ (α_ X Y Z).inv) w q =
      mat f w (q.1.1, q.1.2, q.2) *
        (((ω.1 (X.deg q.1.1) (Y.deg q.1.2) (Z.deg q.2))⁻¹ : kˣ) : k) := by
  rw [associator_inv_eq, mat_comp_mono]
  rfl

theorem mat_leftUnitor_hom (X : VecG k ω) (p : PUnit × X.ι) (i : X.ι) :
    mat (λ_ X).hom p i = if p.2 = i then (((ω.1 1 1 (X.deg p.2))⁻¹ : kˣ) : k) else 0 := rfl

theorem mat_leftUnitor_inv (X : VecG k ω) (i : X.ι) (p : PUnit × X.ι) :
    mat (λ_ X).inv i p = if (PUnit.unit, i) = p then (ω.1 1 1 (X.deg i) : k) else 0 := by
  rw [leftUnitor_inv_eq, mat_mono_apply]
  rfl

theorem mat_rightUnitor_hom (X : VecG k ω) (p : X.ι × PUnit) (i : X.ι) :
    mat (ρ_ X).hom p i = if p.1 = i then (ω.1 (X.deg p.1) 1 1 : k) else 0 := rfl

theorem mat_rightUnitor_inv (X : VecG k ω) (i : X.ι) (p : X.ι × PUnit) :
    mat (ρ_ X).inv i p =
      if (i, PUnit.unit) = p then (((ω.1 (X.deg i) 1 1)⁻¹ : kˣ) : k) else 0 := rfl

theorem mat_leftUnitor_hom_comp (X : VecG k ω) (f : X ⟶ W) (p : PUnit × X.ι) (w : W.ι) :
    mat ((λ_ X).hom ≫ f) p w = (((ω.1 1 1 (X.deg p.2))⁻¹ : kˣ) : k) * mat f p.2 w := by
  rw [leftUnitor_hom_eq, mat_mono_comp]
  rfl

theorem mat_comp_leftUnitor_hom (X : VecG k ω) (f : W ⟶ 𝟙_ (VecG k ω) ⊗ X) (w : W.ι)
    (i : X.ι) :
    mat (f ≫ (λ_ X).hom) w i =
      mat f w (PUnit.unit, i) * (((ω.1 1 1 (X.deg i))⁻¹ : kˣ) : k) := by
  rw [leftUnitor_hom_eq, mat_comp_mono]
  rfl

theorem mat_leftUnitor_inv_comp (X : VecG k ω) (f : 𝟙_ (VecG k ω) ⊗ X ⟶ W) (i : X.ι)
    (w : W.ι) :
    mat ((λ_ X).inv ≫ f) i w = (ω.1 1 1 (X.deg i) : k) * mat f (PUnit.unit, i) w := by
  rw [leftUnitor_inv_eq, mat_mono_comp]
  rfl

theorem mat_comp_leftUnitor_inv (X : VecG k ω) (f : W ⟶ X) (w : W.ι) (p : PUnit × X.ι) :
    mat (f ≫ (λ_ X).inv) w p = mat f w p.2 * (ω.1 1 1 (X.deg p.2) : k) := by
  rw [leftUnitor_inv_eq, mat_comp_mono]
  rfl

theorem mat_rightUnitor_hom_comp (X : VecG k ω) (f : X ⟶ W) (p : X.ι × PUnit) (w : W.ι) :
    mat ((ρ_ X).hom ≫ f) p w = (ω.1 (X.deg p.1) 1 1 : k) * mat f p.1 w := by
  rw [rightUnitor_hom_eq, mat_mono_comp]
  rfl

theorem mat_comp_rightUnitor_hom (X : VecG k ω) (f : W ⟶ X ⊗ 𝟙_ (VecG k ω)) (w : W.ι)
    (i : X.ι) :
    mat (f ≫ (ρ_ X).hom) w i = mat f w (i, PUnit.unit) * (ω.1 (X.deg i) 1 1 : k) := by
  rw [rightUnitor_hom_eq, mat_comp_mono]
  rfl

theorem mat_rightUnitor_inv_comp (X : VecG k ω) (f : X ⊗ 𝟙_ (VecG k ω) ⟶ W) (i : X.ι)
    (w : W.ι) :
    mat ((ρ_ X).inv ≫ f) i w =
      (((ω.1 (X.deg i) 1 1)⁻¹ : kˣ) : k) * mat f (i, PUnit.unit) w := by
  rw [rightUnitor_inv_eq, mat_mono_comp]
  rfl

theorem mat_comp_rightUnitor_inv (X : VecG k ω) (f : W ⟶ X) (w : W.ι) (p : X.ι × PUnit) :
    mat (f ≫ (ρ_ X).inv) w p =
      mat f w p.1 * (((ω.1 (X.deg p.1) 1 1)⁻¹ : kˣ) : k) := by
  rw [rightUnitor_inv_eq, mat_comp_mono]
  rfl

theorem whiskerLeft_mono (W : VecG k ω) (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e)
    (s : X.ι → k) :
    W ◁ mono e he s = mono (Equiv.prodCongr (Equiv.refl W.ι) e)
      (degPreserving_prodCongr (Obj.DegPreserving.refl W) he)
      (fun p : W.ι × X.ι => s p.2) := by
  change tensorHom (𝟙 W) (mono e he s) = _
  rw [id_eq_mono, tensorHom_mono_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

theorem mono_whiskerRight (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k)
    (W : VecG k ω) :
    mono e he s ▷ W = mono (Equiv.prodCongr e (Equiv.refl W.ι))
      (degPreserving_prodCongr he (Obj.DegPreserving.refl W))
      (fun p : X.ι × W.ι => s p.1) := by
  change tensorHom (mono e he s) (𝟙 W) = _
  rw [id_eq_mono, tensorHom_mono_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

theorem tensorHom_mono (e : X.ι ≃ Y.ι) (he : Obj.DegPreserving X Y e) (s : X.ι → k)
    (e' : W.ι ≃ Z.ι) (he' : Obj.DegPreserving W Z e') (s' : W.ι → k) :
    mono e he s ⊗ₘ mono e' he' s' =
      mono (Equiv.prodCongr e e') (degPreserving_prodCongr he he')
        (fun p : X.ι × W.ι => s p.1 * s' p.2) :=
  tensorHom_mono_mono e he s e' he' s'

end Entries

end VecG

end TensorCat
