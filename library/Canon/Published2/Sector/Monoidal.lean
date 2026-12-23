/-
The monoidal category of the amplified endomorphisms of an algebra.
-/
import Canon.Published2.Sector.Product
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal category of amplified endomorphisms

The amplified endomorphisms of an algebra `A` are the objects of a category, whose morphisms are
the intertwiners. With the composition of amplified endomorphisms as the product it is a monoidal
category, as the endomorphisms of `A` are.

## Main definition

* `Published2.AmplifiedEnd.monoidal`: the monoidal category of the amplified endomorphisms.
-/

open CategoryTheory

universe w u

namespace Published2.AmplifiedEnd

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- The category of the amplified endomorphisms of `A`. A morphism from `ρ` to `σ` is an
intertwiner, the composite of `s` with `t` after it is the product `t s` of matrices, and the
identity of `ρ` is the idempotent matrix `ρ(1)`. -/
instance category : Category.{u} (AmplifiedEnd k A) where
  Hom ρ σ := ρ.intertwiners σ
  id ρ := ⟨ρ 1, fun a => by rw [← map_mul, ← map_mul, one_mul, mul_one],
    by rw [← map_mul, one_mul]⟩
  comp s t := ⟨t.1 * s.1, fun a => by
    rw [Matrix.mul_assoc, s.2.1, ← Matrix.mul_assoc, t.2.1, Matrix.mul_assoc],
    by rw [← Matrix.mul_assoc, t.2.2]⟩
  id_comp {ρ σ} s := Subtype.ext ((s.2.1 1).trans s.2.2)
  comp_id s := Subtype.ext s.2.2
  assoc r s t := Subtype.ext (Matrix.mul_assoc t.1 s.1 r.1).symm

instance : Preadditive (AmplifiedEnd k A) where
  homGroup ρ σ := inferInstanceAs (AddCommGroup (ρ.intertwiners σ))
  add_comp _ _ _ s t r := Subtype.ext (Matrix.mul_add r.1 s.1 t.1)
  comp_add _ _ _ r s t := Subtype.ext (Matrix.add_mul s.1 t.1 r.1)

instance : Linear k (AmplifiedEnd k A) where
  homModule ρ σ := inferInstanceAs (Module k (ρ.intertwiners σ))
  smul_comp _ _ _ c s t := Subtype.ext (Matrix.mul_smul t.1 c s.1)
  comp_smul _ _ _ s c t := Subtype.ext (Matrix.smul_mul c t.1 s.1)

private theorem block_mul {I J K L M N : Type*} [Fintype J] [Fintype L]
    (F : I → J → Matrix K L A) (G : J → M → Matrix L N A) :
    (Matrix.of fun p q => F p.1 q.1 p.2 q.2 : Matrix (I × K) (J × L) A) *
      (Matrix.of fun p q => G p.1 q.1 p.2 q.2 : Matrix (J × L) (M × N) A) =
      Matrix.of fun p q => (∑ j, F p.1 j * G j q.1) p.2 q.2 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Matrix.sum_apply]

private theorem map_intertwiner {ρ ρ' : AmplifiedEnd k A} (σ : AmplifiedEnd k A)
    (t : ρ ⟶ ρ') (a : A) (i : ρ'.index) (j : ρ.index) :
    ∑ l, σ (t.1 i l) * σ (ρ a l j) = ∑ l, σ (ρ' a i l) * σ (t.1 l j) := by
  simp only [← map_mul, ← map_sum, ← Matrix.mul_apply, t.2.1 a]

/-- The product of two intertwiners `t : ρ → ρ'` and `s : σ → σ'`. -/
def tensorHom {ρ ρ' σ σ' : AmplifiedEnd k A} (t : ρ ⟶ ρ') (s : σ ⟶ σ') :
    ρ.comp σ ⟶ ρ'.comp σ' :=
  ⟨Matrix.of fun p q => (σ' (t.1 p.1 q.1) * s.1) p.2 q.2, fun a => by
    refine (block_mul (fun i j => σ' (t.1 i j) * s.1) fun i j => σ (ρ a i j)).trans
      (Eq.trans ?_ (block_mul (fun i j => σ' (ρ' a i j)) fun i j => σ' (t.1 i j) * s.1).symm)
    ext p q
    simp only [Matrix.of_apply, Matrix.mul_assoc, s.2.1]
    simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, map_intertwiner], by
    refine (block_mul (fun i j => σ' (ρ' 1 i j)) fun i j => σ' (t.1 i j) * s.1).trans ?_
    ext p q
    simp only [Matrix.of_apply, ← Matrix.mul_assoc, ← map_mul, ← Matrix.sum_mul, ← map_sum,
      ← Matrix.mul_apply, t.2.2]
    rfl⟩

private theorem id_tensorHom_id (ρ σ : AmplifiedEnd k A) :
    tensorHom (𝟙 ρ) (𝟙 σ) = 𝟙 (ρ.comp σ) := by
  apply Subtype.ext
  ext p q
  show (σ (ρ 1 p.1 q.1) * σ 1) p.2 q.2 = σ (ρ 1 p.1 q.1) p.2 q.2
  rw [← map_mul, mul_one]

private theorem tensorHom_comp {ρ ρ' ρ'' σ σ' σ'' : AmplifiedEnd k A} (t : ρ ⟶ ρ') (s : σ ⟶ σ')
    (t' : ρ' ⟶ ρ'') (s' : σ' ⟶ σ'') :
    tensorHom t s ≫ tensorHom t' s' = tensorHom (t ≫ t') (s ≫ s') := by
  apply Subtype.ext
  refine (block_mul (fun i j => σ'' (t'.1 i j) * s'.1) fun i j => σ' (t.1 i j) * s.1).trans ?_
  ext p q
  show (∑ j, σ'' (t'.1 p.1 j) * s'.1 * (σ' (t.1 j q.1) * s.1)) p.2 q.2 =
    (σ'' ((t'.1 * t.1) p.1 q.1) * (s'.1 * s.1)) p.2 q.2
  simp only [Matrix.mul_apply (M := t'.1), map_sum, map_mul, Matrix.sum_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc s'.1, s'.2.1]
  simp only [Matrix.mul_assoc]

section Rename

variable {ρ σ τ ρ' σ' : AmplifiedEnd k A}

/-- The isomorphism of two amplified endomorphisms that differ by a renaming `e` of the
indices. -/
private def rename (e : ρ.index ≃ σ.index) (h : ∀ a i j, σ a (e i) (e j) = ρ a i j) : ρ ⟶ σ :=
  ⟨(σ 1).submatrix id e, fun a => by
    rw [show ρ a = (σ a).submatrix e e from by ext i j; exact (h a i j).symm,
      Matrix.submatrix_mul_equiv, ← map_mul, one_mul]
    exact (show σ a * (σ 1).submatrix id e = (σ a * σ 1).submatrix id e from rfl).trans
      (by rw [← map_mul, mul_one]) |>.symm,
    (show σ 1 * (σ 1).submatrix id e = (σ 1 * σ 1).submatrix id e from rfl).trans
      (by rw [← map_mul, one_mul])⟩

private theorem rename_comp (e : ρ.index ≃ σ.index) (h : ∀ a i j, σ a (e i) (e j) = ρ a i j)
    (e' : σ.index ≃ τ.index) (h' : ∀ a i j, τ a (e' i) (e' j) = σ a i j) :
    rename e h ≫ rename e' h' =
      rename (e.trans e') fun a i j => (h' a (e i) (e j)).trans (h a i j) := by
  apply Subtype.ext
  show (τ 1).submatrix id e' * (σ 1).submatrix id e = (τ 1).submatrix id (e.trans e')
  rw [show σ 1 = (τ 1).submatrix e' e' from by ext i j; exact (h' 1 i j).symm,
    Matrix.submatrix_submatrix, Function.comp_id]
  refine (Matrix.submatrix_mul_equiv (τ 1) (τ 1) id e' (e' ∘ e)).trans ?_
  rw [← map_mul, one_mul]
  rfl

private theorem rename_refl (ρ : AmplifiedEnd k A) (e : ρ.index ≃ ρ.index) (he : e = Equiv.refl _)
    (h : ∀ a i j, ρ a (e i) (e j) = ρ a i j) : rename e h = 𝟙 ρ := by
  subst he
  rfl

/-- Two amplified endomorphisms that differ by a renaming `e` of the indices are isomorphic. -/
private def renameIso (e : ρ.index ≃ σ.index) (h : ∀ a i j, σ a (e i) (e j) = ρ a i j) :
    ρ ≅ σ where
  hom := rename e h
  inv := rename e.symm fun a i j => by rw [← h, e.apply_symm_apply, e.apply_symm_apply]
  hom_inv_id := (rename_comp _ _ _ _).trans (rename_refl _ _ e.self_trans_symm _)
  inv_hom_id := (rename_comp _ _ _ _).trans (rename_refl _ _ e.symm_trans_self _)

private theorem comp_rename (t : ρ ⟶ ρ') (s : σ ⟶ σ') (e : ρ.index ≃ σ.index)
    (h : ∀ a i j, σ a (e i) (e j) = ρ a i j) (e' : ρ'.index ≃ σ'.index)
    (h' : ∀ a i j, σ' a (e' i) (e' j) = ρ' a i j) (hts : ∀ i j, s.1 (e' i) (e j) = t.1 i j) :
    t ≫ rename e' h' = rename e h ≫ s := by
  apply Subtype.ext
  show (σ' 1).submatrix id e' * t.1 = s.1 * (σ 1).submatrix id e
  rw [show t.1 = s.1.submatrix e' e from by ext i j; exact (hts i j).symm,
    Matrix.submatrix_mul_equiv, s.2.2]
  ext i j
  exact (congrFun (congrFun ((s.2.1 1).trans s.2.2) i) (e j)).symm

private def prodEquiv (e : ρ.index ≃ ρ'.index) (e' : σ.index ≃ σ'.index) :
    (ρ.comp σ).index ≃ (ρ'.comp σ').index :=
  e.prodCongr e'

private theorem prodEquiv_apply (e : ρ.index ≃ ρ'.index)
    (h : ∀ a i j, ρ' a (e i) (e j) = ρ a i j) (e' : σ.index ≃ σ'.index)
    (h' : ∀ a i j, σ' a (e' i) (e' j) = σ a i j) (a : A) (i j : (ρ.comp σ).index) :
    ρ'.comp σ' a (prodEquiv e e' i) (prodEquiv e e' j) = ρ.comp σ a i j :=
  (h' _ i.2 j.2).trans (congrArg (fun x => σ x i.2 j.2) (h a i.1 j.1))

private theorem tensorHom_rename (e : ρ.index ≃ ρ'.index)
    (h : ∀ a i j, ρ' a (e i) (e j) = ρ a i j) (e' : σ.index ≃ σ'.index)
    (h' : ∀ a i j, σ' a (e' i) (e' j) = σ a i j) :
    tensorHom (rename e h) (rename e' h') =
      rename (prodEquiv e e') (prodEquiv_apply e h e' h') := by
  apply Subtype.ext
  ext p q
  show (σ' (ρ' 1 p.1 (e q.1)) * σ' 1) p.2 (e' q.2) = σ' (ρ' 1 p.1 (e q.1)) p.2 (e' q.2)
  rw [← map_mul, mul_one]

private theorem refl_apply (ρ : AmplifiedEnd k A) (a : A) (i j : ρ.index) :
    ρ a (Equiv.refl _ i) (Equiv.refl _ j) = ρ a i j :=
  rfl

private theorem rename_one (ρ : AmplifiedEnd k A) :
    𝟙 ρ = rename (Equiv.refl ρ.index) (refl_apply ρ) :=
  rfl

private def assocEquiv (ρ σ τ : AmplifiedEnd k A) :
    ((ρ.comp σ).comp τ).index ≃ (ρ.comp (σ.comp τ)).index :=
  Equiv.prodAssoc _ _ _

private theorem assocEquiv_apply (ρ σ τ : AmplifiedEnd k A) (a : A)
    (i j : ((ρ.comp σ).comp τ).index) :
    ρ.comp (σ.comp τ) a (assocEquiv ρ σ τ i) (assocEquiv ρ σ τ j) = (ρ.comp σ).comp τ a i j :=
  rfl

/-- Renaming the indices by associativity of the product of sets. -/
private def assoc (ρ σ τ : AmplifiedEnd k A) : (ρ.comp σ).comp τ ≅ ρ.comp (σ.comp τ) :=
  renameIso (assocEquiv ρ σ τ) (assocEquiv_apply ρ σ τ)

private theorem assoc_naturality {τ' : AmplifiedEnd k A} (t : ρ ⟶ ρ') (s : σ ⟶ σ') (r : τ ⟶ τ') :
    tensorHom (tensorHom t s) r ≫ (assoc ρ' σ' τ').hom =
      (assoc ρ σ τ).hom ≫ tensorHom t (tensorHom s r) := by
  refine comp_rename _ _ _ (fun _ _ _ => rfl) _ (fun _ _ _ => rfl) fun i j => ?_
  have h := congrFun (congrFun (block_mul (fun a b => τ' (σ' (t.1 i.1.1 j.1.1) a b))
    fun a b => τ' (s.1 a b) * r.1) (i.1.2, i.2)) (j.1.2, j.2)
  refine h.trans ?_
  show (∑ m, τ' (σ' (t.1 i.1.1 j.1.1) i.1.2 m) * (τ' (s.1 m j.1.2) * r.1)) i.2 j.2 =
    (τ' ((σ' (t.1 i.1.1 j.1.1) * s.1) i.1.2 j.1.2) * r.1) i.2 j.2
  simp only [Matrix.mul_apply (M := σ' (t.1 i.1.1 j.1.1)), map_sum, map_mul, Matrix.sum_mul,
    Matrix.mul_assoc]

private def leftUnitEquiv (ρ : AmplifiedEnd k A) :
    ((AmplifiedEnd.id k A).comp ρ).index ≃ ρ.index :=
  Equiv.punitProd _

private def rightUnitEquiv (ρ : AmplifiedEnd k A) :
    (ρ.comp (AmplifiedEnd.id k A)).index ≃ ρ.index :=
  Equiv.prodPUnit _

private theorem leftUnitEquiv_apply (ρ : AmplifiedEnd k A) (a : A)
    (i j : ((AmplifiedEnd.id k A).comp ρ).index) :
    ρ a (leftUnitEquiv ρ i) (leftUnitEquiv ρ j) = (AmplifiedEnd.id k A).comp ρ a i j :=
  rfl

private theorem rightUnitEquiv_apply (ρ : AmplifiedEnd k A) (a : A)
    (i j : (ρ.comp (AmplifiedEnd.id k A)).index) :
    ρ a (rightUnitEquiv ρ i) (rightUnitEquiv ρ j) = ρ.comp (AmplifiedEnd.id k A) a i j :=
  rfl

private theorem pentagon (ρ σ τ υ : AmplifiedEnd k A) :
    tensorHom (assoc ρ σ τ).hom (𝟙 υ) ≫ (assoc ρ (σ.comp τ) υ).hom ≫
      tensorHom (𝟙 ρ) (assoc σ τ υ).hom =
    (assoc (ρ.comp σ) τ υ).hom ≫ (assoc ρ σ (τ.comp υ)).hom := by
  simp only [assoc, renameIso, rename_one, tensorHom_rename, rename_comp]
  exact rename_comp _ _ _ _

private theorem triangle (ρ σ : AmplifiedEnd k A) :
    (assoc ρ (AmplifiedEnd.id k A) σ).hom ≫
      tensorHom (𝟙 ρ) (renameIso (leftUnitEquiv σ) (leftUnitEquiv_apply σ)).hom =
    tensorHom (renameIso (rightUnitEquiv ρ) (rightUnitEquiv_apply ρ)).hom (𝟙 σ) := by
  simp only [assoc, renameIso, rename_one, tensorHom_rename, rename_comp]
  rfl

end Rename

/-- The **monoidal category of amplified endomorphisms** of an algebra `A`: the product of `ρ` and
`σ` is the composite `σ ∘ ρ`, the unit is the identity of `A`, and the product of two intertwiners
`t : ρ → ρ'` and `s : σ → σ'` has at `(i, m)` and `(j, n)` the entry at `m` and `n` of
`σ'(tᵢⱼ) s = s σ(tᵢⱼ)`. The associativity and unit isomorphisms only rename the indices.

See more: standard textbooks
Convention: the first factor is applied first, so that bimodules multiply in the same order. -/
instance monoidal : MonoidalCategory (AmplifiedEnd k A) where
  tensorObj := comp
  tensorUnit := AmplifiedEnd.id k A
  tensorHom := tensorHom
  whiskerLeft ρ _ _ s := tensorHom (𝟙 ρ) s
  whiskerRight t σ := tensorHom t (𝟙 σ)
  associator := assoc
  leftUnitor ρ := renameIso (leftUnitEquiv ρ) (leftUnitEquiv_apply ρ)
  rightUnitor ρ := renameIso (rightUnitEquiv ρ) (rightUnitEquiv_apply ρ)
  tensorHom_def t s := by rw [tensorHom_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id := id_tensorHom_id
  tensorHom_comp_tensorHom := tensorHom_comp
  whiskerLeft_id := id_tensorHom_id
  id_whiskerRight := id_tensorHom_id
  associator_naturality := assoc_naturality
  leftUnitor_naturality {ρ σ} t := by
    refine comp_rename _ _ _ (fun _ _ _ => rfl) _ (fun _ _ _ => rfl) fun i j => ?_
    exact (congrFun (congrFun t.2.2 i.2) j.2).symm
  rightUnitor_naturality {ρ σ} t := by
    refine comp_rename _ _ _ (fun _ _ _ => rfl) _ (fun _ _ _ => rfl) fun i j => ?_
    show t.1 i.1 j.1 = ∑ _ : Unit, t.1 i.1 j.1 * 1
    rw [Finset.univ_unique, Finset.sum_singleton, mul_one]
  pentagon := pentagon
  triangle := triangle

end Published2.AmplifiedEnd
