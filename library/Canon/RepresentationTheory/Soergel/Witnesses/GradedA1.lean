import Canon.RepresentationTheory.Coxeter.Realization.Sanity
import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# The graded Bott–Samelson category of `A₁`, localized at the root

For `A₁` over `ℚ` (`𝔥 = ℚ`, `α = 2x`, `R = ℚ[x]`, `s(x) = -x`) put `L = ℚ[T, T⁻¹] = R[α⁻¹]`,
graded with `T` in degree `2`.  Over `L` the Bott–Samelson bimodule `B_s^{⊗ n}` is the sum of
the `2ⁿ` standard bimodules `L_{s^{|e|}}`, `e ∈ {0,1}ⁿ`, so that a map `B_s^{⊗ m} → B_s^{⊗ n}`
is a matrix over `L` indexed by `{0,1}ⁿ × {0,1}ᵐ` that vanishes off the pairs of equal parity,
composed by matrix multiplication and tensored by the Kronecker product twisted by `s`.  The
maps of degree `d` are the matrices with entries in `L_{d + n - m}`; the Hom spaces are the
direct sums of these.  This file builds that category `Obj` with its grading, the dots, the
trivalent vertices and the boxes, proves the one-colour relations between them and computes
their degrees, with no reference to the diagrammatic presentation: the tests of the generators
of the presentation are stated on it.
-/

open Module CategoryTheory MonoidalCategory

noncomputable section

namespace CoxeterMatrix.Realization.GradedA1

/-- `L = ℚ[T, T⁻¹]`. -/
abbrev L : Type := LaurentPolynomial ℚ

/-- The character `n ↦ (-1)^n T^n`. -/
def sgnT : Multiplicative ℤ →* L where
  toFun n := ((-1 : ℚ) ^ (Multiplicative.toAdd n)) • LaurentPolynomial.T (Multiplicative.toAdd n)
  map_one' := by simp [LaurentPolynomial.T_zero]
  map_mul' a b := by
    simp only [toAdd_mul, LaurentPolynomial.T_add, smul_mul_smul_comm]
    rw [zpow_add₀ (by norm_num)]

/-- The reflection `σ : T ↦ -T` of `L`. -/
def σ : L →ₐ[ℚ] L := AddMonoidAlgebra.lift ℚ L ℤ sgnT

theorem σ_single (n : ℤ) (c : ℚ) :
    σ (AddMonoidAlgebra.single n c) = c • (((-1 : ℚ) ^ n) • LaurentPolynomial.T n) := by
  rw [σ, AddMonoidAlgebra.lift_single]
  rfl

theorem σ_σ (p : L) : σ (σ p) = p := by
  have : σ.comp σ = AlgHom.id ℚ L := by
    apply AddMonoidAlgebra.algHom_ext
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [σ_single, one_smul, map_smul]
    change (-1 : ℚ) ^ n • σ (AddMonoidAlgebra.single n 1) = _
    rw [σ_single, one_smul, smul_smul, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_smul]
    rfl
    case single_zero_left => exact Subsingleton.elim _ _
  exact congrArg (fun φ : L →ₐ[ℚ] L ↦ φ p) this

/-- `n ↦ 2n`: `T^n` has degree `2n`. -/
def dbl : ℤ →+ ℤ := (2 : ℤ) • AddMonoidHom.id ℤ

/-- The homogeneous elements of degree `j` of `L`. -/
abbrev grL (j : ℤ) : Submodule ℚ L := AddMonoidAlgebra.gradeBy ℚ dbl j

theorem grL_isInternal : DirectSum.IsInternal grL := AddMonoidAlgebra.gradeBy.isInternal dbl

theorem mul_mem_grL {i j : ℤ} {a b : L} (ha : a ∈ grL i) (hb : b ∈ grL j) :
    a * b ∈ grL (i + j) :=
  SetLike.GradedMul.mul_mem ha hb

theorem single_mem_grL (n : ℤ) (c : ℚ) : AddMonoidAlgebra.single n c ∈ grL (2 * n) := by
  have h : dbl n = 2 * n := by simp [dbl]
  rw [← h]
  exact AddMonoidAlgebra.single_mem_gradeBy _ _ _

theorem one_mem_grL : (1 : L) ∈ grL 0 := by
  have h := single_mem_grL 0 1
  rw [mul_zero] at h
  exact h

theorem σ_coeff (p : L) (n : ℤ) : (σ p).coeff n = (-1 : ℚ) ^ n * p.coeff n := by
  induction p using AddMonoidAlgebra.induction_on with
  | of m =>
    change (σ (AddMonoidAlgebra.single m 1)).coeff n =
      (-1 : ℚ) ^ n * (AddMonoidAlgebra.single m (1 : ℚ)).coeff n
    rw [σ_single, one_smul]
    change (((-1 : ℚ) ^ m) • AddMonoidAlgebra.single m (1 : ℚ)).coeff n = _
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    classical
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [h, mul_one]
    · rw [mul_zero]
  | add x y hx hy => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      mul_add]
  | smul r x hx => simp only [map_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hx,
      smul_eq_mul]; ring

theorem σ_mem {j : ℤ} {p : L} (hp : p ∈ grL j) : σ p ∈ grL j := by
  intro n hn
  apply hp n
  rw [Finsupp.mem_support_iff] at hn ⊢
  rw [σ_coeff] at hn
  exact right_ne_zero_of_mul hn

/-- The subexpressions `e ∈ {0,1}^n` of `B_s^n`. -/
abbrev Idx (n : ℕ) : Type := Fin n → Bool

/-- The parity of `e`: the element `s^{|e|}` of `W = {1, s}`. -/
def par {n : ℕ} (e : Idx n) : ZMod 2 := ∑ i, if e i then 1 else 0

/-- The action of `s^p` on `L`. -/
def tw (p : ZMod 2) : L →ₐ[ℚ] L := if p = 0 then AlgHom.id ℚ L else σ

theorem tw_zero (x : L) : tw 0 x = x := by simp [tw]

theorem tw_one (x : L) : tw 1 x = σ x := by simp [tw]

theorem tw_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p; decide

theorem tw_add (p q : ZMod 2) (x : L) : tw (p + q) x = tw p (tw q x) := by
  rcases tw_cases p with rfl | rfl <;> rcases tw_cases q with rfl | rfl
  · simp [tw_zero]
  · simp [tw_zero]
  · simp [tw_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, tw_zero, tw_one, tw_one, σ_σ]

theorem tw_mem {j : ℤ} (p : ZMod 2) {x : L} (hx : x ∈ grL j) : tw p x ∈ grL j := by
  rcases tw_cases p with rfl | rfl
  · rwa [tw_zero]
  · rw [tw_one]; exact σ_mem hx

/-- The first `m` letters of `e ∈ {0,1}^{m+n}`. -/
def lft {m n : ℕ} (e : Idx (m + n)) : Idx m := fun i ↦ e (Fin.castAdd n i)

/-- The last `n` letters of `e ∈ {0,1}^{m+n}`. -/
def rgt {m n : ℕ} (e : Idx (m + n)) : Idx n := fun i ↦ e (Fin.natAdd m i)

@[simp] theorem lft_append {m n : ℕ} (a : Idx m) (b : Idx n) : lft (Fin.append a b) = a :=
  funext fun i ↦ Fin.append_left a b i

@[simp] theorem rgt_append {m n : ℕ} (a : Idx m) (b : Idx n) : rgt (Fin.append a b) = b :=
  funext fun i ↦ Fin.append_right a b i

theorem append_lft_rgt {m n : ℕ} (e : Idx (m + n)) : Fin.append (lft e) (rgt e) = e :=
  Fin.append_castAdd_natAdd

theorem eq_iff_lft_rgt {m n : ℕ} (e f : Idx (m + n)) : e = f ↔ lft e = lft f ∧ rgt e = rgt f := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    rw [← append_lft_rgt e, ← append_lft_rgt f, h₁, h₂]

/-- `{0,1}^m × {0,1}^n ≃ {0,1}^{m+n}`. -/
def appendEquiv (m n : ℕ) : Idx m × Idx n ≃ Idx (m + n) where
  toFun p := Fin.append p.1 p.2
  invFun e := (lft e, rgt e)
  left_inv p := by simp
  right_inv e := append_lft_rgt e

theorem sum_append {m n : ℕ} (F : Idx (m + n) → L) :
    ∑ e, F e = ∑ a : Idx m, ∑ b : Idx n, F (Fin.append a b) := by
  rw [← Fintype.sum_prod_type', ← (appendEquiv m n).sum_comp]
  rfl

theorem par_eq {m n : ℕ} (e : Idx (m + n)) : par e = par (lft e) + par (rgt e) := by
  simp only [par, Fin.sum_univ_add, lft, rgt]
  rfl

/-- The morphisms `B_s^m → B_s^n`: matrices `(A_{f,e})` with `A_{f,e} = 0` unless
`s^{|f|} = s^{|e|}`. -/
def homSub (m n : ℕ) : Submodule ℚ (Idx n → Idx m → L) where
  carrier := {A | ∀ f e, par f ≠ par e → A f e = 0}
  add_mem' ha hb f e h := by simp [ha f e h, hb f e h]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA f e h := by simp [hA f e h]

/-- The Bott–Samelson word `B_s^n` of `A₁`. -/
@[ext]
structure Obj where
  /-- The length `n`. -/
  n : ℕ

instance : Category Obj where
  Hom X Y := homSub X.n Y.n
  id X := ⟨fun f e ↦ if f = e then 1 else 0, fun f e h ↦ by
    show (if f = e then (1 : L) else 0) = 0
    rw [if_neg]
    rintro rfl
    exact h rfl⟩
  comp {X Y Z} A B := ⟨fun g e ↦ ∑ f, B.1 g f * A.1 f e, fun g e h ↦ by
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    by_cases hgf : par g = par f
    · rw [A.2 f e (hgf ▸ h), mul_zero]
    · rw [B.2 g f hgf, zero_mul]⟩
  id_comp A := Subtype.ext <| funext fun g ↦ funext fun e ↦ by
    simp
  comp_id A := Subtype.ext <| funext fun g ↦ funext fun e ↦ by
    simp
  assoc A B C := Subtype.ext <| funext fun g ↦ funext fun e ↦ by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

namespace Obj

/-- The matrix of a morphism. -/
abbrev v {X Y : Obj} (A : X ⟶ Y) : Idx Y.n → Idx X.n → L := (show homSub X.n Y.n from A).1

theorem v_supp {X Y : Obj} (A : X ⟶ Y) {f : Idx Y.n} {e : Idx X.n} (h : par f ≠ par e) :
    v A f e = 0 :=
  (show homSub X.n Y.n from A).2 f e h

theorem hom_ext {X Y : Obj} {A B : X ⟶ Y} (h : ∀ f e, v A f e = v B f e) : A = B :=
  Subtype.ext <| funext fun f ↦ funext fun e ↦ h f e

@[simp] theorem id_v (X : Obj) (f e : Idx X.n) : v (𝟙 X) f e = if f = e then 1 else 0 := rfl

@[simp] theorem comp_v {X Y Z : Obj} (A : X ⟶ Y) (B : Y ⟶ Z) (g : Idx Z.n) (e : Idx X.n) :
    v (A ≫ B) g e = ∑ f, v B g f * v A f e := rfl

/-- A matrix as a morphism. -/
def ofMat {X Y : Obj} (A : Idx Y.n → Idx X.n → L) (hA : ∀ f e, par f ≠ par e → A f e = 0) :
    X ⟶ Y := ⟨A, hA⟩

@[simp] theorem ofMat_v {X Y : Obj} (A : Idx Y.n → Idx X.n → L)
    (hA : ∀ f e, par f ≠ par e → A f e = 0) (f e) : v (ofMat (X := X) (Y := Y) A hA) f e = A f e :=
  rfl

end Obj

namespace Obj

theorem eqToHom_v {X Y : Obj} (h : X = Y) (f : Idx Y.n) (e : Idx X.n) :
    v (eqToHom h) f e = if (fun i ↦ f (Fin.cast (congrArg Obj.n h) i)) = e then 1 else 0 := by
  subst h; rfl

theorem comp_eqToHom_v {X Y Z : Obj} (A : X ⟶ Y) (h : Y = Z) (g : Idx Z.n) (e : Idx X.n) :
    v (A ≫ eqToHom h) g e = v A (fun i ↦ g (Fin.cast (congrArg Obj.n h) i)) e := by
  subst h; simp

theorem eqToHom_comp_v {X Y Z : Obj} (h : X = Y) (A : Y ⟶ Z) (g : Idx Z.n) (e : Idx X.n) :
    v (eqToHom h ≫ A) g e = v A g (fun i ↦ e (Fin.cast (congrArg Obj.n h).symm i)) := by
  subst h; simp

/-- The twisted Kronecker product `(A ⊗ B)_{(f,f'),(e,e')} = A_{f,e} · s^{|e|}(B_{f',e'})`. -/
def tensorHomM {X₁ Y₁ X₂ Y₂ : Obj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    (⟨X₁.n + X₂.n⟩ : Obj) ⟶ ⟨Y₁.n + Y₂.n⟩ :=
  ofMat (fun f e ↦ v A (lft f) (lft e) * tw (par (lft e)) (v B (rgt f) (rgt e))) fun f e h ↦ by
    by_cases h₁ : par (lft f) = par (lft e)
    · have h₂ : par (rgt f) ≠ par (rgt e) := fun h₂ ↦ h (by rw [par_eq, par_eq, h₁, h₂])
      rw [v_supp B h₂, map_zero, mul_zero]
    · rw [v_supp A h₁, zero_mul]

@[simp] theorem tensorHomM_v {X₁ Y₁ X₂ Y₂ : Obj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) f e :
    v (tensorHomM A B) f e = v A (lft f) (lft e) * tw (par (lft e)) (v B (rgt f) (rgt e)) := rfl

theorem tensorHomM_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj} (A₁ : X₁ ⟶ Y₁) (B₁ : X₂ ⟶ Y₂)
    (A₂ : Y₁ ⟶ Z₁) (B₂ : Y₂ ⟶ Z₂) :
    tensorHomM A₁ B₁ ≫ tensorHomM A₂ B₂ = tensorHomM (A₁ ≫ A₂) (B₁ ≫ B₂) := by
  refine hom_ext fun g e ↦ ?_
  rw [comp_v, sum_append, tensorHomM_v, comp_v, comp_v, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [tensorHomM_v, lft_append, rgt_append, map_mul]
  by_cases ha : par a = par (lft e)
  · rw [ha]; ring
  · rw [v_supp A₁ ha]; ring

theorem tensorHomM_id (X Y : Obj) : tensorHomM (𝟙 X) (𝟙 Y) = 𝟙 (⟨X.n + Y.n⟩ : Obj) := by
  refine hom_ext fun f e ↦ ?_
  rw [tensorHomM_v, id_v, id_v, id_v]
  by_cases hfe : f = e
  · subst hfe; simp
  · rw [if_neg hfe]
    rw [eq_iff_lft_rgt] at hfe
    by_cases h₁ : lft f = lft e
    · rw [if_neg (fun h₂ ↦ hfe ⟨h₁, h₂⟩)]; simp
    · rw [if_neg h₁, zero_mul]

theorem tensorHomM_eqToHom_id {X X' : Obj} (h : X = X') (Y : Obj) :
    tensorHomM (eqToHom h) (𝟙 Y) = eqToHom (by rw [h]) := by
  subst h; rw [eqToHom_refl, tensorHomM_id, eqToHom_refl]

theorem tensorHomM_id_eqToHom (X : Obj) {Y Y' : Obj} (h : Y = Y') :
    tensorHomM (𝟙 X) (eqToHom h) = eqToHom (by rw [h]) := by
  subst h; rw [eqToHom_refl, tensorHomM_id, eqToHom_refl]

section Cast

variable {m n p : ℕ}

@[simp] theorem lft_lft_cast (h : m + n + p = m + (n + p)) (g : Idx (m + (n + p))) :
    lft (lft (fun i ↦ g (Fin.cast h i))) = lft g := by
  funext i; simp only [lft]; congr 1

@[simp] theorem rgt_lft_cast (h : m + n + p = m + (n + p)) (g : Idx (m + (n + p))) :
    rgt (lft (fun i ↦ g (Fin.cast h i))) = lft (rgt g) := by
  funext i; simp only [lft, rgt]; congr 1

@[simp] theorem rgt_cast (h : m + n + p = m + (n + p)) (g : Idx (m + (n + p))) :
    rgt (fun i ↦ g (Fin.cast h i)) = rgt (rgt g) := by
  funext i; simp only [rgt]; congr 1; ext; simp; omega

@[simp] theorem lft_cast' (h : m + (n + p) = m + n + p) (e : Idx (m + n + p)) :
    lft (fun i ↦ e (Fin.cast h i)) = lft (lft e) := by
  funext i; simp only [lft]; congr 1

@[simp] theorem lft_rgt_cast' (h : m + (n + p) = m + n + p) (e : Idx (m + n + p)) :
    lft (rgt (fun i ↦ e (Fin.cast h i))) = rgt (lft e) := by
  funext i; simp only [lft, rgt]; congr 1

@[simp] theorem rgt_rgt_cast' (h : m + (n + p) = m + n + p) (e : Idx (m + n + p)) :
    rgt (rgt (fun i ↦ e (Fin.cast h i))) = rgt e := by
  funext i; simp only [rgt]; congr 1; ext; simp; omega

theorem rgt_zero_cast (h : m + n = n) (hm : m = 0) (g : Idx n) :
    rgt (fun i ↦ g (Fin.cast h i)) = g := by
  subst hm; funext i; simp only [rgt]; congr 1; ext; simp

theorem rgt_zero (h : m + n = n) (hm : m = 0) (e : Idx (m + n)) :
    rgt e = fun i ↦ e (Fin.cast h.symm i) := by
  subst hm; funext i; simp only [rgt]; congr 1; ext; simp

theorem lft_zero_cast (h : n + m = n) (g : Idx n) :
    lft (fun i ↦ g (Fin.cast h i)) = g := by
  funext i; simp only [lft]; congr 1

theorem lft_zero (h : n + m = n) (e : Idx (n + m)) :
    lft e = fun i ↦ e (Fin.cast h.symm i) := by
  funext i; simp only [lft]; congr 1

theorem par_zero (hm : m = 0) (e : Idx m) : par e = 0 := by subst hm; simp [par]

theorem idx_zero (hm : m = 0) (e f : Idx m) : e = f := by
  subst hm; exact funext fun i ↦ i.elim0

end Cast

instance : MonoidalCategoryStruct Obj where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft X _ _ B := tensorHomM (𝟙 X) B
  whiskerRight A Y := tensorHomM A (𝟙 Y)
  tensorHom A B := tensorHomM A B
  tensorUnit := ⟨0⟩
  associator _ _ _ := eqToIso (Obj.ext (Nat.add_assoc _ _ _))
  leftUnitor _ := eqToIso (Obj.ext (Nat.zero_add _))
  rightUnitor _ := eqToIso (Obj.ext (Nat.add_zero _))

@[simp] theorem tensorObj_n (X Y : Obj) : (X ⊗ Y).n = X.n + Y.n := rfl

@[simp] theorem tensorUnit_n : (𝟙_ Obj).n = 0 := rfl

theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : Obj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    A ⊗ₘ B = tensorHomM A B := rfl

theorem whiskerLeft_eq (X : Obj) {Y Y' : Obj} (B : Y ⟶ Y') : X ◁ B = tensorHomM (𝟙 X) B := rfl

theorem whiskerRight_eq {X X' : Obj} (A : X ⟶ X') (Y : Obj) : A ▷ Y = tensorHomM A (𝟙 Y) := rfl

theorem associator_hom_eq (X Y Z : Obj) :
    (α_ X Y Z).hom = eqToHom (Obj.ext (Nat.add_assoc _ _ _)) := rfl

theorem associator_inv_eq (X Y Z : Obj) :
    (α_ X Y Z).inv = eqToHom (Obj.ext (Nat.add_assoc _ _ _).symm) := rfl

theorem leftUnitor_hom_eq (X : Obj) : (λ_ X).hom = eqToHom (Obj.ext (Nat.zero_add _)) := rfl

theorem leftUnitor_inv_eq (X : Obj) :
    (λ_ X).inv = eqToHom (Obj.ext (Nat.zero_add _).symm) := rfl

theorem rightUnitor_hom_eq (X : Obj) : (ρ_ X).hom = eqToHom (Obj.ext (Nat.add_zero _)) := rfl

theorem rightUnitor_inv_eq (X : Obj) :
    (ρ_ X).inv = eqToHom (Obj.ext (Nat.add_zero _).symm) := rfl

instance : MonoidalCategory Obj where
  tensorHom_def A B := by
    rw [tensorHom_eq, whiskerRight_eq, whiskerLeft_eq, tensorHomM_comp, Category.comp_id,
      Category.id_comp]
  id_tensorHom_id X Y := tensorHomM_id X Y
  tensorHom_comp_tensorHom A₁ B₁ A₂ B₂ := tensorHomM_comp A₁ B₁ A₂ B₂
  whiskerLeft_id X Y := tensorHomM_id X Y
  id_whiskerRight X Y := tensorHomM_id X Y
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} A B C := by
    refine hom_ext fun g e ↦ ?_
    rw [associator_hom_eq, associator_hom_eq, comp_eqToHom_v, eqToHom_comp_v, tensorHom_eq,
      tensorHom_eq, tensorHom_eq, tensorHom_eq, tensorHomM_v, tensorHomM_v, tensorHomM_v,
      tensorHomM_v]
    erw [lft_lft_cast, rgt_lft_cast, rgt_cast, lft_cast', lft_rgt_cast', rgt_rgt_cast']
    rw [map_mul, ← tw_add, ← par_eq]
    ring
  leftUnitor_naturality {X Y} A := by
    refine hom_ext fun g e ↦ ?_
    rw [leftUnitor_hom_eq, leftUnitor_hom_eq, comp_eqToHom_v, eqToHom_comp_v, whiskerLeft_eq,
      tensorHomM_v]
    erw [rgt_zero_cast _ rfl, rgt_zero (Nat.zero_add _) rfl e, par_zero rfl, tw_zero, id_v,
      if_pos (idx_zero rfl _ _), one_mul]
  rightUnitor_naturality {X Y} A := by
    refine hom_ext fun g e ↦ ?_
    rw [rightUnitor_hom_eq, rightUnitor_hom_eq, comp_eqToHom_v, eqToHom_comp_v, whiskerRight_eq,
      tensorHomM_v]
    erw [lft_zero_cast, lft_zero (Nat.add_zero _) e, id_v, if_pos (idx_zero rfl _ _),
      map_one, mul_one]
  pentagon W X Y Z := by
    rw [associator_hom_eq, associator_hom_eq, associator_hom_eq, associator_hom_eq,
      associator_hom_eq, whiskerRight_eq, whiskerLeft_eq, tensorHomM_eqToHom_id,
      tensorHomM_id_eqToHom, eqToHom_trans, eqToHom_trans, eqToHom_trans]
  triangle X Y := by
    rw [associator_hom_eq, whiskerRight_eq, whiskerLeft_eq, rightUnitor_hom_eq, leftUnitor_hom_eq,
      tensorHomM_eqToHom_id, tensorHomM_id_eqToHom, eqToHom_trans]

end Obj

namespace Obj

instance : Preadditive Obj where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X.n Y.n))
  add_comp _ _ _ A A' B := hom_ext fun g e ↦ by
    show ∑ f, v B g f * (v A f e + v A' f e) = ∑ f, v B g f * v A f e + ∑ f, v B g f * v A' f e
    rw [← Finset.sum_add_distrib]; simp only [mul_add]
  comp_add _ _ _ A B B' := hom_ext fun g e ↦ by
    show ∑ f, (v B g f + v B' g f) * v A f e = ∑ f, v B g f * v A f e + ∑ f, v B' g f * v A f e
    rw [← Finset.sum_add_distrib]; simp only [add_mul]

instance : Linear ℚ Obj where
  homModule X Y := inferInstanceAs (Module ℚ (homSub X.n Y.n))
  smul_comp _ _ _ c A B := hom_ext fun g e ↦ by
    show ∑ f, v B g f * (c • v A f e) = c • ∑ f, v B g f * v A f e
    rw [Finset.smul_sum]; simp only [mul_smul_comm]
  comp_smul _ _ _ A c B := hom_ext fun g e ↦ by
    show ∑ f, (c • v B g f) * v A f e = c • ∑ f, v B g f * v A f e
    rw [Finset.smul_sum]; simp only [smul_mul_assoc]

@[simp] theorem add_v {X Y : Obj} (A B : X ⟶ Y) (f e) : v (A + B) f e = v A f e + v B f e := rfl

@[simp] theorem zero_v' {X Y : Obj} (f e) : v (0 : X ⟶ Y) f e = 0 := rfl

@[simp] theorem smul_v {X Y : Obj} (c : ℚ) (A : X ⟶ Y) (f e) : v (c • A) f e = c • v A f e := rfl

instance : MonoidalPreadditive Obj where
  whiskerLeft_zero := hom_ext fun f e ↦ by
    show _ * tw _ 0 = 0; rw [map_zero, mul_zero]
  zero_whiskerRight := hom_ext fun f e ↦ by
    show (0 : L) * _ = 0; rw [zero_mul]
  whiskerLeft_add _ _ := hom_ext fun f e ↦ by
    simp only [whiskerLeft_eq, tensorHomM_v, add_v, map_add, mul_add]
  add_whiskerRight _ _ := hom_ext fun f e ↦ by
    simp only [whiskerRight_eq, tensorHomM_v, add_v, add_mul]

instance : MonoidalLinear ℚ Obj where
  whiskerLeft_smul _ _ _ c B := hom_ext fun f e ↦ by
    simp only [whiskerLeft_eq, tensorHomM_v, smul_v, map_smul, mul_smul_comm]
  smul_whiskerRight _ _ _ c A := hom_ext fun f e ↦ by
    simp only [whiskerRight_eq, tensorHomM_v, smul_v, smul_mul_assoc]

/-- The degree-`d` maps `X → Y`. -/
def degM (X Y : Obj) (d : ℤ) : Submodule ℚ (X ⟶ Y) where
  carrier := {A | ∀ f e, v A f e ∈ grL (d + Y.n - X.n)}
  add_mem' ha hb f e := Submodule.add_mem _ (ha f e) (hb f e)
  zero_mem' _ _ := Submodule.zero_mem _
  smul_mem' c _ hA f e := Submodule.smul_mem _ c (hA f e)

theorem id_mem_degM (X : Obj) : 𝟙 X ∈ degM X X 0 := fun f e ↦ by
  rw [id_v, show (0 : ℤ) + X.n - X.n = 0 by ring]
  split_ifs
  · exact one_mem_grL
  · exact Submodule.zero_mem _

theorem comp_mem_degM {X Y Z : Obj} {d d' : ℤ} {A : X ⟶ Y} {B : Y ⟶ Z} (hA : A ∈ degM X Y d)
    (hB : B ∈ degM Y Z d') : A ≫ B ∈ degM X Z (d + d') := fun g e ↦ by
  rw [comp_v]
  refine Submodule.sum_mem _ fun f _ ↦ ?_
  have h := mul_mem_grL (hB g f) (hA f e)
  rwa [show d' + Z.n - Y.n + (d + Y.n - X.n) = d + d' + Z.n - X.n by ring] at h

/-- The entry `(f, e)` of a matrix, as a linear map. -/
def ev {X Y : Obj} (f : Idx Y.n) (e : Idx X.n) : (X ⟶ Y) →ₗ[ℚ] L where
  toFun A := v A f e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The matrix with the single entry `x` at `(f, e)` (if `s^{|f|} = s^{|e|}`). -/
def unitMat {X Y : Obj} (f : Idx Y.n) (e : Idx X.n) : L →ₗ[ℚ] (X ⟶ Y) where
  toFun x := ofMat (X := X) (Y := Y)
    (fun f' e' ↦ if f' = f ∧ e' = e ∧ par f = par e then x else 0) fun f' e' h ↦ by
      rw [if_neg]
      rintro ⟨rfl, rfl, h'⟩
      exact h h'
  map_add' x y := hom_ext fun f' e' ↦ by
    simp only [ofMat_v, add_v]
    split_ifs <;> simp
  map_smul' c x := hom_ext fun f' e' ↦ by
    simp only [ofMat_v, smul_v, RingHom.id_apply]
    split_ifs <;> simp

theorem isInternal_degM (X Y : Obj) : DirectSum.IsInternal (degM X Y) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  have hL := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top grL).1 grL_isInternal
  constructor
  · intro d
    rw [Submodule.disjoint_def]
    intro A hA hA'
    refine hom_ext fun f e ↦ ?_
    have key : ev f e A ∈ ⨆ (j : ℤ) (_ : j ≠ d + Y.n - X.n), grL j := by
      have h1 := Submodule.mem_map_of_mem (f := ev f e) hA'
      simp only [Submodule.map_iSup] at h1
      have hle : (⨆ (j : ℤ) (_ : j ≠ d), Submodule.map (ev f e) (degM X Y j)) ≤
          ⨆ (j : ℤ) (_ : j ≠ d + Y.n - X.n), grL j := by
        refine iSup₂_le fun j hj ↦ ?_
        refine le_iSup₂_of_le (f := fun (j' : ℤ) (_ : j' ≠ d + Y.n - X.n) ↦ grL j')
          (j + Y.n - X.n) (fun h ↦ hj (by linarith)) ?_
        exact Submodule.map_le_iff_le_comap.2 fun B hB ↦ hB f e
      exact hle h1
    exact Submodule.disjoint_def.1 (hL.1 (d + Y.n - X.n)) _ (hA f e) key
  · refine eq_top_iff.2 fun A _ ↦ ?_
    have hA : A = ∑ f, ∑ e, unitMat f e (v A f e) := by
      refine hom_ext fun f' e' ↦ ?_
      have hs : ∀ (B : Idx Y.n → Idx X.n → (X ⟶ Y)),
          v (∑ f, ∑ e, B f e) f' e' = ∑ f, ∑ e, v (B f e) f' e' := by
        intro B
        change ev f' e' (∑ f, ∑ e, B f e) = ∑ f, ∑ e, ev f' e' (B f e)
        simp only [map_sum]
      rw [hs]
      simp only [unitMat, LinearMap.coe_mk, AddHom.coe_mk, ofMat_v]
      rw [Finset.sum_eq_single f', Finset.sum_eq_single e']
      · by_cases hp : par f' = par e'
        · simp [hp]
        · simp [hp, v_supp A hp]
      · intro e _ he; simp [Ne.symm he]
      · simp
      · intro f _ hf; refine Finset.sum_eq_zero fun e _ ↦ ?_; simp [Ne.symm hf]
      · simp
    rw [hA]
    refine Submodule.sum_mem _ fun f _ ↦ Submodule.sum_mem _ fun e _ ↦ ?_
    have hx : v A f e ∈ ⨆ j, grL j := hL.2 ▸ Submodule.mem_top
    have h1 := Submodule.mem_map_of_mem (f := unitMat f e) hx
    rw [Submodule.map_iSup] at h1
    have hle : (⨆ j, Submodule.map (unitMat f e) (grL j)) ≤ ⨆ j, degM X Y j := by
      refine iSup_le fun j ↦ ?_
      refine le_iSup_of_le (j - Y.n + X.n) (Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_)
      exact fun f' e' ↦ (show (if f' = f ∧ e' = e ∧ par f = par e then x else 0) ∈ _ by
        rw [show j - Y.n + X.n + Y.n - X.n = j by ring]
        split_ifs
        · exact hx
        · exact Submodule.zero_mem _)
    exact hle h1

end Obj

namespace Obj

theorem eqToHom_mem_degM {X Y : Obj} (h : X = Y) : eqToHom h ∈ degM X Y 0 := by
  subst h; exact id_mem_degM X

theorem tensorHom_mem_degM {X Y X' Y' : Obj} {d d' : ℤ} {A : X ⟶ Y} {B : X' ⟶ Y'}
    (hA : A ∈ degM X Y d) (hB : B ∈ degM X' Y' d') :
    A ⊗ₘ B ∈ degM (X ⊗ X') (Y ⊗ Y') (d + d') := fun f e ↦ by
  show v A (lft f) (lft e) * tw _ (v B (rgt f) (rgt e)) ∈ grL _
  have h := mul_mem_grL (hA (lft f) (lft e)) (tw_mem (par (lft e)) (hB (rgt f) (rgt e)))
  convert h using 2
  simp only [tensorObj_n]; push_cast; ring

theorem associator_mem_degM (X Y Z : Obj) :
    (α_ X Y Z).hom ∈ degM _ _ 0 ∧ (α_ X Y Z).inv ∈ degM _ _ 0 :=
  ⟨by rw [associator_hom_eq]; exact eqToHom_mem_degM _,
    by rw [associator_inv_eq]; exact eqToHom_mem_degM _⟩

theorem unitors_mem_degM (X : Obj) : (λ_ X).hom ∈ degM _ _ 0 ∧ (λ_ X).inv ∈ degM _ _ 0 ∧
    (ρ_ X).hom ∈ degM _ _ 0 ∧ (ρ_ X).inv ∈ degM _ _ 0 :=
  ⟨by rw [leftUnitor_hom_eq]; exact eqToHom_mem_degM _,
    by rw [leftUnitor_inv_eq]; exact eqToHom_mem_degM _,
    by rw [rightUnitor_hom_eq]; exact eqToHom_mem_degM _,
    by rw [rightUnitor_inv_eq]; exact eqToHom_mem_degM _⟩

/-- A non-zero map has at most one degree. -/
theorem eq_of_mem_degM {X Y : Obj} {d d' : ℤ} {A : X ⟶ Y} (hd : A ∈ degM X Y d)
    (hd' : A ∈ degM X Y d') (hA : A ≠ 0) : d = d' := by
  by_contra hne
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (isInternal_degM X Y)).1
  exact hA (Submodule.disjoint_def.1 (hind.pairwiseDisjoint hne) A hd hd')

end Obj


theorem sum_idx1 (F : Idx 1 → L) : ∑ a, F a = F (fun _ ↦ true) + F (fun _ ↦ false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

theorem sum_idx0 {m : ℕ} (hm : m = 0) (F : Idx m → L) : ∑ a, F a = F (fun i ↦ (hm ▸ i).elim0) := by
  subst hm
  exact Fintype.sum_subsingleton _ _

theorem idx1_eq (a : Idx 1) : a = fun _ ↦ a 0 := funext fun i ↦ by rw [Subsingleton.elim i 0]

theorem forall_idx1 (P : Idx 1 → Prop) : (∀ a, P a) ↔ ∀ b, P (fun _ ↦ b) :=
  ⟨fun h b ↦ h _, fun h a ↦ by rw [idx1_eq a]; exact h _⟩

theorem forall_append {m n : ℕ} (P : Idx (m + n) → Prop) :
    (∀ a, P a) ↔ ∀ a b, P (Fin.append a b) :=
  ⟨fun h a b ↦ h _, fun h a ↦ by rw [← append_lft_rgt a]; exact h _ _⟩

@[simp] theorem par_append {m n : ℕ} (a : Idx m) (b : Idx n) :
    par (Fin.append a b) = par a + par b := by
  rw [par_eq, lft_append, rgt_append]

@[simp] theorem par_const1 (b : Bool) : par (fun _ : Fin 1 ↦ b) = if b then 1 else 0 := by
  simp [par]

@[simp] theorem append_eq_append {m n : ℕ} (a a' : Idx m) (b b' : Idx n) :
    Fin.append a b = Fin.append a' b' ↔ a = a' ∧ b = b' := by
  rw [eq_iff_lft_rgt]; simp

@[simp] theorem const1_eq (b b' : Bool) : ((fun _ : Fin 1 ↦ b) = fun _ ↦ b') ↔ b = b' :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ h ▸ rfl⟩

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group := Sanity.csA1

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
abbrev realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ := Sanity.a1 ℚ

/-- `R = Sym(𝔥^*)` for `𝔥 = ℚ`. -/
abbrev Poly : Type := SymmetricAlgebra ℚ (Dual ℚ ℚ)

theorem polyAction_ι (s : Fin 1) (x : Dual ℚ ℚ) :
    realA1.polyAction cs₁ (cs₁.simple s) (SymmetricAlgebra.ι ℚ _ x) =
      -SymmetricAlgebra.ι ℚ _ x := by
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple]
  rw [← map_neg]
  congr 1
  ext
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, LinearMap.neg_apply]
  simp [realA1, Sanity.a1]
  ring

/-- `R → L`, a linear form `x` going to `x(1) T` (degree `2`). -/
def φ : Poly →ₐ[ℚ] L :=
  SymmetricAlgebra.lift (LinearMap.smulRight (Module.Dual.eval ℚ ℚ 1) (LaurentPolynomial.T 1))

theorem φ_ι (x : Dual ℚ ℚ) : φ (SymmetricAlgebra.ι ℚ _ x) = x 1 • LaurentPolynomial.T 1 := by
  simp [φ]

/-- The basis `{id}` of `𝔥^* = ℚ^*`. -/
def bD : Basis Unit ℚ (Dual ℚ ℚ) := (Basis.singleton Unit ℚ).dualBasis

theorem bD_one (i : Unit) : bD i 1 = 1 := by simp [bD]

theorem φ_eq : φ = Polynomial.toLaurentAlg.comp ((MvPolynomial.uniqueAlgEquiv ℚ Unit).toAlgHom.comp
    (SymmetricAlgebra.equivMvPolynomial bD).toAlgHom) := by
  apply SymmetricAlgebra.algHom_ext
  refine bD.ext fun i ↦ ?_
  show φ (SymmetricAlgebra.ι ℚ _ (bD i)) = Polynomial.toLaurent (MvPolynomial.uniqueAlgEquiv ℚ Unit
    (SymmetricAlgebra.equivMvPolynomial bD (SymmetricAlgebra.ι ℚ _ (bD i))))
  rw [φ_ι, bD_one, one_smul]
  rw [SymmetricAlgebra.equivMvPolynomial_ι_apply]
  show _ = Polynomial.toLaurent (MvPolynomial.eval₂ Polynomial.C (fun _ ↦ Polynomial.X)
    (MvPolynomial.X i))
  rw [MvPolynomial.eval₂_X]
  simp

theorem φ_injective : Function.Injective φ := by
  rw [φ_eq]
  exact Polynomial.toLaurent_injective.comp
    ((MvPolynomial.uniqueAlgEquiv ℚ Unit).injective.comp
      (SymmetricAlgebra.equivMvPolynomial bD).injective)

theorem φ_ps (f : Poly) : φ (realA1.polyAction cs₁ (cs₁.simple 0) f) = σ (φ f) := by
  have : φ.comp (realA1.polyAction cs₁ (cs₁.simple 0)) = σ.comp φ := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun x ↦ ?_
    show φ (realA1.polyAction cs₁ (cs₁.simple 0) (SymmetricAlgebra.ι ℚ _ x)) =
      σ (φ (SymmetricAlgebra.ι ℚ _ x))
    rw [polyAction_ι, map_neg, φ_ι, map_smul]
    change _ = x 1 • σ (AddMonoidAlgebra.single 1 1)
    rw [σ_single, zpow_one, neg_one_smul, one_smul, smul_neg]
  exact congrArg (fun ψ : Poly →ₐ[ℚ] L ↦ ψ f) this

theorem φ_ps' (s : Fin 1) (f : Poly) :
    φ (realA1.polyAction cs₁ (cs₁.simple s) f) = σ (φ f) := by
  rw [Subsingleton.elim s 0]; exact φ_ps f

/-- `α_s = 2T ∈ L`. -/
def αL : L := AddMonoidAlgebra.single 1 2

/-- `α_s⁻¹ = T⁻¹/2 ∈ L`. -/
def αLi : L := AddMonoidAlgebra.single (-1) (1 / 2)

theorem αL_mul_αLi : αL * αLi = 1 := by
  simp only [αL, αLi, AddMonoidAlgebra.single_mul_single]
  norm_num

theorem αLi_mul_αL : αLi * αL = 1 := by rw [mul_comm, αL_mul_αLi]

theorem σ_αL : σ αL = -αL := by
  rw [αL, σ_single, zpow_one, neg_one_smul, smul_neg]
  congr 1
  rw [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem σ_αLi : σ αLi = -αLi := by
  rw [αLi, σ_single, zpow_neg, zpow_one, inv_neg, inv_one, neg_one_smul, smul_neg]
  congr 1
  rw [LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem root_one : (realA1.root 0) 1 = 2 := by
  simp [realA1, Sanity.a1]

theorem φ_root : φ (SymmetricAlgebra.ι ℚ _ (realA1.root 0)) = αL := by
  rw [φ_ι, root_one, LaurentPolynomial.T, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rfl

theorem φ_root' (s : Fin 1) : φ (SymmetricAlgebra.ι ℚ _ (realA1.root s)) = αL := by
  rw [Subsingleton.elim s 0]; exact φ_root

theorem αL_mem : αL ∈ grL 2 := by
  have h := single_mem_grL 1 2
  rwa [mul_one] at h

theorem αLi_mem : αLi ∈ grL (-2) := by
  have h := single_mem_grL (-1) (1 / 2)
  rwa [show (2 : ℤ) * -1 = -2 by norm_num] at h

theorem φ_ι_mem (x : Dual ℚ ℚ) : φ (SymmetricAlgebra.ι ℚ _ x) ∈ grL 2 := by
  rw [φ_ι]
  have h := single_mem_grL 1 1
  rw [mul_one] at h
  exact Submodule.smul_mem _ _ h

theorem ι_ne_zero {x : Dual ℚ ℚ} (hx : x ≠ 0) : SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) x ≠ 0 :=
  fun h ↦ by
    have h1 : φ (SymmetricAlgebra.ι ℚ _ x) = 0 := by rw [h, map_zero]
    rw [φ_ι] at h1
    have hT : (LaurentPolynomial.T 1 : L) ≠ 0 := fun hT ↦ by
      have h2 : (LaurentPolynomial.T 1 : L) * LaurentPolynomial.T (-1) = 1 := by
        rw [← LaurentPolynomial.T_add]
        exact LaurentPolynomial.T_zero
      rw [hT, zero_mul] at h2
      exact zero_ne_one h2
    exact hx (LinearMap.ext_ring ((smul_eq_zero.1 h1).resolve_right hT))

theorem root_ne_zero (s : Fin 1) : SymmetricAlgebra.ι ℚ (Dual ℚ ℚ) (realA1.root s) ≠ 0 :=
  ι_ne_zero fun h ↦ by
    have h1 := congrArg (fun f : Dual ℚ ℚ ↦ f 1) h
    simp [realA1, Sanity.a1] at h1


namespace A1

open Obj

theorem tw_two (x : L) : tw 2 x = x := by
  rw [show (2 : ZMod 2) = 0 by decide, tw_zero]

@[simp] theorem lft_const {m n : ℕ} (b : Bool) : lft (fun _ : Fin (m + n) ↦ b) = fun _ ↦ b := rfl

@[simp] theorem rgt_const {m n : ℕ} (b : Bool) : rgt (fun _ : Fin (m + n) ↦ b) = fun _ ↦ b := rfl

theorem cases_idx1 (a : Idx 1) : ∃ b, a = fun _ ↦ b := ⟨a 0, idx1_eq a⟩

theorem cases_idx2 (a : Idx (1 + 1)) : ∃ b c : Bool, a = Fin.append (fun _ ↦ b) (fun _ ↦ c) := by
  obtain ⟨b, hb⟩ := cases_idx1 (lft a)
  obtain ⟨c, hc⟩ := cases_idx1 (rgt a)
  exact ⟨b, c, by rw [← hb, ← hc, append_lft_rgt]⟩

theorem cases_idx3 (a : Idx (1 + 1 + 1)) : ∃ b c d : Bool,
    a = Fin.append (Fin.append (fun _ ↦ b) (fun _ ↦ c)) (fun _ ↦ d) := by
  obtain ⟨b, c, hbc⟩ := cases_idx2 (lft a)
  obtain ⟨d, hd⟩ := cases_idx1 (rgt a)
  exact ⟨b, c, d, by rw [← hbc, ← hd, append_lft_rgt]⟩

theorem cases_idx3' (a : Idx (1 + (1 + 1))) : ∃ b c d : Bool,
    a = Fin.append (fun _ ↦ b) (Fin.append (fun _ ↦ c) (fun _ ↦ d)) := by
  obtain ⟨b, hb⟩ := cases_idx1 (lft a)
  obtain ⟨c, d, hcd⟩ := cases_idx2 (rgt a)
  exact ⟨b, c, d, by rw [← hb, ← hcd, append_lft_rgt]⟩

theorem append_cast_assoc {m n p : ℕ} (h : m + (n + p) = m + n + p) (a : Idx m)
    (b : Idx n) (c : Idx p) :
    (fun i ↦ Fin.append (Fin.append a b) c (Fin.cast h i)) = Fin.append a (Fin.append b c) := by
  rw [Fin.append_assoc]; rfl

theorem append_cast_assoc' {m n p : ℕ} (h : m + n + p = m + (n + p)) (a : Idx m)
    (b : Idx n) (c : Idx p) :
    (fun i ↦ Fin.append a (Fin.append b c) (Fin.cast h i)) = Fin.append (Fin.append a b) c := by
  rw [Fin.append_assoc]; funext i; simp

@[simp] theorem lft_append' {m n : ℕ} (a : Idx m) (b : Idx n) :
    lft (fun i ↦ Fin.append a b i) = a := lft_append a b

@[simp] theorem rgt_append' {m n : ℕ} (a : Idx m) (b : Idx n) :
    rgt (fun i ↦ Fin.append a b i) = b := rgt_append a b

@[simp] theorem lft_append_assoc (a b c : Idx 1) :
    @lft 1 (1 + 1) (Fin.append (Fin.append a b) c : Idx (1 + 1 + 1)) = a := by
  funext i; fin_cases i; rfl

@[simp] theorem rgt_append_assoc (a b c : Idx 1) :
    @rgt 1 (1 + 1) (Fin.append (Fin.append a b) c : Idx (1 + 1 + 1)) = Fin.append b c := by
  funext i; fin_cases i <;> rfl

@[simp] theorem lft_append_assoc' (a b c : Idx 1) :
    @lft (1 + 1) 1 (Fin.append a (Fin.append b c) : Idx (1 + (1 + 1))) = Fin.append a b := by
  funext i; fin_cases i <;> rfl

@[simp] theorem rgt_append_assoc' (a b c : Idx 1) :
    @rgt (1 + 1) 1 (Fin.append a (Fin.append b c) : Idx (1 + (1 + 1))) = c := by
  funext i; fin_cases i; rfl

@[simp] theorem lft_append_assoc_eta (a b c : Idx 1) :
    @lft 1 (1 + 1) (fun i ↦
      (Fin.append (Fin.append a b) c : Idx (1 + 1 + 1)) i) = a :=
  lft_append_assoc a b c

@[simp] theorem rgt_append_assoc_eta (a b c : Idx 1) :
    @rgt 1 (1 + 1) (fun i ↦
      (Fin.append (Fin.append a b) c : Idx (1 + 1 + 1)) i) = Fin.append b c :=
  rgt_append_assoc a b c

@[simp] theorem lft_append_assoc_eta' (a b c : Idx 1) :
    @lft (1 + 1) 1 (fun i ↦
      (Fin.append a (Fin.append b c) : Idx (1 + (1 + 1))) i) = Fin.append a b :=
  lft_append_assoc' a b c

@[simp] theorem rgt_append_assoc_eta' (a b c : Idx 1) :
    @rgt (1 + 1) 1 (fun i ↦
      (Fin.append a (Fin.append b c) : Idx (1 + (1 + 1))) i) = c := rgt_append_assoc' a b c

@[simp] theorem par_idx0 (e : Idx 0) : par e = 0 := par_zero rfl e

@[simp] theorem eq_idx0 (e f : Idx 0) : e = f ↔ True := iff_true_intro (idx_zero rfl e f)

theorem sum_idx0' (F : Idx 0 → L) : ∑ a, F a = F (fun i ↦ i.elim0) := sum_idx0 rfl F

/-- `B_s`. -/
abbrev objB : Obj := ⟨1⟩

/-- The start dot `𝟙 → B_s`: `1 ↦ (α_s, 0)`. -/
def startDotM : 𝟙_ Obj ⟶ objB :=
  ofMat (fun f e ↦ if par f = par e then αL else 0) fun _ _ h ↦ if_neg h

/-- The end dot `B_s → 𝟙`: `(a, b) ↦ a`. -/
def endDotM : objB ⟶ 𝟙_ Obj :=
  ofMat (fun f e ↦ if par f = par e then 1 else 0) fun _ _ h ↦ if_neg h

/-- The merge `B_s B_s → B_s`. -/
def mergeM : objB ⊗ objB ⟶ objB :=
  ofMat (X := objB ⊗ objB) (Y := objB)
    (fun f e ↦ if par f = par e then (if lft e ⟨0, Nat.one_pos⟩ = false then αLi else -αLi)
      else 0) fun _ _ h ↦ if_neg h

/-- The split `B_s → B_s B_s`. -/
def splitM : objB ⟶ objB ⊗ objB :=
  ofMat (X := objB) (Y := objB ⊗ objB) (fun f e ↦ if par f = par e then 1 else 0)
    fun _ _ h ↦ if_neg h

/-- The scalar `x` on `𝟙`. -/
def boxMat (x : L) : 𝟙_ Obj ⟶ 𝟙_ Obj :=
  ofMat (fun _ _ ↦ x) fun f e h ↦ absurd (by rw [par_zero rfl f, par_zero rfl e]) h

theorem boxMat_v (x : L) (f e) : v (boxMat x) f e = x := rfl

/-- Boxes: `r ∈ R` acts by `φ(r) ∈ L`. -/
def boxM : Poly →ₐ[ℚ] End (𝟙_ Obj) where
  toFun r := boxMat (φ r)
  map_one' := hom_ext fun f e ↦ by
    rw [boxMat_v, map_one]
    change (1 : L) = if f = e then 1 else 0
    rw [if_pos (idx_zero rfl f e)]
  map_mul' a b := hom_ext fun f e ↦ by
    rw [boxMat_v, End.mul_def, comp_v, Finset.sum_eq_single e
      (fun g _ hg ↦ absurd (idx_zero rfl g e) hg) (fun h ↦ absurd (Finset.mem_univ e) h),
      boxMat_v, boxMat_v, map_mul, mul_comm]
  map_zero' := hom_ext fun f e ↦ by rw [boxMat_v, map_zero]; rfl
  map_add' a b := hom_ext fun f e ↦ by rw [boxMat_v, map_add, add_v, boxMat_v, boxMat_v]
  commutes' c := hom_ext fun f e ↦ by
    rw [boxMat_v, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_v]
    change c • (1 : L) = c • (if f = e then (1 : L) else 0)
    rw [if_pos (idx_zero rfl f e)]

theorem sum_idx2 (F : Idx (1 + 1) → L) : ∑ a, F a =
    F (Fin.append (fun _ ↦ true) (fun _ ↦ true)) + F (Fin.append (fun _ ↦ true) (fun _ ↦ false)) +
    (F (Fin.append (fun _ ↦ false) (fun _ ↦ true)) +
      F (Fin.append (fun _ ↦ false) (fun _ ↦ false))) := by
  rw [sum_append, sum_idx1, sum_idx1, sum_idx1]

theorem sum_idx3 (F : Idx (1 + 1 + 1) → L) : ∑ a, F a =
    ∑ a : Idx (1 + 1), (F (Fin.append a (fun _ ↦ true)) + F (Fin.append a (fun _ ↦ false))) := by
  rw [sum_append]; simp only [sum_idx1]

theorem sum_idx3' (F : Idx (1 + (1 + 1)) → L) : ∑ a, F a =
    ∑ a : Idx (1 + 1), (F (Fin.append (fun _ ↦ true) a) + F (Fin.append (fun _ ↦ false) a)) := by
  rw [sum_append, sum_idx1, ← Finset.sum_add_distrib]

theorem sum_idx01 (F : Idx (0 + 1) → L) : ∑ a, F a = F (fun _ ↦ true) + F (fun _ ↦ false) :=
  sum_idx1 F

theorem sum_idx10 (F : Idx (1 + 0) → L) : ∑ a, F a = F (fun _ ↦ true) + F (fun _ ↦ false) :=
  sum_idx1 F

theorem par_one_true : par (fun _ : Fin 1 ↦ true) = 1 := by simp
theorem par_one_false : par (fun _ : Fin 1 ↦ false) = 0 := by simp

attribute [local simp] startDotM endDotM mergeM splitM boxM boxMat_v whiskerRight_eq whiskerLeft_eq
  tensorHomM_v id_v comp_v sum_idx1 sum_idx2 sum_idx3 sum_idx3' sum_idx01 sum_idx10 par_append
  par_const1 append_eq_append const1_eq tw_zero tw_one tw_two σ_αL σ_αLi αL_mul_αLi αLi_mul_αL
  comp_eqToHom_v eqToHom_comp_v lft_append' rgt_append'
  lft_append_assoc rgt_append_assoc lft_append_assoc' rgt_append_assoc' lft_append_assoc_eta
  rgt_append_assoc_eta lft_append_assoc_eta' rgt_append_assoc_eta'


/-! ### The one-colour relations -/

theorem unit_left : (λ_ objB).inv ≫ startDotM ▷ objB ≫ mergeM = 𝟙 objB := hom_ext fun f e ↦ by
  erw [leftUnitor_inv_eq, eqToHom_comp_v, comp_v, sum_idx2]
  obtain ⟨b, rfl⟩ := cases_idx1 f
  obtain ⟨c, rfl⟩ := cases_idx1 e
  cases b <;> cases c <;> simp (config := {decide := true})

theorem unit_right : (ρ_ objB).inv ≫ objB ◁ startDotM ≫ mergeM = 𝟙 objB := hom_ext fun f e ↦ by
  erw [rightUnitor_inv_eq, eqToHom_comp_v, comp_v, sum_idx2]
  obtain ⟨b, rfl⟩ := cases_idx1 f
  obtain ⟨c, rfl⟩ := cases_idx1 e
  cases b <;> cases c <;> simp (config := {decide := true})

theorem counit_left : splitM ≫ endDotM ▷ objB ≫ (λ_ objB).hom = 𝟙 objB := hom_ext fun f e ↦ by
  erw [leftUnitor_hom_eq, comp_v, sum_idx2]
  simp only [comp_eqToHom_v]
  obtain ⟨b, rfl⟩ := cases_idx1 f
  obtain ⟨c, rfl⟩ := cases_idx1 e
  cases b <;> cases c <;> simp (config := {decide := true})

theorem counit_right : splitM ≫ objB ◁ endDotM ≫ (ρ_ objB).hom = 𝟙 objB := hom_ext fun f e ↦ by
  erw [rightUnitor_hom_eq, comp_v, sum_idx2]
  simp only [comp_eqToHom_v]
  obtain ⟨b, rfl⟩ := cases_idx1 f
  obtain ⟨c, rfl⟩ := cases_idx1 e
  cases b <;> cases c <;> simp (config := {decide := true})

theorem merge_assoc :
    mergeM ▷ objB ≫ mergeM = (α_ objB objB objB).hom ≫ objB ◁ mergeM ≫ mergeM :=
  hom_ext fun f e ↦ by
    rw [associator_hom_eq]
    simp only [eqToHom_comp_v]
    simp only [comp_v]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, d, g, rfl⟩ := cases_idx3 e
    cases b <;> cases c <;> cases d <;> cases g <;> simp (config := {decide := true})

theorem split_coassoc :
    splitM ≫ splitM ▷ objB = splitM ≫ objB ◁ splitM ≫ (α_ objB objB objB).inv :=
  hom_ext fun f e ↦ by
    rw [associator_inv_eq]
    simp only [comp_v]
    obtain ⟨c, d, g, rfl⟩ := cases_idx3 f
    obtain ⟨b, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;> cases d <;> cases g <;> simp (config := {decide := true})

theorem merge_split :
    mergeM ≫ splitM = splitM ▷ objB ≫ (α_ objB objB objB).hom ≫ objB ◁ mergeM :=
  hom_ext fun f e ↦ by
    rw [associator_hom_eq]
    simp only [comp_v, sum_idx1]
    obtain ⟨b, c, rfl⟩ := cases_idx2 f
    obtain ⟨d, g, rfl⟩ := cases_idx2 e
    cases b <;> cases c <;> cases d <;> cases g <;> simp (config := {decide := true})

theorem split_merge : splitM ≫ mergeM = 0 := hom_ext fun f e ↦ by
  erw [comp_v, sum_idx2]
  obtain ⟨b, rfl⟩ := cases_idx1 f
  obtain ⟨c, rfl⟩ := cases_idx1 e
  cases b <;> cases c <;> simp (config := {decide := true})

theorem startDotM_endDotM (s : Fin 1) :
    startDotM ≫ endDotM = boxM (SymmetricAlgebra.ι ℚ _ (realA1.root s)) := hom_ext fun f e ↦ by
  erw [comp_v, sum_idx1]
  show _ = φ _
  rw [φ_root']
  simp (config := {decide := true})

theorem boxM_injective : Function.Injective boxM := fun _ _ hab ↦
  φ_injective (congrArg (fun A : 𝟙_ Obj ⟶ 𝟙_ Obj ↦ v A (fun i ↦ i.elim0) (fun i ↦ i.elim0)) hab)

theorem forcing (s : Fin 1) (f g : Poly)
    (hfg : SymmetricAlgebra.ι ℚ _ (realA1.root s) * g =
      f - realA1.polyAction cs₁ (cs₁.simple s) f) :
    (λ_ objB).inv ≫ (boxM f : 𝟙_ Obj ⟶ 𝟙_ Obj) ▷ objB ≫ (λ_ objB).hom =
      (ρ_ objB).inv ≫
          objB ◁ (boxM (realA1.polyAction cs₁ (cs₁.simple s) f) : 𝟙_ Obj ⟶ 𝟙_ Obj) ≫
        (ρ_ objB).hom + endDotM ≫ (boxM g : 𝟙_ Obj ⟶ 𝟙_ Obj) ≫ startDotM := by
  have h1 : αL * φ g = φ f - σ (φ f) := by
    rw [← φ_root' s, ← φ_ps' s, ← map_mul, ← map_sub]
    exact congrArg φ hfg
  have h2 : φ ((realA1.polyAction cs₁ ((CoxeterMatrix.A 1).simple s)) f) = σ (φ f) := φ_ps' s f
  have h3 : σ (φ ((realA1.polyAction cs₁ ((CoxeterMatrix.A 1).simple s)) f)) = φ f := by
    rw [h2, σ_σ]
  refine hom_ext fun a e ↦ ?_
  rw [leftUnitor_inv_eq, leftUnitor_hom_eq, rightUnitor_inv_eq, rightUnitor_hom_eq]
  simp only [eqToHom_comp_v, comp_eqToHom_v, add_v]
  obtain ⟨b, rfl⟩ := cases_idx1 a
  obtain ⟨c, rfl⟩ := cases_idx1 e
  cases b <;> cases c <;>
    simp (config := {decide := true}) [startDotM, endDotM, boxM, boxMat_v, whiskerRight_eq,
      whiskerLeft_eq, tensorHomM_v, id_v, comp_v, par_const1, tw_zero, tw_one] <;>
    first
      | linear_combination h1
      | linear_combination -h1
      | linear_combination h2
      | linear_combination -h2
      | linear_combination h1 - h3
      | linear_combination -h1 - h2
      | linear_combination -h3

/-! ### The degrees of the generators -/

theorem ite_mem {j : ℤ} {P : Prop} [Decidable P] {x : L} (hx : x ∈ grL j) :
    (if P then x else 0) ∈ grL j := by
  split_ifs
  · exact hx
  · exact Submodule.zero_mem _

theorem boxM_ι_mem (x : Dual ℚ ℚ) :
    (boxM (SymmetricAlgebra.ι ℚ _ x) : 𝟙_ Obj ⟶ 𝟙_ Obj) ∈ degM _ _ 2 := fun f e ↦ by
  show φ (SymmetricAlgebra.ι ℚ _ x) ∈ grL (2 + 0 - 0)
  simpa using φ_ι_mem x

theorem startDotM_mem : startDotM ∈ degM _ _ 1 := fun f e ↦ by
  show (if par f = par e then αL else 0) ∈ grL (1 + 1 - 0)
  exact ite_mem (by simpa using αL_mem)

theorem endDotM_mem : endDotM ∈ degM _ _ 1 := fun f e ↦ by
  show (if par f = par e then (1 : L) else 0) ∈ grL (1 + 0 - 1)
  exact ite_mem (by simpa using one_mem_grL)

theorem mergeM_mem : mergeM ∈ degM _ _ (-1) := fun f e ↦ by
  show (if par f = par e then (if lft e ⟨0, Nat.one_pos⟩ = false then αLi else -αLi) else 0) ∈
    grL (-1 + 1 - (1 + 1))
  refine ite_mem ?_
  have h : (-1 : ℤ) + 1 - (1 + 1) = -2 := by norm_num
  rw [h]
  split_ifs
  · exact αLi_mem
  · exact Submodule.neg_mem _ αLi_mem

theorem splitM_mem : splitM ∈ degM _ _ (-1) := fun f e ↦ by
  show (if par f = par e then (1 : L) else 0) ∈ grL (-1 + (1 + 1) - 1)
  exact ite_mem (by simpa using one_mem_grL)

theorem αL_ne_zero : αL ≠ 0 := fun h ↦ by
  have h1 := αL_mul_αLi
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

theorem αLi_ne_zero : αLi ≠ 0 := fun h ↦ by
  have h1 := αL_mul_αLi
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem startDotM_ne_zero : startDotM ≠ 0 := fun h ↦ αL_ne_zero <| by
  have h1 := congrArg (fun A : 𝟙_ Obj ⟶ objB ↦ v A (fun _ ↦ false) (fun i ↦ i.elim0)) h
  simpa [startDotM] using h1

theorem endDotM_ne_zero : endDotM ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun A : objB ⟶ 𝟙_ Obj ↦ v A (fun i ↦ i.elim0) (fun _ ↦ false)) h
  simp [endDotM] at h1

theorem mergeM_ne_zero : mergeM ≠ 0 := fun h ↦ αLi_ne_zero <| by
  have h1 := congrArg (fun A : objB ⊗ objB ⟶ objB ↦
    v A (fun _ ↦ false) (Fin.append (fun _ ↦ false) (fun _ ↦ false))) h
  simpa [mergeM] using h1

theorem splitM_ne_zero : splitM ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun A : objB ⟶ objB ⊗ objB ↦
    v A (Fin.append (fun _ ↦ false) (fun _ ↦ false)) (fun _ ↦ false)) h
  simp [splitM] at h1

end A1

end CoxeterMatrix.Realization.GradedA1
