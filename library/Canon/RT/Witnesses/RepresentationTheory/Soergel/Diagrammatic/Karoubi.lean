import Canon.RepresentationTheory.Soergel.Diagrammatic.Karoubi
import Canon.RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Localization.FractionRing

open Module CategoryTheory MonoidalCategory

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Karoubi

open CoxeterMatrix.Realization.GradedA1

/-- The grading of the twisted matrices: `Hom^d(B_s^m, B_s^n)` the matrices with entries in
`L_{d + n - m}`. -/
def gradingObj : LinearHomGrading ℚ Obj where
  deg := Obj.degM
  id_mem := Obj.id_mem_degM
  comp_mem := Obj.comp_mem_degM
  isInternal := Obj.isInternal_degM

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)

namespace A1

open Obj CoxeterMatrix.Realization.GradedA1.A1

/-- The Elias–Williamson generators for `A₁` in the twisted matrices. -/
abbrev gensA1 : realA1.SoergelGenerators Obj :=
  CoxeterMatrix.Realization.SoergelGenerators.gradedA1

/-- `D` for `A₁` over `ℚ`, graded: the twisted matrices over `ℚ[T, T⁻¹]`. -/
abbrev heckeA1 : realA1.DiagrammaticHeckeModel cs₁ :=
  RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Basic.heckeA1

/-- The Elias–Khovanov grading of the `A₁` model: dots of degree `1`, trivalent vertices `-1`,
boxes of linear forms `2`. -/
def gradingA1 : heckeA1.Grading where
  toLinearHomGrading := gradingObj
  tensor_mem hA hB := tensorHom_mem_degM hA hB
  associator_mem := associator_mem_degM
  unitors_mem := unitors_mem_degM
  box_mem := boxM_ι_mem
  startDot_mem _ := startDotM_mem
  endDot_mem _ := endDotM_mem
  merge_mem _ := mergeM_mem
  split_mem _ := splitM_mem
  vertex_mem s t hst _ := absurd (Subsingleton.elim s t) hst

end A1


/-- A Hom grading of a `ℚ`-linear category: the twisted matrices `B_s^m → B_s^n` over
`ℚ[T, T⁻¹]` (`T` of degree `2`), a map of degree `d` having entries of degree `d + n - m`. -/
def linearHomGradingA1 : LinearHomGrading ℚ Obj := gradingObj

/-- The grading shift `B_s(1)` of `B_s`, an object of `DC₂` for the `A₁` model. -/
def shiftedA1 : linearHomGradingA1.Shifted := ⟨⟨1⟩, 1⟩

/-- The grading of `D` for `A₁` over `ℚ` (realized over `ℚ[T, T⁻¹]`), generators in their
Elias–Khovanov degrees. -/
def diagrammaticGradingA1 : A1.heckeA1.Grading := A1.gradingA1

/-- `K = ℚ(T)`, the fraction field of `L`. -/
abbrev K : Type := FractionRing L

theorem σ_injective : Function.Injective σ := Function.LeftInverse.injective σ_σ

/-- `L → K`, `x ↦ σ(x)`. -/
def σL : L →ₐ[ℚ] K := (IsScalarTower.toAlgHom ℚ L K).comp σ

theorem σL_injective : Function.Injective σL :=
  (IsFractionRing.injective L K).comp σ_injective

/-- The reflection `σ : T ↦ -T` of `K`. -/
def σK : K →ₐ[ℚ] K := IsFractionRing.liftAlgHom σL_injective

theorem σK_algebraMap (x : L) : σK (algebraMap L K x) = algebraMap L K (σ x) :=
  IsFractionRing.lift_algebraMap σL_injective x

theorem σK_σ (x : K) : σK (σK x) = x := by
  have : (σK.comp σK : K →ₐ[ℚ] K).toRingHom = RingHom.id K :=
    IsFractionRing.ringHom_ext (A := L) fun y ↦ by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, σK_algebraMap, σ_σ,
        RingHom.id_apply]
  exact congrArg (fun g : K →+* K ↦ g x) this

/-- `R → K`, a linear form `x` going to `x(1) T`. -/
def φK : R₁ →ₐ[ℚ] K := (IsScalarTower.toAlgHom ℚ L K).comp φ

theorem φK_injective : Function.Injective φK := (IsFractionRing.injective L K).comp φ_injective

theorem φK_ps' (s : Fin 1) (f : R₁) :
    φK (realA1.polyAction cs₁ (cs₁.simple s) f) = σK (φK f) := by
  simp only [φK, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', φ_ps', σK_algebraMap]

/-- `α_s = 2T ∈ K`. -/
def αK : K := algebraMap L K αL

/-- `α_s⁻¹ = T⁻¹/2 ∈ K`. -/
def αKi : K := algebraMap L K αLi

theorem αK_mul_αKi : αK * αKi = 1 := by rw [αK, αKi, ← map_mul, αL_mul_αLi, map_one]

theorem αKi_mul_αK : αKi * αK = 1 := by rw [mul_comm, αK_mul_αKi]

theorem σK_αK : σK αK = -αK := by rw [αK, σK_algebraMap, σ_αL, map_neg]

theorem σK_αKi : σK αKi = -αKi := by rw [αKi, σK_algebraMap, σ_αLi, map_neg]

theorem φK_root' (s : Fin 1) : φK (SymmetricAlgebra.ι ℚ _ (realA1.root s)) = αK := by
  simp only [φK, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', φ_root', αK]

/-- `Q = Frac(R) → K`, extending `φK`. -/
def liftK : FractionRing R₁ →ₐ[ℚ] K := IsFractionRing.liftAlgHom φK_injective

theorem liftK_algebraMap (f : R₁) : liftK (algebraMap R₁ (FractionRing R₁) f) = φK f :=
  IsFractionRing.lift_algebraMap φK_injective f

/-- The action of `s^p` on `K`. -/
def twQ (p : ZMod 2) : K →ₐ[ℚ] K := if p = 0 then AlgHom.id ℚ K else σK

theorem twQ_zero (x : K) : twQ 0 x = x := by simp [twQ]

theorem twQ_one (x : K) : twQ 1 x = σK x := by simp [twQ]

theorem twQ_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  revert p; decide

theorem twQ_add (p q : ZMod 2) (x : K) : twQ (p + q) x = twQ p (twQ q x) := by
  rcases twQ_cases p with rfl | rfl <;> rcases twQ_cases q with rfl | rfl
  · simp [twQ_zero]
  · simp [twQ_zero]
  · simp [twQ_zero]
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, twQ_zero, twQ_one, twQ_one, σK_σ]

theorem sum_appendQ {m n : ℕ} (F : Idx (m + n) → K) :
    ∑ e, F e = ∑ a : Idx m, ∑ b : Idx n, F (Fin.append a b) := by
  rw [← Fintype.sum_prod_type', ← (appendEquiv m n).sum_comp]
  rfl

/-- The morphisms `B_s^m → B_s^n`: matrices `(A_{f,e})` with `A_{f,e} = 0` unless
`s^{|f|} = s^{|e|}`. -/
def homSubQ (m n : ℕ) : Submodule ℚ (Idx n → Idx m → K) where
  carrier := {A | ∀ f e, par f ≠ par e → A f e = 0}
  add_mem' ha hb f e h := by simp [ha f e h, hb f e h]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA f e h := by simp [hA f e h]

/-- The Bott–Samelson word `B_s^n` of `A₁`. -/
@[ext]
structure QObj where
  /-- The length `n`. -/
  n : ℕ

instance : Category QObj where
  Hom X Y := homSubQ X.n Y.n
  id X := ⟨fun f e ↦ if f = e then 1 else 0, fun f e h ↦ by
    show (if f = e then (1 : K) else 0) = 0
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

namespace QObj

/-- The matrix of a morphism. -/
abbrev v {X Y : QObj} (A : X ⟶ Y) : Idx Y.n → Idx X.n → K := (show homSubQ X.n Y.n from A).1

theorem v_supp {X Y : QObj} (A : X ⟶ Y) {f : Idx Y.n} {e : Idx X.n} (h : par f ≠ par e) :
    v A f e = 0 :=
  (show homSubQ X.n Y.n from A).2 f e h

theorem hom_ext {X Y : QObj} {A B : X ⟶ Y} (h : ∀ f e, v A f e = v B f e) : A = B :=
  Subtype.ext <| funext fun f ↦ funext fun e ↦ h f e

@[simp] theorem id_v (X : QObj) (f e : Idx X.n) : v (𝟙 X) f e = if f = e then 1 else 0 := rfl

@[simp] theorem comp_v {X Y Z : QObj} (A : X ⟶ Y) (B : Y ⟶ Z) (g : Idx Z.n) (e : Idx X.n) :
    v (A ≫ B) g e = ∑ f, v B g f * v A f e := rfl

/-- A matrix as a morphism. -/
def ofMat {X Y : QObj} (A : Idx Y.n → Idx X.n → K) (hA : ∀ f e, par f ≠ par e → A f e = 0) :
    X ⟶ Y := ⟨A, hA⟩

@[simp] theorem ofMat_v {X Y : QObj} (A : Idx Y.n → Idx X.n → K)
    (hA : ∀ f e, par f ≠ par e → A f e = 0) (f e) : v (ofMat (X := X) (Y := Y) A hA) f e = A f e :=
  rfl

end QObj

namespace QObj

theorem eqToHom_v {X Y : QObj} (h : X = Y) (f : Idx Y.n) (e : Idx X.n) :
    v (eqToHom h) f e = if (fun i ↦ f (Fin.cast (congrArg QObj.n h) i)) = e then 1 else 0 := by
  subst h; rfl

theorem comp_eqToHom_v {X Y Z : QObj} (A : X ⟶ Y) (h : Y = Z) (g : Idx Z.n) (e : Idx X.n) :
    v (A ≫ eqToHom h) g e = v A (fun i ↦ g (Fin.cast (congrArg QObj.n h) i)) e := by
  subst h; simp

theorem eqToHom_comp_v {X Y Z : QObj} (h : X = Y) (A : Y ⟶ Z) (g : Idx Z.n) (e : Idx X.n) :
    v (eqToHom h ≫ A) g e = v A g (fun i ↦ e (Fin.cast (congrArg QObj.n h).symm i)) := by
  subst h; simp

/-- The twisted Kronecker product `(A ⊗ B)_{(f,f'),(e,e')} = A_{f,e} · s^{|e|}(B_{f',e'})`. -/
def tensorHomM {X₁ Y₁ X₂ Y₂ : QObj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    (⟨X₁.n + X₂.n⟩ : QObj) ⟶ ⟨Y₁.n + Y₂.n⟩ :=
  ofMat (fun f e ↦ v A (lft f) (lft e) * twQ (par (lft e)) (v B (rgt f) (rgt e))) fun f e h ↦ by
    by_cases h₁ : par (lft f) = par (lft e)
    · have h₂ : par (rgt f) ≠ par (rgt e) := fun h₂ ↦ h (by rw [par_eq, par_eq, h₁, h₂])
      rw [v_supp B h₂, map_zero, mul_zero]
    · rw [v_supp A h₁, zero_mul]

@[simp] theorem tensorHomM_v {X₁ Y₁ X₂ Y₂ : QObj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) f e :
    v (tensorHomM A B) f e = v A (lft f) (lft e) * twQ (par (lft e)) (v B (rgt f) (rgt e)) := rfl

theorem tensorHomM_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : QObj} (A₁ : X₁ ⟶ Y₁) (B₁ : X₂ ⟶ Y₂)
    (A₂ : Y₁ ⟶ Z₁) (B₂ : Y₂ ⟶ Z₂) :
    tensorHomM A₁ B₁ ≫ tensorHomM A₂ B₂ = tensorHomM (A₁ ≫ A₂) (B₁ ≫ B₂) := by
  refine hom_ext fun g e ↦ ?_
  rw [comp_v, sum_appendQ, tensorHomM_v, comp_v, comp_v, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [tensorHomM_v, lft_append, rgt_append, map_mul]
  by_cases ha : par a = par (lft e)
  · rw [ha]; ring
  · rw [v_supp A₁ ha]; ring

theorem tensorHomM_id (X Y : QObj) : tensorHomM (𝟙 X) (𝟙 Y) = 𝟙 (⟨X.n + Y.n⟩ : QObj) := by
  refine hom_ext fun f e ↦ ?_
  rw [tensorHomM_v, id_v, id_v, id_v]
  by_cases hfe : f = e
  · subst hfe; simp
  · rw [if_neg hfe]
    rw [eq_iff_lft_rgt] at hfe
    by_cases h₁ : lft f = lft e
    · rw [if_neg (fun h₂ ↦ hfe ⟨h₁, h₂⟩)]; simp
    · rw [if_neg h₁, zero_mul]

theorem tensorHomM_eqToHom_id {X X' : QObj} (h : X = X') (Y : QObj) :
    tensorHomM (eqToHom h) (𝟙 Y) = eqToHom (by rw [h]) := by
  subst h; rw [eqToHom_refl, tensorHomM_id, eqToHom_refl]

theorem tensorHomM_id_eqToHom (X : QObj) {Y Y' : QObj} (h : Y = Y') :
    tensorHomM (𝟙 X) (eqToHom h) = eqToHom (by rw [h]) := by
  subst h; rw [eqToHom_refl, tensorHomM_id, eqToHom_refl]

section Cast

variable {m n p : ℕ}

@[simp] theorem lft_lft_cast (h : m + n + p = m + (n + p)) (g : Idx (m + (n + p))) :
    lft (lft (fun i ↦ g (Fin.cast h i))) = lft g := by
  funext i; simp only [lft]; congr 1 <;> (ext; simp <;> omega)

@[simp] theorem rgt_lft_cast (h : m + n + p = m + (n + p)) (g : Idx (m + (n + p))) :
    rgt (lft (fun i ↦ g (Fin.cast h i))) = lft (rgt g) := by
  funext i; simp only [lft, rgt]; congr 1 <;> (ext; simp <;> omega)

@[simp] theorem rgt_cast (h : m + n + p = m + (n + p)) (g : Idx (m + (n + p))) :
    rgt (fun i ↦ g (Fin.cast h i)) = rgt (rgt g) := by
  funext i; simp only [rgt]; congr 1 <;> (ext; simp <;> omega)

@[simp] theorem lft_cast' (h : m + (n + p) = m + n + p) (e : Idx (m + n + p)) :
    lft (fun i ↦ e (Fin.cast h i)) = lft (lft e) := by
  funext i; simp only [lft]; congr 1

@[simp] theorem lft_rgt_cast' (h : m + (n + p) = m + n + p) (e : Idx (m + n + p)) :
    lft (rgt (fun i ↦ e (Fin.cast h i))) = rgt (lft e) := by
  funext i; simp only [lft, rgt]; congr 1

@[simp] theorem rgt_rgt_cast' (h : m + (n + p) = m + n + p) (e : Idx (m + n + p)) :
    rgt (rgt (fun i ↦ e (Fin.cast h i))) = rgt e := by
  funext i; simp only [rgt]; congr 1 <;> (ext; simp <;> omega)

theorem rgt_zero_cast (h : m + n = n) (hm : m = 0) (g : Idx n) :
    rgt (fun i ↦ g (Fin.cast h i)) = g := by
  subst hm; funext i; simp only [rgt]; congr 1 <;> (ext; simp <;> omega)

theorem rgt_zero (h : m + n = n) (hm : m = 0) (e : Idx (m + n)) :
    rgt e = fun i ↦ e (Fin.cast h.symm i) := by
  subst hm; funext i; simp only [rgt]; congr 1 <;> (ext; simp <;> omega)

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

instance : MonoidalCategoryStruct QObj where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft X _ _ B := tensorHomM (𝟙 X) B
  whiskerRight A Y := tensorHomM A (𝟙 Y)
  tensorHom A B := tensorHomM A B
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (QObj.ext (Nat.add_assoc _ _ _))
  leftUnitor X := eqToIso (QObj.ext (Nat.zero_add _))
  rightUnitor X := eqToIso (QObj.ext (Nat.add_zero _))

@[simp] theorem tensorObj_n (X Y : QObj) : (X ⊗ Y).n = X.n + Y.n := rfl

@[simp] theorem tensorUnit_n : (𝟙_ QObj).n = 0 := rfl

theorem tensorHom_eq {X₁ Y₁ X₂ Y₂ : QObj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    A ⊗ₘ B = tensorHomM A B := rfl

theorem whiskerLeft_eq (X : QObj) {Y Y' : QObj} (B : Y ⟶ Y') : X ◁ B = tensorHomM (𝟙 X) B := rfl

theorem whiskerRight_eq {X X' : QObj} (A : X ⟶ X') (Y : QObj) : A ▷ Y = tensorHomM A (𝟙 Y) := rfl

theorem associator_hom_eq (X Y Z : QObj) :
    (α_ X Y Z).hom = eqToHom (QObj.ext (Nat.add_assoc _ _ _)) := rfl

theorem associator_inv_eq (X Y Z : QObj) :
    (α_ X Y Z).inv = eqToHom (QObj.ext (Nat.add_assoc _ _ _).symm) := rfl

theorem leftUnitor_hom_eq (X : QObj) : (λ_ X).hom = eqToHom (QObj.ext (Nat.zero_add _)) := rfl

theorem leftUnitor_inv_eq (X : QObj) :
    (λ_ X).inv = eqToHom (QObj.ext (Nat.zero_add _).symm) := rfl

theorem rightUnitor_hom_eq (X : QObj) : (ρ_ X).hom = eqToHom (QObj.ext (Nat.add_zero _)) := rfl

theorem rightUnitor_inv_eq (X : QObj) :
    (ρ_ X).inv = eqToHom (QObj.ext (Nat.add_zero _).symm) := rfl

instance : MonoidalCategory QObj where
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
    rw [map_mul, ← twQ_add, ← par_eq]
    ring
  leftUnitor_naturality {X Y} A := by
    refine hom_ext fun g e ↦ ?_
    rw [leftUnitor_hom_eq, leftUnitor_hom_eq, comp_eqToHom_v, eqToHom_comp_v, whiskerLeft_eq,
      tensorHomM_v]
    erw [rgt_zero_cast _ rfl, rgt_zero (Nat.zero_add _) rfl e, par_zero rfl, twQ_zero, id_v,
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

end QObj

namespace QObj

instance : Preadditive QObj where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubQ X.n Y.n))
  add_comp _ _ _ A A' B := hom_ext fun g e ↦ by
    show ∑ f, v B g f * (v A f e + v A' f e) = ∑ f, v B g f * v A f e + ∑ f, v B g f * v A' f e
    rw [← Finset.sum_add_distrib]; simp only [mul_add]
  comp_add _ _ _ A B B' := hom_ext fun g e ↦ by
    show ∑ f, (v B g f + v B' g f) * v A f e = ∑ f, v B g f * v A f e + ∑ f, v B' g f * v A f e
    rw [← Finset.sum_add_distrib]; simp only [add_mul]

instance : Linear ℚ QObj where
  homModule X Y := inferInstanceAs (Module ℚ (homSubQ X.n Y.n))
  smul_comp _ _ _ c A B := hom_ext fun g e ↦ by
    show ∑ f, v B g f * (c • v A f e) = c • ∑ f, v B g f * v A f e
    first
      | (simp only [Algebra.smul_def, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      | (simp only [smul_eq_mul, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  comp_smul _ _ _ A c B := hom_ext fun g e ↦ by
    show ∑ f, (c • v B g f) * v A f e = c • ∑ f, v B g f * v A f e
    first
      | (simp only [Algebra.smul_def, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      | (simp only [smul_eq_mul, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring)

@[simp] theorem add_v {X Y : QObj} (A B : X ⟶ Y) (f e) : v (A + B) f e = v A f e + v B f e := rfl

@[simp] theorem zero_v' {X Y : QObj} (f e) : v (0 : X ⟶ Y) f e = 0 := rfl

@[simp] theorem smul_v {X Y : QObj} (c : ℚ) (A : X ⟶ Y) (f e) : v (c • A) f e = c • v A f e := rfl

instance : MonoidalPreadditive QObj where
  whiskerLeft_zero := hom_ext fun f e ↦ by
    show _ * twQ _ 0 = 0; rw [map_zero, mul_zero]
  zero_whiskerRight := hom_ext fun f e ↦ by
    show (0 : K) * _ = 0; rw [zero_mul]
  whiskerLeft_add _ _ := hom_ext fun f e ↦ by
    simp only [whiskerLeft_eq, tensorHomM_v, add_v, map_add, mul_add]
  add_whiskerRight _ _ := hom_ext fun f e ↦ by
    simp only [whiskerRight_eq, tensorHomM_v, add_v, add_mul]

instance : MonoidalLinear ℚ QObj where
  whiskerLeft_smul _ _ _ c B := hom_ext fun f e ↦ by
    simp only [whiskerLeft_eq, tensorHomM_v, smul_v, map_smul, mul_smul_comm]
  smul_whiskerRight _ _ _ c A := hom_ext fun f e ↦ by
    simp only [whiskerRight_eq, tensorHomM_v, smul_v, smul_mul_assoc]

end QObj

theorem sum_idx1Q (F : Idx 1 → K) : ∑ a, F a = F (fun _ ↦ true) + F (fun _ ↦ false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

theorem sum_idx0Q {m : ℕ} (hm : m = 0) (F : Idx m → K) : ∑ a, F a = F (fun i ↦ (hm ▸ i).elim0) := by
  subst hm
  exact Fintype.sum_subsingleton _ _

namespace QA1

open QObj

theorem twQ_two (x : K) : twQ 2 x = x := by
  rw [show (2 : ZMod 2) = 0 by decide, twQ_zero]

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

@[simp] theorem append_cast_assoc {m n p : ℕ} (h : m + (n + p) = m + n + p) (a : Idx m)
    (b : Idx n) (c : Idx p) :
    (fun i ↦ Fin.append (Fin.append a b) c (Fin.cast h i)) = Fin.append a (Fin.append b c) := by
  rw [Fin.append_assoc]; rfl

@[simp] theorem append_cast_assoc' {m n p : ℕ} (h : m + n + p = m + (n + p)) (a : Idx m)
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

theorem sum_idx0' (F : Idx 0 → K) : ∑ a, F a = F (fun i ↦ i.elim0) := sum_idx0Q rfl F

/-- `B_s`. -/
abbrev objB : QObj := ⟨1⟩

/-- The start dot `𝟙 → B_s`: `1 ↦ (α_s, 0)`. -/
def startDotM : 𝟙_ QObj ⟶ objB :=
  ofMat (fun f e ↦ if par f = par e then αK else 0) fun _ _ h ↦ if_neg h

/-- The end dot `B_s → 𝟙`: `(a, b) ↦ a`. -/
def endDotM : objB ⟶ 𝟙_ QObj :=
  ofMat (fun f e ↦ if par f = par e then 1 else 0) fun _ _ h ↦ if_neg h

/-- The merge `B_s B_s → B_s`. -/
def mergeM : objB ⊗ objB ⟶ objB :=
  ofMat (X := objB ⊗ objB) (Y := objB)
    (fun f e ↦ if par f = par e then (if lft e ⟨0, Nat.one_pos⟩ = false then αKi else -αKi)
      else 0) fun _ _ h ↦ if_neg h

/-- The split `B_s → B_s B_s`. -/
def splitM : objB ⟶ objB ⊗ objB :=
  ofMat (X := objB) (Y := objB ⊗ objB) (fun f e ↦ if par f = par e then 1 else 0)
    fun _ _ h ↦ if_neg h

/-- The scalar `x` on `𝟙`. -/
def boxMat (x : K) : 𝟙_ QObj ⟶ 𝟙_ QObj :=
  ofMat (fun _ _ ↦ x) fun f e h ↦ absurd (by rw [par_zero rfl f, par_zero rfl e]) h

theorem boxMat_v (x : K) (f e) : v (boxMat x) f e = x := rfl

/-- Boxes: `r ∈ R` acts by `φK(r) ∈ K`. -/
def boxM : R₁ →ₐ[ℚ] End (𝟙_ QObj) where
  toFun r := boxMat (φK r)
  map_one' := hom_ext fun f e ↦ by
    rw [boxMat_v, map_one]
    change (1 : K) = if f = e then 1 else 0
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
    change c • (1 : K) = c • (if f = e then (1 : K) else 0)
    rw [if_pos (idx_zero rfl f e)]

/-- The Elias–Williamson generators for `A₁` in the twisted matrices. -/
abbrev gensA1 : realA1.SoergelGenerators QObj where
  obj _ := objB
  box := boxM
  startDot _ := startDotM
  endDot _ := endDotM
  merge _ := mergeM
  split _ := splitM
  vertex s t hst _ := absurd (Subsingleton.elim s t) hst

theorem foldr_n (n : ℕ) :
    (((List.replicate n (0 : Fin 1)).map gensA1.obj).foldr (· ⊗ ·) (𝟙_ QObj)).n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.foldr_cons, tensorObj_n, ih]
    show 1 + n = n + 1
    omega

end QA1

namespace QA1

open QObj

theorem sum_idx2 (F : Idx (1 + 1) → K) : ∑ a, F a =
    F (Fin.append (fun _ ↦ true) (fun _ ↦ true)) + F (Fin.append (fun _ ↦ true) (fun _ ↦ false)) +
    (F (Fin.append (fun _ ↦ false) (fun _ ↦ true)) +
      F (Fin.append (fun _ ↦ false) (fun _ ↦ false))) := by
  rw [sum_appendQ, sum_idx1Q, sum_idx1Q, sum_idx1Q]

theorem sum_idx3 (F : Idx (1 + 1 + 1) → K) : ∑ a, F a =
    ∑ a : Idx (1 + 1), (F (Fin.append a (fun _ ↦ true)) + F (Fin.append a (fun _ ↦ false))) := by
  rw [sum_appendQ]; simp only [sum_idx1Q]

theorem sum_idx3' (F : Idx (1 + (1 + 1)) → K) : ∑ a, F a =
    ∑ a : Idx (1 + 1), (F (Fin.append (fun _ ↦ true) a) + F (Fin.append (fun _ ↦ false) a)) := by
  rw [sum_appendQ, sum_idx1Q, ← Finset.sum_add_distrib]

theorem sum_idx01 (F : Idx (0 + 1) → K) : ∑ a, F a = F (fun _ ↦ true) + F (fun _ ↦ false) :=
  sum_idx1Q F

theorem sum_idx10 (F : Idx (1 + 0) → K) : ∑ a, F a = F (fun _ ↦ true) + F (fun _ ↦ false) :=
  sum_idx1Q F

theorem par_one_true : par (fun _ : Fin 1 ↦ true) = 1 := by simp
theorem par_one_false : par (fun _ : Fin 1 ↦ false) = 0 := by simp

/-- `D` for `A₁` over `ℚ`, graded: the twisted matrices over `ℚ[T, T⁻¹]`. -/
abbrev heckeA1 : realA1.DiagrammaticHeckeModel cs₁ where
  C := QObj
  gens := gensA1
  root_surjective _ y := ⟨y / 2, by simp [realA1, CoxeterMatrix.Realization.Sanity.a1]; ring⟩
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso X := ⟨List.replicate X.n 0, ⟨eqToIso (QObj.ext (foldr_n X.n).symm)⟩⟩
  box_injective a b hab := φK_injective (congrArg (fun A : 𝟙_ QObj ⟶ 𝟙_ QObj ↦
    v A (fun i ↦ i.elim0) (fun i ↦ i.elim0)) hab)
  unit _ := hom_ext fun f e ↦ by
    erw [leftUnitor_inv_eq, eqToHom_comp_v, comp_v, sum_idx2]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  unit' _ := hom_ext fun f e ↦ by
    erw [rightUnitor_inv_eq, eqToHom_comp_v, comp_v, sum_idx2]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  counit _ := hom_ext fun f e ↦ by
    erw [leftUnitor_hom_eq, comp_v, sum_idx2]
    simp only [comp_eqToHom_v]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  counit' _ := hom_ext fun f e ↦ by
    erw [rightUnitor_hom_eq, comp_v, sum_idx2]
    simp only [comp_eqToHom_v]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  assoc _ := hom_ext fun f e ↦ by
    rw [associator_hom_eq]
    simp only [eqToHom_comp_v]
    simp only [comp_v, sum_idx2]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, d, g, rfl⟩ := cases_idx3 e
    cases b <;> cases c <;> cases d <;> cases g <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  coassoc _ := hom_ext fun f e ↦ by
    rw [associator_inv_eq]
    simp only [comp_v, comp_eqToHom_v, sum_idx2]
    obtain ⟨c, d, g, rfl⟩ := cases_idx3 f
    obtain ⟨b, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;> cases d <;> cases g <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  frobenius _ := hom_ext fun f e ↦ by
    rw [associator_hom_eq]
    simp only [comp_v, eqToHom_comp_v, sum_idx3, sum_idx1Q]
    obtain ⟨b, c, rfl⟩ := cases_idx2 f
    obtain ⟨d, g, rfl⟩ := cases_idx2 e
    cases b <;> cases c <;> cases d <;> cases g <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  needle _ := hom_ext fun f e ↦ by
    erw [comp_v, sum_idx2]
    obtain ⟨b, rfl⟩ := cases_idx1 f
    obtain ⟨c, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  barbell _ := hom_ext fun f e ↦ by
    erw [comp_v, sum_idx1Q]
    show _ = φK _
    rw [φK_root']
    simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, append_cast_assoc, append_cast_assoc', lft_append', rgt_append',
        lft_append_assoc, rgt_append_assoc, lft_append_assoc', rgt_append_assoc',
        lft_append_assoc_eta, rgt_append_assoc_eta, lft_append_assoc_eta', rgt_append_assoc_eta']
  forcing s f g hfg := by
    have h1 : αK * φK g = φK f - σK (φK f) := by
      rw [← φK_root' s, ← φK_ps' s, ← map_mul, ← map_sub]
      exact congrArg φK hfg
    have h2 : φK ((realA1.polyAction cs₁ ((CoxeterMatrix.A 1).simple s)) f) = σK (φK f) :=
      φK_ps' s f
    have h3 : σK (φK ((realA1.polyAction cs₁ ((CoxeterMatrix.A 1).simple s)) f)) = φK f := by
      rw [h2, σK_σ]
    refine hom_ext fun a e ↦ ?_
    rw [leftUnitor_inv_eq, leftUnitor_hom_eq, rightUnitor_inv_eq, rightUnitor_hom_eq]
    simp only [eqToHom_comp_v, comp_eqToHom_v, add_v]
    obtain ⟨b, rfl⟩ := cases_idx1 a
    obtain ⟨c, rfl⟩ := cases_idx1 e
    cases b <;> cases c <;>
      simp (config := {decide := true}) [startDotM, endDotM, mergeM, splitM, boxM,
        boxMat_v, whiskerRight_eq, whiskerLeft_eq, tensorHomM_v, id_v, comp_v, sum_idx1Q,
        sum_idx2, sum_idx3, sum_idx3', sum_idx01, sum_idx10, par_append, par_const1,
        append_eq_append,
        const1_eq, twQ_zero, twQ_one, twQ_two, σK_αK, σK_αKi, αK_mul_αKi, αKi_mul_αK,
        comp_eqToHom_v,
        eqToHom_comp_v, sum_idx0', σK_σ, φK_ps' s] <;>
      first
        | linear_combination h1
        | linear_combination -h1
        | linear_combination h2
        | linear_combination -h2
        | linear_combination h1 - h3
        | linear_combination -h1 - h2
        | linear_combination -h3
        | linear_combination h2 - h3

end QA1

namespace QA1

open QObj

/-- Boxes labelled by `x ∈ K`. -/
def boxK : K →ₐ[ℚ] End (𝟙_ QObj) where
  toFun x := boxMat x
  map_one' := hom_ext fun f e ↦ by
    rw [boxMat_v]
    change (1 : K) = if f = e then 1 else 0
    rw [if_pos (idx_zero rfl f e)]
  map_mul' a b := hom_ext fun f e ↦ by
    rw [boxMat_v, End.mul_def, comp_v, Finset.sum_eq_single e
      (fun g _ hg ↦ absurd (idx_zero rfl g e) hg) (fun h ↦ absurd (Finset.mem_univ e) h),
      boxMat_v, boxMat_v, mul_comm]
  map_zero' := hom_ext fun f e ↦ by rw [boxMat_v]; rfl
  map_add' a b := hom_ext fun f e ↦ by rw [boxMat_v, add_v, boxMat_v, boxMat_v]
  commutes' c := hom_ext fun f e ↦ by
    rw [boxMat_v, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_v]
    change c • (1 : K) = c • (if f = e then (1 : K) else 0)
    rw [if_pos (idx_zero rfl f e)]

/-- `D_Q` for `A₁` over `ℚ`: the twisted matrices over `K = ℚ(T)`, a box `q ∈ Q` acting by its
image in `K`. -/
abbrev locA1 : realA1.LocalizedDiagrammaticCategory cs₁ where
  toDiagrammaticHeckeModel := heckeA1
  boxQ := boxK.comp liftK
  boxQ_algebraMap f := by
    show boxK (liftK _) = boxMat (φK f)
    rw [liftK_algebraMap]; rfl

end QA1

/-- The maps `Q_{s^m} → Q_{s^n}`: scalars, zero unless `s^m = s^n`. -/
def sHom (m n : ℕ) : Submodule ℚ K where
  carrier := {a | (m : ZMod 2) ≠ n → a = 0}
  add_mem' ha hb h := by simp [ha h, hb h]
  zero_mem' _ := rfl
  smul_mem' c a ha h := by simp [ha h]

/-- The standard object `Q_{s^n}`. -/
@[ext]
structure SObj where
  /-- The length `n`. -/
  n : ℕ

instance : Category SObj where
  Hom X Y := sHom X.n Y.n
  id X := ⟨1, fun h ↦ absurd rfl h⟩
  comp {X Y Z} A B := ⟨B.1 * A.1, fun h ↦ by
    by_cases hXY : (X.n : ZMod 2) = Y.n
    · rw [B.2 (hXY ▸ h), zero_mul]
    · rw [A.2 hXY, mul_zero]⟩
  id_comp A := Subtype.ext (mul_one A.1)
  comp_id A := Subtype.ext (one_mul A.1)
  assoc A B C := Subtype.ext (mul_assoc C.1 B.1 A.1).symm

namespace SObj

/-- The scalar of a map. -/
abbrev a {X Y : SObj} (A : X ⟶ Y) : K := (show sHom X.n Y.n from A).1

theorem a_supp {X Y : SObj} (A : X ⟶ Y) (h : (X.n : ZMod 2) ≠ Y.n) : a A = 0 :=
  (show sHom X.n Y.n from A).2 h

theorem hom_ext {X Y : SObj} {A B : X ⟶ Y} (h : a A = a B) : A = B := Subtype.ext h

/-- A scalar as a map. -/
def mk' {X Y : SObj} (x : K) (hx : (X.n : ZMod 2) ≠ Y.n → x = 0) : X ⟶ Y := ⟨x, hx⟩

@[simp] theorem mk'_a {X Y : SObj} (x : K) (hx) : a (mk' (X := X) (Y := Y) x hx) = x := rfl

@[simp] theorem id_a (X : SObj) : a (𝟙 X) = 1 := rfl

@[simp] theorem comp_a {X Y Z : SObj} (A : X ⟶ Y) (B : Y ⟶ Z) : a (A ≫ B) = a B * a A := rfl

theorem eqToHom_a {X Y : SObj} (h : X = Y) : a (eqToHom h) = 1 := by subst h; rfl

/-- `A ⊗ B = A · s^m(B)`, `m` the length of the source of `A`. -/
def tensorHomS {X₁ Y₁ X₂ Y₂ : SObj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    (⟨X₁.n + X₂.n⟩ : SObj) ⟶ ⟨Y₁.n + Y₂.n⟩ :=
  mk' (a A * twQ (X₁.n : ZMod 2) (a B)) fun h ↦ by
    by_cases h₁ : (X₁.n : ZMod 2) = Y₁.n
    · have h₂ : (X₂.n : ZMod 2) ≠ Y₂.n := fun h₂ ↦ h (by push_cast; rw [h₁, h₂])
      rw [a_supp B h₂, map_zero, mul_zero]
    · rw [a_supp A h₁, zero_mul]

@[simp] theorem tensorHomS_a {X₁ Y₁ X₂ Y₂ : SObj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    a (tensorHomS A B) = a A * twQ (X₁.n : ZMod 2) (a B) := rfl

theorem tw_of_a {X Y : SObj} (A : X ⟶ Y) (x : K) :
    twQ (Y.n : ZMod 2) x * a A = twQ (X.n : ZMod 2) x * a A := by
  by_cases h : (X.n : ZMod 2) = Y.n
  · rw [h]
  · rw [a_supp A h, mul_zero, mul_zero]

theorem tensorHomS_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : SObj} (A₁ : X₁ ⟶ Y₁) (B₁ : X₂ ⟶ Y₂)
    (A₂ : Y₁ ⟶ Z₁) (B₂ : Y₂ ⟶ Z₂) :
    tensorHomS A₁ B₁ ≫ tensorHomS A₂ B₂ = tensorHomS (A₁ ≫ A₂) (B₁ ≫ B₂) := by
  refine hom_ext ?_
  simp only [comp_a, tensorHomS_a, map_mul]
  have := tw_of_a A₁ (a B₂)
  linear_combination (a A₂ * twQ (X₁.n : ZMod 2) (a B₁)) * this

theorem tensorHomS_id (X Y : SObj) : tensorHomS (𝟙 X) (𝟙 Y) = 𝟙 (⟨X.n + Y.n⟩ : SObj) :=
  hom_ext (by simp)

theorem tensorHomS_eqToHom_id {X X' : SObj} (h : X = X') (Y : SObj) :
    tensorHomS (eqToHom h) (𝟙 Y) = eqToHom (by rw [h]) := by
  subst h; rw [eqToHom_refl, tensorHomS_id, eqToHom_refl]

theorem tensorHomS_id_eqToHom (X : SObj) {Y Y' : SObj} (h : Y = Y') :
    tensorHomS (𝟙 X) (eqToHom h) = eqToHom (by rw [h]) := by
  subst h; rw [eqToHom_refl, tensorHomS_id, eqToHom_refl]

instance : MonoidalCategoryStruct SObj where
  tensorObj X Y := ⟨X.n + Y.n⟩
  whiskerLeft X _ _ B := tensorHomS (𝟙 X) B
  whiskerRight A Y := tensorHomS A (𝟙 Y)
  tensorHom A B := tensorHomS A B
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (SObj.ext (Nat.add_assoc _ _ _))
  leftUnitor X := eqToIso (SObj.ext (Nat.zero_add _))
  rightUnitor X := eqToIso (SObj.ext (Nat.add_zero _))

@[simp] theorem tensorObj_n (X Y : SObj) : (X ⊗ Y).n = X.n + Y.n := rfl

@[simp] theorem tensorUnit_n : (𝟙_ SObj).n = 0 := rfl

@[simp] theorem tensorHom_a {X₁ Y₁ X₂ Y₂ : SObj} (A : X₁ ⟶ Y₁) (B : X₂ ⟶ Y₂) :
    a (A ⊗ₘ B) = a A * twQ (X₁.n : ZMod 2) (a B) := rfl

@[simp] theorem whiskerLeft_a (X : SObj) {Y Y' : SObj} (B : Y ⟶ Y') :
    a (X ◁ B) = twQ (X.n : ZMod 2) (a B) := by
  show 1 * _ = _; rw [one_mul]

@[simp] theorem whiskerRight_a {X X' : SObj} (A : X ⟶ X') (Y : SObj) : a (A ▷ Y) = a A := by
  show _ * twQ _ 1 = _; rw [map_one, mul_one]

@[simp] theorem associator_hom_a (X Y Z : SObj) : a (α_ X Y Z).hom = 1 :=
  eqToHom_a (SObj.ext (Nat.add_assoc _ _ _))
@[simp] theorem associator_inv_a (X Y Z : SObj) : a (α_ X Y Z).inv = 1 :=
  eqToHom_a (SObj.ext (Nat.add_assoc _ _ _).symm)
@[simp] theorem leftUnitor_hom_a (X : SObj) : a (λ_ X).hom = 1 :=
  eqToHom_a (SObj.ext (Nat.zero_add _))
@[simp] theorem leftUnitor_inv_a (X : SObj) : a (λ_ X).inv = 1 :=
  eqToHom_a (SObj.ext (Nat.zero_add _).symm)
@[simp] theorem rightUnitor_hom_a (X : SObj) : a (ρ_ X).hom = 1 :=
  eqToHom_a (SObj.ext (Nat.add_zero _))
@[simp] theorem rightUnitor_inv_a (X : SObj) : a (ρ_ X).inv = 1 :=
  eqToHom_a (SObj.ext (Nat.add_zero _).symm)

instance : MonoidalCategory SObj where
  tensorHom_def A B := by
    show tensorHomS A B = tensorHomS A (𝟙 _) ≫ tensorHomS (𝟙 _) B
    rw [tensorHomS_comp, Category.comp_id, Category.id_comp]
  id_tensorHom_id X Y := tensorHomS_id X Y
  tensorHom_comp_tensorHom A₁ B₁ A₂ B₂ := tensorHomS_comp A₁ B₁ A₂ B₂
  whiskerLeft_id X Y := tensorHomS_id X Y
  id_whiskerRight X Y := tensorHomS_id X Y
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} A B C := hom_ext <| by
    simp only [comp_a, tensorHom_a, associator_hom_a, one_mul, mul_one, map_mul, tensorObj_n,
      Nat.cast_add, twQ_add, mul_assoc]
  leftUnitor_naturality {X Y} A := hom_ext <| by
    simp only [comp_a, whiskerLeft_a, leftUnitor_hom_a, tensorUnit_n, Nat.cast_zero, twQ_zero,
      one_mul, mul_one]
  rightUnitor_naturality {X Y} A := hom_ext <| by
    simp only [comp_a, whiskerRight_a, rightUnitor_hom_a, one_mul, mul_one]
  pentagon W X Y Z := hom_ext <| by simp
  triangle X Y := hom_ext <| by simp

instance : Preadditive SObj where
  homGroup X Y := inferInstanceAs (AddCommGroup (sHom X.n Y.n))
  add_comp _ _ _ A A' B := hom_ext (mul_add (a B) (a A) (a A'))
  comp_add _ _ _ A B B' := hom_ext (add_mul (a B) (a B') (a A))

@[simp] theorem add_a {X Y : SObj} (A B : X ⟶ Y) : a (A + B) = a A + a B := rfl

@[simp] theorem zero_a {X Y : SObj} : a (0 : X ⟶ Y) = 0 := rfl

@[simp] theorem sum_a {X Y : SObj} {ι : Type*} (s : Finset ι) (F : ι → (X ⟶ Y)) :
    a (∑ i ∈ s, F i) = ∑ i ∈ s, a (F i) :=
  map_sum ((sHom X.n Y.n).subtype.toAddMonoidHom) F s

instance : Linear ℚ SObj where
  homModule X Y := inferInstanceAs (Module ℚ (sHom X.n Y.n))
  smul_comp _ _ _ c A B := hom_ext (mul_smul_comm c (a B) (a A))
  comp_smul _ _ _ A c B := hom_ext (smul_mul_assoc c (a B) (a A))

@[simp] theorem smul_a {X Y : SObj} (c : ℚ) (A : X ⟶ Y) : a (c • A) = c • a A := rfl

instance : MonoidalPreadditive SObj where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

instance : MonoidalLinear ℚ SObj where
  whiskerLeft_smul _ _ _ c B := hom_ext (by simp)
  smul_whiskerRight _ _ _ c A := hom_ext (by simp)

/-- Boxes labelled by `x ∈ K`. -/
def sbox : K →ₐ[ℚ] End (𝟙_ SObj) where
  toFun x := mk' x fun h ↦ absurd rfl h
  map_one' := rfl
  map_mul' x y := hom_ext rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := hom_ext <| by
    rw [mk'_a, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_a]; rfl

@[simp] theorem sbox_a (x : K) : a (sbox x : 𝟙_ SObj ⟶ 𝟙_ SObj) = x := rfl

theorem foldr_n (n : ℕ) :
    (((List.replicate n (0 : Fin 1)).map fun _ ↦ (⟨1⟩ : SObj)).foldr (· ⊗ ·) (𝟙_ SObj)).n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.map_cons, List.foldr_cons, tensorObj_n, ih]
    show 1 + n = n + 1
    omega

end SObj

open SObj in
/-- `D_Q^std` for `A₁` over `ℚ`: the standard objects `Q_{s^n}`, maps scalars in `K = ℚ(T)`
(zero between different parities), `⊗` twisted by `s : T ↦ -T`; the box of `f ∈ R` is `φ(f)`. -/
abbrev stdA1 : realA1.StandardDiagrammaticCategory cs₁ where
  C := SObj
  obj _ := ⟨1⟩
  cap _ := { hom := mk' 1 fun h ↦ absurd (by decide) h, inv := mk' 1 fun h ↦ absurd (by decide) h
             hom_inv_id := hom_ext (mul_one 1), inv_hom_id := hom_ext (mul_one 1) }
  vertex s t hst _ := absurd (Subsingleton.elim s t) hst
  zigzag _ := hom_ext <| by simp [twQ_one]
  vertex_symm s t hst _ _ := absurd (Subsingleton.elim s t) hst
  obj_iso X := ⟨List.replicate X.n 0, ⟨eqToIso (SObj.ext (foldr_n X.n).symm)⟩⟩
  smul_id_injective c d h := by
    have h' : c • (1 : K) = d • (1 : K) := congrArg a h
    exact (algebraMap ℚ K).injective (by simpa [Algebra.smul_def] using h')
  zamolodchikov := by
    intro _ _ _ _ _ _ _ _ p q
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons _ e => exact absurd (Subsingleton.elim _ _) e.1.ne
    | cons _ e => exact absurd (Subsingleton.elim _ _) e.1.ne
  vertex_cyclic s t hst _ _ _ _ _ _ _ _ _ _ := absurd (Subsingleton.elim s t) hst
  box := sbox.comp φK
  box_injective x y h := φK_injective (congrArg a h)
  slide s f := hom_ext <| by
    simp only [comp_a, whiskerRight_a, whiskerLeft_a, leftUnitor_inv_a, leftUnitor_hom_a,
      rightUnitor_inv_a, rightUnitor_hom_a, AlgHom.comp_apply, sbox_a, one_mul, mul_one]
    show φK f = twQ ((1 : ℕ) : ZMod 2) (φK (realA1.polyAction cs₁ (cs₁.simple s) f))
    rw [φK_ps', Nat.cast_one, twQ_one, σK_σ]

/-- A splitting `P = S T`, `T S = 1` of an idempotent matrix through `K^r`. -/
structure Split {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K) where
  /-- The rank. -/
  r : ℕ
  /-- The inclusion of the image. -/
  S : Matrix ι (Fin r) K
  /-- The projection onto the image. -/
  T : Matrix (Fin r) ι K
  TS : T * S = 1
  ST : S * T = P

theorem exists_split {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι K) (hP : P * P = P) :
    Nonempty (Split P) := by
  let f := Matrix.toLin' P
  have hf : ∀ x, f (f x) = f x := fun x ↦ by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP]
  let E := LinearMap.range f
  let b := Module.finBasis K E
  let g : (ι → K) →ₗ[K] (Fin (Module.finrank K E) → K) :=
    b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  let i : (Fin (Module.finrank K E) → K) →ₗ[K] (ι → K) := E.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hgi : g ∘ₗ i = LinearMap.id := by
    refine LinearMap.ext fun w ↦ ?_
    have hy : f.rangeRestrict (i w) = b.equivFun.symm w := by
      obtain ⟨x, hx⟩ := (b.equivFun.symm w).2
      exact Subtype.ext (by
        change f (i w) = (b.equivFun.symm w : ι → K)
        change f (E.subtype (b.equivFun.symm w)) = _
        rw [Submodule.subtype_apply, ← hx, hf])
    change b.equivFun (f.rangeRestrict (i w)) = w
    rw [hy, LinearEquiv.apply_symm_apply]
  have hig : i ∘ₗ g = f := by
    refine LinearMap.ext fun x ↦ ?_
    change (E.subtype (b.equivFun.symm (b.equivFun (f.rangeRestrict x)))) = f x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact ⟨⟨_, LinearMap.toMatrix' i, LinearMap.toMatrix' g,
    by rw [← LinearMap.toMatrix'_comp, hgi, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, hig, LinearMap.toMatrix'_toLin']⟩⟩

namespace GA1

open CategoryTheory.Idempotents

open QObj

/-- The matrix of a morphism of `D_Q`. -/
def mv {X Y : QObj} (A : X ⟶ Y) : Matrix (Idx Y.n) (Idx X.n) K := Matrix.of (v A)

@[simp] theorem mv_apply {X Y : QObj} (A : X ⟶ Y) (f e) : mv A f e = v A f e := rfl

theorem mv_comp {X Y Z : QObj} (A : X ⟶ Y) (B : Y ⟶ Z) : mv (A ≫ B) = mv B * mv A := by
  ext g e; simp [Matrix.mul_apply]

theorem mv_add {X Y : QObj} (A B : X ⟶ Y) : mv (A + B) = mv A + mv B := by
  ext g e; simp

/-- The projection onto the subexpressions of parity `c`. -/
def pm (n : ℕ) (c : ZMod 2) : Matrix (Idx n) (Idx n) K :=
  Matrix.diagonal fun x ↦ if par x = c then 1 else 0

theorem pm_mul_pm (n : ℕ) (c : ZMod 2) : pm n c * pm n c = pm n c := by
  simp only [pm, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> simp

theorem pm_mul_pm_ne (n : ℕ) {c c' : ZMod 2} (h : c ≠ c') : pm n c * pm n c' = 0 := by
  simp only [pm, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_zero]
  congr 1; funext x
  split_ifs with h₁ h₂ <;> simp_all

theorem sum_pm (n : ℕ) : ∑ c, pm n c = 1 := by
  ext x y
  simp only [pm, Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · simp
  · simp

theorem pm_comm {X Y : QObj} (A : X ⟶ Y) (c : ZMod 2) : pm Y.n c * mv A = mv A * pm X.n c := by
  ext f e
  simp only [pm, Matrix.diagonal_mul, Matrix.mul_diagonal, mv_apply]
  by_cases h : par f = par e
  · rw [h]; ring
  · rw [v_supp A h]; ring

theorem pm_mv_pm {X Y : QObj} (A : X ⟶ Y) {c c' : ZMod 2} (h : c' ≠ c) :
    pm Y.n c' * mv A * pm X.n c = 0 := by
  rw [pm_comm, Matrix.mul_assoc, pm_mul_pm_ne _ h, Matrix.mul_zero]

/-- The idempotent `p` of a Karoubi object, restricted to the parity `c`. -/
def blk (P : Karoubi QObj) (c : ZMod 2) : Matrix (Idx P.X.n) (Idx P.X.n) K := pm P.X.n c * mv P.p

theorem mv_idem (P : Karoubi QObj) : mv P.p * mv P.p = mv P.p := by rw [← mv_comp, P.idem]

theorem blk_idem (P : Karoubi QObj) (c : ZMod 2) : blk P c * blk P c = blk P c := by
  simp only [blk]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mv P.p), ← pm_comm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pm _ c), pm_mul_pm, mv_idem]

/-- A chosen splitting of the parity-`c` part of a Karoubi object. -/
def spl (P : Karoubi QObj) (c : ZMod 2) : Split (blk P c) :=
  Classical.choice (exists_split _ (blk_idem P c))

/-- The inclusion `K^r → K^{Idx n}`. -/
abbrev sS (P : Karoubi QObj) (c : ZMod 2) := (spl P c).S

/-- The projection `K^{Idx n} → K^r`. -/
abbrev sT (P : Karoubi QObj) (c : ZMod 2) := (spl P c).T

theorem sT_sS (P : Karoubi QObj) (c : ZMod 2) : sT P c * sS P c = 1 := (spl P c).TS

theorem sS_sT (P : Karoubi QObj) (c : ZMod 2) : sS P c * sT P c = pm P.X.n c * mv P.p :=
  (spl P c).ST

theorem blk_sS (P : Karoubi QObj) (c : ZMod 2) : pm P.X.n c * mv P.p * sS P c = sS P c := by
  rw [← sS_sT, Matrix.mul_assoc, sT_sS, Matrix.mul_one]

theorem sT_blk (P : Karoubi QObj) (c : ZMod 2) : sT P c * (pm P.X.n c * mv P.p) = sT P c := by
  rw [← sS_sT, ← Matrix.mul_assoc, sT_sS, Matrix.one_mul]

theorem mv_sS (P : Karoubi QObj) (c : ZMod 2) : mv P.p * sS P c = sS P c := by
  have h : mv P.p * (pm P.X.n c * mv P.p) = pm P.X.n c * mv P.p := by
    rw [← Matrix.mul_assoc, ← pm_comm, Matrix.mul_assoc, mv_idem]
  conv_lhs => rw [← blk_sS]
  rw [← Matrix.mul_assoc, h, blk_sS]

theorem sT_mv (P : Karoubi QObj) (c : ZMod 2) : sT P c * mv P.p = sT P c := by
  conv_lhs => rw [← sT_blk]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, mv_idem, sT_blk]

theorem sT_sS_ne (P : Karoubi QObj) {c' c : ZMod 2} (h : c' ≠ c) : sT P c' * sS P c = 0 := by
  have h0 : pm P.X.n c' * mv P.p * (pm P.X.n c * mv P.p) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mv P.p), ← pm_comm, Matrix.mul_assoc (pm _ c),
      ← Matrix.mul_assoc (pm _ c'), pm_mul_pm_ne _ h, Matrix.zero_mul]
  rw [← sT_blk P c', ← blk_sS P c, Matrix.mul_assoc, ← Matrix.mul_assoc (pm _ c' * mv P.p), h0,
    Matrix.zero_mul, Matrix.mul_zero]

theorem sum_sS_sT (P : Karoubi QObj) : ∑ c, sS P c * sT P c = mv P.p := by
  simp only [sS_sT, ← Finset.sum_mul, sum_pm, Matrix.one_mul]

theorem sS_row (P : Karoubi QObj) (c : ZMod 2) {x : Idx P.X.n} (hx : par x ≠ c)
    (a : Fin (spl P c).r) : sS P c x a = 0 := by
  rw [← blk_sS, Matrix.mul_assoc]
  simp [pm, Matrix.diagonal_mul, hx]

theorem sT_col (P : Karoubi QObj) (c : ZMod 2) {x : Idx P.X.n} (hx : par x ≠ c)
    (a : Fin (spl P c).r) : sT P c a x = 0 := by
  rw [← sT_blk, pm_comm, ← Matrix.mul_assoc]
  simp [pm, Matrix.mul_diagonal, hx]

/-- `G(P) = ⨁_{c} Q_{s^c}^{r_c}`. -/
def gObj (P : Karoubi QObj) : Mat_ SObj := ⟨Σ c : ZMod 2, Fin (spl P c).r, fun i ↦ ⟨i.1.val⟩⟩

theorem gObj_par (P : Karoubi QObj) (i : (gObj P).ι) : (((gObj P).X i).n : ZMod 2) = i.1 :=
  ZMod.natCast_zmod_val i.1

/-- The coordinates of `f : P → Q` in the chosen bases. -/
def gMat {P Q : Karoubi QObj} (f : P.X ⟶ Q.X) (c c' : ZMod 2) :
    Matrix (Fin (spl Q c').r) (Fin (spl P c).r) K :=
  sT Q c' * mv f * sS P c

theorem gMat_ne {P Q : Karoubi QObj} (f : P ⟶ Q) {c c' : ZMod 2} (h : c' ≠ c) :
    gMat f.f c c' = 0 := by
  rw [gMat, ← sT_blk Q c', ← blk_sS P c]
  have h0 : pm Q.X.n c' * mv Q.p * mv f.f * (pm P.X.n c * mv P.p * sS P c) = 0 := by
    rw [Matrix.mul_assoc (pm _ c'), ← mv_comp, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      pm_mv_pm _ h, Matrix.zero_mul, Matrix.zero_mul]
  simp only [Matrix.mul_assoc] at h0 ⊢
  rw [h0, Matrix.mul_zero]

/-- `G` on morphisms. -/
def gMap {P Q : Karoubi QObj} (f : P ⟶ Q) : gObj P ⟶ gObj Q :=
  fun i j ↦ SObj.mk' (gMat f.f i.1 j.1 j.2 i.2) fun h ↦ by
    rw [gMat_ne f (fun hc ↦ h (by rw [gObj_par, gObj_par, hc]))]; rfl

@[simp] theorem gMap_a {P Q : Karoubi QObj} (f : P ⟶ Q) (i j) :
    SObj.a (gMap f i j) = gMat f.f i.1 j.1 j.2 i.2 := rfl

open scoped Classical in
theorem mat_id_a (M : Mat_ SObj) (i j : M.ι) :
    SObj.a ((𝟙 M : M ⟶ M) i j) = if i = j then 1 else 0 := by
  rw [Mat_.id_apply]
  split_ifs with h
  · exact SObj.eqToHom_a _
  · rfl

theorem mat_comp_a {M N O : Mat_ SObj} (A : M ⟶ N) (B : N ⟶ O) (i k) :
    SObj.a ((A ≫ B) i k) = ∑ j, SObj.a (B j k) * SObj.a (A i j) := by
  rw [Mat_.comp_apply, SObj.sum_a]; rfl

theorem gMap_id (P : Karoubi QObj) : gMap (𝟙 P) = 𝟙 (gObj P) := by
  refine Mat_.hom_ext _ _ fun i j ↦ SObj.hom_ext ?_
  rw [gMap_a, mat_id_a]
  obtain ⟨c, a⟩ := i
  obtain ⟨c', b⟩ := j
  by_cases hc : c' = c
  · subst hc
    have : gMat (𝟙 P : P ⟶ P).f c' c' = 1 := by
      change sT P c' * mv P.p * sS P c' = 1
      rw [Matrix.mul_assoc, mv_sS, sT_sS]
    rw [this, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · have hb : b = a := h1
      subst hb
      exact absurd rfl h2
    · exact absurd (eq_of_heq (Sigma.mk.inj_iff.mp h2).2).symm h1
    · rfl
  · rw [gMat_ne (𝟙 P) hc, Matrix.zero_apply]
    split_ifs with h
    · exact absurd (congrArg Sigma.fst h).symm hc
    · rfl

theorem gMat_comp {P Q R : Karoubi QObj} (f : P ⟶ Q) (g : Q ⟶ R) (c c'' : ZMod 2) :
    ∑ c', gMat g.f c' c'' * gMat f.f c c' = gMat (f ≫ g).f c c'' := by
  have e : ∀ c', gMat g.f c' c'' * gMat f.f c c' =
      sT R c'' * mv g.f * (sS Q c' * sT Q c') * (mv f.f * sS P c) := fun c' ↦ by
    simp only [gMat, Matrix.mul_assoc]
  have hq : mv Q.p * mv f.f = mv f.f := by rw [← mv_comp, Karoubi.comp_p]
  simp only [e]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_sS_sT, gMat, Karoubi.comp_f, mv_comp]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (mv Q.p), hq]

theorem gMap_comp {P Q R : Karoubi QObj} (f : P ⟶ Q) (g : Q ⟶ R) :
    gMap (f ≫ g) = gMap f ≫ gMap g := by
  refine Mat_.hom_ext _ _ fun i k ↦ SObj.hom_ext ?_
  rw [gMap_a, mat_comp_a]
  erw [Fintype.sum_sigma]
  rw [← gMat_comp, Matrix.sum_apply]
  simp only [Matrix.mul_apply]
  rfl

/-- `G : Kar(D_Q) → Mat(D_Q^std)` on the Karoubi envelope of the `A₁` model: an idempotent `p`
of `B_s^n` goes to `⨁_c Q_{s^c}^{r_c}`, `r_c` the rank of the parity-`c` part of `p`, a map to
its matrix in chosen bases of the images. -/
def gFunctor : Karoubi QObj ⥤ Mat_ SObj where
  obj := gObj
  map := gMap
  map_id := gMap_id
  map_comp := gMap_comp

instance : gFunctor.Additive where
  map_add {P Q f g} := Mat_.hom_ext _ _ fun i j ↦ SObj.hom_ext <| by
    change gMat (f.f + g.f) i.1 j.1 j.2 i.2 = gMat f.f i.1 j.1 j.2 i.2 + gMat g.f i.1 j.1 j.2 i.2
    rw [gMat, gMat, gMat, mv_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

end GA1

end RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Karoubi
