import Canon.CategoryTheory.Monoidal.Center.Unitary
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas


noncomputable section

open CategoryTheory MonoidalCategory Limits PivotalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Center.Unitary


structure GV : Type 1 where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  deg : ι → ℤˣ

attribute [instance] GV.fin GV.dec

def homSub (X Y : GV) : Submodule ℂ (Matrix X.ι Y.ι ℂ) where
  carrier := {M | ∀ i j, X.deg i ≠ Y.deg j → M i j = 0}
  add_mem' {a b} ha hb i j h := by
    change a i j + b i j = 0
    rw [ha i j h, hb i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c a ha i j h := by
    change c * a i j = 0
    rw [ha i j h, mul_zero]

def gcomp {X Y Z : GV} (f : homSub X Y) (g : homSub Y Z) : homSub X Z :=
  ⟨f.1 * g.1, fun i k h => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : X.deg i = Y.deg j
    · rw [g.2 j k (fun e => h (hij.trans e)), mul_zero]
    · rw [f.2 i j hij, zero_mul]⟩

instance category : Category GV where
  Hom X Y := homSub X Y
  id X := ⟨1, fun i j h => Matrix.one_apply_ne (fun e => h (congrArg X.deg e))⟩
  comp := gcomp
  id_comp _ := Subtype.ext (Matrix.one_mul _)
  comp_id _ := Subtype.ext (Matrix.mul_one _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _)

def m {X Y : GV} (f : X ⟶ Y) : Matrix X.ι Y.ι ℂ := Subtype.val (f : homSub X Y)

theorem hom_ext {X Y : GV} {f g : X ⟶ Y} (h : ∀ i j, m f i j = m g i j) : f = g :=
  Subtype.ext (Matrix.ext h)

theorem m_eq_zero {X Y : GV} (f : X ⟶ Y) {i : X.ι} {j : Y.ι} (h : X.deg i ≠ Y.deg j) :
    m f i j = 0 :=
  (f : homSub X Y).2 i j h

def mk {X Y : GV} (M : Matrix X.ι Y.ι ℂ) (h : ∀ i j, X.deg i ≠ Y.deg j → M i j = 0) :
    X ⟶ Y :=
  ⟨M, h⟩

@[simp] theorem m_mk {X Y : GV} (M : Matrix X.ι Y.ι ℂ)
    (h : ∀ i j, X.deg i ≠ Y.deg j → M i j = 0) (i j) : m (mk M h) i j = M i j := rfl
@[simp] theorem m_id (X : GV) (i j : X.ι) : m (𝟙 X) i j = if i = j then 1 else 0 := rfl
@[simp] theorem m_comp {X Y Z : GV} (f : X ⟶ Y) (g : Y ⟶ Z) (i k) :
    m (f ≫ g) i k = ∑ j, m f i j * m g j k := rfl

instance preadditive : Preadditive GV where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSub X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.add_mul f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.mul_add f.1 g.1 g'.1)

instance linear : Linear ℂ GV where
  homModule X Y := inferInstanceAs (Module ℂ (homSub X Y))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.smul_mul c f.1 g.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.mul_smul f.1 c g.1)

@[simp] theorem m_add {X Y : GV} (f g : X ⟶ Y) (i j) : m (f + g) i j = m f i j + m g i j := rfl
@[simp] theorem m_smul {X Y : GV} (c : ℂ) (f : X ⟶ Y) (i j) : m (c • f) i j = c * m f i j := rfl
@[simp] theorem m_zero {X Y : GV} (i j) : m (0 : X ⟶ Y) i j = 0 := rfl
@[simp] theorem m_neg {X Y : GV} (f : X ⟶ Y) (i j) : m (-f) i j = -m f i j := rfl


abbrev unitObj : GV := ⟨Unit, fun _ => 1⟩

abbrev tens (X Y : GV) : GV := ⟨X.ι × Y.ι, fun p => X.deg p.1 * Y.deg p.2⟩

def tensHom {X₁ Y₁ X₂ Y₂ : GV} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : tens X₁ X₂ ⟶ tens Y₁ Y₂ :=
  mk (fun p q => m f p.1 q.1 * m g p.2 q.2) fun p q h => by
    by_cases h1 : X₁.deg p.1 = Y₁.deg q.1
    · refine mul_eq_zero_of_right _ (m_eq_zero g fun h2 => h ?_)
      change X₁.deg p.1 * X₂.deg p.2 = Y₁.deg q.1 * Y₂.deg q.2
      rw [h1, h2]
    · exact mul_eq_zero_of_left (m_eq_zero f h1) _

def perm {X Y : GV} (e : X.ι → Y.ι) (he : ∀ p, Y.deg (e p) = X.deg p) : X ⟶ Y :=
  mk (fun p q => if e p = q then 1 else 0) fun p q h => if_neg fun h' => h (h' ▸ he p).symm

@[simp] theorem m_perm {X Y : GV} (e : X.ι → Y.ι) (he : ∀ p, Y.deg (e p) = X.deg p) (p q) :
    m (perm e he) p q = if e p = q then 1 else 0 := rfl

def permIso {X Y : GV} (e : X.ι ≃ Y.ι) (he : ∀ p, Y.deg (e p) = X.deg p) : X ≅ Y where
  hom := perm e he
  inv := perm e.symm fun q => by rw [← he, e.apply_symm_apply]
  hom_inv_id := hom_ext fun p q => by
    simp only [m_comp, m_perm, m_id, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Equiv.symm_apply_eq, Equiv.apply_eq_iff_eq]
  inv_hom_id := hom_ext fun p q => by
    simp only [m_comp, m_perm, m_id, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Equiv.apply_symm_apply]

@[simp] theorem m_permIso_hom {X Y : GV} (e : X.ι ≃ Y.ι) (he : ∀ p, Y.deg (e p) = X.deg p)
    (p q) : m (permIso e he).hom p q = if e p = q then 1 else 0 := rfl
@[simp] theorem m_permIso_inv {X Y : GV} (e : X.ι ≃ Y.ι) (he : ∀ p, Y.deg (e p) = X.deg p)
    (p q) : m (permIso e he).inv p q = if e.symm p = q then 1 else 0 := rfl

instance monoidalStruct : MonoidalCategoryStruct GV where
  tensorObj := tens
  whiskerLeft X _ _ f := tensHom (𝟙 X) f
  whiskerRight f Y := tensHom f (𝟙 Y)
  tensorHom := tensHom
  tensorUnit := unitObj
  associator X Y Z := permIso (Equiv.prodAssoc X.ι Y.ι Z.ι) fun _ => by simp [mul_assoc]
  leftUnitor X := permIso (Equiv.punitProd X.ι) fun _ => by simp
  rightUnitor X := permIso (Equiv.prodPUnit X.ι) fun _ => by simp

@[simp] theorem tensorObj_ι (X Y : GV) : (X ⊗ Y).ι = (X.ι × Y.ι) := rfl
@[simp] theorem tensorObj_deg (X Y : GV) (p : (X ⊗ Y).ι) :
    (X ⊗ Y).deg p = X.deg p.1 * Y.deg p.2 := rfl
@[simp] theorem tensorUnit_ι : (𝟙_ GV).ι = Unit := rfl
@[simp] theorem m_tensorHom {X₁ Y₁ X₂ Y₂ : GV} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (p q) :
    m (f ⊗ₘ g) p q = m f p.1 q.1 * m g p.2 q.2 := rfl
@[simp] theorem m_whiskerLeft (X : GV) {Y Z : GV} (f : Y ⟶ Z) (p q) :
    m (X ◁ f) p q = (if p.1 = q.1 then 1 else 0) * m f p.2 q.2 := rfl
@[simp] theorem m_whiskerRight {X Y : GV} (f : X ⟶ Y) (Z : GV) (p q) :
    m (f ▷ Z) p q = m f p.1 q.1 * (if p.2 = q.2 then 1 else 0) := rfl
@[simp] theorem m_associator_hom (X Y Z : GV) (p q) :
    m (α_ X Y Z).hom p q = if (p.1.1, p.1.2, p.2) = q then 1 else 0 := rfl
@[simp] theorem m_associator_inv (X Y Z : GV) (p q) :
    m (α_ X Y Z).inv p q = if ((p.1, p.2.1), p.2.2) = q then 1 else 0 := rfl
@[simp] theorem m_leftUnitor_hom (X : GV) (p q) :
    m (λ_ X).hom p q = if p.2 = q then 1 else 0 := rfl
@[simp] theorem m_leftUnitor_inv (X : GV) (p q) :
    m (λ_ X).inv p q = if ((), p) = q then 1 else 0 := rfl
@[simp] theorem m_rightUnitor_hom (X : GV) (p q) :
    m (ρ_ X).hom p q = if p.1 = q then 1 else 0 := rfl
@[simp] theorem m_rightUnitor_inv (X : GV) (p q) :
    m (ρ_ X).inv p q = if (p, ()) = q then 1 else 0 := rfl

theorem tens_eq_iff {X Y : GV} (p q : (X ⊗ Y).ι) : p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  Prod.ext_iff

@[simp] theorem unit_eq (a b : (𝟙_ GV).ι) : a = b ↔ True := iff_true_intro rfl

instance monoidal : MonoidalCategory GV where
  tensorHom_def _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, ite_mul, mul_ite]
  id_tensorHom_id _ _ := hom_ext fun p q => by
    simp only [m_tensorHom, m_id, tens_eq_iff]; split_ifs <;> simp_all
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]
  whiskerLeft_id _ _ := hom_ext fun p q => by
    simp only [m_whiskerLeft, m_id, tens_eq_iff]; split_ifs <;> simp_all
  id_whiskerRight _ _ := hom_ext fun p q => by
    simp only [m_whiskerRight, m_id, tens_eq_iff]; split_ifs <;> simp_all
  associator_naturality _ _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, ite_mul, mul_ite, Prod.ext_iff, ite_and, mul_assoc]
  leftUnitor_naturality _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, ite_mul, mul_ite]
    exact fun h => (h rfl).elim
  rightUnitor_naturality _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, ite_mul, mul_ite]
    exact fun h => (h rfl).elim
  pentagon _ _ _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, Prod.ext_iff, ite_and]
    split_ifs <;> simp_all
  triangle _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, Prod.ext_iff, ite_and]
    split_ifs <;> simp_all

attribute [-simp] m_associator_hom m_associator_inv m_leftUnitor_inv m_rightUnitor_inv

@[simp] theorem m_associator_hom' (X Y Z : GV) (p q) : m (α_ X Y Z).hom p q =
    if p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0 := by
  rw [m_associator_hom]; rcases q with ⟨a, b, c⟩; simp
@[simp] theorem m_associator_inv' (X Y Z : GV) (p q) : m (α_ X Y Z).inv p q =
    if p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then 1 else 0 := by
  rw [m_associator_inv]; rcases q with ⟨⟨a, b⟩, c⟩; simp [and_assoc]
@[simp] theorem m_leftUnitor_inv' (X : GV) (p q) :
    m (λ_ X).inv p q = if p = q.2 then 1 else 0 := by
  rw [m_leftUnitor_inv]; rcases q with ⟨⟨⟩, x⟩; simp
@[simp] theorem m_rightUnitor_inv' (X : GV) (p q) :
    m (ρ_ X).inv p q = if p = q.1 then 1 else 0 := by
  rw [m_rightUnitor_inv]; rcases q with ⟨x, ⟨⟩⟩; simp

instance uniqueUnit : Unique (𝟙_ GV).ι := inferInstanceAs (Unique Unit)

instance monoidalPreadditive : MonoidalPreadditive GV where
  whiskerLeft_zero := hom_ext fun p q => by simp
  zero_whiskerRight := hom_ext fun p q => by simp
  whiskerLeft_add _ _ := hom_ext fun p q => by simp [mul_add]
  add_whiskerRight _ _ := hom_ext fun p q => by simp; split_ifs <;> simp

instance monoidalLinear : MonoidalLinear ℂ GV where
  whiskerLeft_smul _ _ _ _ _ := hom_ext fun p q => by simp [mul_left_comm]
  smul_whiskerRight _ _ _ _ _ := hom_ext fun p q => by simp


theorem deg_mul_self (g : ℤˣ) : g * g = 1 := Int.units_mul_self g

def coevM (X : GV) : 𝟙_ GV ⟶ X ⊗ X :=
  mk (fun _ q => if q.1 = q.2 then 1 else 0) fun _ q h => if_neg fun e => h (by
    change 1 = X.deg q.1 * X.deg q.2
    rw [e, deg_mul_self])

def evM (X : GV) : X ⊗ X ⟶ 𝟙_ GV :=
  mk (fun p _ => if p.1 = p.2 then 1 else 0) fun p _ h => if_neg fun e => h (by
    change X.deg p.1 * X.deg p.2 = 1
    rw [e, deg_mul_self])

@[simp] theorem m_coevM (X : GV) (p q) : m (coevM X) p q = if q.1 = q.2 then 1 else 0 := by
  with_unfolding_all rfl
@[simp] theorem m_evM (X : GV) (p q) : m (evM X) p q = if p.1 = p.2 then 1 else 0 := rfl

@[instance_reducible] def selfPair (X : GV) : ExactPairing X X where
  coevaluation' := coevM X
  evaluation' := evM X
  coevaluation_evaluation' := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, ite_and, -Finset.sum_boole]
    try (split_ifs <;> simp_all)
  evaluation_coevaluation' := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, ite_and, -Finset.sum_boole]
    try (split_ifs <;> simp_all)

instance leftRigid : LeftRigidCategory GV where
  leftDual X := { leftDual := X, exact := selfPair X }

@[simp] theorem m_coev (X : GV) (p q) : m (η_ (ᘁX) X) p q = if q.1 = q.2 then 1 else 0 := by
  with_unfolding_all rfl
@[simp] theorem m_ev (X : GV) (p q) : m (ε_ (ᘁX) X) p q = if p.1 = p.2 then 1 else 0 := rfl

theorem m_leftAdjointMate_gen {X Y : GV} (hX : HasLeftDual X) (hY : HasLeftDual Y) (f : X ⟶ Y)
    (p : (@HasLeftDual.leftDual _ _ _ Y hY).ι) (q : (@HasLeftDual.leftDual _ _ _ X hX).ι) :
    m (@leftAdjointMate _ _ _ X Y hX hY f) p q = ∑ a, ∑ b,
      m (@ExactPairing.coevaluation _ _ _ _ _ hX.exact) () (q, a) * m f a b *
        m (@ExactPairing.evaluation _ _ _ _ _ hY.exact) (b, p) () := by
  simp [leftAdjointMate, Fintype.sum_prod_type, mul_ite, ite_mul, Finset.mul_sum, mul_assoc,
    ite_and, -Finset.sum_boole]

theorem m_leftAdjointMate {X Y : GV} (f : X ⟶ Y) (p q) :
    m (leftAdjointMate f) p q = m f q p := by
  rw [m_leftAdjointMate_gen]
  simp [mul_ite, ite_mul]

theorem sum_leftDual {X Y : GV} (f : (ᘁ(X ⊗ Y)).ι → ℂ) :
    ∑ x, f x = ∑ a : X.ι, ∑ b : Y.ι, f (a, b) :=
  Fintype.sum_prod_type _
@[simp] theorem sum_tens {X Y : GV} (f : (X ⊗ Y).ι → ℂ) : ∑ x, f x = ∑ a, ∑ b, f (a, b) :=
  Fintype.sum_prod_type _

theorem m_tensor_coev (A B : GV) (p) (q : (((ᘁB : GV) ⊗ (ᘁA : GV)) ⊗ (A ⊗ B)).ι) :
    m (η_ ((ᘁB : GV) ⊗ (ᘁA : GV)) (A ⊗ B)) p q =
      if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then 1 else 0 := by
  rw [ExactPairing.tensor_coevaluation]
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.comp_id, Category.id_comp,
    id_whiskerRight]
  simp only [m_comp, m_id, m_whiskerLeft, m_whiskerRight, m_associator_hom', m_associator_inv',
    m_rightUnitor_inv', m_leftUnitor_hom, m_rightUnitor_hom, m_coev, m_ev, sum_tens, mul_ite,
    ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and,
    Finset.sum_const_zero, Fintype.sum_unique, Finset.sum_ite_irrel, tens_eq_iff]
  try (split_ifs <;> simp_all)

theorem m_tensor_ev (A B : GV) (p : ((A ⊗ B) ⊗ ((ᘁB : GV) ⊗ (ᘁA : GV))).ι) (q) :
    m (ε_ ((ᘁB : GV) ⊗ (ᘁA : GV)) (A ⊗ B)) p q =
      if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then 1 else 0 := by
  rw [ExactPairing.tensor_evaluation]
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.comp_id, Category.id_comp,
    id_whiskerRight]
  simp only [m_comp, m_id, m_whiskerLeft, m_whiskerRight, m_associator_hom', m_associator_inv',
    m_rightUnitor_inv', m_leftUnitor_hom, m_rightUnitor_hom, m_coev, m_ev, sum_tens, mul_ite,
    ite_mul, mul_one, one_mul,
    mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and,
    Finset.sum_const_zero, Fintype.sum_unique, Finset.sum_ite_irrel, tens_eq_iff]
  try (split_ifs <;> simp_all)

theorem sum_ite_ite_eq {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (q : α) : (∑ x, if P x then (if q = x then (1 : ℂ) else 0) else 0) = if P q then 1 else 0 := by
  rw [Finset.sum_eq_single q (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp

theorem m_leftDualTensorIso_hom (A B : GV) (p q) :
    m (leftDualTensorIso A B).hom p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  simp only [leftDualTensorIso, leftDualIso]
  rw [m_leftAdjointMate_gen]
  simp only [m_comp, m_id, m_whiskerLeft, m_whiskerRight, m_tensorHom, m_coev, m_ev, sum_tens,
    sum_leftDual, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and, Finset.sum_const_zero,
    Fintype.sum_unique, Finset.sum_ite_irrel, tens_eq_iff, m_tensor_coev]
  try (split_ifs <;> simp_all)

theorem m_leftDualTensorIso_inv (A B : GV) (p q) :
    m (leftDualTensorIso A B).inv p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  simp only [leftDualTensorIso, leftDualIso]
  rw [m_leftAdjointMate_gen]
  simp only [m_id, m_coev, m_tensor_ev, mul_ite, ite_mul, one_mul, zero_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero,
    Finset.sum_ite_irrel]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_self,
    Finset.sum_const_zero, Finset.sum_ite_irrel]
  rw [sum_ite_ite_eq]
  split_ifs <;> simp_all

instance pivotal : PivotalCategory GV where
  pivot X := Iso.refl X
  pivot_naturality f := hom_ext fun p q => by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [m_leftAdjointMate, m_leftAdjointMate]
  pivot_tensor A B := hom_ext fun p q => by
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    simp only [Iso.refl_hom, m_comp, m_tensorHom, m_id, m_leftAdjointMate,
      m_leftDualTensorIso_hom, m_leftDualTensorIso_inv, sum_tens, sum_leftDual, mul_ite, ite_mul,
      mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ite_and, Finset.sum_const_zero, Finset.sum_ite_irrel, Prod.mk.injEq]
    try (split_ifs <;> simp_all)

def swapIso (X Y : GV) : X ⊗ Y ≅ Y ⊗ X :=
  permIso (Equiv.prodComm X.ι Y.ι) fun _ => mul_comm _ _

@[simp] theorem m_swapIso_hom (X Y : GV) (p q) :
    m (swapIso X Y).hom p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  show (if (p.2, p.1) = q then (1 : ℂ) else 0) = _
  rcases q with ⟨a, b⟩; simp [and_comm]
@[simp] theorem m_swapIso_inv (X Y : GV) (p q) :
    m (swapIso X Y).inv p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  show (if (p.2, p.1) = q then (1 : ℂ) else 0) = _
  rcases q with ⟨a, b⟩; simp [and_comm]

instance braided : BraidedCategory GV where
  braiding := swapIso
  braiding_naturality_right _ _ _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, ite_and, -Finset.sum_boole, mul_comm]
  braiding_naturality_left _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, ite_and, -Finset.sum_boole, mul_comm]
  hexagon_forward _ _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, ite_and, -Finset.sum_boole]
    try (split_ifs <;> simp_all)
  hexagon_reverse _ _ _ := hom_ext fun p q => by
    simp [Fintype.sum_prod_type, mul_ite, ite_and, -Finset.sum_boole]
    try (split_ifs <;> simp_all)


@[simp] theorem pivot_hom_eq (X : GV) : (pivot X).hom = 𝟙 X := rfl
@[simp] theorem pivot_inv_eq (X : GV) : (pivot X).inv = 𝟙 X := rfl

theorem m_leftTrace {X : GV} (f : X ⟶ X) (p q) : m (leftTrace f) p q = ∑ i, m f i i := by
  simp only [leftTrace]
  simp only [m_comp, m_id, m_whiskerLeft, m_whiskerRight, m_coev, m_ev, sum_tens,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and, Finset.sum_const_zero,
    Fintype.sum_unique, Finset.sum_ite_irrel, pivot_hom_eq, pivot_inv_eq, Category.comp_id,
    Category.id_comp]
  rfl

theorem m_rightTrace {X : GV} (f : X ⟶ X) (p q) : m (rightTrace f) p q = ∑ i, m f i i := by
  simp only [rightTrace, pivot_inv_eq, Category.id_comp]
  simp only [m_comp, m_id, m_whiskerLeft, m_whiskerRight, m_coev, m_ev, sum_tens,
    mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_and, Finset.sum_const_zero,
    Fintype.sum_unique, Finset.sum_ite_irrel, pivot_hom_eq, pivot_inv_eq, Category.comp_id,
    Category.id_comp]
  show ∑ x : X.ι, ∑ y : X.ι, m (𝟙 X) x y * m f y x = _
  simp

theorem unitHom_eq (f : 𝟙_ GV ⟶ 𝟙_ GV) : f = m f () () • 𝟙 (𝟙_ GV) :=
  hom_ext fun p q => by
    rcases p; rcases q
    simp

def elem {X Y : GV} (a : X.ι) (b : Y.ι) (h : X.deg a = Y.deg b) : X ⟶ Y :=
  mk (fun x y => if x = a ∧ y = b then 1 else 0) fun x y hxy => if_neg fun e => hxy (by
    rw [e.1, e.2, h])

@[simp] theorem m_elem {X Y : GV} (a : X.ι) (b : Y.ι) (h : X.deg a = Y.deg b) (x y) :
    m (elem a b h) x y = if x = a ∧ y = b then 1 else 0 := rfl

theorem trace_elem {X Y : GV} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) (h : Y.deg j = X.deg i) :
    ∑ x, m (f ≫ elem j i h) x x = m f i j := by
  simp [ite_and, mul_ite, Finset.sum_ite_irrel]

theorem trace_elem' {X Y : GV} (g : Y ⟶ X) (i : X.ι) (j : Y.ι) (h : X.deg i = Y.deg j) :
    ∑ x, m (elem i j h ≫ g) x x = m g j i := by
  simp [ite_and, ite_mul, Finset.sum_ite_irrel]

instance nondegenerate : IsNondegenerateSpherical GV ℂ where
  leftTrace_eq_rightTrace f := hom_ext fun p q => by rw [m_leftTrace, m_rightTrace]
  bijective_smul_id := by
    refine ⟨fun c d h => ?_, fun f => ⟨m f () (), (unitHom_eq f).symm⟩⟩
    have := congrArg (fun g => m g () ()) h
    simpa using this
  finiteDimensional_hom X Y := inferInstanceAs (FiniteDimensional ℂ (homSub X Y))
  nondegenerate A B := by
    refine ⟨fun f hf => hom_ext fun i j => ?_, fun g hg => hom_ext fun j i => ?_⟩
    · by_cases hd : A.deg i = B.deg j
      · have h := congrArg (fun t => m t () ()) (hf (elem j i hd.symm))
        simp only [tracePairing, LinearMap.mk₂_apply, m_leftTrace, m_zero] at h
        rw [trace_elem] at h
        simpa using h
      · simpa using m_eq_zero f hd
    · by_cases hd : B.deg j = A.deg i
      · have h := congrArg (fun t => m t () ()) (hg (elem i j hd.symm))
        simp only [tracePairing, LinearMap.mk₂_apply, m_leftTrace, m_zero] at h
        rw [trace_elem'] at h
        simpa using h
      · simpa using m_eq_zero g hd

end QT.Witnesses.CategoryTheory.Monoidal.Center.Unitary
