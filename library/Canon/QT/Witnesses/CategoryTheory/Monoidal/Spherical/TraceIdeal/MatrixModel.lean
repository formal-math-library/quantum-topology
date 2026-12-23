import Canon.CategoryTheory.Monoidal.Spherical.TraceIdeal
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Rat


namespace QT.Witnesses.CategoryTheory.Monoidal.Spherical.TraceIdeal.MatrixModel

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.PivotalCategory _root_.CategoryTheory.ObjectProperty

open scoped Kronecker

structure MatObj : Type 1 where
  carrier : Type
  [fin : Fintype carrier]
  [dec : DecidableEq carrier]

attribute [scoped instance] MatObj.fin MatObj.dec

structure MatHom (X Y : MatObj) : Type where
  mat : Matrix Y.carrier X.carrier ℚ

theorem MatHom.ext' {X Y : MatObj} {f g : MatHom X Y} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; cases h; rfl

scoped instance matCat : Category MatObj where
  Hom X Y := MatHom X Y
  id _ := ⟨1⟩
  comp f g := ⟨MatHom.mat g * MatHom.mat f⟩
  id_comp f := MatHom.ext' (Matrix.mul_one (MatHom.mat f))
  comp_id f := MatHom.ext' (Matrix.one_mul (MatHom.mat f))
  assoc f g h := MatHom.ext' (Matrix.mul_assoc (MatHom.mat h) (MatHom.mat g) (MatHom.mat f)).symm


theorem hom_ext {X Y : MatObj} {f g : X ⟶ Y} (h : MatHom.mat f = MatHom.mat g) : f = g :=
  MatHom.ext' h

@[simp] theorem mat_comp {X Y Z : MatObj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    MatHom.mat (f ≫ g) = MatHom.mat g * MatHom.mat f := rfl

@[simp] theorem mat_id (X : MatObj) : MatHom.mat (𝟙 X) = 1 := rfl

scoped instance (X Y : MatObj) : Zero (MatHom X Y) := ⟨⟨0⟩⟩

scoped instance (X Y : MatObj) : Add (MatHom X Y) := ⟨fun f g => ⟨f.mat + g.mat⟩⟩

scoped instance (X Y : MatObj) : Neg (MatHom X Y) := ⟨fun f => ⟨-f.mat⟩⟩

scoped instance (X Y : MatObj) : Sub (MatHom X Y) := ⟨fun f g => ⟨f.mat - g.mat⟩⟩

scoped instance (X Y : MatObj) : SMul ℕ (MatHom X Y) := ⟨fun n f => ⟨n • f.mat⟩⟩

scoped instance (X Y : MatObj) : SMul ℤ (MatHom X Y) := ⟨fun n f => ⟨n • f.mat⟩⟩

scoped instance (X Y : MatObj) : SMul ℚ (MatHom X Y) := ⟨fun q f => ⟨q • f.mat⟩⟩

scoped instance (X Y : MatObj) : AddCommGroup (MatHom X Y) :=
  Function.Injective.addCommGroup MatHom.mat (fun _ _ h => MatHom.ext' h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def matAddHom (X Y : MatObj) : MatHom X Y →+ Matrix Y.carrier X.carrier ℚ where
  toFun := MatHom.mat
  map_zero' := rfl
  map_add' _ _ := rfl

scoped instance (X Y : MatObj) : Module ℚ (MatHom X Y) :=
  Function.Injective.module ℚ (matAddHom X Y) (fun _ _ h => MatHom.ext' h) (fun _ _ => rfl)

scoped instance matPreadditive : Preadditive MatObj where
  homGroup X Y := (inferInstance : AddCommGroup (MatHom X Y))
  add_comp _ _ _ f f' g :=
    MatHom.ext' (Matrix.mul_add (MatHom.mat g) (MatHom.mat f) (MatHom.mat f'))
  comp_add _ _ _ f g g' :=
    MatHom.ext' (Matrix.add_mul (MatHom.mat g) (MatHom.mat g') (MatHom.mat f))

scoped instance matLinear : Linear ℚ MatObj where
  homModule X Y := (inferInstance : Module ℚ (MatHom X Y))
  smul_comp _ _ _ r f g := MatHom.ext' (Matrix.mul_smul (MatHom.mat g) r (MatHom.mat f))
  comp_smul _ _ _ f r g := MatHom.ext' (Matrix.smul_mul r (MatHom.mat g) (MatHom.mat f))

abbrev matTensorObj (X Y : MatObj) : MatObj := ⟨X.carrier × Y.carrier⟩

abbrev matUnit : MatObj := ⟨PUnit⟩

def permMat {A B : Type} [DecidableEq B] (e : A ≃ B) : Matrix B A ℚ :=
  Matrix.of fun b a => if b = e a then 1 else 0

@[simp] theorem permMat_apply {A B : Type} [DecidableEq B] (e : A ≃ B) (b : B) (a : A) :
    permMat e b a = if b = e a then 1 else 0 := rfl

@[simp] theorem sum_punit (F : PUnit.{1} → ℚ) : ∑ u : PUnit.{1}, F u = F PUnit.unit :=
  Fintype.sum_unique F

theorem sum_ite_irrel' {ι : Type} [Fintype ι] (p : Prop) {d : Decidable p} (f : ι → ℚ) :
    (∑ x, @ite ℚ p d (f x) 0) = @ite ℚ p d (∑ x, f x) 0 := by
  split
  · rfl
  · exact Finset.sum_const_zero

theorem sum_ite_eq_l {ι : Type} [Fintype ι] (a : ι) {d : ∀ x, Decidable (a = x)}
    (f : ι → ℚ) : (∑ x, @ite ℚ (a = x) (d x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a]
  · split <;> simp_all
  · intro b _ hb
    split <;> simp_all [eq_comm]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem sum_ite_eq_r {ι : Type} [Fintype ι] (a : ι) {d : ∀ x, Decidable (x = a)}
    (f : ι → ℚ) : (∑ x, @ite ℚ (x = a) (d x) (f x) 0) = f a := by
  rw [Finset.sum_eq_single a]
  · split <;> simp_all
  · intro b _ hb
    split <;> simp_all
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem ite_mul' {p : Prop} {d : Decidable p} (a b c : ℚ) :
    @ite ℚ p d a b * c = @ite ℚ p d (a * c) (b * c) := by
  split <;> rfl

theorem mul_ite' {p : Prop} {d : Decidable p} (a b c : ℚ) :
    c * @ite ℚ p d a b = @ite ℚ p d (c * a) (c * b) := by
  split <;> rfl

theorem ite_and' {P Q : Prop} {d : Decidable (P ∧ Q)} (a b : ℚ) :
    @ite ℚ (P ∧ Q) d a b =
      @ite ℚ P (Classical.propDecidable P) (@ite ℚ Q (Classical.propDecidable Q) a b) b := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

attribute [local simp] Matrix.mul_apply Matrix.one_apply Fintype.sum_prod_type
  Finset.sum_mul Finset.mul_sum sum_ite_irrel' sum_ite_eq_l sum_ite_eq_r ite_mul' mul_ite'
  ite_and' Equiv.eq_symm_apply

def permIso {X Y : MatObj} (e : X.carrier ≃ Y.carrier) : X ≅ Y where
  hom := ⟨permMat e⟩
  inv := ⟨permMat e.symm⟩
  hom_inv_id := hom_ext (by
    ext i j
    simp only [mat_comp, mat_id, Matrix.mul_apply, permMat_apply]
    rw [Finset.sum_eq_single (e j)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [hk]
    · simp)
  inv_hom_id := hom_ext (by
    ext i j
    simp only [mat_comp, mat_id, Matrix.mul_apply, permMat_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [hk]
    · simp)

scoped instance matMonoidalStruct : MonoidalCategoryStruct MatObj where
  tensorObj := matTensorObj
  whiskerLeft X _ _ f := ⟨(1 : Matrix X.carrier X.carrier ℚ) ⊗ₖ MatHom.mat f⟩
  whiskerRight f X := ⟨MatHom.mat f ⊗ₖ (1 : Matrix X.carrier X.carrier ℚ)⟩
  tensorHom f g := ⟨MatHom.mat f ⊗ₖ MatHom.mat g⟩
  tensorUnit := matUnit
  associator X Y Z := permIso (Equiv.prodAssoc X.carrier Y.carrier Z.carrier)
  leftUnitor X := permIso (Equiv.punitProd X.carrier)
  rightUnitor X := permIso (Equiv.prodPUnit X.carrier)

@[simp] theorem mat_whiskerLeft (X : MatObj) {Y Z : MatObj} (f : Y ⟶ Z) :
    MatHom.mat (X ◁ f) = (1 : Matrix X.carrier X.carrier ℚ) ⊗ₖ MatHom.mat f := rfl

@[simp] theorem mat_whiskerRight {X Y : MatObj} (f : X ⟶ Y) (Z : MatObj) :
    MatHom.mat (f ▷ Z) = MatHom.mat f ⊗ₖ (1 : Matrix Z.carrier Z.carrier ℚ) := rfl

@[simp] theorem mat_tensorHom {X Y Z W : MatObj} (f : X ⟶ Y) (g : Z ⟶ W) :
    MatHom.mat (f ⊗ₘ g) = MatHom.mat f ⊗ₖ MatHom.mat g := rfl

theorem mat_associator_hom (X Y Z : MatObj) :
    MatHom.mat (α_ X Y Z).hom = permMat (Equiv.prodAssoc X.carrier Y.carrier Z.carrier) := rfl

@[simp] theorem mat_associator_hom_apply (X Y Z : MatObj) (a a' : X.carrier)
    (b b' : Y.carrier) (c c' : Z.carrier) :
    MatHom.mat (α_ X Y Z).hom (a, b, c) ((a', b'), c') =
      if a = a' then (if b = b' then (if c = c' then 1 else 0) else 0) else 0 := by
  show (if (a, b, c) = (a', b', c') then (1 : ℚ) else 0) = _
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [ha, hb, hc]

@[simp] theorem mat_associator_inv_apply (X Y Z : MatObj) (a a' : X.carrier)
    (b b' : Y.carrier) (c c' : Z.carrier) :
    MatHom.mat (α_ X Y Z).inv ((a, b), c) (a', b', c') =
      if a = a' then (if b = b' then (if c = c' then 1 else 0) else 0) else 0 := by
  show (if ((a, b), c) = ((a', b'), c') then (1 : ℚ) else 0) = _
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [ha, hb, hc]

@[simp] theorem mat_leftUnitor_hom_apply (X : MatObj) (x x' : X.carrier) :
    MatHom.mat (λ_ X).hom x (PUnit.unit, x') = if x = x' then 1 else 0 := rfl

@[simp] theorem mat_leftUnitor_inv_apply (X : MatObj) (x x' : X.carrier) :
    MatHom.mat (λ_ X).inv (PUnit.unit, x) x' = if x = x' then 1 else 0 := by
  show (if ((PUnit.unit : PUnit.{1}), x) = (PUnit.unit, x') then (1 : ℚ) else 0) = _
  by_cases h : x = x' <;> simp [h]

@[simp] theorem mat_rightUnitor_hom_apply (X : MatObj) (x x' : X.carrier) :
    MatHom.mat (ρ_ X).hom x (x', PUnit.unit) = if x = x' then 1 else 0 := rfl

@[simp] theorem mat_rightUnitor_inv_apply (X : MatObj) (x x' : X.carrier) :
    MatHom.mat (ρ_ X).inv (x, PUnit.unit) x' = if x = x' then 1 else 0 := by
  show (if (x, (PUnit.unit : PUnit.{1})) = (x', PUnit.unit) then (1 : ℚ) else 0) = _
  by_cases h : x = x' <;> simp [h]

@[simp] theorem sum_tensor (X Y : MatObj) (F : (X ⊗ Y).carrier → ℚ) :
    ∑ p, F p = ∑ x : X.carrier, ∑ y : Y.carrier, F (x, y) :=
  Fintype.sum_prod_type F

@[simp] theorem sum_unit (F : (𝟙_ MatObj).carrier → ℚ) : ∑ u, F u = F PUnit.unit :=
  Fintype.sum_unique (ι := PUnit.{1}) F

@[simp] theorem card_unit : Fintype.card (𝟙_ MatObj).carrier = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun _ => rfl⟩

@[simp] theorem tensor_eq_iff {X Y : MatObj} (p q : (X ⊗ Y).carrier) :
    p = q ↔ p.1 = q.1 ∧ p.2 = q.2 :=
  Prod.ext_iff

theorem mat_associator_hom_apply' (X Y Z : MatObj) (p : (X ⊗ (Y ⊗ Z)).carrier)
    (q : ((X ⊗ Y) ⊗ Z).carrier) :
    MatHom.mat (α_ X Y Z).hom p q =
      if p.1 = q.1.1 then (if p.2.1 = q.1.2 then (if p.2.2 = q.2 then 1 else 0) else 0)
      else 0 := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨⟨a', b'⟩, c'⟩ := q
  exact mat_associator_hom_apply X Y Z a a' b b' c c'

theorem mat_associator_inv_apply' (X Y Z : MatObj) (p : ((X ⊗ Y) ⊗ Z).carrier)
    (q : (X ⊗ (Y ⊗ Z)).carrier) :
    MatHom.mat (α_ X Y Z).inv p q =
      if p.1.1 = q.1 then (if p.1.2 = q.2.1 then (if p.2 = q.2.2 then 1 else 0) else 0)
      else 0 := by
  obtain ⟨⟨a, b⟩, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  exact mat_associator_inv_apply X Y Z a a' b b' c c'

theorem mat_leftUnitor_hom_apply' (X : MatObj) (p : X.carrier) (q : (𝟙_ MatObj ⊗ X).carrier) :
    MatHom.mat (λ_ X).hom p q = if p = q.2 then 1 else 0 := rfl

theorem mat_leftUnitor_inv_apply' (X : MatObj) (p : (𝟙_ MatObj ⊗ X).carrier) (q : X.carrier) :
    MatHom.mat (λ_ X).inv p q = if p.2 = q then 1 else 0 := by
  obtain ⟨⟨⟩, x⟩ := p
  exact mat_leftUnitor_inv_apply X x q

theorem mat_rightUnitor_hom_apply' (X : MatObj) (p : X.carrier) (q : (X ⊗ 𝟙_ MatObj).carrier) :
    MatHom.mat (ρ_ X).hom p q = if p = q.1 then 1 else 0 := rfl

theorem mat_rightUnitor_inv_apply' (X : MatObj) (p : (X ⊗ 𝟙_ MatObj).carrier) (q : X.carrier) :
    MatHom.mat (ρ_ X).inv p q = if p.1 = q then 1 else 0 := by
  obtain ⟨x, ⟨⟩⟩ := p
  exact mat_rightUnitor_inv_apply X x q

scoped instance matMonoidal : MonoidalCategory MatObj where
  toMonoidalCategoryStruct := matMonoidalStruct
  tensorHom_def _ _ := hom_ext (by
    simp only [mat_tensorHom, mat_comp, mat_whiskerLeft, mat_whiskerRight]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one])
  id_tensorHom_id _ _ := hom_ext (by
    simp only [mat_tensorHom, mat_id]
    exact Matrix.one_kronecker_one)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by
    simp only [mat_tensorHom, mat_comp]
    rw [Matrix.mul_kronecker_mul])
  whiskerLeft_id _ _ := hom_ext (by
    simp only [mat_whiskerLeft, mat_id]
    exact Matrix.one_kronecker_one)
  id_whiskerRight _ _ := hom_ext (by
    simp only [mat_whiskerRight, mat_id]
    exact Matrix.one_kronecker_one)
  associator_naturality _ _ _ := hom_ext (by
    ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
    simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by
    ext y ⟨⟨⟩, x⟩
    simp)
  rightUnitor_naturality _ := hom_ext (by
    ext y ⟨x, ⟨⟩⟩
    simp)
  pentagon _ _ _ _ := hom_ext (by
    ext ⟨w, x, y, z⟩ ⟨⟨⟨w', x'⟩, y'⟩, z'⟩
    simp <;> (try split_ifs) <;> (try simp_all))
  triangle _ _ := hom_ext (by
    ext ⟨x, y⟩ ⟨⟨x', ⟨⟩⟩, y'⟩
    simp <;> (try split_ifs) <;> (try simp_all))


def coevMat (X : MatObj) : Matrix (X.carrier × X.carrier) PUnit.{1} ℚ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

def evMat (X : MatObj) : Matrix PUnit.{1} (X.carrier × X.carrier) ℚ :=
  Matrix.of fun _ p => if p.1 = p.2 then 1 else 0

@[simp] theorem coevMat_apply (X : MatObj) (p : X.carrier × X.carrier) (u : PUnit.{1}) :
    coevMat X p u = if p.1 = p.2 then 1 else 0 := rfl

@[simp] theorem evMat_apply (X : MatObj) (u : PUnit.{1}) (p : X.carrier × X.carrier) :
    evMat X u p = if p.1 = p.2 then 1 else 0 := rfl

scoped instance matExact (X : MatObj) : ExactPairing X X where
  coevaluation' := ⟨coevMat X⟩
  evaluation' := ⟨evMat X⟩
  coevaluation_evaluation' := hom_ext (by
    ext ⟨⟨⟩, y⟩ ⟨y', ⟨⟩⟩
    simp)
  evaluation_coevaluation' := hom_ext (by
    ext ⟨y, ⟨⟩⟩ ⟨⟨⟩, y'⟩
    simp)

scoped instance matHasLeftDual (X : MatObj) : HasLeftDual X where
  leftDual := X

scoped instance matLeftRigid : LeftRigidCategory MatObj where
  leftDual X := matHasLeftDual X

@[simp] theorem sum_dual (X : MatObj) (F : (ᘁX).carrier → ℚ) :
    ∑ p, F p = ∑ p : X.carrier, F p := rfl

@[simp] theorem mat_coev (X : MatObj) : MatHom.mat (η_ (ᘁX) X) = coevMat X := rfl

@[simp] theorem mat_ev (X : MatObj) : MatHom.mat (ε_ (ᘁX) X) = evMat X := rfl

@[simp] theorem mat_coev' (X : MatObj) : MatHom.mat (η_ X X) = coevMat X := rfl

@[simp] theorem mat_ev' (X : MatObj) : MatHom.mat (ε_ X X) = evMat X := rfl

theorem mat_leftAdjointMate {X Y : MatObj} (f : X ⟶ Y) (x : X.carrier) (y : Y.carrier) :
    MatHom.mat (ᘁf) x y = MatHom.mat f y x := by
  simp [leftAdjointMate]

theorem mat_leftAdjointMate_gen {X Y : MatObj} (hX : HasLeftDual X) (hY : HasLeftDual Y)
    (f : X ⟶ Y) (p : (@HasLeftDual.leftDual _ _ _ X hX).carrier)
    (q : (@HasLeftDual.leftDual _ _ _ Y hY).carrier) :
    MatHom.mat (@leftAdjointMate _ _ _ X Y hX hY f) p q = ∑ a : X.carrier, ∑ b : Y.carrier,
      MatHom.mat (@ExactPairing.evaluation _ _ _ _ _ hY.exact) PUnit.unit (b, q) *
        (MatHom.mat f b a *
          MatHom.mat (@ExactPairing.coevaluation _ _ _ _ _ hX.exact) (p, a) PUnit.unit) := by
  simp [leftAdjointMate, mat_associator_hom_apply', mat_leftUnitor_inv_apply',
    mat_rightUnitor_hom_apply', mul_assoc]

theorem mat_tensor_coev (A B : MatObj)
    (q : (((ᘁB : MatObj) ⊗ (ᘁA : MatObj)) ⊗ (A ⊗ B)).carrier) (u : (𝟙_ MatObj).carrier) :
    MatHom.mat (η_ ((ᘁB : MatObj) ⊗ (ᘁA : MatObj)) (A ⊗ B)) q u =
      if q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 then 1 else 0 := by
  obtain ⟨⟨b, a⟩, ⟨a', b'⟩⟩ := q
  obtain ⟨⟩ := u
  rw [ExactPairing.tensor_coevaluation]
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.comp_id, Category.id_comp,
    id_whiskerRight]
  simp [mat_associator_hom_apply', mat_associator_inv_apply', mat_leftUnitor_hom_apply',
    mat_leftUnitor_inv_apply', mat_rightUnitor_hom_apply', mat_rightUnitor_inv_apply'] <;>
    (try split_ifs) <;> (try simp_all)

theorem mat_tensor_ev (A B : MatObj) (u : (𝟙_ MatObj).carrier)
    (p : ((A ⊗ B) ⊗ ((ᘁB : MatObj) ⊗ (ᘁA : MatObj))).carrier) :
    MatHom.mat (ε_ ((ᘁB : MatObj) ⊗ (ᘁA : MatObj)) (A ⊗ B)) u p =
      if p.1.1 = p.2.2 ∧ p.1.2 = p.2.1 then 1 else 0 := by
  obtain ⟨⟨a, b⟩, ⟨b', a'⟩⟩ := p
  obtain ⟨⟩ := u
  rw [ExactPairing.tensor_evaluation]
  simp only [monoidalComp, MonoidalCoherence.iso, Iso.trans_hom, Iso.refl_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.comp_id, Category.id_comp,
    id_whiskerRight]
  simp [mat_associator_hom_apply', mat_associator_inv_apply', mat_leftUnitor_hom_apply'] <;>
    (try split_ifs) <;> (try simp_all)

theorem mat_leftDualTensorIso_hom (A B : MatObj) (p : (B ⊗ A).carrier) (q : (A ⊗ B).carrier) :
    MatHom.mat (leftDualTensorIso A B).hom p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨b, a⟩ := p
  obtain ⟨a', b'⟩ := q
  simp only [leftDualTensorIso, leftDualIso]
  rw [mat_leftAdjointMate_gen]
  simp [mat_tensor_coev] <;> (try split_ifs) <;> (try simp_all)

theorem mat_leftDualTensorIso_inv (A B : MatObj) (p : (A ⊗ B).carrier) (q : (B ⊗ A).carrier) :
    MatHom.mat (leftDualTensorIso A B).inv p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  obtain ⟨a, b⟩ := p
  obtain ⟨b', a'⟩ := q
  simp only [leftDualTensorIso, leftDualIso]
  rw [mat_leftAdjointMate_gen]
  simp [mat_tensor_ev]

scoped instance matPivotal : PivotalCategory MatObj where
  pivot X := Iso.refl X
  pivot_naturality f := hom_ext (by
    ext i j
    simp [mat_leftAdjointMate])
  pivot_tensor A B := hom_ext (by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [mat_leftAdjointMate, mat_leftDualTensorIso_hom, mat_leftDualTensorIso_inv] <;>
      (try split_ifs) <;> (try simp_all))

@[simp] theorem mat_pivot_hom (X : MatObj) : MatHom.mat (pivot X).hom = 1 := rfl

@[simp] theorem mat_pivot_inv (X : MatObj) : MatHom.mat (pivot X).inv = 1 := rfl


theorem mat_leftPartialTrace (Y : MatObj) {X Z : MatObj} (f : Y ⊗ X ⟶ Y ⊗ Z)
    (z : Z.carrier) (x : X.carrier) :
    MatHom.mat (leftPartialTrace Y f) z x = ∑ y : Y.carrier, MatHom.mat f (y, z) (y, x) := by
  simp [leftPartialTrace]

theorem mat_rightPartialTrace (Y : MatObj) {X Z : MatObj} (g : X ⊗ Y ⟶ Z ⊗ Y)
    (z : Z.carrier) (x : X.carrier) :
    MatHom.mat (rightPartialTrace Y g) z x = ∑ y : Y.carrier, MatHom.mat g (z, y) (x, y) := by
  simp [rightPartialTrace]

scoped instance matTopIsIdeal : (⊤ : ObjectProperty MatObj).IsIdeal where
  of_retract _ _ := trivial
  tensor_left_mem _ _ := trivial
  tensor_right_mem _ _ := trivial

theorem matTop_isLeftIdeal : (⊤ : ObjectProperty MatObj).IsLeftIdeal := inferInstance

theorem matTop_isRightIdeal : (⊤ : ObjectProperty MatObj).IsRightIdeal := inferInstance

def matHomLinear (X Y : MatObj) : (X ⟶ Y) →ₗ[ℚ] Matrix Y.carrier X.carrier ℚ where
  toFun := MatHom.mat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def matTraceForm (X : MatObj) : (X ⟶ X) →ₗ[ℚ] ℚ :=
  (Matrix.traceLinearMap X.carrier ℚ ℚ).comp (matHomLinear X X)

theorem matTraceForm_apply (X : MatObj) (f : X ⟶ X) :
    matTraceForm X f = Matrix.trace (MatHom.mat f) := rfl

theorem matTraceForm_tensor_left (X Y : MatObj) (f : Y ⊗ X ⟶ Y ⊗ X) :
    matTraceForm (Y ⊗ X) f = matTraceForm X (leftPartialTrace Y f) := by
  rw [matTraceForm_apply, matTraceForm_apply, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, mat_leftPartialTrace]
  rw [sum_tensor]
  exact Finset.sum_comm

theorem matTraceForm_tensor_right (X Z : MatObj) (f : X ⊗ Z ⟶ X ⊗ Z) :
    matTraceForm (X ⊗ Z) f = matTraceForm X (rightPartialTrace Z f) := by
  rw [matTraceForm_apply, matTraceForm_apply, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag, mat_rightPartialTrace]
  rw [sum_tensor]

theorem matTraceForm_comp_comm {U V : MatObj} (g : U ⟶ V) (h : V ⟶ U) :
    matTraceForm V (h ≫ g) = matTraceForm U (g ≫ h) := by
  rw [matTraceForm_apply, matTraceForm_apply, mat_comp, mat_comp]
  exact Matrix.trace_mul_comm _ _


def matLeftTrace : LeftTraceOnIdeal ℚ (⊤ : ObjectProperty MatObj) where
  trace X _ := matTraceForm X
  trace_tensor_left _ Y f := matTraceForm_tensor_left _ Y f
  trace_comp_comm _ _ g h := matTraceForm_comp_comm g h

def matRightTrace : RightTraceOnIdeal ℚ (⊤ : ObjectProperty MatObj) where
  trace X _ := matTraceForm X
  trace_tensor_right _ Z f := matTraceForm_tensor_right _ Z f
  trace_comp_comm _ _ g h := matTraceForm_comp_comm g h

def matTrace : TraceOnIdeal ℚ (⊤ : ObjectProperty MatObj) where
  trace X _ := matTraceForm X
  trace_tensor_left _ Y f := matTraceForm_tensor_left _ Y f
  trace_tensor_right _ Z f := matTraceForm_tensor_right _ Z f
  trace_comp_comm _ _ g h := matTraceForm_comp_comm g h

theorem matLeftTrace_id (X : MatObj) :
    matLeftTrace.trace X trivial (𝟙 X) = Fintype.card X.carrier := by
  change Matrix.trace (1 : Matrix X.carrier X.carrier ℚ) = _
  exact Matrix.trace_one

theorem matRightTrace_id (X : MatObj) :
    matRightTrace.trace X trivial (𝟙 X) = Fintype.card X.carrier := by
  change Matrix.trace (1 : Matrix X.carrier X.carrier ℚ) = _
  exact Matrix.trace_one

theorem matTrace_id (X : MatObj) :
    matTrace.trace X trivial (𝟙 X) = Fintype.card X.carrier := by
  change Matrix.trace (1 : Matrix X.carrier X.carrier ℚ) = _
  exact Matrix.trace_one

abbrev plane : MatObj := ⟨Fin 2⟩

theorem matLeftTrace_id_fin_two : matLeftTrace.trace plane trivial (𝟙 plane) = 2 := by
  rw [matLeftTrace_id]
  simp

theorem matRightTrace_id_fin_two : matRightTrace.trace plane trivial (𝟙 plane) = 2 := by
  rw [matRightTrace_id]
  simp

theorem matTrace_id_fin_two : matTrace.trace plane trivial (𝟙 plane) = 2 := by
  rw [matTrace_id]
  simp

end QT.Witnesses.CategoryTheory.Monoidal.Spherical.TraceIdeal.MatrixModel
