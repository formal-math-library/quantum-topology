import Canon.Hopf.DualBraided
import Canon.Hopf.FDRep.Braided
import Canon.Lemmas.Hopf.RMatrixExamples
import Canon.Lemmas.Links.Hopf.ModuleAlgebra
import Canon.Published.Hopf.BraidedTensor
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Tests for the braided tensor product of two module algebras

For a universal R-matrix the product is associative with unit `1 ⊗ 1`, it is a homomorphism of
modules, and for finite-dimensional module algebras it is the product that Mathlib gives to the
tensor product of two monoid objects in a braided category. For the trivial R-matrix it is the usual
product. With the sign rule of super vector spaces `i ⊗ 1` and `1 ⊗ i` anticommute in the square of
the complex numbers. For the adjoint module algebra of a quasitriangular Hopf algebra the transmuted
comultiplication is multiplicative.
-/

namespace Published.Hopf.BraidedTensorSanity

open TensorProduct

variable {k H A B : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] (M : Bialgebra.ModuleAlgebra k H A) (N : Bialgebra.ModuleAlgebra k H B)

/-- Value. For `R = ∑ α ⊗ β` the product of `a ⊗ b` and `a' ⊗ b'` is `∑ a (β a') ⊗ (α b) b'`. -/
theorem mul_tmul_tmul {ι : Type*} (s : Finset ι) (α β : ι → H) (a a' : A) (b b' : B) :
    braidedTensorMul (∑ i ∈ s, α i ⊗ₜ[k] β i) M N (a ⊗ₜ b) (a' ⊗ₜ b') =
      ∑ i ∈ s, (a * M.act (β i) a') ⊗ₜ[k] (N.act (α i) b * b') := by
  simp only [braidedTensorMul, _root_.Hopf.braidMap, _root_.Hopf.extTensorRep,
    TensorProduct.curry_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.tensorTensorTensorAssoc_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    map_sum, LinearMap.sum_apply, TensorProduct.tmul_sum, TensorProduct.sum_tmul]
  rfl

/-- Value. An element of the second algebra passes an element of the first by the braiding. -/
theorem one_tmul_mul_tmul_one (R : H ⊗[k] H) (a : A) (b : B) :
    braidedTensorMul R M N (1 ⊗ₜ b) (a ⊗ₜ 1) =
      _root_.Hopf.braidMap R N.act M.act (b ⊗ₜ a) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  simp only [mul_tmul_tmul, one_mul, mul_one, _root_.Hopf.braidMap, map_sum, LinearMap.comp_apply,
    LinearMap.sum_apply]
  rfl

/-- Value. For the R-matrix `1 ⊗ 1` of a cocommutative Hopf algebra the product is the usual
one of a tensor product of algebras. -/
theorem braidedTensorMul_one_rMatrix (x y : A ⊗[k] B) :
    braidedTensorMul (1 : H ⊗[k] H) M N x y = x * y := by
  have h : (1 : H ⊗[k] H) = ∑ _i ∈ ({()} : Finset Unit), (1 : H) ⊗ₜ[k] (1 : H) := by
    rw [Finset.sum_singleton, Algebra.TensorProduct.one_def]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | tmul a b =>
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
  | tmul a' b' => rw [h, mul_tmul_tmul, Finset.sum_singleton, map_one, map_one,
      Module.End.one_apply, Module.End.one_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- The first hexagon identity of a universal R-matrix `∑ α ⊗ β`, under a linear map. -/
theorem sum_comul_left {P : Type*} [AddCommGroup P] [Module k P] {ι : Type*} {s : Finset ι}
    {α β : ι → H} (hR : _root_.Hopf.IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i))
    (F : (H ⊗[k] H) ⊗[k] H →ₗ[k] P) :
    ∑ i ∈ s, F (Coalgebra.comul (α i) ⊗ₜ β i) =
      ∑ i ∈ s, ∑ j ∈ s, F ((α i ⊗ₜ α j) ⊗ₜ (β i * β j)) := by
  have h := congrArg F hR.comul_fst
  simpa only [map_sum, LinearMap.rTensor_tmul, _root_.Hopf.leg13_tmul, _root_.Hopf.leg23_tmul,
    Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h

/-- The second hexagon identity of a universal R-matrix `∑ α ⊗ β`, under a linear map. -/
theorem sum_comul_right {P : Type*} [AddCommGroup P] [Module k P] {ι : Type*} {s : Finset ι}
    {α β : ι → H} (hR : _root_.Hopf.IsUniversalRMatrix k (∑ i ∈ s, α i ⊗ₜ[k] β i))
    (F : H ⊗[k] (H ⊗[k] H) →ₗ[k] P) :
    ∑ i ∈ s, F (α i ⊗ₜ Coalgebra.comul (β i)) =
      ∑ i ∈ s, ∑ j ∈ s, F ((α i * α j) ⊗ₜ (β j ⊗ₜ β i)) := by
  have h := congrArg (F ∘ₗ (TensorProduct.assoc k H H H).toLinearMap) hR.comul_snd
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    map_sum, LinearMap.lTensor_tmul, _root_.Hopf.leg13_tmul, _root_.Hopf.leg12_tmul,
    Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    TensorProduct.assoc_tmul] using h

/-- The action of a module algebra on a product, from the coproduct. -/
theorem act_mul_eq (h : H) (a a' : A) :
    M.act h (a * a') = (LinearMap.mul' k A ∘ₗ TensorProduct.map (M.act.toLinearMap.flip a)
      (M.act.toLinearMap.flip a')) (Coalgebra.comul h) := by
  rw [M.act_mul]
  generalize Coalgebra.comul (R := k) h = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]

/-- Property. For a universal R-matrix the product is associative. -/
theorem braidedTensorMul_assoc {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R)
    (x y z : A ⊗[k] B) :
    braidedTensorMul R M N (braidedTensorMul R M N x y) z =
      braidedTensorMul R M N x (braidedTensorMul R M N y z) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
  | tmul a' b' =>
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul a'' b'' =>
  simp only [mul_tmul_tmul, map_sum, LinearMap.sum_apply]
  trans ∑ i ∈ s, ∑ j ∈ s, ∑ l ∈ s, (a * M.act i.2 a' * M.act (j.2 * l.2) a'') ⊗ₜ[k]
      (N.act (j.1 * i.1) b * N.act l.1 b' * b'')
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h := sum_comul_left hR ((TensorProduct.comm k B A).toLinearMap ∘ₗ TensorProduct.map
      (LinearMap.mulRight k b'' ∘ₗ LinearMap.mul' k B ∘ₗ TensorProduct.map
        (N.act.toLinearMap.flip (N.act i.1 b)) (N.act.toLinearMap.flip b'))
      (LinearMap.mulLeft k (a * M.act i.2 a') ∘ₗ M.act.toLinearMap.flip a''))
    simpa [act_mul_eq, mul_assoc] using h
  · symm
    have h : ∀ l ∈ s, ∑ i ∈ s, (a * M.act i.2 (a' * M.act l.2 a'')) ⊗ₜ[k]
        (N.act i.1 b * (N.act l.1 b' * b'')) =
        ∑ j ∈ s, ∑ i ∈ s, (a * M.act i.2 a' * M.act (j.2 * l.2) a'') ⊗ₜ[k]
          (N.act (j.1 * i.1) b * N.act l.1 b' * b'') := fun l _ => by
      have h := sum_comul_right hR ((TensorProduct.comm k B A).toLinearMap ∘ₗ TensorProduct.map
        (LinearMap.mulRight k (N.act l.1 b' * b'') ∘ₗ N.act.toLinearMap.flip b)
        (LinearMap.mulLeft k a ∘ₗ LinearMap.mul' k A ∘ₗ TensorProduct.map
          (M.act.toLinearMap.flip a') (M.act.toLinearMap.flip (M.act l.2 a''))))
      simpa [act_mul_eq, mul_assoc] using h
    rw [Finset.sum_congr rfl h, Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Value. For a universal R-matrix the elements `a ⊗ 1` multiply from the left as in the usual
tensor product of algebras. -/
theorem tmul_one_mul {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R) (a : A)
    (x : A ⊗[k] B) : braidedTensorMul R M N (a ⊗ₜ 1) x = (a ⊗ₜ 1) * x := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, mul_add, hx, hx']
  | tmul a' b =>
    have h := congrArg (fun u => (a * M.act u a') ⊗ₜ[k] b) hR.counitLeft_eq_one
    simp only [map_sum, _root_.Hopf.counitLeft_tmul, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.mul_sum, mul_smul_comm, TensorProduct.sum_tmul, map_one,
      Module.End.one_apply] at h
    simpa only [mul_tmul_tmul, N.act_one, one_mul, smul_mul_assoc, TensorProduct.smul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul] using h

/-- Value. For a universal R-matrix the elements `1 ⊗ b` multiply from the right as in the usual
tensor product of algebras. -/
theorem mul_one_tmul {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R) (x : A ⊗[k] B)
    (b : B) : braidedTensorMul R M N x (1 ⊗ₜ b) = x * (1 ⊗ₜ b) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | tmul a b' =>
    have h := congrArg (fun u => a ⊗ₜ[k] (N.act u b' * b)) hR.counitRight_eq_one
    simp only [map_sum, _root_.Hopf.counitRight_tmul, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, Finset.sum_mul, smul_mul_assoc, TensorProduct.tmul_sum, map_one,
      Module.End.one_apply] at h
    simpa only [mul_tmul_tmul, M.act_one, mul_one, mul_smul_comm, TensorProduct.smul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul] using h

/-- Property. For a universal R-matrix `1 ⊗ 1` is a unit on both sides. -/
theorem one_mul_and_mul_one {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R)
    (x : A ⊗[k] B) :
    braidedTensorMul R M N (1 ⊗ₜ 1) x = x ∧ braidedTensorMul R M N x (1 ⊗ₜ 1) = x := by
  rw [tmul_one_mul M N hR, mul_one_tmul M N hR, ← Algebra.TensorProduct.one_def, one_mul, mul_one]
  exact ⟨rfl, rfl⟩

/-- The product of a module algebra is a homomorphism of modules. -/
theorem isRepHom_mul' : _root_.Hopf.IsRepHom (_root_.Hopf.tensorRep M.act M.act) M.act
    (LinearMap.mul' k A) := by
  intro h
  ext a a'
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.comp_apply, LinearMap.mul'_apply, act_mul_eq]
  rw [_root_.Hopf.tensorRep_eq_extTensorRep]
  generalize Coalgebra.comul (R := k) h = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The reassociation of a tensor product of four representations is a homomorphism. -/
theorem isRepHom_tensorTensorTensorAssoc {U V W X : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
    (ρ : H →ₐ[k] Module.End k U) (σ : H →ₐ[k] Module.End k V) (τ : H →ₐ[k] Module.End k W)
    (υ : H →ₐ[k] Module.End k X) :
    _root_.Hopf.IsRepHom
      (_root_.Hopf.tensorRep (_root_.Hopf.tensorRep ρ σ) (_root_.Hopf.tensorRep τ υ))
      (_root_.Hopf.tensorRep (_root_.Hopf.tensorRep ρ (_root_.Hopf.tensorRep σ τ)) υ)
      (TensorProduct.tensorTensorTensorAssoc k U V W X).toLinearMap :=
  ((_root_.Hopf.isRepHom_assoc ρ σ τ).tensor (_root_.Hopf.IsRepHom.id υ)).comp
    (_root_.Hopf.isRepHom_assoc (_root_.Hopf.tensorRep ρ σ) τ υ).symm

/-- Property. For a universal R-matrix the product is a homomorphism of modules over `H`, so that
`A ⊗ B` is again an algebra in the category of modules. -/
theorem isRepHom_braidedTensorMul {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R) :
    _root_.Hopf.IsRepHom (_root_.Hopf.tensorRep (_root_.Hopf.tensorRep M.act N.act)
      (_root_.Hopf.tensorRep M.act N.act)) (_root_.Hopf.tensorRep M.act N.act)
      (TensorProduct.lift (braidedTensorMul R M N)) := by
  have h : ∀ f : (A ⊗[k] B) ⊗[k] (A ⊗[k] B) →ₗ[k] A ⊗[k] B,
      TensorProduct.lift (TensorProduct.curry f) = f := fun f => TensorProduct.ext' fun _ _ => rfl
  rw [braidedTensorMul, h]
  exact ((isRepHom_mul' M).tensor (isRepHom_mul' N)).comp
    ((isRepHom_tensorTensorTensorAssoc M.act M.act N.act N.act).symm.comp
      ((((_root_.Hopf.IsRepHom.id M.act).tensor
        (_root_.Hopf.isRepHom_braidMap hR N.act M.act)).tensor (_root_.Hopf.IsRepHom.id N.act)).comp
          (isRepHom_tensorTensorTensorAssoc M.act N.act M.act N.act)))

section MonoidObject

universe u v

open CategoryTheory MonoidalCategory

variable {k A B : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [Ring A] [Algebra k A]
  [Module.Finite k A] [Ring B] [Algebra k B] [Module.Finite k B]

/-- The representation under a finite-dimensional module algebra. -/
@[reducible]
def toRep (M : Bialgebra.ModuleAlgebra k H A) : _root_.Hopf.FDRep k H where
  V := A
  ρ := M.act

/-- A finite-dimensional module algebra is a monoid object in the category of representations. -/
@[reducible]
noncomputable def monObj (M : Bialgebra.ModuleAlgebra k H A) : MonObj (toRep M) where
  one := ⟨Algebra.linearMap k A, fun h => LinearMap.ext_ring (by
    change algebraMap k A (Coalgebra.counit h * 1) = M.act h (algebraMap k A 1)
    rw [map_one, M.act_one, mul_one, Algebra.algebraMap_eq_smul_one])⟩
  mul := ⟨LinearMap.mul' k A, isRepHom_mul' M⟩
  one_mul := _root_.Hopf.FDRep.hom_ext (TensorProduct.ext' fun c a =>
    (Algebra.smul_def c a).symm)
  mul_one := _root_.Hopf.FDRep.hom_ext (TensorProduct.ext' fun a c =>
    (Algebra.commutes c a).symm.trans (Algebra.smul_def c a).symm)
  mul_assoc := _root_.Hopf.FDRep.hom_ext (TensorProduct.ext_threefold fun a b c => mul_assoc a b c)

/-- Comparison. For finite-dimensional module algebras the product is the one that Mathlib gives to
the tensor product of two monoid objects in the braided category of representations of `(H, R)`. -/
theorem mul_tensorObj_eq {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R)
    (M : Bialgebra.ModuleAlgebra k H A) (N : Bialgebra.ModuleAlgebra k H B) :
    letI := _root_.Hopf.FDRep.braidedCategory hR
    letI := monObj M
    letI := monObj N
    (MonObj.mul (X := toRep M ⊗ toRep N)).1 = TensorProduct.lift (braidedTensorMul R M N) := by
  refine TensorProduct.ext_fourfold' fun a b a' b' => ?_
  have h (w : A ⊗[k] B) : TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k B)
      ((TensorProduct.assoc k A A (B ⊗[k] B)).symm
        (TensorProduct.map LinearMap.id (TensorProduct.assoc k A B B).toLinearMap
          (a ⊗ₜ (w ⊗ₜ b')))) =
      TensorProduct.map (LinearMap.mul' k A) (LinearMap.mul' k B)
        ((TensorProduct.tensorTensorTensorAssoc k A A B B).symm ((a ⊗ₜ w) ⊗ₜ b')) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => rfl
    | add w w' hw hw' =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hw, hw']
  exact h (_root_.Hopf.braidMap R N.act M.act (b ⊗ₜ a'))

end MonoidObject

section Super

variable {k H A B : Type*} [CommRing k] [Invertible (2 : k)] [CommRing H] [HopfAlgebra k H]
  [Ring A] [Algebra k A] [Ring B] [Algebra k B] (M : Bialgebra.ModuleAlgebra k H A)
  (N : Bialgebra.ModuleAlgebra k H B)

/-- Value. For `R = ½ (1 ⊗ 1 + 1 ⊗ q + p ⊗ 1 - p ⊗ q)` an element `b` with `p b = -b` anticommutes
with an element `a` with `q a = -a`. -/
theorem mul_bicharacter_odd (p q : H) {a : A} {b : B} (ha : M.act q a = -a) (hb : N.act p b = -b) :
    braidedTensorMul (_root_.Hopf.Bicharacter.rMatrix k p q) M N (1 ⊗ₜ b) (a ⊗ₜ 1) =
      -(a ⊗ₜ b) := by
  have h : ((⅟2 : k) • (2 : k) • (a ⊗ₜ[k] b)) = a ⊗ₜ b := by
    rw [smul_smul, invOf_mul_self, one_smul]
  rw [one_tmul_mul_tmul_one]
  simp only [_root_.Hopf.braidMap, _root_.Hopf.Bicharacter.rMatrix, _root_.Hopf.Bicharacter.tensor]
  simp only [map_smul, map_add, map_sub, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, _root_.Hopf.extTensorRep_tmul, TensorProduct.map_tmul,
    map_one, Module.End.one_apply, ha, hb, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg]
  rw [show a ⊗ₜ[k] b + -(a ⊗ₜ[k] b) + -(a ⊗ₜ[k] b) - - -(a ⊗ₜ[k] b) = -((2 : k) • (a ⊗ₜ[k] b)) by
    rw [two_smul]; abel, smul_neg, h]

end Super

section Complex

open Complex Published.Links.Hopf

/-- The R-matrix of the sign rule, for the group algebra of the group of order two. -/
theorem isUniversalRMatrix_sign :
    _root_.Hopf.IsUniversalRMatrix ℝ (_root_.Hopf.Bicharacter.rMatrix ℝ
      (MonoidAlgebra.of ℝ ℤˣ (-1)) (MonoidAlgebra.of ℝ ℤˣ (-1))) :=
  have h1 : IsGroupLikeElem ℝ (MonoidAlgebra.of ℝ ℤˣ (-1)) := MonoidAlgebra.isGroupLikeElem_of _
  have h2 : MonoidAlgebra.of ℝ ℤˣ (-1) * MonoidAlgebra.of ℝ ℤˣ (-1) = 1 := by
    rw [← map_mul, show (-1 : ℤˣ) * -1 = 1 by decide, map_one]
  _root_.Hopf.Bicharacter.isUniversalRMatrix_rMatrix h1 h1 h2 h2

/-- Example. In the braided tensor square of the complex numbers, graded by conjugation, the
elements `i ⊗ 1` and `1 ⊗ i` anticommute. -/
theorem complex_anticommute :
    braidedTensorMul (_root_.Hopf.Bicharacter.rMatrix ℝ (MonoidAlgebra.of ℝ ℤˣ (-1))
      (MonoidAlgebra.of ℝ ℤˣ (-1))) (actionModuleAlgebra conjAction)
      (actionModuleAlgebra conjAction) (1 ⊗ₜ I) (I ⊗ₜ 1) = -(I ⊗ₜ I) := by
  refine mul_bicharacter_odd _ _ _ _ ?_ ?_
  · rw [actionModuleAlgebra_act_of, conjAction_neg_one_I]
  · rw [actionModuleAlgebra_act_of, conjAction_neg_one_I]

/-- Example. The elements `i ⊗ 1` and `1 ⊗ i` have the square `-1` and the product `i ⊗ i`, so that
with `complex_anticommute` they satisfy the relations of two quaternion units. -/
theorem complex_relations (m : ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ →ₗ[ℝ] ℂ ⊗[ℝ] ℂ)
    (hm : m = braidedTensorMul (_root_.Hopf.Bicharacter.rMatrix ℝ (MonoidAlgebra.of ℝ ℤˣ (-1))
      (MonoidAlgebra.of ℝ ℤˣ (-1))) (actionModuleAlgebra conjAction)
      (actionModuleAlgebra conjAction)) :
    m (I ⊗ₜ 1) (I ⊗ₜ 1) = -1 ∧ m (1 ⊗ₜ I) (1 ⊗ₜ I) = -1 ∧ m (I ⊗ₜ 1) (1 ⊗ₜ I) = I ⊗ₜ I := by
  rw [hm, tmul_one_mul _ _ isUniversalRMatrix_sign, tmul_one_mul _ _ isUniversalRMatrix_sign,
    mul_one_tmul _ _ isUniversalRMatrix_sign]
  simp [Algebra.TensorProduct.one_def, TensorProduct.neg_tmul, TensorProduct.tmul_neg]

/-- Example. The first leg of the R-matrix acts on the second algebra, and the second leg on the
first: `1 ⊗ i` and `i ⊗ 1` anticommute when the second algebra is graded by the first leg and the
first algebra by the second one. -/
theorem complex_tensor_complex_of_legs :
    braidedTensorMul (_root_.Hopf.Bicharacter.rMatrix ℝ (MonoidAlgebra.of ℝ (ℤˣ × ℤˣ) (-1, 1))
      (MonoidAlgebra.of ℝ (ℤˣ × ℤˣ) (1, -1)))
      (actionModuleAlgebra (conjAction.comp (MonoidHom.snd ℤˣ ℤˣ)))
      (actionModuleAlgebra (conjAction.comp (MonoidHom.fst ℤˣ ℤˣ))) (1 ⊗ₜ I) (I ⊗ₜ 1) =
        -(I ⊗ₜ I) := by
  refine mul_bicharacter_odd _ _ _ _ ?_ ?_
  · rw [actionModuleAlgebra_act_of]
    exact conjAction_neg_one_I
  · rw [actionModuleAlgebra_act_of]
    exact conjAction_neg_one_I

end Complex

section Transmutation

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

open Published.Links.Hopf

/-- Property. The comultiplication of the transmuted Hopf algebra is multiplicative for the
braided tensor square of the adjoint module algebra. -/
theorem dualBraidedComul_mul {R : H ⊗[k] H} (hR : _root_.Hopf.IsUniversalRMatrix k R) (x y : H) :
    _root_.Hopf.dualBraidedComul R (x * y) =
      braidedTensorMul R (adjointModuleAlgebra k H) (adjointModuleAlgebra k H)
        (_root_.Hopf.dualBraidedComul R x) (_root_.Hopf.dualBraidedComul R y) := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset R
  set D : H ⊗[k] H →ₗ[k] H ⊗[k] H := (TensorProduct.comm k H H).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' k H) (TensorProduct.lift (_root_.Hopf.adjoint k)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap ∘ₗ
    TensorProduct.mk k (H ⊗[k] H) (H ⊗[k] H) (∑ i ∈ s, i.1 ⊗ₜ[k] i.2) with hD
  have hD' (f g : H) : D (f ⊗ₜ g) =
      ∑ i ∈ s, _root_.Hopf.adjoint k i.2 g ⊗ₜ[k] (i.1 * f) := by
    simp only [hD, LinearMap.comp_apply, map_sum, LinearMap.sum_apply]
    rfl
  have key (X Y : H ⊗[k] H) : D (X * Y) = braidedTensorMul (∑ i ∈ s, i.1 ⊗ₜ[k] i.2)
      (adjointModuleAlgebra k H) (adjointModuleAlgebra k H) (D X) (D Y) := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X X' hX hX' => simp only [add_mul, map_add, LinearMap.add_apply, hX, hX']
    | tmul f g =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add Y Y' hY hY' => simp only [mul_add, map_add, hY, hY']
    | tmul f' g' =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, hD', map_sum, LinearMap.sum_apply,
      mul_tmul_tmul, adjointModuleAlgebra_act]
    have h1 := sum_comul_right hR ((TensorProduct.comm k H H).toLinearMap ∘ₗ TensorProduct.map
      (LinearMap.mulRight k (f * f')) (LinearMap.mul' k H ∘ₗ TensorProduct.map
        ((_root_.Hopf.adjoint k).flip g) ((_root_.Hopf.adjoint k).flip g')))
    have h2 (i : H × H) := sum_comul_left hR ((TensorProduct.comm k H H).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.mulRight k f' ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map
        ((_root_.Hopf.adjoint k).flip (i.1 * f)) LinearMap.id)
        (LinearMap.mulLeft k (_root_.Hopf.adjoint k i.2 g) ∘ₗ (_root_.Hopf.adjoint k).flip g'))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.comm_tmul, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
      LinearMap.mul'_apply, LinearMap.flip_apply, LinearMap.id_apply,
      _root_.Hopf.mul_map_adjoint_comul, _root_.Hopf.adjoint_mul_left, mul_assoc] at h1 h2
    calc ∑ i ∈ s, _root_.Hopf.adjoint k i.2 (g * g') ⊗ₜ[k] (i.1 * (f * f'))
        = ∑ i ∈ s, ∑ j ∈ s, (_root_.Hopf.adjoint k j.2 g * _root_.Hopf.adjoint k i.2 g') ⊗ₜ[k]
            (i.1 * (j.1 * (f * f'))) := by
          rw [← h1]
          exact Finset.sum_congr rfl fun i _ => congrArg (· ⊗ₜ[k] (i.1 * (f * f')))
            (act_mul_eq (adjointModuleAlgebra k H) i.2 g g')
      _ = _ := by
          rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h2 i]
          exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
  change D (Coalgebra.comul (x * y)) = _
  rw [Bialgebra.comul_mul, key]
  rfl

end Transmutation

end Published.Hopf.BraidedTensorSanity
