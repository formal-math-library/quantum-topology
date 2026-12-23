import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.CategoryTheory.Monoidal.Symmetric.Super.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

namespace QT.Witnesses.CategoryTheory.Monoidal.Symmetric.Super

open _root_.CategoryTheory MonoidalCategory DirectSum TensorProduct TrivSqZeroExt DualNumber

section Even

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]

/-- The purely even `ZMod 2`-grading on a `k`-module: `V₀ = V`, `V₁ = 0`. -/
def evenGrading : ZMod 2 → Submodule k V := fun i => if i = 0 then ⊤ else ⊥

theorem evenGrading_zero : evenGrading k V 0 = ⊤ := if_pos rfl

theorem evenGrading_one : evenGrading k V 1 = ⊥ := if_neg (by decide)

variable {k V}

theorem mem_evenGrading_zero (x : V) : x ∈ evenGrading k V 0 := by
  rw [evenGrading_zero]; trivial

theorem mem_evenGrading_of_eq_zero {i : ZMod 2} (hi : i = 0) (x : V) : x ∈ evenGrading k V i := by
  subst hi; exact mem_evenGrading_zero x

theorem eq_zero_of_mem_evenGrading_one {x : V} (h : x ∈ evenGrading k V 1) : x = 0 := by
  rwa [evenGrading_one, Submodule.mem_bot] at h

theorem zmod_two_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by revert i; decide

theorem of_even_add (x y : V) :
    DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x + y, mem_evenGrading_zero _⟩ =
      DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩ +
        DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨y, mem_evenGrading_zero y⟩ :=
  map_add _ (⟨x, mem_evenGrading_zero x⟩ : evenGrading k V 0) ⟨y, mem_evenGrading_zero y⟩

/-- The purely even grading is a decomposition: `x ↦ x` in degree `0`. -/
instance evenGrading.decomposition : Decomposition (evenGrading k V) where
  decompose' x := DirectSum.of (fun i => ↥(evenGrading k V i)) 0 ⟨x, mem_evenGrading_zero x⟩
  left_inv x := by simp [DirectSum.coeAddMonoidHom_of]
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero]
      exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
        (map_zero _)
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of]
      rcases zmod_two_cases i with rfl | rfl
      · exact congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.coe_eta a _)
      · obtain rfl : a = 0 := Subtype.ext (eq_zero_of_mem_evenGrading_one a.2)
        exact (congrArg (DirectSum.of (fun i => ↥(evenGrading k V i)) 0) (Subtype.ext rfl)).trans
          ((map_zero _).trans (map_zero _).symm)
    | add a b ha hb =>
      rw [map_add]
      dsimp only at ha hb ⊢
      rw [of_even_add, ha, hb]

theorem decompose_evenGrading_zero (x : V) : (decompose (evenGrading k V) x 0 : V) = x :=
  decompose_of_mem_same _ (mem_evenGrading_zero x)

theorem decompose_evenGrading_one (x : V) : (decompose (evenGrading k V) x 1 : V) = 0 :=
  decompose_of_mem_ne _ (mem_evenGrading_zero x) (by decide)

end Even

section EvenAlgebra

variable (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A]

instance evenGrading.gradedMonoid : SetLike.GradedMonoid (evenGrading k A) where
  one_mem := mem_evenGrading_zero 1
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one ha, zero_mul]; exact zero_mem _

instance evenGrading.gradedAlgebra : GradedAlgebra (evenGrading k A) where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

variable {k A}

/-- On a purely even algebra the graded tensor product is the ordinary one: `of` is
multiplicative. -/
theorem of_mul_even (x y : A ⊗[k] A) :
    GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) (x * y) =
      GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) x *
        GradedTensorProduct.of k (evenGrading k A) (evenGrading k A) y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a₁ b₁ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a₂ b₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul (evenGrading k A) (evenGrading k A)
        a₁ ⟨b₁, mem_evenGrading_zero b₁⟩ ⟨a₂, mem_evenGrading_zero a₂⟩ b₂).symm
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, add_mul]

end EvenAlgebra

section EvenHopf

variable {k : Type*} [Field k] (A : Type*) [CommRing A] [HopfAlgebra k A]

/-- A commutative Hopf algebra, purely even, is a Hopf superalgebra (EGNO p. 303: the case where
`F₁` is braided and `H = O(G)` is commutative). -/
theorem evenGrading.hopfSuperalgebra : HopfSuperalgebra (evenGrading k A) where
  supercomm i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · simp [mul_comm]
      · simp [eq_zero_of_mem_evenGrading_one hb]
    · simp [eq_zero_of_mem_evenGrading_one ha]
  comul_mem i a ha := by
    rcases zmod_two_cases i with rfl | rfl
    · have hs : Function.Surjective (evenGrading k A 0).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_zero x⟩, rfl⟩
      have hs' : Function.Surjective (evenGrading k A (0 - 0)).subtype := fun x =>
        ⟨⟨x, mem_evenGrading_of_eq_zero (sub_zero _) x⟩, rfl⟩
      obtain ⟨y, hy⟩ := TensorProduct.map_surjective hs hs' (CoalgebraStruct.comul (R := k) a)
      exact Submodule.mem_iSup_of_mem 0 ⟨y, hy⟩
    · rw [eq_zero_of_mem_evenGrading_one ha, map_zero]; exact zero_mem _
  comul_one := by rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  comul_mul a b := by rw [Bialgebra.comul_mul, of_mul_even]
  counit_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  counit_one := Bialgebra.counit_one (R := k) (A := A)
  counit_mul a b := Bialgebra.counit_mul a b
  exists_antipode := ⟨HopfAlgebra.antipode k, HopfAlgebra.mul_antipode_rTensor_comul,
    HopfAlgebra.mul_antipode_lTensor_comul⟩

end EvenHopf

section ZTwo

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- The group algebra `ℚ[ℤ/2]`, Mathlib's Hopf algebra structure (`Δg = g ⊗ g`). -/
abbrev QZTwo : Type := MonoidAlgebra ℚ ZTwo

/-- The non-trivial group element `σ ∈ ℚ[ℤ/2]` (`sigmaElt`). -/
def sigmaElt : QZTwo := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The sign character `ℤ/2 → ℚˣ`, `σ ↦ -1`. -/
def sign : ZTwo →* ℚ where
  toFun g := (-1 : ℚ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem sign_apply (g : ZTwo) : sign g = (-1 : ℚ) ^ (Multiplicative.toAdd g).val := rfl

theorem sign_mul_self (g : ZTwo) : sign g * sign g = 1 := by
  rw [sign_apply, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

theorem sign_ofAdd_one : sign (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  rw [sign_apply, toAdd_ofAdd, ZMod.val_one, pow_one]

/-- The purely even Hopf superalgebra `ℚ[ℤ/2]` (`G = ℤ/2`, an even finite group). -/
theorem groupAlgebraZTwoHopf : HopfSuperalgebra (evenGrading ℚ QZTwo) :=
  evenGrading.hopfSuperalgebra QZTwo

/-- The sign character as an algebra map `ℚ[ℤ/2] → ℚ`: the point `z ∈ G(ℚ)`. -/
def zChar : QZTwo →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ ZTwo sign

theorem zChar_single (g : ZTwo) (r : ℚ) : zChar (MonoidAlgebra.single g r) = r * sign g := by
  rw [zChar, MonoidAlgebra.lift_single, smul_eq_mul]

theorem zChar_sigmaElt : zChar sigmaElt = -1 := by
  rw [sigmaElt, zChar_single, sign_ofAdd_one, one_mul]

theorem comul_single_one (g : ZTwo) :
    CoalgebraStruct.comul (R := ℚ) (MonoidAlgebra.single g (1 : ℚ)) =
      MonoidAlgebra.single g 1 ⊗ₜ[ℚ] MonoidAlgebra.single g 1 := by
  simp

theorem counit_single_one (g : ZTwo) :
    CoalgebraStruct.counit (R := ℚ) (MonoidAlgebra.single g (1 : ℚ)) = 1 := by
  rw [MonoidAlgebra.counit_single, CommSemiring.counit_apply]

/-- `z = σ ∈ ℤ/2 = G(ℚ)`: `z² = 1`, and its adjoint action is the (trivial) parity of the purely
even `ℚ[ℤ/2]` — the pair `(ℤ/2, z)` of EGNO Example 9.9.3, `Rep(ℤ/2, z) = sVec`. -/
def zTwoParity : groupAlgebraZTwoHopf.ParityElement where
  z := zChar
  map_odd a ha := by rw [eq_zero_of_mem_evenGrading_one ha, map_zero]
  sq := by
    ext g
    simp [zChar_single, sign_mul_self]
  ad := by
    rw [superParity_eq_id_of_eq_bot _ (evenGrading_one ℚ QZTwo)]
    ext g
    simp [zChar_single, sign_mul_self]

end ZTwo

section DualNumber

/-- `x ↦ x.fst`, the even coordinate, as a linear map. -/
def fstL : ℚ[ε] →ₗ[ℚ] ℚ where
  toFun := TrivSqZeroExt.fst
  map_add' := TrivSqZeroExt.fst_add
  map_smul' r x := TrivSqZeroExt.fst_smul r x

/-- `x ↦ x.snd`, the odd coordinate, as a linear map. -/
def sndL : ℚ[ε] →ₗ[ℚ] ℚ where
  toFun := TrivSqZeroExt.snd
  map_add' := TrivSqZeroExt.snd_add
  map_smul' r x := TrivSqZeroExt.snd_smul r x

@[simp] theorem fstL_apply (x : ℚ[ε]) : fstL x = x.fst := rfl

@[simp] theorem sndL_apply (x : ℚ[ε]) : sndL x = x.snd := rfl

/-- The super grading of `ℚ[ε]`: `1` even, `ε` odd. -/
def superGrading : ZMod 2 → Submodule ℚ ℚ[ε] :=
  fun i => if i = 0 then LinearMap.ker sndL else LinearMap.ker fstL

theorem mem_superGrading_zero (x : ℚ[ε]) : x ∈ superGrading 0 ↔ x.snd = 0 := by
  rw [superGrading, if_pos rfl, LinearMap.mem_ker, sndL_apply]

theorem mem_superGrading_one (x : ℚ[ε]) : x ∈ superGrading 1 ↔ x.fst = 0 := by
  rw [superGrading, if_neg (by decide), LinearMap.mem_ker, fstL_apply]

theorem one_mem_superGrading_zero : (1 : ℚ[ε]) ∈ superGrading 0 :=
  (mem_superGrading_zero 1).2 snd_one

theorem eps_mem_superGrading_one : (ε : ℚ[ε]) ∈ superGrading 1 :=
  (mem_superGrading_one ε).2 fst_eps

theorem inl_mem_superGrading_zero (r : ℚ) : (inl r : ℚ[ε]) ∈ superGrading 0 :=
  (mem_superGrading_zero _).2 (snd_inl ℚ r)

theorem inr_mem_superGrading_one (r : ℚ) : (inr r : ℚ[ε]) ∈ superGrading 1 :=
  (mem_superGrading_one _).2 (fst_inr ℚ r)

theorem eq_smul_one_add_smul_eps (x : ℚ[ε]) : x = x.fst • (1 : ℚ[ε]) + x.snd • ε := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  rw [inr_eq_smul_eps, ← inl_one, ← inl_smul, smul_eq_mul, mul_one]

theorem smul_one_mem_superGrading_zero (r : ℚ) : r • (1 : ℚ[ε]) ∈ superGrading 0 :=
  (mem_superGrading_zero _).2 (by rw [snd_smul, snd_one, smul_zero])

theorem smul_eps_mem_superGrading_one (r : ℚ) : r • (ε : ℚ[ε]) ∈ superGrading 1 :=
  (mem_superGrading_one _).2 (by rw [fst_smul, fst_eps, smul_zero])

/-- Every linear map out of `ℚ[ε]` is determined by its values at `1` and `ε`. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module ℚ N] {f g : ℚ[ε] →ₗ[ℚ] N}
    (h1 : f 1 = g 1) (he : f ε = g ε) : f = g := by
  refine LinearMap.ext fun x => ?_
  rw [eq_smul_one_add_smul_eps x, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1,
    he]

/-- The decomposition `x = x.fst • 1 + x.snd • ε` as a linear map. -/
def superDecompose : ℚ[ε] →ₗ[ℚ] ⨁ i, ↥(superGrading i) :=
  DirectSum.lof ℚ (ZMod 2) (fun i => ↥(superGrading i)) 0 ∘ₗ
      LinearMap.codRestrict (superGrading 0) (fstL.smulRight 1)
        (fun c => smul_one_mem_superGrading_zero c.fst) +
    DirectSum.lof ℚ (ZMod 2) (fun i => ↥(superGrading i)) 1 ∘ₗ
      LinearMap.codRestrict (superGrading 1) (sndL.smulRight ε)
        (fun c => smul_eps_mem_superGrading_one c.snd)

theorem superDecompose_apply (x : ℚ[ε]) :
    superDecompose x =
      DirectSum.of (fun i => ↥(superGrading i)) 0 ⟨x.fst • 1, smul_one_mem_superGrading_zero _⟩ +
        DirectSum.of (fun i => ↥(superGrading i)) 1 ⟨x.snd • ε, smul_eps_mem_superGrading_one _⟩ :=
  rfl

instance superGrading.decomposition : Decomposition superGrading where
  decompose' := superDecompose
  left_inv x := by
    rw [superDecompose_apply, map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    exact (eq_smul_one_add_smul_eps x).symm
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i a =>
      rw [DirectSum.coeAddMonoidHom_of, superDecompose_apply]
      rcases zmod_two_cases i with rfl | rfl
      · have ha := (mem_superGrading_zero _).1 a.2
        have h0 : (⟨(a : ℚ[ε]).fst • 1, smul_one_mem_superGrading_zero _⟩ : superGrading 0) = a :=
          Subtype.ext (by
            conv_rhs => rw [eq_smul_one_add_smul_eps (a : ℚ[ε])]
            rw [ha, zero_smul, add_zero])
        have h1 : (⟨(a : ℚ[ε]).snd • ε, smul_eps_mem_superGrading_one _⟩ : superGrading 1) = 0 :=
          Subtype.ext (by simp [ha])
        rw [h0, h1, map_zero, add_zero]
      · have ha := (mem_superGrading_one _).1 a.2
        have h0 : (⟨(a : ℚ[ε]).fst • 1, smul_one_mem_superGrading_zero _⟩ : superGrading 0) = 0 :=
          Subtype.ext (by simp [ha])
        have h1 : (⟨(a : ℚ[ε]).snd • ε, smul_eps_mem_superGrading_one _⟩ : superGrading 1) = a :=
          Subtype.ext (by
            conv_rhs => rw [eq_smul_one_add_smul_eps (a : ℚ[ε])]
            rw [ha, zero_smul, zero_add])
        rw [h0, h1, map_zero, zero_add]
    | add a b ha hb => rw [map_add, map_add, ha, hb]

instance superGrading.gradedMonoid : SetLike.GradedMonoid superGrading where
  one_mem := one_mem_superGrading_zero
  mul_mem i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · rw [add_zero, mem_superGrading_zero]
      rw [mem_superGrading_zero] at ha hb
      simp [ha, hb]
    · rw [zero_add, mem_superGrading_one]
      rw [mem_superGrading_one] at hb
      simp [fst_mul, hb]
    · rw [add_zero, mem_superGrading_one]
      rw [mem_superGrading_one] at ha
      simp [fst_mul, ha]
    · rw [(by decide : (1 : ZMod 2) + 1 = 0), mem_superGrading_zero]
      rw [mem_superGrading_one] at ha hb
      simp [ha, hb]

instance superGrading.gradedAlgebra : GradedAlgebra superGrading where
  toGradedMonoid := inferInstance
  toDecomposition := inferInstance

/-- `Δ : ℚ[ε] → ℚ[ε] ⊗ ℚ[ε]`, `1 ↦ 1 ⊗ 1`, `ε ↦ ε ⊗ 1 + 1 ⊗ ε` (`ε` primitive). -/
def comulDN : ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] ℚ[ε] :=
  fstL.smulRight ((1 : ℚ[ε]) ⊗ₜ[ℚ] 1) + sndL.smulRight (ε ⊗ₜ[ℚ] 1 + (1 : ℚ[ε]) ⊗ₜ[ℚ] ε)

theorem comulDN_apply (x : ℚ[ε]) :
    comulDN x = x.fst • ((1 : ℚ[ε]) ⊗ₜ[ℚ] 1) + x.snd • (ε ⊗ₜ[ℚ] 1 + (1 : ℚ[ε]) ⊗ₜ[ℚ] ε) := rfl

@[simp] theorem comulDN_one : comulDN 1 = (1 : ℚ[ε]) ⊗ₜ[ℚ] 1 := by
  rw [comulDN_apply, fst_one, snd_one, one_smul, zero_smul, add_zero]

@[simp] theorem comulDN_eps : comulDN ε = ε ⊗ₜ[ℚ] 1 + (1 : ℚ[ε]) ⊗ₜ[ℚ] ε := by
  rw [comulDN_apply, fst_eps, snd_eps, one_smul, zero_smul, zero_add]

/-- The coalgebra `ℚ[ε]` with `ε` primitive and `ε(ε) = 0`. -/
instance dualNumberCoalgebra : Coalgebra ℚ ℚ[ε] where
  comul := comulDN
  counit := fstL
  coassoc := linearMap_ext (by simp) (by simp [tmul_add, add_tmul, add_assoc])
  rTensor_counit_comp_comul := linearMap_ext (by simp) (by simp)
  lTensor_counit_comp_comul := linearMap_ext (by simp) (by simp)

theorem comul_eq_comulDN : CoalgebraStruct.comul (R := ℚ) (A := ℚ[ε]) = comulDN := rfl

theorem counit_eq_fstL : CoalgebraStruct.counit (R := ℚ) (A := ℚ[ε]) = fstL := rfl

/-- The antipode `S(a + bε) = a - bε`. -/
def antipodeDN : ℚ[ε] →ₗ[ℚ] ℚ[ε] := fstL.smulRight 1 - sndL.smulRight ε

@[simp] theorem antipodeDN_one : antipodeDN 1 = 1 := by
  simp [antipodeDN]

@[simp] theorem antipodeDN_eps : antipodeDN ε = -ε := by
  simp [antipodeDN]

/-- `of ∘ Δ : ℚ[ε] → ℚ[ε] ⊗̂ ℚ[ε]`, the comultiplication into the graded tensor square. -/
def ofComul : ℚ[ε] →ₗ[ℚ] superGrading ᵍ⊗[ℚ] superGrading :=
  (GradedTensorProduct.of ℚ superGrading superGrading).toLinearMap ∘ₗ comulDN

theorem ofComul_apply (x : ℚ[ε]) :
    ofComul x = GradedTensorProduct.of ℚ superGrading superGrading (comulDN x) := rfl

theorem ofComul_one : ofComul 1 = 1 := by
  rw [ofComul_apply, comulDN_one, ← Algebra.TensorProduct.one_def, GradedTensorProduct.of_one]

theorem ofComul_eps :
    ofComul ε = (ε : ℚ[ε]) ᵍ⊗ₜ[ℚ] (1 : ℚ[ε]) + (1 : ℚ[ε]) ᵍ⊗ₜ[ℚ] (ε : ℚ[ε]) := by
  rw [ofComul_apply, comulDN_eps, map_add]

/-- The Koszul sign at work: `(ε ⊗ 1 + 1 ⊗ ε)² = ε ⊗ ε - ε ⊗ ε = 0` in `ℚ[ε] ⊗̂ ℚ[ε]`
(in the ungraded tensor square it would be `2 ε ⊗ ε ≠ 0`). -/
theorem sq_eps_tmul :
    ((ε : ℚ[ε]) ᵍ⊗ₜ[ℚ] (1 : ℚ[ε]) + (1 : ℚ[ε]) ᵍ⊗ₜ[ℚ] (ε : ℚ[ε]) :
        superGrading ᵍ⊗[ℚ] superGrading) *
      ((ε : ℚ[ε]) ᵍ⊗ₜ[ℚ] (1 : ℚ[ε]) + (1 : ℚ[ε]) ᵍ⊗ₜ[ℚ] (ε : ℚ[ε])) = 0 := by
  have hε : (ε : ℚ[ε]) ∈ superGrading 1 := eps_mem_superGrading_one
  have p1 := GradedTensorProduct.tmul_one_mul_coe_tmul superGrading superGrading (ε : ℚ[ε])
    (⟨ε, hε⟩ : superGrading 1) (1 : ℚ[ε])
  have p2 := GradedTensorProduct.tmul_one_mul_one_tmul superGrading superGrading (ε : ℚ[ε])
    (ε : ℚ[ε])
  have p3 := GradedTensorProduct.tmul_coe_mul_coe_tmul superGrading superGrading (1 : ℚ[ε])
    (⟨ε, hε⟩ : superGrading 1) (⟨ε, hε⟩ : superGrading 1) (1 : ℚ[ε])
  have p4 := GradedTensorProduct.tmul_coe_mul_one_tmul superGrading superGrading (1 : ℚ[ε])
    (⟨ε, hε⟩ : superGrading 1) (ε : ℚ[ε])
  dsimp only at p1 p2 p3 p4
  rw [add_mul, mul_add, mul_add]
  simp only [p1, p2, p3, p4, eps_mul_eps, mul_one, one_mul, uzpow_one, Units.smul_def,
    Units.val_neg, Units.val_one, neg_one_zsmul]
  simp [GradedTensorProduct.tmul]

/-- `Δ` is multiplicative for the Koszul-signed product on `ℚ[ε] ⊗̂ ℚ[ε]`. -/
theorem ofComul_mul (a b : ℚ[ε]) : ofComul (a * b) = ofComul a * ofComul b := by
  have key : (LinearMap.mul ℚ ℚ[ε]).compr₂ ofComul =
      (LinearMap.mul ℚ (superGrading ᵍ⊗[ℚ] superGrading)).compl₁₂ ofComul ofComul := by
    refine linearMap_ext (linearMap_ext ?_ ?_) (linearMap_ext ?_ ?_) <;>
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    · rw [one_mul, ofComul_one, one_mul]
    · rw [one_mul, ofComul_one, one_mul]
    · rw [mul_one, ofComul_one, mul_one]
    · rw [eps_mul_eps, map_zero, ofComul_eps, sq_eps_tmul]
  exact LinearMap.congr_fun₂ key a b

/-- `Λ(ξ) = ℚ[ε]`, `ε` odd and primitive, is a supercommutative Hopf superalgebra: `O(G_a^{0|1})`,
dimension `2` with a one-dimensional odd part. -/
theorem dualNumberHopf : HopfSuperalgebra superGrading where
  supercomm i j a b ha hb := by
    rcases zmod_two_cases i with rfl | rfl <;> rcases zmod_two_cases j with rfl | rfl
    · simp [mul_comm]
    · simp [mul_comm]
    · simp [mul_comm]
    · rw [mem_superGrading_one] at ha hb
      have hab : a * b = 0 :=
        TrivSqZeroExt.ext (by simp [fst_mul, ha]) (by simp [ha, hb])
      have hba : b * a = 0 :=
        TrivSqZeroExt.ext (by simp [fst_mul, hb]) (by simp [ha, hb])
      rw [hab, hba, mul_zero]
  comul_mem i a ha := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [mem_superGrading_zero] at ha
      rw [comul_eq_comulDN, comulDN_apply, ha, zero_smul, add_zero]
      refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem 0
        ⟨⟨1, one_mem_superGrading_zero⟩ ⊗ₜ ⟨1, ?_⟩, by simp⟩)
      rw [sub_zero]; exact one_mem_superGrading_zero
    · rw [mem_superGrading_one] at ha
      rw [comul_eq_comulDN, comulDN_apply, ha, zero_smul, zero_add]
      refine Submodule.smul_mem _ _ (add_mem (Submodule.mem_iSup_of_mem 1
        ⟨⟨ε, eps_mem_superGrading_one⟩ ⊗ₜ ⟨1, ?_⟩, by simp⟩) (Submodule.mem_iSup_of_mem 0
        ⟨⟨1, one_mem_superGrading_zero⟩ ⊗ₜ ⟨ε, ?_⟩, by simp⟩))
      · rw [sub_self]; exact one_mem_superGrading_zero
      · rw [sub_zero]; exact eps_mem_superGrading_one
  comul_one := by rw [comul_eq_comulDN, comulDN_one]
  comul_mul a b := by rw [comul_eq_comulDN]; exact ofComul_mul a b
  counit_odd a ha := by rw [counit_eq_fstL, fstL_apply]; exact (mem_superGrading_one a).1 ha
  counit_one := by rw [counit_eq_fstL, fstL_apply, fst_one]
  counit_mul a b := by rw [counit_eq_fstL, fstL_apply, fstL_apply, fstL_apply, fst_mul]
  exists_antipode :=
    ⟨antipodeDN, linearMap_ext (by simp [comul_eq_comulDN, counit_eq_fstL])
        (by simp [comul_eq_comulDN, counit_eq_fstL]),
      linearMap_ext (by simp [comul_eq_comulDN, counit_eq_fstL])
        (by simp [comul_eq_comulDN, counit_eq_fstL])⟩

end DualNumber

section SuperLine

/-- The coaction `1 ↦ 1 ⊗ 1`, `ε ↦ ε ⊗ σ` of `ℚ[ℤ/2]` on `ℚ^{1|1} = ℚ[ε]`: the grading. -/
def coactLine : ℚ[ε] →ₗ[ℚ] ℚ[ε] ⊗[ℚ] QZTwo :=
  (TensorProduct.mk ℚ ℚ[ε] QZTwo).flip 1 ∘ₗ fstL.smulRight 1 +
    (TensorProduct.mk ℚ ℚ[ε] QZTwo).flip sigmaElt ∘ₗ sndL.smulRight ε

theorem coactLine_apply (x : ℚ[ε]) :
    coactLine x = (x.fst • (1 : ℚ[ε])) ⊗ₜ[ℚ] (1 : QZTwo) + (x.snd • (ε : ℚ[ε])) ⊗ₜ[ℚ] sigmaElt :=
  rfl

@[simp] theorem coactLine_one : coactLine 1 = (1 : ℚ[ε]) ⊗ₜ[ℚ] (1 : QZTwo) := by
  rw [coactLine_apply, fst_one, snd_one, one_smul, zero_smul, zero_tmul, add_zero]

@[simp] theorem coactLine_eps : coactLine ε = (ε : ℚ[ε]) ⊗ₜ[ℚ] sigmaElt := by
  rw [coactLine_apply, fst_eps, snd_eps, one_smul, zero_smul, zero_tmul, zero_add]

theorem comul_one_QZTwo : CoalgebraStruct.comul (R := ℚ) (1 : QZTwo) = 1 ⊗ₜ[ℚ] 1 := by
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]

theorem comul_sigmaElt : CoalgebraStruct.comul (R := ℚ) sigmaElt = sigmaElt ⊗ₜ[ℚ] sigmaElt :=
  comul_single_one _

theorem counit_one_QZTwo : CoalgebraStruct.counit (R := ℚ) (1 : QZTwo) = 1 :=
  Bialgebra.counit_one (R := ℚ) (A := QZTwo)

theorem counit_sigmaElt : CoalgebraStruct.counit (R := ℚ) sigmaElt = 1 := counit_single_one _

/-- The super line `ℚ^{1|1}` as a super-comodule over `ℚ[ℤ/2]` (EGNO Example 9.9.3, Remark
9.9.2: `Rep(ℤ/2, z) = sVec`). -/
def superLine : SuperComodule superGrading (evenGrading ℚ QZTwo) where
  coact := coactLine
  coassoc := linearMap_ext (by simp [Algebra.TensorProduct.one_def]) (by simp [comul_sigmaElt])
  coact_counit := linearMap_ext (by simp) (by simp [counit_sigmaElt])
  coact_mem i v hv := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [mem_superGrading_zero] at hv
      rw [coactLine_apply, hv, zero_smul, zero_tmul, add_zero]
      exact Submodule.mem_iSup_of_mem 0 ⟨⟨_, smul_one_mem_superGrading_zero v.fst⟩ ⊗ₜ
        ⟨1, mem_evenGrading_of_eq_zero (sub_zero _) 1⟩, by simp⟩
    · rw [mem_superGrading_one] at hv
      rw [coactLine_apply, hv, zero_smul, zero_tmul, zero_add]
      exact Submodule.mem_iSup_of_mem 1 ⟨⟨_, smul_eps_mem_superGrading_one v.snd⟩ ⊗ₜ
        ⟨sigmaElt, mem_evenGrading_of_eq_zero (sub_self _) sigmaElt⟩, by simp⟩

/-- `z = σ` acts on `ℚ^{1|1}` by the parity automorphism: the super line lies in `Rep(ℤ/2, z)`
(the source's first claim about `Rep(G, z)`, Remark 9.9.2 / Example 9.9.3). -/
theorem superLine_isRepGz :
    SuperComodule.IsRepGz superGrading (evenGrading ℚ QZTwo) zTwoParity superLine := by
  refine linearMap_ext ?_ ?_
  · rw [superParity_of_mem_zero _ one_mem_superGrading_zero]
    simp [superLine, zTwoParity]
  · rw [superParity_of_mem_one _ eps_mem_superGrading_one]
    simp [superLine, zTwoParity, zChar_sigmaElt]

end SuperLine

section Fiber

/-- The fibre functor `Vec_ℚ → Vec_ℚ`, the inclusion of the finite-dimensional spaces. -/
abbrev vecFiber : FGModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ := (ModuleCat.isFG.{0} ℚ).ι

/-- The fibre functor of `Vec_ℚ = FGModuleCat ℚ` with every value purely even, as a super fibre
functor in the sense of EGNO p. 303 (so `H = O(G)` is commutative). -/
def vecSuperFiber : SuperFiberFunctor ℚ (FGModuleCat.{0} ℚ) where
  toFunctor := vecFiber
  monoidal := inferInstance
  additive := inferInstanceAs (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).Additive
  linear := (inferInstance : Functor.Linear ℚ (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  faithful := inferInstance
  preservesFiniteLimits :=
    inferInstanceAs (Limits.PreservesFiniteLimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  preservesFiniteColimits := inferInstanceAs
    (Limits.PreservesFiniteColimits (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)))
  finite X := inferInstanceAs (Module.Finite ℚ (X : Type))
  grading X := evenGrading ℚ (vecFiber.obj X)
  decomposition X := inferInstance
  map_decompose f x i := by
    rcases zmod_two_cases i with rfl | rfl
    · rw [decompose_evenGrading_zero, decompose_evenGrading_zero]
    · rw [decompose_evenGrading_one, decompose_evenGrading_one, map_zero]
  μ_mem X Y i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · rw [add_zero]; exact mem_evenGrading_zero _
      · rw [eq_zero_of_mem_evenGrading_one hy, tmul_zero, map_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_evenGrading_one hx, zero_tmul, map_zero]; exact zero_mem _
  ε_mem := mem_evenGrading_zero _
  map_braiding X Y i j x y hx hy := by
    rcases zmod_two_cases i with rfl | rfl
    · rcases zmod_two_cases j with rfl | rfl
      · have h := congrArg (fun g => (ModuleCat.Hom.hom g) (x ⊗ₜ[ℚ] y))
          (Functor.LaxBraided.braided (F := vecFiber) X Y)
        have hb : ((β_ (vecFiber.obj X) (vecFiber.obj Y)).hom).hom (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] x :=
          rfl
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hb] at h
        rw [h, ZMod.val_zero, mul_zero, pow_zero, one_smul]
      · rw [eq_zero_of_mem_evenGrading_one hy, tmul_zero, map_zero, map_zero, zero_tmul,
          map_zero, smul_zero]
    · rw [eq_zero_of_mem_evenGrading_one hx, zero_tmul, map_zero, map_zero, tmul_zero, map_zero,
        smul_zero]

end Fiber

end QT.Witnesses.CategoryTheory.Monoidal.Symmetric.Super

end
