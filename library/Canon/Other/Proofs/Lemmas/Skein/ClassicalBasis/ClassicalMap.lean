import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.UnionProduct

/-!
# The state sum on the classical skein algebra

The operators of the product by values generate a commutative algebra in which the values obey all
relations of the classical skein algebra. Applied to the class of the empty diagram this gives a
linear map that takes the class of each diagram to its state sum.
-/

noncomputable section

open Set
open scoped IsMulCommutative

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

variable (hS₁ : ¬S.HasOncePuncturedSphereComponent)

include hS₁

/-- **The state sum passes to the classical skein algebra.** -/
theorem exists_linearMap_mk_eq_value :
    ∃ Φ : ClassicalSkeinAlgebra S →ₗ[ℤ] ClassModule S,
      ∀ D, Φ (ClassicalSkeinAlgebra.mk D) = D.value := by
  have hS := crossingCalculus S
  set e : ClassModule S := (CurveDiagram.empty S).value
  have hempty : ∀ D : CurveDiagram S, unionProduct e D.value = D.value := fun D => by
    rw [← value_union_eq_unionProduct hS₁ (isInGeneralPosition_empty D)]
    exact hS.value_eq_of_image_eq (by
      rw [(isInGeneralPosition_empty D).image_union,
        show (CurveDiagram.empty S).image = ∅ from iUnion_eq_empty.2 fun i => i.elim0, empty_union])
  have hassoc := unionProduct_assoc hS₁
  -- the part on which the empty diagram is the unit
  let N : Submodule ℤ (ClassModule S) :=
    LinearMap.eqLocus (unionProduct e) (LinearMap.id : ClassModule S →ₗ[ℤ] ClassModule S)
  have hN : ∀ x : ClassModule S, ∀ y ∈ N, unionProduct x y ∈ N := fun x y hy => by
    show unionProduct e (unionProduct x y) = unionProduct x y
    rw [← hassoc, unionProduct_comm e x, hassoc]
    exact congrArg (unionProduct x) hy
  let op : ClassModule S → Module.End ℤ N := fun x => (unionProduct x).restrict (hN x)
  have hmul : ∀ x y, op x * op y = op (unionProduct x y) := fun x y =>
    LinearMap.ext fun z => Subtype.ext (hassoc x y z).symm
  have hcomm : ∀ a ∈ range op, ∀ b ∈ range op, a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hmul, hmul, unionProduct_comm x y]
  let _ := Algebra.isMulCommutative_adjoin ℤ hcomm
  let f : MvPolynomial (CurveDiagram S) ℤ →ₐ[ℤ] Algebra.adjoin ℤ (range op) :=
    MvPolynomial.aeval fun D => ⟨op D.value, Algebra.subset_adjoin (mem_range_self _)⟩
  have happ : ∀ (D : CurveDiagram S) (z : N),
      ((f (MvPolynomial.X D) : Module.End ℤ N) z : ClassModule S) = unionProduct D.value z :=
    fun D z => by simp [f, op]
  have hker : Ideal.span (classicalSkeinRelations S) ≤ RingHom.ker f.toRingHom := by
    refine Ideal.span_le.2 fun p hp => ?_
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine Subtype.ext (LinearMap.ext fun z => Subtype.ext ?_)
    rcases hp with ⟨D, D', h, rfl⟩ | rfl | ⟨D₁, D₂, D, h, rfl⟩ | ⟨φ, D, DA, DB, h, rfl⟩ |
      ⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩
    · simp [happ, hS.value_eq_of_isIsotopic h]
    · simp [happ, sub_eq_zero]
      exact z.2
    · have hv : D.value = unionProduct D₁.value D₂.value := by
        rw [← value_union_eq_unionProduct hS₁ h.isInGeneralPosition]
        exact hS.value_eq_of_image_eq (h.1.trans h.isInGeneralPosition.image_union.symm)
      simp [happ, hv, hassoc]
    · have h0 : φ 0 ∈ D.crossingPoints :=
        h.isCrossingWindow.mem_crossingPoints
      simp [happ, hS.value_eq_add h h0]
    · simp [happ, hS.value_eq_of_isLoopRemoval_zero h, two_mul]
    · simp [happ, hS.value_eq_of_isLoopRemoval_one hS₁ h, two_mul, two_smul]
    · simp [happ, hS.value_eq_zero_of_hasMonogon h]
  let g : ClassicalSkeinAlgebra S →+* Algebra.adjoin ℤ (range op) :=
    Ideal.Quotient.lift _ f.toRingHom fun p hp => hker hp
  let e' : N := ⟨e, hempty _⟩
  let Φ : ClassicalSkeinAlgebra S →+ ClassModule S :=
    { toFun := fun x => ((g x : Module.End ℤ N) e' : ClassModule S)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  refine ⟨Φ.toIntLinearMap, fun D => ?_⟩
  show ((f (MvPolynomial.X D) : Module.End ℤ N) e' : ClassModule S) = D.value
  rw [happ, unionProduct_comm]
  exact hempty D

end Canon.MarkedSurface

end
