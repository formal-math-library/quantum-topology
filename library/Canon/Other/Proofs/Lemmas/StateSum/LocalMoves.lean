import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.StateSum.Multilinear
import Canon.Other.Proofs.Lemmas.StateSum.Resolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The local identities of the elementary moves

The Biedenharn–Elliott identity of positively oriented tetrahedra and the identity of the move
that introduces a vertex in a tetrahedron (Proposition 5.2 and Lemma 5.3 of Barrett and Westbury).
The states of the boundary triangles are fixed and the interior triangles are contracted.

Both sides of the Biedenharn–Elliott identity are the trace of one composite round the pentagon:
on the side of two tetrahedra by substituting through the common triangle, on the side of three
also by the resolution of the identity through the simple objects on the interior edge.
-/

open CategoryTheory MonoidalCategory

namespace Canon.StateSum

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i} [Fintype ι] [DecidableEq ι]
  {J : ι → C}

/-- The resolution of the identity inserted in a trace. -/
theorem sum_qdim_mul_insert (hJ : IsCompleteSimpleFamily k J) {W X d a : C}
    (P : W ⟶ d ⊗ X ⊗ a) (R : d ⊗ X ⊗ a ⟶ W) :
    ∑ r, qdim k (J r) * ∑ j, traceScalar k W (P ≫ d ◁ (traceDual (Module.finBasis k (J r ⟶ X)) j ≫
      Module.finBasis k (J r ⟶ X) j) ▷ a ≫ R) = traceScalar k W (P ≫ R) := by
  let Φ : (X ⟶ X) →ₗ[k] k :=
    { toFun := fun m => traceScalar k W (P ≫ d ◁ m ▷ a ≫ R)
      map_add' := fun m n => by simp
      map_smul' := fun c m => by simp }
  calc _ = Φ (∑ r, qdim k (J r) • ∑ j, traceDual (Module.finBasis k (J r ⟶ X)) j ≫
        Module.finBasis k (J r ⟶ X) j) := by
        simp only [map_sum, map_smul, smul_eq_mul]; rfl
    _ = _ := by
        rw [hJ.sum_qdim_smul_dual_comp]
        simp [Φ]

/-- The resolution of the identity inserted in a trace, under a right whiskering. -/
theorem sum_qdim_mul_insert_right (hJ : IsCompleteSimpleFamily k J) {W X a : C}
    (P : W ⟶ X ⊗ a) (R : X ⊗ a ⟶ W) :
    ∑ r, qdim k (J r) * ∑ j, traceScalar k W (P ≫ (traceDual (Module.finBasis k (J r ⟶ X)) j ≫
      Module.finBasis k (J r ⟶ X) j) ▷ a ≫ R) = traceScalar k W (P ≫ R) := by
  let Φ : (X ⟶ X) →ₗ[k] k :=
    { toFun := fun m => traceScalar k W (P ≫ m ▷ a ≫ R)
      map_add' := fun m n => by simp
      map_smul' := fun c m => by simp }
  calc _ = Φ (∑ r, qdim k (J r) • ∑ j, traceDual (Module.finBasis k (J r ⟶ X)) j ≫
        Module.finBasis k (J r ⟶ X) j) := by
        simp only [map_sum, map_smul, smul_eq_mul]; rfl
    _ = _ := by
        rw [hJ.sum_qdim_smul_dual_comp]
        simp [Φ]

section Pentagon

variable {a01 a02 a03 a04 a12 a14 a23 a24 a34 : C}

/-- The composite round the pentagon for positively oriented tetrahedra. -/
def pentagonPos (x034 : triangleSpace a34 a04 a03) (x023 : triangleSpace a23 a03 a02)
    (y234 : dualTriangleSpace a34 a24 a23) (x012 : triangleSpace a12 a02 a01)
    (y124 : dualTriangleSpace a24 a14 a12) (y014 : dualTriangleSpace a14 a04 a01) : a04 ⟶ a04 :=
  x034 ≫ a34 ◁ x023 ≫ (α_ a34 a23 a02).inv ≫ y234 ▷ a02 ≫
    a24 ◁ x012 ≫ (α_ a24 a12 a01).inv ≫ y124 ▷ a01 ≫ y014

/-- Two positive tetrahedra with a common triangle `024` contract to the pentagon. -/
theorem sum_two_pos (x034 : triangleSpace a34 a04 a03) (x023 : triangleSpace a23 a03 a02)
    (y234 : dualTriangleSpace a34 a24 a23) (x012 : triangleSpace a12 a02 a01)
    (y124 : dualTriangleSpace a24 a14 a12) (y014 : dualTriangleSpace a14 a04 a01) :
    ∑ n, tetrahedronPos k x034 x023 y234 (traceDual (Module.finBasis k (a04 ⟶ a24 ⊗ a02)) n) *
        tetrahedronPos k (Module.finBasis k (a04 ⟶ a24 ⊗ a02) n) x012 y124 y014 =
      traceScalar k a04 (pentagonPos x034 x023 y234 x012 y124 y014) := by
  refine (sum_apply_dual_mul_traceScalar _ ((tetrahedronPos_linear₄ x034 x023 y234).mk' _)
    (a24 ◁ x012 ≫ (α_ a24 a12 a01).inv ≫ y124 ▷ a01 ≫ y014)).trans ?_
  rfl

/-- Three positive tetrahedra round an edge, its label summed over the family, contract to the
pentagon. -/
theorem sum_three_pos (hJ : IsCompleteSimpleFamily k J)
    (x034 : triangleSpace a34 a04 a03) (x023 : triangleSpace a23 a03 a02)
    (y234 : dualTriangleSpace a34 a24 a23) (x012 : triangleSpace a12 a02 a01)
    (y124 : dualTriangleSpace a24 a14 a12) (y014 : dualTriangleSpace a14 a04 a01) :
    ∑ r, qdim k (J r) * ∑ j, ∑ n, ∑ l,
        tetrahedronPos k x023 x012 (traceDual (Module.finBasis k (J r ⟶ a23 ⊗ a12)) j)
          (traceDual (Module.finBasis k (a03 ⟶ J r ⊗ a01)) n) *
        tetrahedronPos k x034 (Module.finBasis k (a03 ⟶ J r ⊗ a01) n)
          (traceDual (Module.finBasis k (a14 ⟶ a34 ⊗ J r)) l) y014 *
        tetrahedronPos k (Module.finBasis k (a14 ⟶ a34 ⊗ J r) l)
          (Module.finBasis k (J r ⟶ a23 ⊗ a12) j) y234 y124 =
      traceScalar k a04 (pentagonPos x034 x023 y234 x012 y124 y014) := by
  have h1 : ∀ r j, ∑ n, ∑ l,
        tetrahedronPos k x023 x012 (traceDual (Module.finBasis k (J r ⟶ a23 ⊗ a12)) j)
          (traceDual (Module.finBasis k (a03 ⟶ J r ⊗ a01)) n) *
        tetrahedronPos k x034 (Module.finBasis k (a03 ⟶ J r ⊗ a01) n)
          (traceDual (Module.finBasis k (a14 ⟶ a34 ⊗ J r)) l) y014 *
        tetrahedronPos k (Module.finBasis k (a14 ⟶ a34 ⊗ J r) l)
          (Module.finBasis k (J r ⟶ a23 ⊗ a12) j) y234 y124 =
      traceScalar k a04 ((x034 ≫ a34 ◁ (x023 ≫ a23 ◁ x012 ≫ (α_ a23 a12 a01).inv)) ≫
        a34 ◁ (traceDual (Module.finBasis k (J r ⟶ a23 ⊗ a12)) j ≫
          Module.finBasis k (J r ⟶ a23 ⊗ a12) j) ▷ a01 ≫
        ((α_ _ _ _).inv ≫ ((α_ a34 a23 a12).inv ≫ y234 ▷ a12 ≫ y124) ▷ a01 ≫ y014)) := by
    intro r j
    set d := traceDual (Module.finBasis k (J r ⟶ a23 ⊗ a12)) j
    set c := Module.finBasis k (J r ⟶ a23 ⊗ a12) j
    set Q : a03 ⟶ J r ⊗ a01 := x023 ≫ a23 ◁ x012 ≫ (α_ a23 a12 a01).inv ≫ d ▷ a01
    set B : a34 ⊗ J r ⟶ a14 := a34 ◁ c ≫ (α_ a34 a23 a12).inv ≫ y234 ▷ a12 ≫ y124
    calc _ = ∑ n, tetrahedronPos k x023 x012 d
            (traceDual (Module.finBasis k (a03 ⟶ J r ⊗ a01)) n) *
          tetrahedronPos k x034 (Module.finBasis k (a03 ⟶ J r ⊗ a01) n) B y014 := by
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [mul_assoc, ← Finset.mul_sum]
          exact congrArg _ (sum_apply_dual_mul_traceScalar _
            ((tetrahedronPos_linear₃ x034 _ y014).mk' _) B)
      _ = tetrahedronPos k x034 Q B y014 := by
          refine Eq.trans ?_ (sum_apply_mul_traceScalar (Module.finBasis k (a03 ⟶ J r ⊗ a01))
            ((tetrahedronPos_linear₂ x034 B y014).mk' _) Q)
          refine Finset.sum_congr rfl fun n _ => (mul_comm _ _).trans (congrArg _ ?_)
          simp only [tetrahedronPos, Q, traceScalar_apply, Category.assoc]
      _ = _ := by
          rw [tetrahedronPos, ← traceScalar_apply]
          congr 1
          simp only [Q, B]
          monoidal
  simp only [h1]
  rw [sum_qdim_mul_insert hJ]
  congr 1
  calc _ = x034 ≫ a34 ◁ x023 ≫ (α_ a34 a23 a02).inv ≫
        ((a34 ⊗ a23) ◁ x012 ≫ y234 ▷ (a12 ⊗ a01)) ≫
          (α_ a24 a12 a01).inv ≫ y124 ▷ a01 ≫ y014 := by monoidal
    _ = _ := by rw [whisker_exchange]; simp only [pentagonPos, Category.assoc]

end Pentagon

section Bubble

omit [Fintype ι] [DecidableEq ι] [PivotalCategory C] [IsFiniteSemisimpleSpherical k C] in
/-- Bending the first factor of the target to the source preserves the multiplicity. -/
theorem finrank_hom_bend (z y p : C) :
    Module.finrank k (z ⟶ y ⊗ p) = Module.finrank k ((yᘁ : C) ⊗ z ⟶ p) := by
  refine ((Equiv.toLinearEquiv (R := k) (tensorLeftHomEquiv z y (yᘁ : C) p) ?_).finrank_eq).symm
  constructor <;> intros <;>
    simp [tensorLeftHomEquiv, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add]

omit [Fintype ι] [DecidableEq ι] in
/-- The dimension is multiplicative. -/
theorem qdim_tensor_eq (x y : C) : qdim k (x ⊗ y) = qdim k x * qdim k y := by
  have hc : x ◁ catTrace (𝟙 y) = (ρ_ x).hom ≫ (λ_ x).inv ≫ catTrace (𝟙 y) ▷ x ≫
      (λ_ x).hom ≫ (ρ_ x).inv := by
    rw [← endScalar_smul_id (k := k) (catTrace (𝟙 y)), MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight]
    simp
  have h := catTrace_tensor (𝟙 x) (𝟙 y) hc
  rw [id_tensorHom_id, catTrace_id, catTrace_id, catTrace_id] at h
  rw [qdim, h, endScalar_comp, mul_comm]
  rfl

/-- The bubble: the composites of dual bases through all pairs of simple objects, weighted by
their dimensions, sum to the dimension of the category times the identity of a simple object. -/
theorem sum_qdim_smul_comp_dual (hJ : IsCompleteSimpleFamily k J) (z : C) [HasScalarEnd_o k z] :
    ∑ q, ∑ p, (qdim k (J q) * qdim k (J p)) •
        ∑ i, Module.finBasis k (z ⟶ J q ⊗ J p) i ≫
          traceDual (Module.finBasis k (z ⟶ J q ⊗ J p)) i =
      categoryDimension k J hJ • 𝟙 z := by
  have hz : qdim k z ≠ 0 := qdim_ne_zero_of_hasScalarEnd z
  have h1 : ∀ q p, ∑ i, Module.finBasis k (z ⟶ J q ⊗ J p) i ≫
      traceDual (Module.finBasis k (z ⟶ J q ⊗ J p)) i =
      ((Module.finrank k (((J q)ᘁ : C) ⊗ z ⟶ J p) : k) / qdim k z) • 𝟙 z := fun q p => by
    calc _ = ∑ _i : Fin (Module.finrank k (z ⟶ J q ⊗ J p)), (qdim k z)⁻¹ • 𝟙 z :=
          Finset.sum_congr rfl fun i _ => by
            conv_lhs => rw [← endScalar_smul_id (k := k) (_ ≫ _)]
            rw [endScalar_eq_traceScalar_div, ← homTracePairing_apply, traceDual,
              pairing_pairingDualBasis, if_pos rfl, one_div]
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul k, smul_smul, finrank_hom_bend, div_eq_mul_inv]
  simp only [h1, smul_smul, ← Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  calc _ = qdim k (J q) / qdim k z *
        ∑ p, qdim k (J p) * (Module.finrank k (J p ⟶ ((J q)ᘁ : C) ⊗ z) : k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [StateSum.finrank_hom_comm]; ring
    _ = _ := by
        have hd : qdim k ((J q)ᘁ : C) = qdim k (J q) :=
          congrArg (endScalar k) (catDim_rightDual_eq (J q))
        rw [← hJ.qdim_eq_sum_finrank, qdim_tensor_eq, hd]
        field_simp

variable {a02 a03 a04 a23 a24 a34 : C} [HasScalarEnd_o k a02]

/-- Four tetrahedra round a new vertex, the new edges summed over the family, give the dimension
of the category times the positive tetrahedron on the old vertices. The new vertex is the second
of five. -/
theorem sum_four_pos (hJ : IsCompleteSimpleFamily k J)
    (x034 : triangleSpace a34 a04 a03) (x023 : triangleSpace a23 a03 a02)
    (y234 : dualTriangleSpace a34 a24 a23) (y024 : dualTriangleSpace a24 a04 a02) :
    ∑ q, ∑ p, (qdim k (J q) * qdim k (J p)) * ∑ i, ∑ s, qdim k (J s) * ∑ m, ∑ h,
        tetrahedronNeg k (Module.finBasis k (J s ⟶ a24 ⊗ J q) m)
          (Module.finBasis k (a04 ⟶ J s ⊗ J p) h) y024
          (traceDual (Module.finBasis k (a02 ⟶ J q ⊗ J p)) i) *
        ∑ r, qdim k (J r) * ∑ j, ∑ n, ∑ l,
          tetrahedronPos k x023 (Module.finBasis k (a02 ⟶ J q ⊗ J p) i)
            (traceDual (Module.finBasis k (J r ⟶ a23 ⊗ J q)) j)
            (traceDual (Module.finBasis k (a03 ⟶ J r ⊗ J p)) n) *
          tetrahedronPos k x034 (Module.finBasis k (a03 ⟶ J r ⊗ J p) n)
            (traceDual (Module.finBasis k (J s ⟶ a34 ⊗ J r)) l)
            (traceDual (Module.finBasis k (a04 ⟶ J s ⊗ J p)) h) *
          tetrahedronPos k (Module.finBasis k (J s ⟶ a34 ⊗ J r) l)
            (Module.finBasis k (J r ⟶ a23 ⊗ J q) j) y234
            (traceDual (Module.finBasis k (J s ⟶ a24 ⊗ J q)) m) =
      categoryDimension k J hJ * tetrahedronPos k x034 x023 y234 y024 := by
  simp only [sum_three_pos hJ]
  set A : a04 ⟶ a24 ⊗ a02 := x034 ≫ a34 ◁ x023 ≫ (α_ a34 a23 a02).inv ≫ y234 ▷ a02
  let Φ : (a02 ⟶ a02) →ₗ[k] k :=
    { toFun := fun e => traceScalar k a04 (A ≫ a24 ◁ e ≫ y024)
      map_add' := fun m n => by simp
      map_smul' := fun c m => by simp }
  have h1 : ∀ q p i, ∑ s, qdim k (J s) * ∑ m, ∑ h,
      tetrahedronNeg k (Module.finBasis k (J s ⟶ a24 ⊗ J q) m)
          (Module.finBasis k (a04 ⟶ J s ⊗ J p) h) y024
          (traceDual (Module.finBasis k (a02 ⟶ J q ⊗ J p)) i) *
        traceScalar k a04 (pentagonPos x034 x023 y234 (Module.finBasis k (a02 ⟶ J q ⊗ J p) i)
          (traceDual (Module.finBasis k (J s ⟶ a24 ⊗ J q)) m)
          (traceDual (Module.finBasis k (a04 ⟶ J s ⊗ J p)) h)) =
      Φ (Module.finBasis k (a02 ⟶ J q ⊗ J p) i ≫
        traceDual (Module.finBasis k (a02 ⟶ J q ⊗ J p)) i) := by
    intro q p i
    set g := Module.finBasis k (a02 ⟶ J q ⊗ J p) i
    set g' := traceDual (Module.finBasis k (a02 ⟶ J q ⊗ J p)) i
    calc _ = ∑ s, qdim k (J s) * ∑ m, traceScalar k a04
          ((A ≫ a24 ◁ g ≫ (α_ a24 (J q) (J p)).inv) ≫
            (traceDual (Module.finBasis k (J s ⟶ a24 ⊗ J q)) m ≫
              Module.finBasis k (J s ⟶ a24 ⊗ J q) m) ▷ J p ≫
            ((α_ a24 (J q) (J p)).hom ≫ a24 ◁ g' ≫ y024)) := by
          refine Finset.sum_congr rfl fun s _ => congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
          set pre : a04 ⟶ J s ⊗ J p := A ≫ a24 ◁ g ≫ (α_ a24 (J q) (J p)).inv ≫
            (traceDual (Module.finBasis k (J s ⟶ a24 ⊗ J q)) m) ▷ J p
          calc _ = tetrahedronNeg k (Module.finBasis k (J s ⟶ a24 ⊗ J q) m) pre y024 g' := by
                refine Eq.trans ?_ (sum_apply_mul_traceScalar
                  (Module.finBasis k (a04 ⟶ J s ⊗ J p))
                  ((tetrahedronNeg_linear₂ (Module.finBasis k (J s ⟶ a24 ⊗ J q) m) y024 g').mk' _)
                  pre)
                refine Finset.sum_congr rfl fun h _ => congrArg _ ?_
                simp only [pentagonPos, pre, A, Category.assoc]
            _ = _ := by
                simp only [tetrahedronNeg, pre, traceScalar_apply, comp_whiskerRight,
                  Category.assoc]
      _ = Φ (g ≫ g') := by
          rw [sum_qdim_mul_insert_right hJ]
          simp [Φ]
  simp only [h1]
  calc _ = Φ (∑ q, ∑ p, (qdim k (J q) * qdim k (J p)) •
        ∑ i, Module.finBasis k (a02 ⟶ J q ⊗ J p) i ≫
          traceDual (Module.finBasis k (a02 ⟶ J q ⊗ J p)) i) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
        rw [sum_qdim_smul_comp_dual hJ, map_smul, smul_eq_mul]
        congr 1
        simp [Φ, A, tetrahedronPos, traceScalar_apply]

end Bubble

end Canon.StateSum
