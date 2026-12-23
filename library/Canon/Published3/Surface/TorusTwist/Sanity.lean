/-
Tests for the Dehn twists of the once-holed torus and the monodromy of the trefoil.
-/
import Canon.Published3.Surface.TorusTwist
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Group

/-!
# Tests for the Dehn twists of the once-holed torus

* The twists fix the class `a b a⁻¹ b⁻¹` of the boundary, and they satisfy the braid relation.
* The twelfth power of the two twists is the twist about the boundary: the sixth power of their
  product is conjugation by the boundary.
* The mapping torus of the monodromy of the trefoil has the group of the trefoil as fundamental
  group.
* On the first homology the monodromy has the Alexander polynomial of the trefoil as characteristic
  polynomial.
-/

namespace Published3.TorusTwistSanity

open FreeGroup (of)

/-! ### The values on the generators -/

/-- The twist about `a`. -/
theorem torusTwistA_of : torusTwistA (of 0) = of 0 ∧ torusTwistA (of 1) = of 1 * of 0 := by
  constructor <;> simp [torusTwistA]

/-- The twist about `b`. -/
theorem torusTwistB_of : torusTwistB (of 0) = of 0 * (of 1)⁻¹ ∧ torusTwistB (of 1) = of 1 := by
  constructor <;> simp [torusTwistB]

/-- The monodromy of the trefoil sends `a` to `b⁻¹` and `b` to `b a`. -/
theorem trefoilMonodromy_of :
    trefoilMonodromy (of 0) = (of 1)⁻¹ ∧ trefoilMonodromy (of 1) = of 1 * of 0 := by
  constructor <;> simp [trefoilMonodromy, torusTwistA, torusTwistB]

/-! ### Relations in the mapping class group -/

/-- Two automorphisms of the free group that agree on the generators are equal. -/
theorem mulAut_ext {f g : MulAut (FreeGroup (Fin 2))} (h0 : f (of 0) = g (of 0))
    (h1 : f (of 1) = g (of 1)) : f = g := by
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

/-- **The boundary** of the surface has the class `a b a⁻¹ b⁻¹`, which both twists fix. -/
theorem twist_boundary :
    torusTwistA (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) = of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ ∧
      torusTwistB (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) = of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ := by
  constructor
  · simp only [map_mul, map_inv, torusTwistA_of]
    group
  · simp only [map_mul, map_inv, torusTwistB_of]
    group

/-- **The braid relation** of the twists about two curves that meet once. -/
theorem braid_relation :
    torusTwistA * torusTwistB * torusTwistA = torusTwistB * torusTwistA * torusTwistB := by
  refine mulAut_ext ?_ ?_ <;>
  · simp only [MulAut.mul_apply, map_mul, map_inv, torusTwistA_of, torusTwistB_of]
    group

/-- **The relation of the chain of two curves**: the sixth power of the product of the twists is the
twist about the boundary, which acts by conjugation with the inverse class of the boundary. -/
theorem trefoilMonodromy_pow_six :
    trefoilMonodromy ^ 6 = MulAut.conj (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹)⁻¹ := by
  refine mulAut_ext ?_ ?_ <;> rw [MulAut.conj_apply] <;>
  · simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, map_mul, map_inv, trefoilMonodromy_of]
    group

/-! ### The trefoil -/

/-- The relation `x y x = y x y` of the group of the trefoil. -/
def trefoilRelation : Set (FreeGroup (Fin 2)) :=
  {of 0 * of 1 * of 0 * (of 1 * of 0 * of 1)⁻¹}

/-- **The group of the trefoil**: the mapping torus of the monodromy has the fundamental group
`⟨x, y | x y x = y x y⟩`, with `x` the direction of the circle and `y = a x`. -/
theorem nonempty_trefoilGroup_mulEquiv :
    Nonempty (PresentedGroup trefoilRelation ≃*
      FreeGroup (Fin 2) ⋊[zpowersHom (MulAut (FreeGroup (Fin 2))) trefoilMonodromy]
        Multiplicative ℤ) := by
  set φ := zpowersHom (MulAut (FreeGroup (Fin 2))) trefoilMonodromy with hφ
  have hφ1 : φ (Multiplicative.ofAdd 1) = trefoilMonodromy := by simp [hφ]
  let x : PresentedGroup trefoilRelation := PresentedGroup.of 0
  let y : PresentedGroup trefoilRelation := PresentedGroup.of 1
  have hxy : x * y * x = y * x * y :=
    PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := trefoilRelation) (Set.mem_singleton _)
  -- the direction `t` of the circle acts on the fibre by the monodromy
  let t : FreeGroup (Fin 2) ⋊[φ] Multiplicative ℤ := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  have ht : ∀ g : FreeGroup (Fin 2), t * SemidirectProduct.inl g =
      SemidirectProduct.inl (trefoilMonodromy g) * t := fun g => by
    rw [← hφ1, SemidirectProduct.inl_aut, map_inv, inv_mul_cancel_right]
  have h0 : t * SemidirectProduct.inl (of 0) = SemidirectProduct.inl (of 1)⁻¹ * t := by
    rw [ht, trefoilMonodromy_of.1]
  let F : PresentedGroup trefoilRelation →* FreeGroup (Fin 2) ⋊[φ] Multiplicative ℤ :=
    PresentedGroup.toGroup (f := ![t, SemidirectProduct.inl (of 0) * t]) (by
      rintro r rfl
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_inv_eq_one]
      have h1 : t * SemidirectProduct.inl (of 1)⁻¹ =
          SemidirectProduct.inl (of 1 * of 0)⁻¹ * t := by
        rw [ht, map_inv, trefoilMonodromy_of.2]
      rw [← mul_assoc t, h0, mul_assoc _ t (_ * t), ← mul_assoc t _ t, h0, mul_assoc _ t (_ * t),
        ← mul_assoc t _ t, ← mul_assoc t _ t, h1]
      simp only [← mul_assoc, ← map_mul]
      congr 4
      group)
  have hF : F x = t ∧ F y = SemidirectProduct.inl (of 0) * t :=
    ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩
  let f₁ : FreeGroup (Fin 2) →* PresentedGroup trefoilRelation :=
    FreeGroup.lift ![y * x⁻¹, x * x * y⁻¹ * x⁻¹]
  have hf : f₁ (of 0) = y * x⁻¹ ∧ f₁ (of 1) = x * x * y⁻¹ * x⁻¹ := by simp [f₁]
  have h1 : ∀ w, f₁ (trefoilMonodromy w) = x * f₁ w * x⁻¹ := by
    have : f₁.comp trefoilMonodromy.toMonoidHom = (MulAut.conj x).toMonoidHom.comp f₁ := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · change f₁ (trefoilMonodromy (of 0)) = x * f₁ (of 0) * x⁻¹
        rw [trefoilMonodromy_of.1, map_inv, hf.1, hf.2]
        group
      · change f₁ (trefoilMonodromy (of 1)) = x * f₁ (of 1) * x⁻¹
        rw [trefoilMonodromy_of.2, map_mul, hf.1, hf.2]
        have : y⁻¹ * x⁻¹ * y = x * y⁻¹ * x⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, mul_assoc,
            inv_mul_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← mul_assoc, ← hxy, mul_assoc]
        calc _ = x * x * (y⁻¹ * x⁻¹ * y) * x⁻¹ := by group
          _ = _ := by rw [this]; group
    exact fun w => DFunLike.congr_fun this w
  have h2 : ∀ (n : ℤ) w, f₁ ((trefoilMonodromy ^ n) w) = x ^ n * f₁ w * (x ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro w
      rw [zpow_add_one, MulAut.mul_apply, ih, h1, zpow_add_one]
      group
    | pred n ih =>
      intro w
      have h := h1 (trefoilMonodromy⁻¹ w)
      rw [MulAut.apply_inv_self] at h
      rw [zpow_sub_one, MulAut.mul_apply, ih, zpow_sub_one, h]
      group
  let G : FreeGroup (Fin 2) ⋊[φ] Multiplicative ℤ →* PresentedGroup trefoilRelation :=
    SemidirectProduct.lift f₁ (zpowersHom _ x) fun g => by
      ext i
      exact h2 (Multiplicative.toAdd g) (of i)
  have hG : (∀ w, G (SemidirectProduct.inl w) = f₁ w) ∧ G t = x :=
    ⟨fun w => SemidirectProduct.lift_inl _ _ _ w, by
      rw [SemidirectProduct.lift_inr]
      exact zpow_one x⟩
  refine ⟨MonoidHom.toMulEquiv F G ?_ ?_⟩
  · refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · change G (F x) = x
      rw [hF.1, hG.2]
    · change G (F y) = y
      rw [hF.2, map_mul, hG.1, hG.2, hf.1, inv_mul_cancel_right]
  · refine SemidirectProduct.hom_ext (FreeGroup.ext_hom _ _ fun i => ?_) (MonoidHom.ext_mint ?_)
    · fin_cases i
      · change F (G (SemidirectProduct.inl (of 0))) = SemidirectProduct.inl (of 0)
        rw [hG.1, hf.1, map_mul, map_inv, hF.1, hF.2, mul_inv_cancel_right]
      · change F (G (SemidirectProduct.inl (of 1))) = SemidirectProduct.inl (of 1)
        rw [hG.1, hf.2]
        simp only [map_mul, map_inv, hF.1, hF.2]
        rw [mul_inv_rev, mul_assoc t, mul_inv_cancel_left, ← map_inv, ht, mul_inv_cancel_right,
          map_inv, trefoilMonodromy_of.1, inv_inv]
    · change F (G t) = t
      rw [hG.2, hF.1]

/-- The exponent of a generator in an element of the free group. -/
def exponent (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift (Pi.mulSingle i (Multiplicative.ofAdd 1))

/-- **The Alexander polynomial**: on the exponents of `a` and `b`, the first homology of the fibre,
the monodromy acts by a matrix with the characteristic polynomial `t² - t + 1`. -/
theorem exponent_trefoilMonodromy :
    (∀ g : FreeGroup (Fin 2),
      (exponent 0 (trefoilMonodromy g)).toAdd = (exponent 1 g).toAdd ∧
      (exponent 1 (trefoilMonodromy g)).toAdd = -(exponent 0 g).toAdd + (exponent 1 g).toAdd) ∧
      (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).charpoly =
        Polynomial.X ^ 2 - Polynomial.X + 1 := by
  refine ⟨fun g => ?_, ?_⟩
  · have h0 : (exponent 0).comp trefoilMonodromy.toMonoidHom = exponent 1 := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · change exponent 0 (trefoilMonodromy (of 0)) = exponent 1 (of 0)
        rw [trefoilMonodromy_of.1]
        simp [exponent]
      · change exponent 0 (trefoilMonodromy (of 1)) = exponent 1 (of 1)
        rw [trefoilMonodromy_of.2]
        simp [exponent]
    have h1 : (exponent 1).comp trefoilMonodromy.toMonoidHom = (exponent 0)⁻¹ * exponent 1 := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i
      · change exponent 1 (trefoilMonodromy (of 0)) = (exponent 0 (of 0))⁻¹ * exponent 1 (of 0)
        rw [trefoilMonodromy_of.1]
        simp [exponent]
      · change exponent 1 (trefoilMonodromy (of 1)) = (exponent 0 (of 1))⁻¹ * exponent 1 (of 1)
        rw [trefoilMonodromy_of.2]
        simp [exponent]
    exact ⟨congrArg Multiplicative.toAdd (DFunLike.congr_fun h0 g),
      congrArg Multiplicative.toAdd (DFunLike.congr_fun h1 g)⟩
  · rw [Matrix.charpoly_fin_two]
    simp [Matrix.trace_fin_two, Matrix.det_fin_two]

end Published3.TorusTwistSanity
