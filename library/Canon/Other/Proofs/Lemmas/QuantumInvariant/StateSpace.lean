import Canon.Other.Proofs.Category.SphericalDimension
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Canon.Other.Proofs.QuantumInvariant.StateSpace

/-!
# The dimension of the space of a surface

The characters of the fusion rules given by an invertible S-matrix evaluate on the handle object
to the global dimension over the squared dimensions, and orthogonality turns this into the
dimension of the morphisms from the unit to its powers.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

omit [Finite (SimpleClass C)] in
/-- The loop scalar of the unit is one. -/
theorem loopScalar_tensorUnit (r : SimpleClass C) : loopScalar k r.rep (𝟙_ C) = 1 := by
  have h := hopfLinkScalar_eq_loopScalar_mul (k := k) r.rep (𝟙_ C)
  rw [hopfLinkScalar_unit_right] at h
  exact mul_right_cancel₀ (qdim_simple_ne_zero r.rep) (h.symm.trans (one_mul _).symm)

omit [Finite (SimpleClass C)] in
/-- The loop scalar of a tensor power. -/
theorem loopScalar_tensorPow (r : SimpleClass C) (X : C) :
    ∀ g : ℕ, loopScalar k r.rep (tensorPow X g) = loopScalar k r.rep X ^ g
  | 0 => by simp [loopScalar_tensorUnit]
  | g + 1 => by simp [loopScalar_tensor, loopScalar_tensorPow r X g, pow_succ']

/-- The number of morphisms from the unit, weighted by the global dimension, from the characters. -/
theorem finrank_hom_unit_mul_globalDim (hS : IsUnit (sMatrix k C)) (X : C) :
    (Module.finrank k (𝟙_ C ⟶ X) : k) * globalDim k C =
      ∑ r : SimpleClass C, qdim k r.rep ^ 2 * loopScalar k r.rep X := by
  have hm : Module.finrank k (𝟙_ C ⟶ X) = multiplicity k X (unitClass k C) := by
    rw [multiplicity_eq_finrank_hom]
    exact (HomFinrank.finrank_hom_congr (nonempty_unitClass_iso (k := k)).some (Iso.refl X)).symm
  calc (Module.finrank k (𝟙_ C ⟶ X) : k) * globalDim k C
      = ∑ s : SimpleClass C, (multiplicity k X s : k) *
          (if s = unitClass k C then globalDim k C else 0) := by simp [hm]
    _ = ∑ s : SimpleClass C, (multiplicity k X s : k) *
          ∑ r, sMatrix k C s r * qdim k r.rep :=
        Finset.sum_congr rfl fun s _ => by rw [sum_sMatrix_mul_qdim hS]
    _ = ∑ r : SimpleClass C, qdim k r.rep * hopfLinkScalar k r.rep X := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hopfLinkScalar_eq_sum_multiplicity r.rep X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sMatrix_comm, show sMatrix k C r s = hopfLinkScalar k r.rep s.rep from rfl]
        ring
    _ = _ := Finset.sum_congr rfl fun r _ => by
        rw [hopfLinkScalar_eq_loopScalar_mul]
        ring

/-- An invertible S-matrix intertwines duality of rows and of columns. -/
theorem sMatrix_dualClass_right (hS : IsUnit (sMatrix k C)) (X Y : SimpleClass C) :
    sMatrix k C X (GrothendieckRing.dualClass k Y) =
      sMatrix k C (GrothendieckRing.dualClass k X) Y := by
  classical
  have h := congrFun (congrFun (mul_assoc (sMatrix k C) (sMatrix k C) (sMatrix k C)) X) Y
  rw [Matrix.mul_apply, Matrix.mul_apply (M := sMatrix k C) (N := sMatrix k C * sMatrix k C)] at h
  simp only [sMatrix_mul_self_apply hS, ite_mul, zero_mul, mul_ite, mul_zero] at h
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)] at h
  simp only [GrothendieckRing.dualClass_eq_comm k _ Y] at h
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_comm] at h
  exact (mul_right_cancel₀ (globalDim_ne_zero_of_isUnit_sMatrix hS) h).symm

/-- The loop scalar of the handle object. -/
theorem loopScalar_handleObject (hS : IsUnit (sMatrix k C)) (r : SimpleClass C) :
    loopScalar k r.rep (handleObject C) = globalDim k C / qdim k r.rep ^ 2 := by
  classical
  have hd := qdim_simple_ne_zero (k := k) r.rep
  have hsplit : hopfLinkScalar k r.rep (handleObject C) =
      ∑ i : SimpleClass C, hopfLinkScalar k r.rep (i.rep ⊗ (i.rep)ᘁ) := by
    let e := Finite.equivFin (SimpleClass C)
    let f : Fin (Nat.card (SimpleClass C)) → C := fun a => (e.symm a).rep ⊗ ((e.symm a).rep)ᘁ
    have a : handleObject C ≅ ⨁ f :=
      biproduct.whiskerEquiv e fun j =>
        eqToIso (congrArg (fun s : SimpleClass C => s.rep ⊗ (s.rep)ᘁ) (e.symm_apply_apply j))
    calc hopfLinkScalar k r.rep (handleObject C)
        = ∑ s : SimpleClass C, (∑ j, (multiplicity k (f j) s : k)) *
            hopfLinkScalar k r.rep s.rep := by
          rw [hopfLinkScalar_eq_sum_multiplicity r.rep (handleObject C)]
          simp only [multiplicity_congr k a, multiplicity_biproduct, Nat.cast_sum]
      _ = ∑ j, hopfLinkScalar k r.rep (f j) := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ =>
            (hopfLinkScalar_eq_sum_multiplicity r.rep (f j)).symm
      _ = _ := Equiv.sum_comp e.symm fun i : SimpleClass C =>
          hopfLinkScalar k r.rep (i.rep ⊗ (i.rep)ᘁ)
  have hterm : ∀ i : SimpleClass C, qdim k r.rep * hopfLinkScalar k r.rep (i.rep ⊗ (i.rep)ᘁ) =
      sMatrix k C r i * sMatrix k C (GrothendieckRing.dualClass k r) i := fun i => by
    rw [← hopfLinkScalar_mul, ← sMatrix_dualClass_right hS]
    obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff k i _).1 rfl
    rw [hopfLinkScalar_congr (Iso.refl r.rep) a]
    rfl
  have hsum : qdim k r.rep * hopfLinkScalar k r.rep (handleObject C) = globalDim k C := by
    rw [hsplit, Finset.mul_sum, Finset.sum_congr rfl fun i _ => hterm i]
    have h := sMatrix_mul_self_apply hS r (GrothendieckRing.dualClass k r)
    rw [if_pos rfl, Matrix.mul_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [sMatrix_comm i]
  rw [eq_div_iff (pow_ne_zero 2 hd), ← hsum, hopfLinkScalar_eq_loopScalar_mul]
  ring

/-- The dimension of the space of a surface, for a square root of the global dimension. -/
theorem finrank_rtStateSpace_eq (hS : IsUnit (sMatrix k C)) (D : k)
    (hD : D ^ 2 = globalDim k C) (g : ℕ) :
    (Module.finrank k (rtStateSpace C g) : k) =
      ∑ r : SimpleClass C, (D / qdim k r.rep) ^ (2 * (g : ℤ) - 2) := by
  have hG := globalDim_ne_zero_of_isUnit_sMatrix hS
  have hD0 : D ≠ 0 := fun h => hG (by simp [← hD, h])
  refine mul_right_cancel₀ hG ?_
  change (Module.finrank k (𝟙_ C ⟶ tensorPow (handleObject C) g) : k) * _ = _
  rw [finrank_hom_unit_mul_globalDim hS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hd := qdim_simple_ne_zero (k := k) r.rep
  rw [loopScalar_tensorPow, loopScalar_handleObject hS, ← hD, ← div_pow, ← pow_mul,
    show (2 * (g : ℤ) - 2) = ((2 * g : ℕ) : ℤ) - ((2 : ℕ) : ℤ) by push_cast; rfl,
    zpow_sub₀ (div_ne_zero hD0 hd), zpow_natCast, zpow_natCast, div_pow D _ 2]
  field_simp

end Canon
