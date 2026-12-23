import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Canon.RingTheory.HopfAlgebra.Representation.Braided

open TensorProduct

universe u v

namespace HopfAlgebra

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The reverse R-matrix `(R₂₁)⁻¹ ∈ H ⊗ H` of `R ∈ H ⊗ H`, `R₂₁` the flip of `R`, as in the
source's Remark 8.3.2. It is the two-sided inverse of `R₂₁` when `R₂₁` is a unit;
otherwise (never for a quasitriangular `R`, whose `R` is a unit) the value is the junk `0` of
`Ring.inverse`.
See more: egno-tensor-categories, Remark 8.3.2, p. 198 (pdf p. 215).
Catalogue: qt-con-reverse-r-matrix. -/
noncomputable def reverseRMatrix (R : H ⊗[k] H) : H ⊗[k] H :=
  Ring.inverse (TensorProduct.comm k H H R)

/-- `(R₂₁)⁻¹` is a two-sided inverse of `R₂₁` when `R` is a unit.
See more: egno-tensor-categories, Remark 8.3.2, p. 198 (pdf p. 215).
Catalogue: qt-con-reverse-r-matrix. -/
theorem reverseRMatrix_mul_comm {R : H ⊗[k] H} (hR : IsUnit R) :
    reverseRMatrix R * TensorProduct.comm k H H R = 1 ∧
      TensorProduct.comm k H H R * reverseRMatrix R = 1 := by
  have hu : IsUnit (TensorProduct.comm k H H R) :=
    hR.map (Algebra.TensorProduct.comm k H H)
  exact ⟨Ring.inverse_mul_cancel _ hu, Ring.mul_inverse_cancel _ hu⟩

open Algebra.TensorProduct in
/-- If `(H, R)` is quasitriangular then so is `(H, (R₂₁)⁻¹)`.
See more: egno-tensor-categories, Remark 8.3.2, p. 198 (pdf p. 215).
Catalogue: qt-con-reverse-r-matrix. -/
theorem IsQuasitriangular.reverse {R : H ⊗[k] H} (hR : IsQuasitriangular R) :
    IsQuasitriangular (reverseRMatrix R) := by
  set τ := Algebra.TensorProduct.comm k H H
  have hτ : ∀ x, TensorProduct.comm k H H x = τ x := fun _ => rfl
  have hττ : ∀ x, τ (τ x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [τ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hu : IsUnit (τ R) := hR.isUnit.map τ
  set u := hu.unit
  have hrev : reverseRMatrix R = ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by
    rw [reverseRMatrix, hτ, ← hu.unit_spec, Ring.inverse_unit]
  have key : ∀ f g h : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H,
      f (τ R) = h (τ R) * g (τ R) →
        f ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) = g ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) *
          h ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by
    intro f g h hfgh
    have hmap : Units.map f.toMonoidHom u = Units.map h.toMonoidHom u * Units.map g.toMonoidHom u :=
      Units.ext (by simpa [u] using hfgh)
    have e := congrArg (fun w : ((H ⊗[k] H) ⊗[k] H)ˣ => ((w⁻¹ : _ˣ) : (H ⊗[k] H) ⊗[k] H)) hmap
    simpa [mul_inv_rev, Units.coe_map_inv] using e
  set F := map (Bialgebra.comulAlgHom k H) (AlgHom.id k H)
  set G := (Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H)
      (D := H)).symm.toAlgHom.comp (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H))
  set f12 : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H := includeLeft (S := k)
  set f13 : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H := map (includeLeft (S := k)) (AlgHom.id k H)
  set f23 : H ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H := map includeRight (AlgHom.id k H)
  set P := Algebra.TensorProduct.comm k H (H ⊗[k] H)
  set A := Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H) (D := H)
  set Q := (A.symm.toAlgHom).comp (Algebra.TensorProduct.comm k (H ⊗[k] H) H).toAlgHom
  have c1 : F.comp τ.toAlgHom = P.toAlgHom.comp (map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)) :=
    ext' fun a b => by simp [F, τ, P]
  have c2 : P.toAlgHom.comp (A.toAlgHom.comp f13) = f23.comp τ.toAlgHom :=
    ext' fun a b => by simp [P, A, f13, f23, τ]
  have c3 : P.toAlgHom.comp (A.toAlgHom.comp f12) = f13.comp τ.toAlgHom :=
    ext' fun a b => by simp [P, A, f12, f13, τ]
  have c4 : G.comp τ.toAlgHom = Q.comp F :=
    ext' fun a b => by simp [G, τ, Q, F, A]
  have c5 : Q.comp f13 = f12.comp τ.toAlgHom :=
    ext' fun a b => by simp [Q, f13, f12, τ, A]
  have c6 : Q.comp f23 = f13.comp τ.toAlgHom :=
    ext' fun a b => by simp [Q, f23, f13, τ, A]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrev]
    exact u⁻¹.isUnit
  · intro x
    have h1 := congrArg τ (hR.comul_op x)
    rw [hτ, map_mul, map_mul, hττ] at h1
    rw [hrev, hτ]
    have hu' : (u : H ⊗[k] H) = τ R := hu.unit_spec
    rw [← hu'] at h1
    calc τ (Coalgebra.comul x) * ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H)
        = ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) * ((u : H ⊗[k] H) * τ (Coalgebra.comul x)) *
            ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by rw [Units.inv_mul_cancel_left]
      _ = ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) * (Coalgebra.comul x * (u : H ⊗[k] H)) *
            ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by rw [h1]
      _ = ((u⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) * Coalgebra.comul x := by
          rw [mul_assoc, Units.mul_inv_cancel_right]
  ·
    have hR3 : map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) R = A (f13 R * f12 R) := by
      rw [← hR.comul_right]
      exact (A.apply_symm_apply _).symm
    have hF : F (τ R) = f23 (τ R) * f13 (τ R) := by
      have e1 := congrArg (fun φ => φ R) c1
      have e2 := congrArg (fun φ => φ R) c2
      have e3 := congrArg (fun φ => φ R) c3
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at e1 e2 e3
      rw [e1, hR3, map_mul, map_mul, e2, e3]
    rw [hrev]
    exact key F f13 f23 hF
  ·
    have hG : G (τ R) = f12 (τ R) * f13 (τ R) := by
      have e4 := congrArg (fun φ => φ R) c4
      have e5 := congrArg (fun φ => φ R) c5
      have e6 := congrArg (fun φ => φ R) c6
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at e4 e5 e6
      rw [e4, show F R = f13 R * f23 R from hR.comul_left, map_mul, e5, e6]
    rw [hrev]
    exact key G f13 f12 hG

/-- The operation `R ↦ (R₂₁)⁻¹` (`reverseRMatrix`) is an involution: `((R₂₁)⁻¹)₂₁⁻¹ = R` when `R`
is a unit (in particular for every quasitriangular `R`). The source does not state this:
Remark 8.3.2 only gives the operation. This is a check on the definition.
Catalogue: qt-con-reverse-r-matrix. -/
theorem reverseRMatrix_reverseRMatrix {R : H ⊗[k] H} (hR : IsUnit R) :
    reverseRMatrix (reverseRMatrix R) = R := by
  set τ := Algebra.TensorProduct.comm k H H
  have hτ : ∀ x, TensorProduct.comm k H H x = τ x := fun _ => rfl
  have hττ : ∀ x, τ (τ x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [τ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hu : IsUnit (τ R) := hR.map τ
  have e : τ ((hu.unit⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) =
      (((Units.map (τ : H ⊗[k] H →* H ⊗[k] H) hu.unit)⁻¹ : (H ⊗[k] H)ˣ) : H ⊗[k] H) := by
    rw [Units.coe_map_inv]
    rfl
  rw [reverseRMatrix, reverseRMatrix, hτ, hτ, ← hu.unit_spec, Ring.inverse_unit, e,
    Ring.inverse_unit, inv_inv, Units.coe_map, IsUnit.unit_spec]
  exact hττ R

section Field

open CategoryTheory MonoidalCategory

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {R : U ⊗[k] U}

/-- `Rep(H, (R₂₁)⁻¹)` is `Rep(H, R)` with the braiding inverted: the braiding `c'_{X,Y}` of the
reverse R-matrix is `c_{Y,X}⁻¹`, the reverse braiding `c̄_{X,Y}` of `Rep(H, R)` (Mathlib's
`CategoryTheory.reverseBraiding`), on finite-dimensional modules over a field.
See more: egno-tensor-categories, Remark 8.3.2, p. 198 (pdf p. 215).
See more: egno-tensor-categories, Definition 8.1.4, p. 195 (pdf p. 212).
Catalogue: qt-con-reverse-r-matrix. -/
theorem BraidedFDRep.braiding_reverse (hR : IsQuasitriangular R) (X Y : FDRep k U) :
    (BraidedCategory.braiding (C := BraidedFDRep hR.reverse) X Y).hom =
      (BraidedCategory.braiding (C := BraidedFDRep hR) Y X).inv := by
  have H (s t : U ⊗[k] U) : ((TensorProduct.comm k X Y).toLinearMap ∘ₗ FDRep.act X Y s) ∘ₗ
      (TensorProduct.comm k Y X).toLinearMap ∘ₗ FDRep.act Y X t =
        FDRep.act Y X (TensorProduct.comm k U U s * t) := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_mul, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s s' hs hs' => simp only [map_add, add_mul, LinearMap.comp_add, LinearMap.add_comp, hs,
        hs']
    | tmul a b =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, mul_zero, LinearMap.comp_zero]
      | add t t' ht ht' => simp only [map_add, mul_add, LinearMap.comp_add, ht, ht']
      | tmul c d =>
        refine TensorProduct.ext' fun x y => ?_
        simp [FDRep.act, Module.endTensorEndAlgHom_apply,
          TensorProduct.AlgebraTensorModule.map_tmul]
  have h1 : TensorProduct.comm k U U (reverseRMatrix R) * R = 1 := by
    have e := congrArg (TensorProduct.comm k U U) (reverseRMatrix_mul_comm hR.isUnit).1
    have hτ : ∀ x, TensorProduct.comm k U U x = Algebra.TensorProduct.comm k U U x :=
      fun _ => rfl
    have hττ : ∀ x : U ⊗[k] U,
        Algebra.TensorProduct.comm k U U (Algebra.TensorProduct.comm k U U x) = x := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hτ, hτ, hτ, map_mul, map_one, hττ] at e
    rw [hτ]
    exact e
  refine Iso.inv_ext' ?_
  apply FDRep.Hom.ext
  change ((TensorProduct.comm k X Y).toLinearMap ∘ₗ FDRep.act X Y (reverseRMatrix R)) ∘ₗ
      (TensorProduct.comm k Y X).toLinearMap ∘ₗ FDRep.act Y X R = LinearMap.id
  rw [H, h1, map_one]
  rfl

end Field

end HopfAlgebra
