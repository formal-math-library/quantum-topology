import Canon.TensorCat.SimpleClassTwist
import Canon.Anyon.Invariants.Sanity
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.TopologicalSpin.Sanity

/-!
# Tests of the twist of a class of simple objects

* The value does not depend on the representative: on the class of a simple object `X` it is
  the twist scalar of `X`; when `End X = k` the twist of `X` is this scalar times the identity,
  and the scalar is the only one with this property.
* In a braided fusion category over an algebraically closed field with a twist `θ`: the twist
  of a label is the trace of the braiding of its simple object with itself divided by the
  dimension, `θ_a = d_a⁻¹ Tr(c_{a,a})`; it is not zero; it is `1` on the unit label; for a ribbon
  structure it is the same on a label and on its dual; the diagonal entry of the T-matrix is
  its inverse; and `θ_x θ_y s_{xy} = ∑_z N_{xy}^z θ_z d_z`.
* Values: `1` for vector spaces; `1` and `i` for the semion category; `1` and `-1` for super
  vector spaces.  The semion shows that the twist of a label is neither the constant `1`, nor
  its own inverse, nor a sign.
* The spin `h_a` in `ℚ/ℤ` of `TensorCat.topologicalSpin` is the class of `q` exactly when the
  twist of the label is `e^{2πi q}`.
* In the semion theory the twist of the non-trivial label is the topological spin computed
  from the F- and R-symbols by `Anyon.topologicalSpin`.
-/

namespace TensorCat

namespace SimpleClassTwistSanity

universe w v u

open CategoryTheory MonoidalCategory

/-! ### The value on the class of a simple object -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The twist of the class of a simple object `X` is the twist scalar of `X` itself: the
choice of a representative does not matter. -/
theorem twist_mk (hθ : IsRibbon θ) (X : C) [Simple X] :
    SimpleClass.twist k θ (SimpleClass.mk X) = twistScalar k θ X := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [SimpleClass.twist, if_pos hθ]
  exact twistScalar_eq_of_iso k θ e

/-- The source's scalar back: on a simple object `X` with `End X = k` the twist `θ_X` is the
twist of the class of `X` times the identity. -/
theorem twist_mk_smul_id (hθ : IsRibbon θ) (X : C) [Simple X] (hX : Function.Bijective (algebraMap k (End X))) :
    SimpleClass.twist k θ (SimpleClass.mk X) • 𝟙 X = θ.hom.app X := by
  rw [twist_mk k θ hθ]
  exact twistScalar_smul_id k θ hX

/-- The scalar is determined by the twist: if `θ_X = c • 𝟙 X` for a simple object `X`, then the
twist of the class of `X` is `c`. -/
theorem twist_mk_eq_of_smul_id_eq (hθ : IsRibbon θ) (X : C) [Simple X] {c : k} (h : c • 𝟙 X = θ.hom.app X) :
    SimpleClass.twist k θ (SimpleClass.mk X) = c := by
  rw [twist_mk k θ hθ, twistScalar, ← h]
  exact endScalar_smul_id k (id_nonzero X) c

/-- A ribbon structure that is the identity has the value `1` on every label. -/
theorem twist_refl (hθ : IsRibbon (Iso.refl (𝟭 C))) (a : SimpleClass C) :
    SimpleClass.twist k (Iso.refl (𝟭 C)) a = 1 := by
  rw [SimpleClass.twist, if_pos hθ]
  exact endScalar_id k (id_nonzero a.out)

/-- An automorphism of the identity functor that is not a ribbon structure has the value `0`. -/
theorem twist_of_not_isRibbon (h : ¬ IsRibbon θ) (a : SimpleClass C) :
    SimpleClass.twist k θ a = 0 :=
  if_neg h

end General

/-! ### Braided fusion categories over an algebraically closed field -/

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- In a fusion category over an algebraically closed field the twist acts on the chosen simple
object of every label by the twist of the label. -/
theorem twist_smul_id (hθ : IsRibbon θ) (a : SimpleClass C) :
    SimpleClass.twist k θ a • 𝟙 a.out = θ.hom.app a.out := by
  rw [SimpleClass.twist, if_pos hθ]
  exact twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)

/-- The twist of a label is not zero. -/
theorem twist_ne_zero (hθ : IsRibbon θ) (a : SimpleClass C) :
    SimpleClass.twist k θ a ≠ 0 := by
  rw [SimpleClass.twist, if_pos hθ]
  exact twistScalar_out_ne_zero k θ a

/-- The closed diagram of the braiding of a label with itself: for a twist `θ`, the trace of
`c_{a,a}` is `θ_a d_a`. -/
theorem endScalar_ribbonTrace_braiding_self (h : IsRibbon θ) (a : SimpleClass C) :
    endScalar k (ribbonTrace θ (β_ a.out a.out).hom) =
      SimpleClass.twist k θ a * ribbonScalarDim k θ a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  rw [ReshetikhinTuraev.ribbonTrace_braiding_self θ h.1, ← twist_smul_id k θ h a, ribbonTrace_smul,
    endScalar_smul hu]
  rfl

/-- The source's formula `θ_a = d_a⁻¹ Tr(R_aa)`: for a twist `θ`, the twist of a label is the
trace of the braiding of its simple object with itself, divided by the dimension. -/
theorem twist_eq_inv_ribbonScalarDim_mul (h : IsRibbon θ) (a : SimpleClass C) :
    SimpleClass.twist k θ a =
      (ribbonScalarDim k θ a.out)⁻¹ * endScalar k (ribbonTrace θ (β_ a.out a.out).hom) := by
  rw [endScalar_ribbonTrace_braiding_self k θ h, mul_comm (SimpleClass.twist k θ a),
    inv_mul_cancel_left₀ (ribbonScalarDim_ne_zero k θ a.out)]

omit [IsAlgClosed k] in
/-- The vacuum has twist `1`. -/
theorem twist_unit (h : IsRibbon θ) : SimpleClass.twist k θ (SimpleClass.unit k C) = 1 := by
  rw [SimpleClass.twist, if_pos h]
  exact h.1.twistScalar_unit_out k

/-- For a ribbon structure a label and its dual (the antiparticle) have the same twist. -/
theorem twist_dual (h : IsRibbon θ) (a : SimpleClass C) :
    SimpleClass.twist k θ (SimpleClass.dual k a) = SimpleClass.twist k θ a := by
  simp only [SimpleClass.twist, if_pos h]
  exact h.twistScalar_dual_out k a

omit [IsAlgClosed k] [IsFusion k C] in
/-- The diagonal entry of the T-matrix at a label is the inverse of its twist. -/
theorem tMatrix_apply_self [DecidableEq (SimpleClass C)] (hθ : IsRibbon θ)
    (a : SimpleClass C) :
    tMatrix k θ a a = (SimpleClass.twist k θ a)⁻¹ := by
  rw [tMatrix, Matrix.diagonal_apply_eq, SimpleClass.twist, if_pos hθ]

/-- For a twist `θ`: `θ_x θ_y s_{xy} = ∑_z N_{xy}^z θ_z d_z`, the sum over the labels. -/
theorem twist_mul_twist_mul_sMatrix [Fintype (SimpleClass C)] (h : IsRibbon θ)
    (x y : SimpleClass C) :
    SimpleClass.twist k θ x * SimpleClass.twist k θ y * sMatrix k θ x y =
      ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
        (SimpleClass.twist k θ z * ribbonScalarDim k θ z.out) := by
  simp only [SimpleClass.twist, if_pos h]
  exact h.1.twistScalar_mul_twistScalar_mul_sMatrix k x y

end Fusion

/-! ### Values -/

section Values

/-- Vector spaces with the trivial twist: the only label has twist `1`. -/
theorem twist_vec (k : Type u) [Field k] (a : SimpleClass (FGModuleCat.{u} k)) :
    SimpleClass.twist k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a = 1 :=
  twist_refl k (fgModuleCat_isPremodular_refl k).2 a

/-- The semion category: the vacuum has twist `1` and the semion has twist `i`. -/
theorem twist_semionClass (g : Multiplicative (ZMod 2)) :
    SimpleClass.twist ℂ (VecG.twist VecG.semion) (VecG.semionClass g) =
      if g = VecG.genTwo then Complex.I else 1 := by
  rw [SimpleClass.twist, if_pos (VecG.isRibbon_twist _)]
  exact VecG.twistScalar_semionClass g

/-- The twist of the semion is `i`. -/
theorem twist_semionClass_genTwo :
    SimpleClass.twist ℂ (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo) = Complex.I := by
  rw [twist_semionClass, if_pos rfl]

/-- The twist of the semion is not `1`, and it is not its own inverse: its square is `-1`. -/
theorem twist_semionClass_genTwo_sq :
    SimpleClass.twist ℂ (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo) ^ 2 = -1 := by
  rw [twist_semionClass_genTwo, Complex.I_sq]

/-- Super vector spaces: the fermion has twist `-1`. -/
theorem twist_fermion_genTwo :
    SimpleClass.twist ℂ (VecG.twist VecG.fermion)
      (VecG.simpleClassEquiv ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle VecG.fermion)
        VecG.genTwo) = -1 := by
  rw [SimpleClass.twist, if_pos (VecG.isRibbon_twist _), twistScalar, VecG.endScalar_twist_out, VecG.fermion_braid,
    if_pos ⟨rfl, rfl⟩]
  simp

end Values

/-! ### The spin in `ℚ/ℤ` -/

section Spin

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The spin `h_a` of a label whose twist is a root of unity is the class of the rational
number `q` exactly when the twist is `e^{2πi q}`. -/
theorem topologicalSpin_out_eq_mk_iff (a : SimpleClass C)
    (hex : ∃ r : ℚ, SimpleClass.twist ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * r))
    (hθ : IsRibbon θ) (q : ℚ) :
    topologicalSpin θ a.out = QuotientAddGroup.mk q ↔
      SimpleClass.twist ℂ θ a = Complex.exp (2 * Real.pi * Complex.I * q) := by
  simp only [SimpleClass.twist, if_pos hθ] at hex ⊢
  exact TopologicalSpinSanity.topologicalSpin_eq_mk_iff θ hex q

end Spin

/-! ### The F- and R-symbol form -/

section Symbols

/-- In the semion theory the twist of the non-trivial label of the semion category is the
topological spin computed from the F-symbols and the R-symbols with exchange `i`. -/
theorem twist_semionClass_genTwo_eq_topologicalSpin :
    SimpleClass.twist ℂ (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo) =
      Anyon.topologicalSpin (fun a b c : ℤˣ => a * b = c) Anyon.semionF 1 (fun a => a⁻¹)
        (Anyon.semionR Complex.I) (-1) := by
  rw [twist_semionClass_genTwo, (Anyon.topologicalSpin_semion Complex.I).1 (Or.inl rfl)]

end Symbols

end SimpleClassTwistSanity

end TensorCat
