/-
Tests for the monodromy element of a quasitriangular Hopf algebra.
-/
import Canon.Hopf.Quasitriangular.Sanity
import Canon.Hopf.ThreeModular
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.TensorForm
import Canon.Published.QuantumGroup.MonodromyElement

/-!
# Tests for `Published.QuantumGroup.monodromyElement`

General properties: the monodromy element acts on a tensor product of two representations as the
square of the braiding, it is invertible, it commutes with all coproducts, it measures how far the
Drinfeld element and a ribbon element are from being group-like, and it is `1` exactly for the
triangular structures.

Examples: the double of the algebra of a finite group, where the order of the two factors matters
as soon as the group is not commutative, and a bicharacter of the group of order two.
-/

namespace Published.QuantumGroup.MonodromyElementSanity

open Hopf TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- On a pure tensor `a ⊗ b` the element is `b a ⊗ a b`. -/
theorem monodromyElement_tmul (a b : A) :
    monodromyElement k (a ⊗ₜ[k] b) = (b * a) ⊗ₜ[k] (a * b) := by
  rw [monodromyElement, TensorProduct.comm_tmul, Algebra.TensorProduct.tmul_mul_tmul]

/-- The square of the braiding `V ⊗ W → W ⊗ V → V ⊗ W` of two representations is the action of
the monodromy element. -/
theorem braidMap_comp_braidMap_eq {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (R : A ⊗[k] A) (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W) :
    braidMap R σ ρ ∘ₗ braidMap R ρ σ = extTensorRep ρ σ (monodromyElement k R) :=
  braidMap_comp_braidMap R R ρ σ

/-- The monodromy element of a universal R-matrix is invertible. -/
theorem isUnit_monodromyElement {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsUnit (monodromyElement k R) :=
  hR.isUnit_comm_mul

/-- The monodromy element of a universal R-matrix commutes with the coproduct of every element. -/
theorem commute_monodromyElement_comul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (x : A) :
    Commute (monodromyElement k R) (Coalgebra.comul (R := k) x) :=
  hR.comm_mul_mul_comul x

/-- A universal R-matrix is triangular exactly when its monodromy element is `1`. -/
theorem isTriangular_iff_monodromyElement_eq_one {R : A ⊗[k] A} :
    IsTriangular k R ↔ IsUniversalRMatrix k R ∧ monodromyElement k R = 1 :=
  ⟨fun h => ⟨h.toIsUniversalRMatrix, h.flip_mul⟩, fun h => ⟨h.1, h.2⟩⟩

/-- `Δ(u) Q = u ⊗ u` for the Drinfeld element `u` and the monodromy element `Q` of a universal
R-matrix. -/
theorem comul_drinfeldElement_mul_monodromyElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    Coalgebra.comul (R := k) (drinfeldElement k R) * monodromyElement k R =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R :=
  hR.comul_drinfeldElement_mul

/-- `Δ(v) = (v ⊗ v) Q⁻¹` for a ribbon element `v` and the monodromy element `Q`. -/
theorem comul_ribbonElement_eq {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    Coalgebra.comul (R := k) v = v ⊗ₜ[k] v * Ring.inverse (monodromyElement k R) :=
  hv.comul_eq

/-- A quasitriangular Hopf algebra is factorizable exactly when contracting the second factor of
its monodromy element is a bijection from the dual space. -/
theorem isFactorizable_iff_monodromyElement {R : A ⊗[k] A} :
    IsFactorizable k R ↔ IsUniversalRMatrix k R ∧ Function.Bijective fun f : Module.Dual k A =>
      TensorProduct.rid k A (f.lTensor A (monodromyElement k R)) :=
  ⟨fun h => ⟨h.toIsUniversalRMatrix, h.bijective⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The flip of the monodromy element `R₂₁ R` is the product `R R₂₁` in the other order. -/
theorem comm_monodromyElement {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] (R : A ⊗[k] A) :
    TensorProduct.comm k A A (monodromyElement k R) = Hopf.monodromy k R := by
  have h : ∀ x : A ⊗[k] A, TensorProduct.comm k A A x = Algebra.TensorProduct.comm k A A x :=
    fun _ => rfl
  have h' : TensorProduct.comm k A A (TensorProduct.comm k A A R) = R :=
    (TensorProduct.comm k A A).symm_apply_apply R
  rw [monodromyElement, Hopf.monodromy, h (_ * _), map_mul, ← h, ← h, h']

section Group

variable (k : Type*) [Field k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

open DrinfeldDouble

/-- In the double of the algebra of a finite group the monodromy element is
`∑ (δ_g ⊗ h) ⊗ (δ_{g h g⁻¹} ⊗ g)`, the sum over all `g` and `h` in the group. -/
theorem monodromyElement_groupDouble :
    monodromyElement k (rMatrix k (MonoidAlgebra k G)) =
      ∑ g : G, ∑ h : G,
        (inl k (MonoidAlgebra k G) (groupForm k G g) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single h 1)) ⊗ₜ[k]
        (inl k (MonoidAlgebra k G) (groupForm k G (g * h * g⁻¹)) *
          inr k (MonoidAlgebra k G) (MonoidAlgebra.single g 1)) :=
  comm_rMatrix_mul_rMatrix_group k G

/-- In the double of the algebra of a finite group with two elements that do not commute, the
monodromy element `R₂₁ R` is not `R R₂₁`. -/
theorem monodromyElement_groupDouble_ne {s t : G} (hst : s * t ≠ t * s) :
    monodromyElement k (rMatrix k (MonoidAlgebra k G)) ≠
      rMatrix k (MonoidAlgebra k G) *
        TensorProduct.comm k _ _ (rMatrix k (MonoidAlgebra k G)) :=
  comm_rMatrix_mul_rMatrix_ne_group k G hst

end Group

/-- The quantum double of the group of order two has a universal R-matrix whose monodromy element
acts by `-1` on the tensor product of the one-dimensional representations where `a` acts by `-1`
and `b` by `1`, respectively `a` by `1` and `b` by `-1`. In particular it is not `1`. -/
theorem tensorChar_monodromyElement_toricRMatrix :
    IsUniversalRMatrix ℚ toricRMatrix ∧
      tensorChar (signChar ℚ (MonoidHom.fst ℤˣ ℤˣ)) (signChar ℚ (MonoidHom.snd ℤˣ ℤˣ))
        (monodromyElement ℚ toricRMatrix) = -1 := by
  refine ⟨isUniversalRMatrix_toricRMatrix, ?_⟩
  simp only [monodromyElement, toricRMatrix, map_mul, map_smul, map_add, map_sub,
    TensorProduct.comm_tmul, tensorChar_tmul, signChar_of, map_one, MonoidHom.coe_fst,
    MonoidHom.coe_snd]
  norm_num

end Published.QuantumGroup.MonodromyElementSanity
