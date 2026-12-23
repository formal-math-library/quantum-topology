/-
Tests for the exchange map of two comodules.
-/
import Canon.Comodule.Category
import Canon.Lemmas.RingTheory.ComoduleBraidedCategory
import Canon.RingTheory.Coalgebra.Comodule.Braiding
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for `LeftComodule.braiding`

On lines graded by group-likes `g`, `h` it is `x ⊗ y ↦ r h g • y ⊗ x`; at the regular comodule
the counits give the form back with the arguments exchanged. For a coquasitriangular form it is
colinear and is the braiding of the monoidal category of comodules.
-/

noncomputable section

open TensorProduct Coalgebra

namespace ComoduleBraidingSanity

section

variable {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- On vectors with coactions `g ⊗ x` and `h ⊗ y`. -/
theorem braiding_of_graded (r : H →ₗ[k] H →ₗ[k] k) (ρV : LeftComodule k H V)
    (ρW : LeftComodule k H W) {g h : H} {x : V} {y : W} (hx : ρV.coact x = g ⊗ₜ x)
    (hy : ρW.coact y = h ⊗ₜ y) :
    LeftComodule.braiding r ρV ρW (x ⊗ₜ y) = r h g • (y ⊗ₜ x) := by
  simp [LeftComodule.braiding, hx, hy]

/-- At the coalgebra itself the counits recover the form. -/
theorem counit_braiding_self (r : H →ₗ[k] H →ₗ[k] k) (a b : H) :
    LinearMap.mul' k k (map counit counit
      (LeftComodule.braiding r (LeftComodule.self k H) (LeftComodule.self k H) (b ⊗ₜ a))) =
      r a b := by
  have key : ∀ s t : H ⊗[k] H, LinearMap.mul' k k (map counit counit
      (TensorProduct.lid k (H ⊗[k] H) (map (lift r) LinearMap.id
        (tensorTensorTensorComm k H H H H (s ⊗ₜ t))))) =
      r (TensorProduct.rid k H ((counit (R := k)).lTensor H s))
        (TensorProduct.rid k H ((counit (R := k)).lTensor H t)) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [add_tmul, map_add, LinearMap.add_apply, hu, hv]
    | tmul p q =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
      | tmul p' q' => simp; ring
  simpa [LeftComodule.braiding, LeftComodule.self] using key (comul (R := k) a) (comul (R := k) b)

end

/-- The comodule `ℚ` graded by the element `-1` of `{±1}`. -/
def oddLine : LeftComodule ℚ (MonoidAlgebra ℚ ℤˣ) ℚ where
  coact := TensorProduct.mk ℚ _ ℚ (MonoidAlgebra.single (-1 : ℤˣ) 1)
  coassoc := by ext; simp
  counit_coact := by ext; simp

/-- The sign form, `-1` at two odd elements, makes odd lines anticommute. -/
theorem braiding_oddLine (r : MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] MonoidAlgebra ℚ ℤˣ →ₗ[ℚ] ℚ)
    (hr : r (MonoidAlgebra.single (-1) 1) (MonoidAlgebra.single (-1) 1) = -1) :
    LeftComodule.braiding r oddLine oddLine ((1 : ℚ) ⊗ₜ (1 : ℚ)) = -((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  rw [braiding_of_graded r oddLine oddLine (g := MonoidAlgebra.single (-1) 1)
    (h := MonoidAlgebra.single (-1) 1) rfl rfl, hr, neg_one_smul]

/-- With the form `counit ⊗ counit` the exchange is the flip. -/
theorem braiding_counit {k H : Type*} [CommRing k] [AddCommGroup H] [Module k H] [Coalgebra k H]
    {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρV : LeftComodule k H V) (ρW : LeftComodule k H W) :
    LeftComodule.braiding ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := H)) counit) ρV ρW =
      (TensorProduct.comm k V W).toLinearMap := by
  refine TensorProduct.ext' fun x y => ?_
  have key : ∀ (s : H ⊗[k] V) (t : H ⊗[k] W), TensorProduct.lid k (W ⊗[k] V)
      (map (lift ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := H)) counit)) LinearMap.id
        (tensorTensorTensorComm k H W H V (t ⊗ₜ s))) =
      TensorProduct.lid k W ((counit (R := k)).rTensor W t) ⊗ₜ[k]
        TensorProduct.lid k V ((counit (R := k)).rTensor V s) := by
    intro s t
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
    | tmul p q =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | tmul p' q' => simp [smul_tmul', tmul_smul, smul_smul, mul_comm]
  have hV := LinearMap.congr_fun ρV.counit_coact x
  have hW := LinearMap.congr_fun ρW.counit_coact y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at hV hW
  simpa [LeftComodule.braiding, hV, hW] using key (ρV.coact x) (ρW.coact y)

/-- Over a commutative bialgebra over a field it is thus the braiding `Comod.braiding` of right
comodules, read on the flipped coactions. -/
theorem braiding_counit_eq_comodBraiding {k A : Type*} [Field k] [CommRing A] [Bialgebra k A]
    (M N : Comod k A) (ρM : LeftComodule k A M) (ρN : LeftComodule k A N) :
    LeftComodule.braiding ((LinearMap.mul k k).compl₁₂ (counit (R := k) (A := A)) counit) ρM ρN =
      Comod.Hom.toLinearMap (Comod.braiding M N).hom :=
  braiding_counit ρM ρN

/-- For a coquasitriangular form on a bialgebra the maps are the braiding of the monoidal
category of left comodules: colinear, invertible, natural and subject to both hexagons. -/
theorem exists_braidedCategory_braiding {k H : Type} [CommRing k] [Ring H] [Bialgebra k H]
    (r : H →ₗ[k] H →ₗ[k] k) (hr : HopfAlgebra.IsCoquasitriangular r) :
    ∃ c : CategoryTheory.BraidedCategory (ComodCat.{0} k H), ∀ X Y : ComodCat.{0} k H,
      (c.braiding X Y).hom.1 = LeftComodule.braiding r X.comodule Y.comodule :=
  ComodCat.exists_braidedCategory r hr

/-- In particular it is then colinear for the tensor coactions in the two orders. -/
theorem braiding_mem_hom {k H : Type} [CommRing k] [Ring H] [Bialgebra k H]
    (r : H →ₗ[k] H →ₗ[k] k) (hr : HopfAlgebra.IsCoquasitriangular r) (X Y : ComodCat.{0} k H) :
    LeftComodule.braiding r X.comodule Y.comodule ∈
      (X.comodule.tensor Y.comodule).hom (Y.comodule.tensor X.comodule) := by
  obtain ⟨c, hc⟩ := ComodCat.exists_braidedCategory r hr
  exact hc X Y ▸ (c.braiding X Y).hom.2

end ComoduleBraidingSanity

end
