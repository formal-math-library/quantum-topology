import Canon.Lemmas.Links3.Comodule.Cocentral
import Canon.Lemmas.Links3.Comodule.IntervalCoalgebra
import Canon.Published3.Comodule.Cocentral
import Canon.QuantumGroup.OqSL.CenterGrading

/-!
# Tests for cocentral maps

The identity of a coalgebra is cocentral if and only if the coalgebra is cocommutative; this fails
for the incidence coalgebra of two comparable points. The map of this coalgebra to the coalgebra of
the two points is not cocentral either: it is not enough that the image is cocommutative. The counit
is cocentral, and so is a cocentral map followed by any other map. The restriction of functions from
the quantum group `SL_n` to the centre of `SL_n` is cocentral.
-/

namespace Published3

open TensorProduct Coalgebra

namespace CocentralTest

variable {R C D E : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid E] [Module R E] [Coalgebra R E]

/-- The identity is cocentral if and only if the coalgebra is cocommutative. -/
theorem isCocentral_id_iff : IsCocentral (CoalgHom.id R C) ↔ IsCocomm R C := by
  have h : (CoalgHom.id R C).toLinearMap.rTensor C = LinearMap.id := LinearMap.rTensor_id C C
  rw [IsCocentral, h, LinearMap.id_comp, LinearMap.id_comp]
  exact ⟨fun h => ⟨h.symm⟩, fun h => h.comm_comp_comul.symm⟩

/-- The identity of the incidence coalgebra of two comparable points is not cocentral. -/
theorem not_isCocentral_id : ¬ IsCocentral (CoalgHom.id ℚ (IntervalCoalgebra ℚ)) := by
  rw [isCocentral_id_iff]
  rintro ⟨h⟩
  have h1 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (IntervalCoalgebra.lift ![1, 0, 0]) (IntervalCoalgebra.lift ![0, 1, 0]))
    (LinearMap.congr_fun h (IntervalCoalgebra.interval 1))
  simp [IntervalCoalgebra.comul_interval] at h1

/-- The map of the incidence coalgebra to the functions on its two points is not cocentral, although
its target is cocommutative. -/
theorem not_isCocentral_ends : ¬ IsCocentral (IntervalCoalgebra.ends (R := ℚ)) := by
  intro h
  have h1 := congrArg (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
    (Finsupp.lapply (1 : ℤˣ) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)
    (IntervalCoalgebra.lift ![0, 1, 0]))
    (LinearMap.congr_fun h (IntervalCoalgebra.interval 1))
  simp [IntervalCoalgebra.comul_interval, IntervalCoalgebra.ends_interval] at h1

/-- The counit is cocentral. -/
theorem isCocentral_counit : IsCocentral (counitCoalgHom R C) :=
  Published3.isCocentral_counit

/-- A cocentral map followed by any other map is cocentral. -/
theorem isCocentral_comp {π : C →ₗc[R] D} (h : IsCocentral π) (ρ : D →ₗc[R] E) :
    IsCocentral (ρ.comp π) :=
  h.comp ρ

/-- The restriction of functions from the quantum group `SL_n` to the centre. -/
theorem isCocentral_centerMap {k : Type*} [Field k] (q : kˣ) (n : ℕ) :
    IsCocentral (QuantumGroup.OqSL.centerMap q n).toCoalgHom :=
  QuantumGroup.OqSL.centerMap_cocentral q n

end CocentralTest

end Published3
