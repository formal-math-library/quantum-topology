/-
The local rings of the places of a function field as subspaces.
-/
import Canon.Lemmas.AlgebraicSet.PlaceOrder
import Canon.Published3.FunctionField.Adeles
import Canon.Published3.FunctionField.AlmostStableCriteria
import Canon.Published3.FunctionField.FiniteQuotient
import Canon.Published3.FunctionField.TranscendenceDegree

/-!
# Local rings of the places of a function field

In a function field of one variable over `k` the local ring of a place has finite dimension over `k`
modulo the multiples of a non-zero element, so it is almost stable in the field.

## Main results

* `Published3.FunctionField.finiteDimensional_localRing_quotient`: the finite dimension.
* `Published3.FunctionField.isAlmostStable_localRing`: the local ring is almost stable.
-/

namespace Published3.FunctionField

open AlgebraicSet
open scoped IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- An element that is algebraic over the constants has no pole. -/
theorem mem_ring_of_isAlgebraic (x : Place k K) {f : K} (hf : IsAlgebraic k f) : f ∈ x.ring := by
  obtain ⟨p, hp, hpf⟩ := hf.isIntegral
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨p.map ((algebraMap k K).codRestrict
    x.ring.toSubring x.algebraMap_mem), hp.map _, by rwa [Polynomial.eval₂_map]⟩ :
      IsIntegral x.ring f)
  exact y.2

/-- The local ring modulo the multiples of a non-zero element has finite dimension. -/
theorem finiteDimensional_localRing_quotient [IsFunctionField k K] (x : Place k K) {h : K}
    (h0 : h ≠ 0) (hx : h ∈ x.ring) :
    FiniteDimensional k
      (localRing x ⧸ ((localRing x).map (LinearMap.mulLeft k h)).submoduleOf (localRing x)) := by
  by_cases hu : h⁻¹ ∈ x.ring
  · have h1 : ((localRing x).map (LinearMap.mulLeft k h)).submoduleOf (localRing x) = ⊤ :=
      eq_top_iff.2 fun a _ =>
        ⟨h⁻¹ * a, x.ring.mul_mem _ _ hu a.2, mul_inv_cancel_left₀ h0 (a : K)⟩
    have := Submodule.Quotient.subsingleton_iff.2 h1
    infer_instance
  · have := IsFunctionField.finiteDimensional_adjoin (k := k) (t := h)
      fun h1 => hu (mem_ring_of_isAlgebraic x h1.inv)
    exact finiteDimensional_quotient_mul h0 fun a ha => x.ring.mul_mem _ _ hx ha

/-- The local ring of a place of a function field is almost stable in the field. -/
theorem isAlmostStable_localRing [IsFunctionField k K] (x : Place k K) :
    IsAlmostStable K (localRing x) := by
  refine isAlmostStable_iff.2 fun f => ?_
  by_cases hf : f ∈ x.ring
  · exact ⟨⊥, inferInstance, fun a ha => Submodule.mem_sup_left (x.ring.mul_mem _ _ hf ha)⟩
  have hf0 : f ≠ 0 := fun h => hf (h ▸ x.ring.zero_mem)
  have := finiteDimensional_localRing_quotient x (inv_ne_zero hf0)
    ((x.ring.mem_or_inv_mem f).resolve_left hf)
  set N := ((localRing x).map (LinearMap.mulLeft k f⁻¹)).submoduleOf (localRing x)
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  refine ⟨(LinearMap.mulLeft k f ∘ₗ (localRing x).subtype ∘ₗ s).range, inferInstance,
    fun a ha => ?_⟩
  obtain ⟨b, hb, h⟩ : (⟨a, ha⟩ : localRing x) - s (N.mkQ ⟨a, ha⟩) ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hs _).symm
  refine Submodule.mem_sup.2 ⟨b, hb, _, ⟨N.mkQ ⟨a, ha⟩, rfl⟩, ?_⟩
  have h1 : f⁻¹ * b = a - s (N.mkQ ⟨a, ha⟩) := h
  rw [inv_mul_eq_iff_eq_mul₀ hf0, mul_sub] at h1
  exact eq_sub_iff_add_eq.1 h1

end Published3.FunctionField
