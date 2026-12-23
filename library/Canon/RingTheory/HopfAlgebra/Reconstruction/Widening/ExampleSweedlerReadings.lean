import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

namespace SweedlerReadings

open Coalgebra TensorProduct

universe u

/-- `Δ(1 + g)` in `k[ℤ/2]` is not a pure tensor. -/
theorem comul_one_add_gen_ne_tmul {k : Type u} [Field k] :
    ¬ ∃ l r : MonoidAlgebra k (Multiplicative (ZMod 2)),
      Coalgebra.comul (R := k)
        (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : k) :
          MonoidAlgebra k (Multiplicative (ZMod 2))) = l ⊗ₜ r := by
  rintro ⟨l, r, hlr⟩
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  let e : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
      MonoidAlgebra k (Multiplicative (ZMod 2)) ⊗[k] MonoidAlgebra k (Multiplicative (ZMod 2))
        →ₗ[k] k := fun x y =>
    TensorProduct.lid k k ∘ₗ TensorProduct.map
      (Finsupp.lapply x ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
      (Finsupp.lapply y ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
  have he : ∀ x y (p q : MonoidAlgebra k (Multiplicative (ZMod 2))),
      e x y (p ⊗ₜ q) = p.coeff x * q.coeff y := by
    intro x y p q
    simp [e]
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let D : MonoidAlgebra k (Multiplicative (ZMod 2)) ⊗[k]
      MonoidAlgebra k (Multiplicative (ZMod 2)) → k := fun t =>
    e 1 1 t * e g g t - e 1 g t * e g 1 t
  have hcomul : Coalgebra.comul (R := k)
      (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : k) :
        MonoidAlgebra k (Multiplicative (ZMod 2))) =
      MonoidAlgebra.single 1 1 ⊗ₜ MonoidAlgebra.single 1 1 +
        MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1 ⊗ₜ
          MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1 := by
    simp [MonoidAlgebra.one_def]
  have h1 : D (Coalgebra.comul (R := k)
      (1 + MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) (1 : k) :
        MonoidAlgebra k (Multiplicative (ZMod 2)))) = 1 := by
    rw [hcomul]
    simp only [D, map_add, he]
    simp [g, hg, hg.symm]
  have h0 : D (l ⊗ₜ r) = 0 := by
    simp only [D, he]
    ring
  rw [← hlr, h1] at h0
  exact one_ne_zero h0

/-- A finite family not tied to `Δ` (here the empty one, for `1 : ℚ`) fails the counit law. -/
theorem untied_family_counit_ne :
    ∃ (s : Finset (Fin 1)) (l r : Fin 1 → ℚ),
      ∑ i ∈ s, Coalgebra.counit (R := ℚ) (l i) • r i ≠ (1 : ℚ) :=
  ⟨∅, fun _ => 0, fun _ => 0, by simp⟩

end SweedlerReadings
