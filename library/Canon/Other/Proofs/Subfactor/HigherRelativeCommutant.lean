import Canon.Other.Proofs.Subfactor.Tower

/-!
# Higher relative commutants

The commutant of one algebra of a Jones tower inside a later one.

## Main definitions

* `Canon.Subfactor.JonesTower.higherRelativeCommutant T h`
-/

universe u

namespace Canon.Subfactor.JonesTower

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

/-- The higher relative commutant `P_m′ ∩ P_n` of a Jones tower, for `m ≤ n`, inside `P_n`. With
Jones's numbering, `N′ ∩ M_k` is the case `(0, k + 1)` and `M′ ∩ M_k` the case `(1, k + 1)`.

-/
noncomputable def higherRelativeCommutant (T : N.JonesTower) {m n : ℕ} (h : m ≤ n) :
    StarSubalgebra ℂ (T.obj n) :=
  StarSubalgebra.centralizer ℂ (Set.range (T.inclLE h))

theorem mem_higherRelativeCommutant_iff (T : N.JonesTower) {m n : ℕ} (h : m ≤ n) (x : T.obj n) :
    x ∈ T.higherRelativeCommutant h ↔ ∀ a : T.obj m, T.inclLE h a * x = x * T.inclLE h a := by
  rw [higherRelativeCommutant, StarSubalgebra.mem_centralizer_iff]
  refine ⟨fun hx a => (hx _ ⟨a, rfl⟩).1, ?_⟩
  rintro hx _ ⟨a, rfl⟩
  exact ⟨hx a, by rw [← map_star]; exact hx (star a)⟩

end Canon.Subfactor.JonesTower
