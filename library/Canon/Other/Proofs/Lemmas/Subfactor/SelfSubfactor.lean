import Canon.Other.Proofs.Subfactor.Basic

/-!
# A II₁ factor as a subfactor of itself

## Main definitions

* `Canon.Subfactor.self M`
-/

universe u

namespace Canon.Subfactor

variable (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]

open FiniteVonNeumannAlgebra

/-- `M` as a subfactor of itself. -/
noncomputable def self : Subfactor M where
  toStarSubalgebra := ⊤
  isVonNeumannSubalgebra := fun x hx hc => by
    obtain ⟨a, ha, hlim⟩ := FiniteVonNeumannAlgebra.complete_unitBall x (fun n => (hx n).2) hc
    exact ⟨a, StarSubalgebra.mem_top, ha, hlim⟩
  center_eq' := by
    refine Set.Subset.antisymm (fun z hz => ?_) ?_
    · have hz' : (z : M) ∈ Set.center M := Semigroup.mem_center_iff.2 fun y =>
        congrArg Subtype.val ((Semigroup.mem_center_iff.1 hz) ⟨y, StarSubalgebra.mem_top⟩)
      rw [IIOneFactor.center_eq] at hz'
      obtain ⟨c, hc⟩ := hz'
      exact ⟨c, Subtype.ext hc⟩
    · rintro _ ⟨c, rfl⟩
      exact Semigroup.mem_center_iff.2 fun y => (Algebra.commutes c y).symm
  not_finiteDimensional' := fun h =>
    IIOneFactor.not_finiteDimensional (M := M) (by
      have := h
      exact Module.Finite.of_surjective
        (⊤ : StarSubalgebra ℂ M).toSubalgebra.val.toLinearMap
        fun x => ⟨⟨x, StarSubalgebra.mem_top⟩, rfl⟩)

variable {M}

theorem mem_self (x : M) : x ∈ Subfactor.self M :=
  StarSubalgebra.mem_top

end Canon.Subfactor
