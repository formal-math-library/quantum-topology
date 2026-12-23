import Canon.RingTheory.HopfAlgebra.YetterDrinfeld
import Mathlib.Algebra.Field.Rat

open Finsupp

namespace RT.Witnesses.RingTheory.HopfAlgebra.YetterDrinfeld

/-- The order cocycle (3.17) on the transpositions of `S_3` over `ℚ`: `φ(g,(ij)) = -1` iff `g`
reverses the pair `i < j`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 3.12. -/
noncomputable def orderCocycleS3 : ConjugationCocycle ℚ (Equiv.Perm.transpositions 3) :=
  Equiv.Perm.orderCocycle ℚ 3

/-- The Fomin–Kirillov Yetter–Drinfeld module `V(S_3, T, φ)` over `ℚ`, three-dimensional with
basis `x_(01), x_(02), x_(12)`, `g·x_t = φ(g,t) x_{gtg⁻¹}`, `δ(x_t) = t ⊗ x_t`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, eq. (3.14)-(3.15), p. 29. -/
noncomputable def fominKirillovS3 :
    YetterDrinfeldRepresentation ℚ (Equiv.Perm (Fin 3)) (Equiv.Perm.transpositions 3 →₀ ℚ) :=
  orderCocycleS3.yetterDrinfeld

/-- The endomorphism `v ↦ 2v` of the Fomin–Kirillov module `V(S_3, T, φ)`, a morphism of
`Γ_Γ YD` that is neither zero nor the identity.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2 (morphisms of `Γ_Γ YD`). -/
noncomputable def twoSmulHom : fominKirillovS3.Hom fominKirillovS3 where
  toLinearMap := (2 : ℚ) • LinearMap.id
  map_ρ g v := by simp
  map_coaction v := by
    ext g
    simp

/-- The Fomin–Kirillov module `V(S_3, T, φ)` as an object of the category `Γ_Γ YD`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, eq. (3.14)-(3.15), p. 29. -/
noncomputable def fominKirillovS3Obj :
    YetterDrinfeldRepresentationCat.{0, 0, 0} ℚ (Equiv.Perm (Fin 3)) :=
  ⟨Equiv.Perm.transpositions 3 →₀ ℚ, fominKirillovS3⟩

/-- `x_(01) ↦ -x_(01)` under `(0 1)`: the action is not trivial. -/
theorem fominKirillovS3_nontrivial :
    fominKirillovS3.ρ (Equiv.swap 0 1) (single ⟨Equiv.swap 0 1, 0, 1, by decide, rfl⟩ 1) =
      -single ⟨Equiv.swap 0 1, 0, 1, by decide, rfl⟩ 1 := by
  have hc : ConjAct.toConjAct (Equiv.swap (0 : Fin 3) 1) •
      (⟨Equiv.swap 0 1, 0, 1, by decide, rfl⟩ : Equiv.Perm.transpositions 3) =
      ⟨Equiv.swap 0 1, 0, 1, by decide, rfl⟩ :=
    Subtype.ext (by simp [ConjAct.toConjAct_smul])
  have hφ : orderCocycleS3.toFun (Equiv.swap 0 1) ⟨Equiv.swap 0 1, 0, 1, by decide, rfl⟩ = -1 := by
    show (if ∃ i j : Fin 3, i < j ∧ Equiv.swap 0 1 i = j ∧ Equiv.swap 0 1 j < Equiv.swap 0 1 i
      then -1 else 1) = (-1 : ℚˣ)
    exact if_pos ⟨0, 1, by decide, by decide, by decide⟩
  simp [fominKirillovS3, ConjugationCocycle.yetterDrinfeld, ConjugationCocycle.representation,
    hc, hφ]

end RT.Witnesses.RingTheory.HopfAlgebra.YetterDrinfeld
