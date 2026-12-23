import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.Algebra.Group.Nat.Hom

noncomputable section

open scoped MonoidAlgebra

namespace ConjAlgAutWidening

/-- The symmetric group on three letters, a nonabelian group.

Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The interior structure `n ↦ t^n` of `ℤS₃` on the monoid `ℕ` (written multiplicatively),
where `t` is the transposition `(0 1)`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 239.
Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
def powersInterior : Multiplicative ℕ →* (ℤ[S3])ˣ :=
  powersHom _ ((MonoidAlgebra.of ℤ S3).toHomUnits (Equiv.swap 0 1))

/-- The instance: the generator `1 ∈ ℕ` acts on `ℤS₃` by conjugation by `(0 1)`, which
carries `(1 2)` to `(0 2)`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 239.
Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
theorem conjAlgAut_powersInterior_swap :
    MonoidHom.conjAlgAut ℤ powersInterior (Multiplicative.ofAdd 1)
        (MonoidAlgebra.of ℤ S3 (Equiv.swap 1 2)) =
      MonoidAlgebra.of ℤ S3 (Equiv.swap 0 2) := by
  have h : ∀ (g : Multiplicative ℕ) (a : ℤ[S3]),
      MonoidHom.conjAlgAut ℤ powersInterior g a =
        powersInterior g * a * ↑(powersInterior g)⁻¹ :=
    fun _ _ => ConjAct.units_smul_def _ _
  rw [h, powersInterior, powersHom_apply, toAdd_ofAdd, pow_one, MonoidHom.coe_toHomUnits,
    ← map_inv, MonoidHom.coe_toHomUnits, ← map_mul, ← map_mul]
  exact congrArg _ (by decide)

/-- The dropped assumption: `ℕ` (written multiplicatively) is
not a group, since its generator has no inverse.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 239.
Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
theorem not_forall_isUnit : ¬ ∀ g : Multiplicative ℕ, IsUnit g := fun h => by
  obtain ⟨v, hv⟩ := (h (Multiplicative.ofAdd 1)).exists_left_inv
  exact absurd (congrArg Multiplicative.toAdd hv) (by simp)

/-- At the generator the action is the conjugation G-algebra of the
group `S₃` at `(0 1)`.
See more: webb-finite-group-rep-theory, §12.4, unnumbered, p. 239.
Catalogue: rt-con-g-algebra-underlying-interior-g-algebra. -/
theorem conjAlgAut_powersInterior_ofAdd_one :
    MonoidHom.conjAlgAut ℤ powersInterior (Multiplicative.ofAdd 1) =
      MonoidAlgebra.conjAlgAut ℤ S3 (Equiv.swap 0 1) := by
  have hu : powersInterior (Multiplicative.ofAdd 1) =
      (MonoidAlgebra.of ℤ S3).toHomUnits (Equiv.swap 0 1) := by
    rw [powersInterior, powersHom_apply, toAdd_ofAdd, pow_one]
  simp only [MonoidAlgebra.conjAlgAut, MonoidHom.conjAlgAut, MonoidHom.comp_apply, hu]

end ConjAlgAutWidening
