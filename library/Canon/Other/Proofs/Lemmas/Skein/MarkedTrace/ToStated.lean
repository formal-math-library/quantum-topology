import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.Relations
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators

/-!
# From the skein algebra of a marked surface to the stated skein algebra

A link of a marked surface is a stated tangle with all signs `+`. This gives a homomorphism of the
skein algebra at `A = u²` into the stated skein algebra at `u`; it reverses products, as the two
algebras stack in opposite orders.

## Main results

* `Canon.MarkedSurface.exists_toStated`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein MulOpposite

namespace Canon.MarkedSurface

variable (S : MarkedSurface) {R : Type*} [CommRing R]

/-- The classes of links, as elements of the stated skein algebra. -/
def linkClassHom (u : Rˣ) :
    (S.linkClasses)ᵐᵒᵖ →* (StatedSkeinAlgebra S.puncturedOrientation u)ᵐᵒᵖ :=
  MonoidHom.op (((Ideal.Quotient.mk
      (relatorIdeal (isStackClosed_statedRelators S.puncturedOrientation u))).toMonoidHom.comp
    (MonoidAlgebra.of R (TangleClass S.punctured))).comp S.linkClasses.subtype)

/-- The homomorphism into the stated skein algebra that reads a link as a stated tangle. -/
theorem exists_toStated {A u : Rˣ} (hu : u ^ 2 = A) :
    ∃ Φ : S.MarkedSkeinAlgebra R A →ₐ[R] (StatedSkeinAlgebra S.puncturedOrientation u)ᵐᵒᵖ,
      ∀ α h, Φ (MarkedSkeinAlgebra.mk R A α h) =
        op (StatedSkeinAlgebra.mk S.puncturedOrientation u α) := by
  subst hu
  let g := MonoidAlgebra.lift R _ _ (S.linkClassHom (R := R) u)
  have hg : ∀ α h, g (S.linkVector R α h) =
      op (StatedSkeinAlgebra.mk S.puncturedOrientation u α) := fun α h => by
    simp only [g, linkVector, MonoidAlgebra.lift_single, one_smul]
    rfl
  have hrel : ∀ ⦃a b⦄, S.skeinRelation R (u ^ 2) a b → g a = g b := by
    rintro a b (⟨α, αA, αB, h, hA, hB, ht, rfl, rfl⟩ | ⟨β, α, h, h', ht, rfl, rfl⟩)
    · rw [map_add, map_smul, map_smul, hg, hg, hg, ← op_smul, ← op_smul, ← op_add,
        StatedSkeinAlgebra.mk_kauffman ht]
    · rw [map_smul, hg, hg, ← op_smul, StatedSkeinAlgebra.mk_trivialLoop ht]
  exact ⟨RingQuot.liftAlgHom R ⟨g, hrel⟩, fun α h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R g hrel _).trans (hg α h)⟩

end Canon.MarkedSurface

end
