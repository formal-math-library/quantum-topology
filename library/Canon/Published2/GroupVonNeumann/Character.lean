/-
The automorphisms of a group von Neumann algebra given by the characters of the group.
-/
import Canon.Lemmas.Links2.GroupVonNeumann.Multiplication
import Canon.Published2.GroupVonNeumann.Algebra
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# The characters of a group act on its von Neumann algebra

## Main definition

* `Published2.GroupVonNeumann.characterAut`: the automorphism of `L(G)` given by a character of `G`.
-/

noncomputable section

namespace Published2.GroupVonNeumann

open _root_.GroupVonNeumann (GroupL2)

variable {G : Type*} [Group G]

/-- Conjugation by the multiplication with a character maps `L(G)` to itself. -/
private theorem conj_mem (χ : G →* Circle) (x : GroupL2 G →L[ℂ] GroupL2 G) (hx : x ∈ algebra G) :
    Unitary.conjStarAlgAut ℂ _ (mulUnitary χ) x ∈ algebra G := by
  refine map_mem_generated _ (Set.forall_mem_range.2 fun g => ?_) hx
  have h : Unitary.conjStarAlgAut ℂ _ (mulUnitary χ) (leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G) =
      (χ g : ℂ) • (leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G) := by
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
    ext f k
    show (χ k : ℂ) * ((χ (g⁻¹ * k))⁻¹ * f (g⁻¹ * k)) = χ g * f (g⁻¹ * k)
    simp [← mul_assoc]
  rw [h]
  exact (algebra G).toStarSubalgebra.smul_mem (VonNeumannAlgebra.subset_generated _ ⟨g, rfl⟩) _

/-- The action of the characters of a group `G` on its von Neumann algebra `L(G)`: the character `χ` acts by
the automorphism that multiplies every element `g` of `G` by `χ g`, which is the conjugation by the
multiplication operator `f ↦ χ f` of `ℓ²(G)`.

See more: standard notion (S. Popa, Deformation and rigidity for group actions and von Neumann algebras)
Original citation: Takesaki, Theory of Operator Algebras II.
See more: standard notion (Hiai, Concise lectures on selected topics of von Neumann algebras, arXiv:2004.02383,
Definition 10.5, the dual action)
Convention: `χ` multiplies `g` by `χ g`, as for Popa; Takesaki lets `χ` act by the multiplication with the complex conjugate of `χ`. -/
def characterAut : (G →* Circle) →*
    ((algebra G).toStarSubalgebra ≃⋆ₐ[ℂ] (algebra G).toStarSubalgebra) :=
  restrictAut ((Unitary.conjStarAlgAut ℂ _).comp (mulUnitary.comp (MonoidHom.coeFn G Circle)))
    (algebra G).toStarSubalgebra conj_mem

end Published2.GroupVonNeumann
