import Canon.Analysis.CStarAlgebra.CompactQuantumGroup
import Canon.Analysis.CStarAlgebra.CompactQuantumGroup.Sanity

noncomputable section

namespace QT.Witnesses.Analysis.CStarAlgebra.CompactQuantumGroup

open CategoryTheory CategoryTheory.CompactQuantumGroupSanity
open CategoryTheory.CompactQuantumGroupSanity.ZL

/-- The `ℤ`-graded complex lines form a C*-category: `Hom(L a, L b)` is `ℂ` for `a = b` and `0`
otherwise, the conjugation is complex conjugation (antilinear), the norm is the modulus, and
`|z̄ z| = |z|²`. It is the full subcategory of finite-dimensional `ℤ`-graded Hilbert spaces on
the one-dimensional ones (EGNO §9.18.4: `Hilb` with the Hermitian adjoint). -/
theorem cStarCategory_zl : Nonempty (CStarCategory ZL) :=
  ⟨{ dagger_add := fun f g => hom_ext (star_add (v f) (v g))
     dagger_smul := fun c f => hom_ext (by simp)
     norm := hnorm _ _
     norm_smul := fun c f => by simp
     completeSpace := fun X Y => by
       let _ : NormedAddCommGroup (X ⟶ Y) := (hnorm X Y).toNormedAddCommGroup
       have hiso : Isometry (v : (X ⟶ Y) → ℂ) := Isometry.of_dist_eq fun f g => by
         rw [dist_eq_norm, dist_eq_norm]
         exact congrArg norm (v_sub f g)
       rw [completeSpace_iff_isComplete_range hiso.isUniformInducing]
       have hr : Set.range (v : (X ⟶ Y) → ℂ) = (homSpace X.as Y.as : Set ℂ) := by
         ext z
         exact ⟨fun ⟨f, hf⟩ => hf ▸ Subtype.property (p := fun z => z ∈ homSpace X.as Y.as) f,
           fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
       rw [hr]
       exact (Submodule.closed_of_finiteDimensional _).isComplete
     norm_comp_le := fun f g => by simp
     norm_comp_dagger := fun f => by simp [sq] }⟩

/-- The C*-category of graded lines is not a degenerate one: `Hom(L 0, L 0) = ℂ` has a morphism
of norm `1` (the identity), and `L 0 ≠ L 1` with `Hom(L 0, L 1) = 0`. -/
theorem cStarCategory_zl_nondegenerate :
    ‖v (𝟙 (L 0))‖ = 1 ∧ ∀ f : L 0 ⟶ L 1, v f = 0 :=
  ⟨by simp, fun f => v_eq_zero f (by decide)⟩

end QT.Witnesses.Analysis.CStarAlgebra.CompactQuantumGroup

