/-
The second derived subdivision of an H-triangulation by starrings.
-/
import Canon.Lemmas.SpineCalculus.Moves.DerivedStages
import Canon.SpineCalculus.HMoves.Proofs.Derived.Complex

/-!
# The second derived state of an H-triangulation

Two rounds of starrings at centres lead from an H-triangulation to a linked triangulation whose
tetrahedra are the flags of flags, so to the simplicial complex of the second derived subdivision.

These are auxiliary results for the connectivity of H-triangulations by moves.

## Main results

* `SpineCalculus.LinkedTriangulation.exists_derivedState`
-/

noncomputable section

open TuraevViro Canon.BarycentricChamber TetrahedralGluing

namespace SpineCalculus

/-- Above dimension zero a chamber is one of the derived subdivision. -/
theorem levelPoint_zero_apply (x : stdSimplex ℝ (Fin 4)) (j : Fin 4) :
    (levelPoint 0 x : Fin 4 → ℝ) j = ofCentred (x : Fin 4 → ℝ) j := by
  fin_cases j <;> simp [levelPoint_apply, ofCentred, Fin.sum_univ_four] <;> ring

namespace LinkedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- The point of a flag of flags is given by two chambers, one in the other. -/
theorem derivedPoint_eq_stagePiece (X : LinkedTriangulation M) (t : X.tri.Tet)
    (π σ : Equiv.Perm (Fin 4)) (y : stdSimplex ℝ (Fin 4)) :
    derivedPoint (T := X.tri) X.quasiRegular.1 ⟨((t, π), σ), y⟩ =
      X.stagePiece t π 0 (renamePoint σ (levelPoint 0 y)) := by
  refine congrArg (X.tri.tetrahedronMap t) (Subtype.ext (funext fun v => ?_))
  change ofCentred (fun w => ofCentred (y : Fin 4 → ℝ) (σ.symm w)) (π.symm v) =
    (levelPoint 0 (renamePoint σ (levelPoint 0 y)) : Fin 4 → ℝ) (π.symm v)
  rw [levelPoint_zero_apply]
  refine congrArg (fun u : Fin 4 → ℝ => ofCentred u (π.symm v)) (funext fun w => ?_)
  exact (levelPoint_zero_apply y (σ.symm w)).symm

variable {r : LinkedTriangulation M → LinkedTriangulation M → Prop}

/-- **If starrings of stages at new centres are steps, steps lead to the second derived
subdivision**: the tetrahedra become the flags of flags, and the link stays. -/
theorem exists_derivedState (hstar : ∀ (X : LinkedTriangulation M) (e : Fin 3) (B : Set M)
      (Z : LinkedTriangulation M) t π, X.IsStage e B Z → X.cellCentre t π e.succ ∉ B →
        ∃ Z', Relation.EqvGen r Z Z' ∧ Z.IsStarring (X.cellCentre t π e.succ) Z')
    (X : LinkedTriangulation M) :
    ∃ Y, Relation.EqvGen r X Y ∧ Y.carrier = X.carrier ∧
      ∀ z, ∃ x : FlagTwo X.tri.Tet,
        Y.IsPiece z (fun y => derivedPoint (T := X.tri) X.quasiRegular.1 ⟨x, y⟩) := by
  obtain ⟨Y₁, h₁, hc₁, hY₁⟩ := exists_flagStarred X (hstar X)
  obtain ⟨Y₂, h₂, hc₂, hY₂⟩ := exists_flagStarred Y₁ (hstar Y₁)
  refine ⟨Y₂, h₁.trans _ _ _ h₂, hc₂.trans hc₁, fun z => ?_⟩
  obtain ⟨u, σ, τ, hz⟩ := hY₂ z
  obtain ⟨t, π, ρ, hu⟩ := hY₁ u
  refine ⟨((t, π), ρ * σ), τ, fun y => ?_⟩
  rw [hz, stagePiece, hu, renamePoint_renamePoint]
  exact (derivedPoint_eq_stagePiece X t π (ρ * σ) _).symm

end LinkedTriangulation

end SpineCalculus

end
