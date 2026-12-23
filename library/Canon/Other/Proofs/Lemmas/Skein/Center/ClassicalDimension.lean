import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Purity
import Canon.Other.Proofs.Lemmas.CharacterVariety.PuncturedSurfaceDimension
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.ClassicalParameter
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Commutative

/-!
# The dimension of a shape from the classical skein algebra

Leading-term data of the skein algebra at `1` or `-1` of a surface of genus `g` with `p` punctures
and negative Euler characteristic have dimension `6 g + 3 p - 6`, that of the character variety.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.StandardFaces.Data

variable {g p : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [ConnectedSpace F] {o : ManifoldOrientation (𝓡 2) F} {ε : ℂˣ}
  {ι : Type*} [Finite ι] {S : Shape ι}

/-- **The dimension.** -/
theorem dim_eq_of_isPuncturedClosedSurface (h : IsPuncturedClosedSurface g p F)
    (hneg : (2 : ℤ) - 2 * g - p < 0) (hF : IsFiniteTypeSurface (𝓡 2) F) (hε : ε = 1 ∨ ε = -1)
    (D : Data S ℂ (SkeinAlgebra o ℂ ε)) : S.dim = 6 * g + 3 * p - 6 := by
  have := hF.t2Space
  have := hF.isDomain_skeinAlgebra_of_eq_one_or_neg_one o hε
  let : CommRing (SkeinAlgebra o ℂ ε) :=
    { (inferInstance : Ring (SkeinAlgebra o ℂ ε)) with
      mul_comm := SkeinAlgebra.mul_comm_of_eq_one_or_neg_one hF.1 hε }
  obtain ⟨x⟩ := ‹ConnectedSpace F›.toNonempty
  obtain ⟨φ⟩ := SkeinAlgebra.nonempty_algEquiv_characterRing_of_eq_one_or_neg_one hF.1 o x hε
  have h₁ := congrArg Cardinal.toNat (h.trdeg_characterRing hneg o x)
  have h₂ := congrArg Cardinal.toNat φ.lift_trdeg_eq
  rw [Cardinal.toNat_natCast] at h₁
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift, D.trdeg_eq_dim, h₁, Cardinal.toNat_natCast] at h₂
  exact h₂

end Canon.StandardFaces.Data

end
