import Canon.Lemmas.RefinedNotions.AngledVolume.Profile
import Canon.Lemmas.RefinedNotions.AngledVolume.VolumeBound
import Canon.Lemmas.FurtherNotions.TeichmullerTQFT.FiveTwo
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.FiveTwo
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Kernel
import Canon.QuantumTeichmuller.SemiclassicalLimit.Proofs.Shapes
import Canon.QuantumTeichmuller.SemiclassicalLimit.Proofs.SourceTriangulations

/-!
# Casson's inequality from the semiclassical limit of `5₂`

The first clause of `QuantumTeichmuller.semiclassicalLimit_fiveTwo` has one function `J` for all
ideal triangulations of the complement of the knot.  Where it holds for a triangulation, no fully
balanced shape of that has more volume than the complement.

## Main results

* `QuantisationTheory.FiveTwo.shapeVolume_le_volume`: for the function of Andersen and Kashaev.
* `QuantisationTheory.FiveTwo.shapeVolume_le_volume_of_hasLaplaceValues`: for every function with the
  partition values of their triangulation.
-/

noncomputable section

open QuantumTeichmuller RefinedNotions.AngledVolume
open scoped Manifold

namespace QuantisationTheory.FiveTwo

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {X : OrderedTriangulation} {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ}
  {p : MvPolynomial (X.Tet × Fin 3) ℝ} {γ γ' α : X.Shape}

/-- **Casson's inequality from the semiclassical limit of `5₂`**: let the partition values of the
fully balanced shapes be the Laplace transforms of the function of Andersen and Kashaev at a linear
function of the angles that takes two values.  Then each of these shapes has at most the volume of
the complement.

Route: the bounds of the partition values on vertical lines of complex shapes and the decay of the
function at zero, by `RefinedNotions.AngledVolume.shapeVolume_le`. -/
theorem shapeVolume_le_volume (hK : Knot.IsFiveTwo K) (s : ℤˣ) (hX : X.IsNondegenerate)
    (hp : p.totalDegree ≤ 2) (h : HasLaplaceValues X (signedWaveFunction s) l p)
    (hγ : γ.IsFullyBalanced) (hγ' : γ'.IsFullyBalanced) (hl : l γ.angle ≠ l γ'.angle)
    (hα : α.IsFullyBalanced) :
    shapeVolume α ≤ (Hyperbolic.volume ↥K.complement).toReal := by
  obtain ⟨-, -, h0, hW⟩ := semiclassicalLimit_signedWaveFunction hK s
  exact shapeVolume_le hX (fun ħ hħ => ⟨continuous_signedWaveFunction s hħ,
    signedWaveFunction_neg s ħ⟩) h0 hW hp h hγ hγ' hl hα

/-- **Casson's inequality from the semiclassical limit of `5₂`**, for any function `J` that gives
the partition values of the triangulation of Andersen and Kashaev and those of `X` as in the first
clause of `QuantumTeichmuller.semiclassicalLimit_fiveTwo`, where the linear function for `X` takes
two values on the fully balanced shapes.

Route: the Laplace transforms of `J` are those of the function of Andersen and Kashaev, up to an
affine change of the argument and up to phases, so that `shapeVolume_le_volume` applies. -/
theorem shapeVolume_le_volume_of_hasLaplaceValues (hK : Knot.IsFiveTwo K) {J : ℝ → ℝ → ℂ}
    (hJ : ∀ ħ > 0, Continuous (J ħ))
    {m : (FurtherTheory.fiveTwoTriangulation.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ}
    {q : MvPolynomial (FurtherTheory.fiveTwoTriangulation.Tet × Fin 3) ℝ} (hq : q.totalDegree ≤ 2)
    (h₀ : HasLaplaceValues FurtherTheory.fiveTwoTriangulation J m q) (hX : X.IsNondegenerate)
    (hp : p.totalDegree ≤ 2) (h : HasLaplaceValues X J l p) (hγ : γ.IsFullyBalanced)
    (hγ' : γ'.IsFullyBalanced) (hl : l γ.angle ≠ l γ'.angle) (hα : α.IsFullyBalanced) :
    shapeVolume α ≤ (Hyperbolic.volume ↥K.complement).toReal := by
  have hX₀ : IsIdealTriangulation FurtherTheory.fiveTwoTriangulation (Equiv.refl (Fin 3)) 1 :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  have hπ := Real.pi_pos
  have hR := OrderedTriangulation.isAdmissible_iff_isRigid.1
    FurtherNotions.TeichmullerTQFT.isAdmissible_fiveTwoTriangulation
  obtain ⟨β, hβ, hβ0⟩ := FurtherTheory.FiveTwo.exists_isFullyBalanced hX₀ (u := 0) (by simp [hπ])
  obtain ⟨P, hs⟩ := hX₀.exists_isServed hR hβ
  obtain ⟨β', hβ', hβ1⟩ := FurtherTheory.FiveTwo.exists_isFullyBalanced hX₀ (u := Real.pi / 8)
    (by rw [abs_of_pos (by positivity)]; linarith)
  have : Nonempty X.Tet := by
    by_contra hN
    rw [not_nonempty_iff] at hN
    exact hl (congrArg l (Subsingleton.elim _ _))
  obtain ⟨l', p', hp', h', hl'⟩ := hs.exists_hasLaplaceValues isLaplaceKernel_signedWaveFunction hR
    hβ hβ' (by rw [hβ0, hβ1]; linarith) hJ hq h₀ hp h
  exact shapeVolume_le_volume hK 1 hX hp' h' hγ hγ' (hl' _ _ hl) hα

end QuantisationTheory.FiveTwo

end
