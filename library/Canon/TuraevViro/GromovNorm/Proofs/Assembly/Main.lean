/-
The bound of the growth rate by the simplicial volume, from the facts it rests on.
-/
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Components
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Sums

/-!
# The assembly

The rates and the simplicial volumes of the components add up, so the bound for connected
manifolds gives the bound for all.

## Main results

* `TuraevViro.Assembly.exists_upperGrowthRate_le_mul_simplicialVolume_of_inputs`: the bound.
-/

noncomputable section

open Set Function Topology TopManifold
open scoped Manifold EReal

namespace TuraevViro.Assembly

/-- **The assembly**: the growth bound follows from the facts of `Inputs`. -/
theorem exists_upperGrowthRate_le_mul_simplicialVolume_of_inputs (hcut : CutTorusBound)
    (hcomp : ComponentsBound) (hsum : SumBound) (hsph : SphereBound) (hsf : SeifertBound) {D : ℝ}
    (hhyp : HyperbolicBound D) (hdec : DecompositionExists) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
        [ChartedSpace (EuclideanHalfSpace 3) M] (k : ℕ) (_ : Manifold3.BoundaryTori M k)
        (μ : TopManifold.ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
        (T : GluedTetrahedra M),
        T.upperGrowthRate ≤ ((C * TopManifold.simplicialVolume μ : ℝ) : EReal) := by
  classical
  set C₀ : ℝ := max D 0 * Hyperbolic.v3 with hC₀
  have h0 : 0 ≤ C₀ := mul_nonneg (le_max_right _ _) Manifold3.GromovThurston.v3_pos.le
  refine ⟨C₀ + 1, by linarith, fun M _ _ _ _ k B μ T => ?_⟩
  have h := IsToralManifold.of_boundaryTori B μ
  have := h.manifold.locallyPathConnectedSpace
  have hpiece : ∀ P : componentSets M, ∃ x, (P : Set M) = connectedComponent x := fun P => by
    obtain ⟨x, -, hP⟩ := P.2
    exact ⟨x, hP.trans (connectedComponentIn_univ x)⟩
  let F : ConnectedComponents M → componentSets M :=
    Quotient.lift (fun x : M => ⟨connectedComponentIn univ x, x, mem_univ x, rfl⟩) fun x y hxy =>
      Subtype.ext <| by
        dsimp only
        rw [connectedComponentIn_univ, connectedComponentIn_univ]
        exact hxy
  have hF : Bijective F := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun x y hxy => Quotient.sound ?_
      have h' := congrArg Subtype.val hxy
      simpa [F, connectedComponentIn_univ] using h'
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨ConnectedComponents.mk x, rfl⟩
  have hfin : Finite (ConnectedComponents M) := inferInstance
  let _ : Fintype (componentSets M) :=
    @Fintype.ofFinite _ (Finite.of_surjective F hF.surjective)
  have htoral : ∀ P : componentSets M, IsToralManifold ↥(P : Set M) := fun P => by
    obtain ⟨x, hP⟩ := hpiece P
    rw [hP]
    exact h.component x
  let ν : ∀ P : componentSets M, ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥(P : Set M))ᶜ :=
    fun P => (htoral P).oriented.some
  have hone : ∀ P : componentSets M, ∀ T : GluedTetrahedra ↥(P : Set M),
      T.upperGrowthRate ≤ ((C₀ * simplicialVolume (ν P) : ℝ) : EReal) := fun P T => by
    have : ConnectedSpace ↥(P : Set M) := by
      obtain ⟨x, hP⟩ := hpiece P
      rw [hP]
      exact isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    exact upperGrowthRate_le_of_connectedSpace hcut hcomp hsum hsph hsf hhyp hdec
      (htoral P) (ν P) T
  refine (hcomp M h (fun a => C₀ * simplicialVolume (ν (F a))) (fun x T' => ?_) T).trans
    (EReal.coe_le_coe_iff.2 ?_)
  · exact upperGrowthRate_le_of_homeomorph
      (Homeomorph.setCongr (connectedComponentIn_univ x)) (hone (F (ConnectedComponents.mk x))) T'
  rw [finsum_eq_of_bijective (f := fun a => C₀ * simplicialVolume (ν (F a)))
    (g := fun P => C₀ * simplicialVolume (ν P)) F hF fun _ => rfl, finsum_eq_sum_of_fintype,
    ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_simplicialVolume_components_le h μ ν) h0).trans
    (mul_le_mul_of_nonneg_right (by linarith) (simplicialVolume_nonneg μ))

end TuraevViro.Assembly
