/-
The reducible surgery on a cable depends only on one surgery of the companion.
-/
import Canon.Bridge.Proofs.Manifold.ConnectedSumHomologySphere
import Canon.Lemmas.Manifold3.CableSurgery.Sum
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The reducible surgery on a cable of a knot with an unknot's surgery

Surgery of coefficient `p q` on the `(p, q)` cable of `K` is the connected sum of the surgeries of
coefficient `p / q` on `K` and `q / p` on the unknot.  So when `p / q` surgery on `K` is, as an
oriented manifold, that on the unknot, the cable and the torus knot `T(p, q)` have the same `p q`
surgery.

## Main results

* `Knot.diffeomorphic_cable_surgery_torusKnot`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Knot

/-- If the `p / q` surgeries on `K` and on the unknot are related by an orientation-preserving
homeomorphism, so are, by a diffeomorphism, the `p q` surgeries on the `(p, q)` cable of `K` and
on the torus knot `T(p, q)`. -/
theorem diffeomorphic_cable_surgery_torusKnot
    {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} (hT : T.IsZeroFramed)
    {U : Tube unknot.toSphere} (hU : U.IsZeroFramed) {p q : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![p] ![q] oN)
    {f : M ≃ₜ N} (hf : oM.HomeomorphPreserves oN f)
    (hC : T.IsTorusCurve p q C) {TC : Tube C} (hTC : TC.IsZeroFramed)
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] {oP : Manifold.Orientation (𝓡 3) P}
    (hP : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) TC ![p * q] ![1] oP)
    (h : Int.gcd p q = 1) {TT : Tube (torusKnot p q h)} (hTT : TT.IsZeroFramed)
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q]
    [IsManifold (𝓡 3) ∞ Q] {oQ : Manifold.Orientation (𝓡 3) Q}
    (hQ : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) TT ![p * q] ![1] oQ) :
    oP.Diffeomorphic oQ := by
  have h1 : ∀ i : Fin 1, IsCoprime (![p * q] i) (![(1 : ℤ)] i) := fun i => by
    rw [Subsingleton.elim i 0]
    exact isCoprime_one_right
  obtain ⟨P₀, _, _, _, oP₀, hP₀⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_sphere TC hP.2.1 h1
  obtain ⟨Q₀, _, _, _, oQ₀, hQ₀⟩ :=
    Manifold3.exists_isOrientedDehnSurgery_sphere TT hQ.2.1 h1
  obtain ⟨A, _, _, _, oA, B, _, _, _, oB, hA, hB, hs⟩ :=
    Manifold3.CableSurgery.exists_isConnectedSum T hT hM.2.1 hC TC hTC hP₀ U hU hN.2.1
  obtain ⟨A', _, _, _, oA', B', _, _, _, oB', hA', hB', hs'⟩ :=
    Manifold3.TorusKnotSum.exists_isConnectedSum h TT hTT (mul_comm p q ▸ hQ₀) U hU hN.2.1
  have := hA.1
  have := hB.1
  have := hA'.1
  have := hB'.1
  have := hA.pathConnectedSpace_of_sphere
  have := hB.pathConnectedSpace_of_sphere
  obtain ⟨α, hα⟩ := hA.exists_diffeomorph hA'
  obtain ⟨g, hg⟩ := diffeomorphic_of_surgery_homeomorphPreserves hM hN hf
  obtain ⟨β, hβ⟩ := hB.exists_diffeomorph hM
  obtain ⟨γ, hγ⟩ := hN.exists_diffeomorph hB'
  obtain ⟨φ, hφ⟩ := hs.diffeomorphic hs' ⟨α, hα⟩
    ⟨(β.trans g).trans γ, (hβ.diffeomorph_trans hg).diffeomorph_trans hγ⟩
  obtain ⟨ε, hε⟩ := hP.exists_diffeomorph hP₀
  obtain ⟨δ, hδ⟩ := hQ₀.exists_diffeomorph hQ
  exact ⟨(ε.trans φ).trans δ, (hε.diffeomorph_trans hφ).diffeomorph_trans hδ⟩

end Knot

end
