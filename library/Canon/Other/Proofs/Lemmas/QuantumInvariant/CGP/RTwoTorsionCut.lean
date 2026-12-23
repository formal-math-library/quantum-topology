import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CarriedCores
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoresTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.CellsInSimplex
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoTorsion

/-!
# The torsion of a surgery cut along its cores

When a homeomorphism homotopic to the identity carries the new cores of a surgery onto full
subcomplexes of a triangulation that subdivides the given cells, a spider glued along the cores
cuts the complex along them. The bases of the homology, the torsion of the other cells and the
translation between the Euler structures then give the torsion of the surgery.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.isTuraevTorsion_of_circleCut`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff Real

namespace Canon.SpatialFramedLink.IsMeridianLift

open CellularChainComplex (realAugmentation)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M] [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}
  {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {a : Fin L.numComponents → ℂ}

omit [CompactSpace M] in
/-- The torsion of a surgery cut along its cores, from a basis positive for the homology
orientation at which the sign of the cut is `(-1) ^ σ₊`, the signed torsion of the other cells
`(-1) ^ m` times the monomial of `k₀` times `v`, and the translation of the given Euler structure
from that of the cut spider by a class with linking vector `l`, `k` being `k₀ + 2 l` up to twice
the image of the linking matrix. -/
theorem isTuraevTorsion_of_circleCut (ha : L.IsMeridianLift ψ c a)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (g : L.toLink.IsSurgeryGluing o τ ψ σ)
    (ha' : ∀ i, ∀ j : ℤ, a i ≠ 2 * j) {η : HomologyOrientation M} {x : M}
    {e : EulerStructure M} (X' : CellularSubdivision M)
    {δ : Fin L.numComponents → C(Circle, X'.Space)}
    (hδ : let x' : X'.Space := x
      ∀ i (γ : Abelianization (FundamentalGroup X'.Space x')),
        hurewiczHom x' (Additive.ofMul γ) = loopHomologyClass (δ i) →
          (show MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space x')) →+* ℂ from
              phaseCharacter (c.comp (hurewiczHom x))) (MonoidAlgebra.of ℤ _ γ) =
            Complex.exp (π * Complex.I * a i))
    {s : EulerSpider X'.Space x} (C : s.CircleCut δ)
    {hbC : C.complex.realComplex.HomologyBasis}
    (hp : let η' : HomologyOrientation X'.Space := η
      C.complex.IsPositiveBasis η' hbC)
    {hbQ : (C.restPart.baseChange realAugmentation).HomologyBasis}
    (hpos : 0 < (-1) ^ L.sigmaPos * ((BasedChainComplex.extensionSign C.split 3 : ℤ) : ℝ) *
      C.complex.realComplex.signRefinedTorsion hbC *
        ((C.circlePart.baseChange realAugmentation).signRefinedTorsion C.basis *
          (C.restPart.baseChange realAugmentation).signRefinedTorsion hbQ))
    {k₀ : Fin L.numComponents → ℤ} {v : ℂ}
    (hz : let φ' : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X'.Space x)) →+* ℂ :=
        phaseCharacter (c.comp (hurewiczHom x))
      (¬(C.restPart.baseChange φ').IsAcyclic ∧ v = 0) ∨
        ∃ hQ : (C.restPart.baseChange φ').IsAcyclic,
          ((SignType.sign ((C.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) : ℤ) :
            ℂ) * hQ.torsion = (-1) ^ L.numComponents *
              (∏ j, Complex.exp ((k₀ j : ℂ) * (π * Complex.I * a j / 2))) * v)
    {h : Abelianization (FundamentalGroup M x)} {k l n : Fin L.numComponents → ℤ}
    (he : let x' : X'.Space := x
      let h' : Abelianization (FundamentalGroup X'.Space x') := h
      h' • s.eulerStructure = X'.eulerEquiv e)
    (hl : c (hurewiczHom x (Additive.ofMul h)) =
      ∑ j, l j • (QuotientAddGroup.mk (a j) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    (hk : ∀ j, k j = k₀ j + 2 * l j + 2 * ∑ i, L.linkingMatrix j i * n i) :
    IsTuraevTorsion (phaseCharacter (c.comp (hurewiczHom x))) e η
      ((-1) ^ L.sigmaPos * (∏ j, Complex.exp ((k j : ℂ) * (π * Complex.I * a j / 2)) /
        (Complex.exp (π * Complex.I * a j) - 1)) * v) := by
  refine ha.isTuraevTorsion_of_glued hτ g X' (p := L.sigmaPos)
    (r := (-1) ^ L.numComponents * (∏ j, Complex.exp ((k₀ j : ℂ) * (π * Complex.I * a j / 2))) * v)
    (e₀ := s.eulerStructure) he hl hk ?_ rfl
  have key := C.isTuraevTorsion (T := fun i => Complex.exp (π * Complex.I * a i)) hδ
    (fun i => exp_pi_mul_I_mul_ne_one (ha' i)) hp hpos
    (z := (-1) ^ L.numComponents * (∏ j, Complex.exp ((k₀ j : ℂ) * (π * Complex.I * a j / 2))) * v)
    (hz.imp_left fun hQ => ⟨hQ.1, by rw [hQ.2, mul_zero]⟩)
  rw [div_eq_mul_inv, mul_assoc ((-1 : ℂ) ^ L.sigmaPos)]
  exact key

end Canon.SpatialFramedLink.IsMeridianLift

end
