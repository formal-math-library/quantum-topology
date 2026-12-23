import Canon.Topology.Isotopy
import Canon.Skein.Teichmuller.FockGoncharov.Surface


noncomputable section

open Set Topology Filter
open scoped Manifold MatrixGroups UpperHalfPlane unitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (𝓜) in
structure CuspedHyperbolicStructure [CompactSpace S] [T2Space S] (o : DiscOrientation S) where
  toGXStructure : GXStructure SL(2, ℝ) ℍ (𝓜.interior S)
  isCuspidal : ∀ x ∈ 𝓜.boundary S, toGXStructure.IsCuspidal x
  isOriented : ∀ φ ∈ toGXStructure.atlas, ∀ δ : C(I × I, 𝓜.interior S), range δ ⊆ φ.source →
    (ContinuousMap.mk Subtype.val continuous_subtype_val).comp δ ∈ o.discs →
    ∃ H : C(I × (I × I), ℍ), (∀ t, IsEmbedding (H.curry t)) ∧ (∀ p, H (0, p) = φ (δ p)) ∧
      ∃ (z : ℂ) (ε : ℝ), 0 < ε ∧ ∀ p : I × I, (H (1, p) : ℂ) = z + ε * (p.1 + p.2 * Complex.I)

namespace CuspedHyperbolicStructure

variable (𝓜) in
def TeichmullerCorner [CompactSpace S] [T2Space S] (o : DiscOrientation S) : Type _ :=
  Quot fun μ μ' : CuspedHyperbolicStructure 𝓜 o =>
    ∃ h, (Homeomorph.refl _).IsotopicB h ∧ μ.toGXStructure.IsIsometry μ'.toGXStructure h

variable (𝓜) in
def Moduli [CompactSpace S] [T2Space S] (o : DiscOrientation S) : Type _ :=
  Quot fun μ μ' : CuspedHyperbolicStructure 𝓜 o =>
    ∃ h, μ.toGXStructure.IsIsometry μ'.toGXStructure h

end CuspedHyperbolicStructure
