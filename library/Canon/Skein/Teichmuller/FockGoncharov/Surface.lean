import Canon.Geometry.Manifold.GeometricStructure.Basic
import Canon.Topology.MappingClassGroup.CentralExtension
import Canon.Topology.Surface.MarkedSurface.Triangulation
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology


noncomputable section

open Set Topology Filter
open scoped Manifold MatrixGroups UpperHalfPlane unitInterval

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

namespace GXStructure

variable (μ μ' : GXStructure SL(2, ℝ) ℍ (𝓜.interior S))

def IsCuspidal (x : S) : Prop :=
  ∃ (c : ℝ) (q : {z : ℍ // c < z.im} → 𝓜.interior S), Continuous q ∧ IsOpenMap q ∧
    (∀ z w, q z = q w ↔ ∃ n : ℤ, (w : ℍ) = (n : ℝ) +ᵥ (z : ℍ)) ∧
    (∀ φ ∈ μ.atlas, ∀ z, q z ∈ φ.source →
      ∃ g : SL(2, ℝ), ∀ᶠ w in 𝓝 z, φ (q w) = g • (w : ℍ)) ∧
    Subtype.val '' range q ∪ connectedComponentIn (𝓜.boundary S) x ∈
      𝓝ˢ (connectedComponentIn (𝓜.boundary S) x) ∧
    Tendsto (fun z => (q z : S)) (comap (fun z => (z : ℍ).im) atTop)
      (𝓝ˢ (connectedComponentIn (𝓜.boundary S) x))

def IsIsometry (h : 𝓜.interior S ≃ₜ 𝓜.interior S) : Prop :=
  ∀ φ ∈ μ.atlas, ∀ ψ ∈ μ'.atlas, ∀ x ∈ φ.source, h x ∈ ψ.source →
    ∃ g : SL(2, ℝ), ∀ᶠ y in 𝓝 x, ψ (h y) = g • φ y

end GXStructure

def CombinatorialTriangulation.IsSpecial (Δ : CombinatorialTriangulation) : Prop :=
  (∃ f, Δ.IsSelfFolded f) ∨
    ∃ f g i j, f ≠ g ∧ Δ.side f i = Δ.side g (j + 1) ∧ Δ.side f (i + 1) = Δ.side g j

namespace PuncturedSurface

def IsSpecial (P : PuncturedSurface 𝓜 S) : Prop := ∃ T : P.IdealTriangulation, T.1.IsSpecial

def IsRegular (P : PuncturedSurface 𝓜 S) : Prop := ¬P.IsSpecial

end PuncturedSurface

def Topology.IsCutAlongLoop {S' : Type*} [TopologicalSpace S'] (o : DiscOrientation S)
    (γ : C(Circle, S)) (c : C(S', S)) (γp γm : C(Circle, S')) : Prop :=
  IsEmbedding γ ∧ IsQuotientMap c ∧ IsClosedEmbedding γp ∧ IsClosedEmbedding γm ∧
    Disjoint (range γp) (range γm) ∧ c.comp γp = γ ∧ (∀ z, c (γm z) = γ z⁻¹) ∧
    (∀ p q, c p = c q ↔ p = q ∨ ∃ z, p = γp z ∧ q = γm z⁻¹ ∨ p = γm z⁻¹ ∧ q = γp z) ∧
    ∃ κp κm : Circle × Ico (0 : ℝ) 1 → S', IsOpenEmbedding κp ∧ IsOpenEmbedding κm ∧
      (∀ z, κp (z, ⟨0, left_mem_Ico.2 one_pos⟩) = γp z) ∧
      (∀ z, κm (z, ⟨0, left_mem_Ico.2 one_pos⟩) = γm z) ∧ Disjoint (range κp) (range κm) ∧
      ∀ κ ∈ ({κp, κm} : Set (Circle × Ico (0 : ℝ) 1 → S')), ∃ δ ∈ o.discs, ∃ (z : Circle) (ε : ℝ)
        (hε : 0 < ε ∧ ε < 1), ∀ p : I × I, δ p = c (κ (z * Circle.exp (ε * p.1),
          ⟨ε * p.2, mul_nonneg hε.1.le p.2.2.1,
            (mul_le_of_le_one_right hε.1.le p.2.2.2).trans_lt hε.2⟩))

namespace UpperHalfPlane

def fareyEdges : Set (Set ℍ) := range fun γ : SL(2, ℤ) => (γ • ·) '' {z : ℍ | z.re = 0}

def quotientFareyEdges (Δ : Subgroup SL(2, ℤ)) : Set (Set (MulAction.orbitRel.Quotient Δ ℍ)) :=
  (fun e => (Quotient.mk _ : ℍ → MulAction.orbitRel.Quotient Δ ℍ) '' e) '' fareyEdges

end UpperHalfPlane
