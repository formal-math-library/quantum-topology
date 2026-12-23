/-
The value of a node read off a link with dots.
-/
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.NodeValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.PresentationValue

/-!
# The value of a node presented by a link with dots

If the level of a node is surgery on an unlinked zero-framed link, the circles being read beside
it, and the two together are a dotted framed link up to directions, then the normalised weighted
sum of the dotted link is a value of the node.

## Main results

* `HandleCalculus.hasNodeValue_of_spatialModel`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open Canon (SimpleClass SpatialFramedLink ClosedOrientedManifold qdim)

namespace HandleCalculus

universe w v u

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- The normalised weighted sum of a dotted link is a value of the notion that it presents. -/
theorem hasNodeValue_of_spatialModel {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M}
    {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier} {F K : SpatialFramedLink}
    {e : Fin N.count ≃ Fin K.numComponents} (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hP : IsPairPresentation Y T F K e) (hF : F.linkingMatrix = 0) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {d : Set (Fin n)} (hFK : F.IsApart K) (ε : Fin n → Bool)
    (a : Fin n ≃ Fin (F.join K hFK).numComponents)
    (hL : SpatialModel ⟨L.toLink.reorient ε, L.framing⟩ (F.join K hFK) a)
    (hd : ∀ i, i ∈ d ↔ (a i).val < F.numComponents) (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) {u : SimpleClass C → k}
    (hu : ∀ s, u (t s) = u s) (c r : k) :
    HasNodeValue u c r N o (linkSum (dotWeights d (fun s : SimpleClass C => qdim k s.rep) u) L /
      (c ^ ((dᶜ.ncard : ℤ) - d.ncard) * r ^ d.ncard)) := by
  classical
  have hσ := sigmaPos_add_sigmaNeg_eq_zero hF
  have hdF : d.ncard = F.numComponents := by
    rw [show d = a ⁻¹' (Fin.castAdd K.numComponents '' univ) from Set.ext fun i => by
      rw [hd]
      constructor
      · exact fun h => ⟨⟨(a i).val, h⟩, mem_univ _, Fin.ext rfl⟩
      · rintro ⟨q, -, hq⟩
        rw [← hq]
        exact q.isLt, Set.ncard_preimage_of_injective_subset_range a.injective
        (fun x _ => a.surjective x)]
    exact (Set.ncard_image_of_injective univ (Fin.castAdd_injective F.numComponents
      K.numComponents)).trans ((ncard_univ _).trans (Nat.card_fin _))
  have hdK : dᶜ.ncard = N.count := by
    have h1 := ncard_add_ncard_compl d
    have h2 : n = F.numComponents + K.numComponents := by
      exact (Fintype.card_fin n).symm.trans ((Fintype.card_congr a).trans (Fintype.card_fin _))
    have h3 : N.count = K.numComponents := by simpa using Fintype.card_congr e
    rw [Nat.card_fin] at h1
    omega
  have hcount : oneHandleCount F = F.numComponents := by
    rw [oneHandleCount, hσ, Nat.sub_zero]
  refine ⟨Y, j, T, F, K, e, hj, hT, hP, ?_⟩
  rw [linkSum_eq_pairSum hFK ε a hL hd t ht u hu hv, pairValue, hcount, hdF, hdK,
    Canon.RibbonValue.surgeryFactor, (Nat.add_eq_zero_iff.1 hσ).1, (Nat.add_eq_zero_iff.1 hσ).2,
    pow_zero, pow_zero, mul_one, div_one]

end HandleCalculus

end
