/-
Flags have volumes of the sign of their listings.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.DerivedSignature
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Volumes of flags

The centres of the initial parts of a listing are combinations of its vertices with a triangular
matrix of positive diagonal, so for an orientation of any complex below, a flag has a volume of
the sign of that of its listing.

## Main results

* `ShadowSignature.exists_hasSignedVolume_flag`.
-/

noncomputable section

open Finset Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K W : SimplicialComplex ℝ E} {c : Finset E → E} {n : ℕ}

/-- **The volume of a flag.** -/
theorem exists_hasSignedVolume_flag (hc : IsCentreMap K c) {oW : W.Orientation n}
    {x : Fin (n + 1) → E} (hx : K.IsOrderedFace x) {a : ℝ} (ha : oW.HasSignedVolume x a) :
    ∃ d > 0, oW.HasSignedVolume (flag c x) (d * a) := by
  classical
  let r : Fin (n + 1) → Finset E := fun i => (Iic i).image x
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun i j => bary K (x j) (c (r i))
  have hspec : ∀ i, (∀ v, 0 ≤ bary K v (c (r i))) ∧ (∀ v, v ∉ r i → bary K v (c (r i)) = 0) ∧
      ∑ v ∈ r i, bary K v (c (r i)) = 1 ∧ ∑ v ∈ r i, bary K v (c (r i)) • v = c (r i) := fun i =>
    bary_spec (image_Iic_mem hx i) (openFace_subset_convexHull _ (hc _ (image_Iic_mem hx i)))
  have htri : ∀ i j, i < j → Q i j = 0 := fun i j hij => (hspec i).2.1 _ fun h => by
    obtain ⟨k, hk, hkj⟩ := mem_image.1 h
    exact absurd (hx.1 hkj ▸ mem_Iic.1 hk) (not_le.2 hij)
  have hQ : ∀ i, Q i ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := fun i => by
    refine ⟨fun j => (hspec i).1 _, ?_⟩
    rw [← (hspec i).2.2.1, sum_image hx.1.injOn]
    exact (sum_subset (subset_univ _) fun j _ hj => htri i j (not_le.1 fun h =>
      hj (mem_Iic.2 h))).symm
  have hv := ha.combination hQ
  refine ⟨Q.det, ?_, ?_⟩
  · rw [Matrix.det_of_isLowerTriangular Q fun i j hij => htri i j hij]
    exact prod_pos fun i _ => (bary_pos_iff (image_Iic_mem hx i) (hc _ (image_Iic_mem hx i)) _).2
      (mem_image_of_mem x (mem_Iic.2 le_rfl))
  · convert hv using 1
    funext i
    show c (r i) = _
    rw [← (hspec i).2.2.2, sum_image hx.1.injOn]
    exact sum_subset (subset_univ _) fun j _ hj => by
      rw [(hspec i).2.1 _ fun h => hj (by
        obtain ⟨k, hk, hkj⟩ := mem_image.1 h
        exact hx.1 hkj ▸ hk), zero_smul]

end ShadowSignature
