/-
Signed volumes in an oriented complex.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Points of simplices and their signed volumes

Complements to the laws of signed volumes: coordinates of points in an ordered simplex,
determinants and affine independence of barycentric combinations, and, among finitely many
simplices that cover the simplex on given points, one that holds a nondegenerate combination.

## Main results

* `HandleCalculus.affineIndependent_combination`, `HandleCalculus.det_ne_zero`.
* `HandleCalculus.exists_hasSignedVolume`, `HandleCalculus.hasSignedVolume_combination`.
* `HandleCalculus.exists_common_simplex`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation Matrix

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {n : ℕ}
  {K : SimplicialComplex ℝ E} {ω : K.Orientation n} {u : Fin (n + 1) → E}

omit [DecidableEq E] in
/-- Barycentric combinations with nonzero determinant of affinely independent points are
affinely independent. -/
theorem affineIndependent_combination {p r : Fin (n + 1) → E}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hp : AffineIndependent ℝ p) (hA : A.det ≠ 0)
    (hA1 : ∀ i, ∑ j, A i j = 1) (hr : ∀ i, r i = ∑ j, A i j • p j) : AffineIndependent ℝ r := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hw0
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hw0
  have hz : w ᵥ* A = 0 := by
    refine weights_eq hp ?_ ?_
    · simp only [vecMul, dotProduct, Pi.zero_apply, Finset.sum_const_zero]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, hA1, hw]
    · simp only [vecMul, dotProduct, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simpa [← Finset.smul_sum, ← hr] using hw0
  intro i
  by_contra hne
  exact hA (exists_vecMul_eq_zero_iff.1 ⟨w, fun h ↦ hne (congrFun h i), hz⟩)

omit [DecidableEq E] in
/-- Barycentric combinations of affinely independent points that are affinely independent have
nonzero determinant. -/
theorem det_ne_zero {p r : Fin (n + 1) → E} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA1 : ∀ i, ∑ j, A i j = 1) (hr : ∀ i, r i = ∑ j, A i j • p j)
    (hri : AffineIndependent ℝ r) : A.det ≠ 0 := by
  intro h
  obtain ⟨w, hw, hz⟩ := exists_vecMul_eq_zero_iff.2 h
  have hcol : ∀ j, ∑ i, w i * A i j = 0 := fun j ↦ congrFun hz j
  have hs : ∑ i, w i = 0 := by
    have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hcol j
    rw [Finset.sum_comm] at this
    simpa [← Finset.mul_sum, hA1] using this
  refine hw (funext fun i ↦ ?_)
  refine hri.eq_zero_of_sum_eq_zero hs ?_ i (Finset.mem_univ i)
  simp only [hr, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, hcol]

/-- Points of an ordered simplex have barycentric coordinates. -/
theorem exists_coords (u : Fin (n + 1) → E) {p : Fin (n + 1) → E}
    (hp : ∀ i, p i ∈ convexHull ℝ ((Finset.univ.image u : Finset E) : Set E)) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ i j, 0 ≤ M i j) ∧ (∀ i, ∑ j, M i j = 1) ∧ ∀ i, p i = ∑ j, M i j • u j := by
  choose w hw hwp using fun i ↦ exists_weights (q := u) (x := p i)
    (by simpa only [Finset.coe_image, Finset.coe_univ, image_univ] using hp i)
  exact ⟨w, fun i ↦ (hw i).1, fun i ↦ (hw i).2, fun i ↦ (hwp i).symm⟩

/-- Points of an `n`-simplex have a signed volume. -/
theorem exists_hasSignedVolume (ω : K.Orientation n) {t : Finset E} (ht : t ∈ K.faces)
    (htc : t.card = n + 1) {p : Fin (n + 1) → E} (hp : ∀ i, p i ∈ convexHull ℝ (t : Set E)) :
    ∃ c, ω.HasSignedVolume p c := by
  let e := t.equivFinOfCardEq htc
  let u : Fin (n + 1) → E := fun i ↦ (e.symm i : E)
  have hu : Function.Injective u := Subtype.val_injective.comp e.symm.injective
  have himg : Finset.univ.image u = t := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun i _ ↦ (e.symm i).2)
    (by rw [Finset.card_image_of_injective _ hu]; simp [htc])
  refine Orientation.exists_hasSignedVolume ω ⟨hu, himg.symm ▸ ht⟩ fun i ↦ ?_
  rw [← image_univ, ← Finset.coe_univ, ← Finset.coe_image, himg]
  exact hp i

/-- Barycentric combinations multiply the signed volume by their determinant. -/
theorem hasSignedVolume_combination {p r : Fin (n + 1) → E} {c : ℝ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (h : ω.HasSignedVolume p c)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA1 : ∀ i, ∑ j, A i j = 1) (hr : ∀ i, r i = ∑ j, A i j • p j) :
    ω.HasSignedVolume r (A.det * c) :=
  (funext hr).symm ▸ h.combination fun j ↦ ⟨hA0 j, hA1 j⟩

/-- **A common simplex.**  Of finitely many simplices with at most `n + 1` vertices that cover the
simplex on affinely independent points `p`, one with exactly `n + 1` vertices contains `n + 1`
affinely independent barycentric combinations of the `p i`. -/
theorem exists_common_simplex {S : Set (Finset E)} (hS : S.Finite)
    (hcard : ∀ s ∈ S, s.card ≤ n + 1) {p : Fin (n + 1) → E} (hp : AffineIndependent ℝ p)
    (hcov : convexHull ℝ (Set.range p) ⊆ ⋃ s ∈ S, convexHull ℝ (s : Set E)) :
    ∃ s ∈ S, s.card = n + 1 ∧ ∃ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (r : Fin (n + 1) → E), (∀ i j, 0 ≤ A i j) ∧ (∀ i, ∑ j, A i j = 1) ∧ A.det ≠ 0 ∧
        (∀ i, r i = ∑ j, A i j • p j) ∧ AffineIndependent ℝ r ∧
          ∀ i, r i ∈ convexHull ℝ (s : Set E) := by
  have := hS.to_subtype
  obtain ⟨⟨s₀, hs₀⟩, A, hA, hAs, hmem⟩ := exists_cell_det_ne_zero
    (fun (s : S) (w : Fin (n + 1) → ℝ) ↦ ∑ j, w j • p j ∈ convexHull ℝ ((s : Finset E) : Set E))
    fun w hw ↦ by
      simpa using hcov ((convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw.1 j) hw.2
        fun j _ ↦ subset_convexHull ℝ _ (mem_range_self j))
  have hri : AffineIndependent ℝ fun i ↦ ∑ j, A i j • p j :=
    affineIndependent_combination hp hA (fun i ↦ (hAs i).2) fun i ↦ rfl
  refine ⟨s₀, hs₀, le_antisymm (hcard s₀ hs₀) ?_, A, _, fun i ↦ (hAs i).1, fun i ↦ (hAs i).2, hA,
    fun i ↦ rfl, hri, hmem⟩
  have hind : AffineIndependent ℝ
      ((↑) : ↥(Finset.univ.image fun i ↦ ∑ j, A i j • p j) → E) := by
    have h := hri.range
    rw [show Set.range (fun i ↦ ∑ j, A i j • p j) =
      ((Finset.univ.image fun i ↦ ∑ j, A i j • p j : Finset E) : Set E) by simp] at h
    exact h
  have := hind.card_le_card_of_subset_affineSpan (t := s₀) fun z hz ↦ by
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range] at hz
    obtain ⟨i, rfl⟩ := hz
    exact convexHull_subset_affineSpan _ (hmem i)
  simpa [Finset.card_image_of_injective _ hri.injective] using this

end HandleCalculus
