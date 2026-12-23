/-
Gluing bijections of blocks.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.PreservedBy
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra

/-!
# Gluing

Bijections of finitely many compact polyhedra that agree on the common parts and carry these onto
the common parts of the targets make one bijection of the unions; if they keep orientations, so
does it.

## Main results

* `HandleCalculus.exists_bijOn_glue`, `HandleCalculus.hasSign_glue`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines

namespace HandleCalculus

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Finite ι]

/-- **Gluing bijections of blocks.** -/
theorem exists_bijOn_glue {B : ι → Set E} {B' : ι → Set F} {h : ι → E → F}
    (hB : ∀ i, IsCompactPolyhedron (B i))
    (hh : ∀ i, IsPiecewiseAffineBijOn (h i) (B i) (B' i))
    (heq : ∀ i j, EqOn (h i) (h j) (B i ∩ B j))
    (hex : ∀ i j, B' i ∩ B' j ⊆ h i '' (B i ∩ B j)) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H (⋃ i, B i) (⋃ i, B' i) ∧ ∀ i, EqOn H (h i) (B i) := by
  classical
  let H : E → F := fun x ↦ if hx : ∃ i, x ∈ B i then h hx.choose x else 0
  have hH : ∀ i, EqOn H (h i) (B i) := fun i x hx ↦ by
    have hex' : ∃ i, x ∈ B i := ⟨i, hx⟩
    simp only [H, dif_pos hex']
    exact heq _ i ⟨hex'.choose_spec, hx⟩
  refine ⟨H, ⟨?_, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun z hz ↦ ?_⟩, hH⟩
  · refine isPiecewiseAffineOn_of_finite_cover (s := B)
      (fun i ↦ (isCompact_of_isCompactPolyhedron (hB i)).isClosed) subset_rfl fun i ↦ ?_
    exact ((hh i).isPiecewiseAffineOn.congr (hH i)).mono inter_subset_right
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, hH i hi ▸ (hh i).bijOn.mapsTo hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [hH i hi, hH j hj] at hxy
    obtain ⟨w, hw, hwx⟩ := hex i j ⟨(hh i).bijOn.mapsTo hi, hxy ▸ (hh j).bijOn.mapsTo hj⟩
    obtain rfl := (hh i).bijOn.injOn hw.1 hi hwx
    exact (hh j).bijOn.injOn hw.2 hj ((heq i j hw).symm.trans hxy)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    obtain ⟨x, hx, rfl⟩ := (hh i).bijOn.surjOn hi
    exact ⟨x, mem_iUnion.2 ⟨i, hx⟩, hH i hx⟩

variable [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq F] {n : ℕ} {K : SimplicialComplex ℝ E}
  {K' : SimplicialComplex ℝ F}

/-- The glued bijection keeps orientations as its parts do. -/
theorem hasSign_glue {ω : K.Orientation n} {ω' : K'.Orientation n} (hK : K.faces.Finite)
    (hKc : ∀ s ∈ K.faces, s.card ≤ n + 1) {B : ι → Set E} {h : ι → E → F} {H : E → F} {ε : ℝ}
    (hB : ∀ i, IsCompactPolyhedron (B i)) (hBK : ∀ i, B i ⊆ K.space)
    (hH : ∀ i, EqOn H (h i) (B i)) (hs : ∀ i, HasSign ω ω' (h i) (B i) ε) :
    HasSign ω ω' H (⋃ i, B i) ε := by
  choose P hP hPs using fun i ↦ hB i
  obtain rfl : B = fun i ↦ (P i).space := funext fun i ↦ (hPs i).symm
  exact HasSign.of_iUnion hK hKc P hP hBK fun i ↦ (hs i).congr (hH i)

end HandleCalculus
