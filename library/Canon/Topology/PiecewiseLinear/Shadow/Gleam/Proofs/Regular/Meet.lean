/-
Adding a vertex to a derived neighbourhood in a sphere.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.ClassNames
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Boundary
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.CellUnion
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.ConeOrdered
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.SphereLinks

/-!
# Adding a vertex to a derived neighbourhood

The dual cell of a vertex meets a derived neighbourhood in a copy of a derived neighbourhood in
the link.  When that is a cell with a cell as complement, adding the dual cell neither creates nor
destroys a cell.

## Main results

* `HandleCalculus.exists_bijOn_meet`: the copy in the link.
* `HandleCalculus.exists_cells_step`: one step in a sphere of dimension at least two.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Topology

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : SimplicialComplex ℝ E} {c d : Finset E → E} {v : E}

/-- The dual cell of a vertex meets each neighbourhood avoiding the vertex in the copy of the
neighbourhood in the link. -/
theorem exists_bijOn_meet (hT : T.faces.Finite) (hc : IsCentreMap T c)
    (hd : IsCentreMap (T.link {v}) d) :
    ∃ g : E → E, IsPiecewiseAffineBijOn g (T.link {v}).space (upperLink T c hc {v}).space ∧
      ∀ U : Set E, v ∉ U →
        g '' derivedNhd (T.link {v}) d U = dualCell T c {v} ∩ derivedNhd T c U := by
  obtain ⟨h, hh, hcell⟩ := exists_bijOn_link_cells (s := {v}) hT hc hd
  obtain ⟨g, hg, hgh⟩ := exists_symm_space (finite_upperLink hT) hh
  refine ⟨g, hg, fun U hvU ↦ ?_⟩
  have hmeet : dualCell T c {v} ∩ derivedNhd T c U =
      ⋃ w ∈ {w ∈ U | {v, w} ∈ T.faces}, dualCell T c {v, w} := by
    ext y
    simp only [derivedNhd, mem_inter_iff, mem_iUnion₂, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨hyv, w, hw, hyw⟩
      have hpair : ({v} : Finset E) ∪ {w} = {v, w} := (Finset.insert_eq _ _).symm
      obtain ⟨hf, hy⟩ := dualCell_inter_subset hc (Finset.singleton_nonempty v) ⟨hyv, hyw⟩
      exact ⟨w, ⟨hw, hpair ▸ hf⟩, hpair ▸ hy⟩
    · rintro ⟨w, ⟨hw, -⟩, hy⟩
      exact ⟨dualCell_anti (by simp) hy, w, hw, dualCell_anti (by simp) hy⟩
  have hss : ∀ w ∈ U, ({v} : Finset E) ⊂ {v, w} := fun w hw ↦ by
    rw [Finset.pair_comm]
    exact Finset.ssubset_insert fun h ↦ hvU (Finset.mem_singleton.1 h ▸ hw)
  have hsub : dualCell T c {v} ∩ derivedNhd T c U ⊆ (upperLink T c hc {v}).space :=
    hmeet.subset.trans (iUnion₂_subset fun w hw ↦ dualCell_subset_upperLink (hss w hw.1))
  have himg : h '' (dualCell T c {v} ∩ derivedNhd T c U) = derivedNhd (T.link {v}) d U := by
    rw [hmeet, image_iUnion₂]
    refine Subset.antisymm (iUnion₂_subset fun w ⟨hw, hf⟩ ↦ ?_) fun y hy ↦ ?_
    · have hsd : ({v, w} : Finset E) \ {v} = {w} := by
        rw [Finset.insert_eq, Finset.union_sdiff_cancel_left]
        exact Finset.disjoint_singleton.2 fun h ↦ hvU (h ▸ hw)
      rw [hcell _ hf (hss w hw), hsd]
      exact subset_biUnion_of_mem (u := fun w ↦ dualCell (T.link {v}) d {w}) hw
    · obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.1 hy
      obtain ⟨C, hC, ⟨r, hr⟩, hCw, -⟩ := mem_dualCell.1 hyw
      have hl : {w} ∈ (T.link {v}).faces :=
        (T.link {v}).down_closed (hC.1 r hr) (hCw r hr) (Finset.singleton_nonempty w)
      have hf : ({v, w} : Finset E) ∈ T.faces := by
        rw [Finset.insert_eq]
        exact hl.2.2
      have hsd : ({v, w} : Finset E) \ {v} = {w} := by
        rw [Finset.insert_eq, Finset.union_sdiff_cancel_left hl.2.1]
      refine mem_biUnion (show w ∈ {w ∈ U | {v, w} ∈ T.faces} from ⟨hw, hf⟩) ?_
      rwa [hcell _ hf (hss w hw), hsd]
  rw [← himg]
  exact hgh.1.image_image' hsub

/-- In a sphere, a step of a cone ordering keeps the neighbourhood a cell, and the complementary
one is a cell after the step exactly when it is before. -/
theorem exists_cells_step {m : ℕ} (hT : T.faces.Finite) {ψ : (Fin (m + 3) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 2)) T.space) (hc : IsCentreMap T c)
    {V : Set E} {a : E} (hv : {v} ∈ T.faces) (hvV : v ∉ V) (haV : a ∈ V)
    (ha : {a} ∈ (T.link {v}).faces)
    (hcone : ∀ u ∈ (T.link {v}).faces, ↑u ⊆ V → insert a u ∈ (T.link {v}).faces)
    (ih : ∀ d, IsCentreMap (T.link {v}) d → ∀ W, IsConeOrdered (T.link {v}) W →
      (∃ B, IsPLCell m (derivedNhd (T.link {v}) d W) B) ∧
        ∃ B, IsPLCell m (derivedNhd (T.link {v}) d Wᶜ) B) :
    ((∃ B, IsPLCell (m + 1) (derivedNhd T c V) B) →
        ∃ B, IsPLCell (m + 1) (derivedNhd T c (insert v V)) B) ∧
      ((∃ B, IsPLCell (m + 1) (derivedNhd T c Vᶜ) B) ↔
        ∃ B, IsPLCell (m + 1) (derivedNhd T c (insert v V)ᶜ) B) := by
  obtain ⟨φ, hφ⟩ := exists_link_sphere_of_plSphere hT hψ hv
  have hlk := finite_link hT {v}
  obtain ⟨d, hd⟩ := GluingSpines.exists_isCentreMap (T.link {v})
  obtain ⟨g, hg, hgN⟩ := exists_bijOn_meet hT hc hd
  set L := T.link {v}
  -- the traces
  let V₀ : Set E := {w | w ∈ V ∧ {w} ∈ L.faces}
  have hV₀ : derivedNhd L d V = derivedNhd L d V₀ :=
    derivedNhd_congr fun w hw ↦ ⟨fun h ↦ ⟨h, hw⟩, fun h ↦ h.1⟩
  have hV₀c : derivedNhd L d (insert v V)ᶜ = derivedNhd L d V₀ᶜ := derivedNhd_congr fun w hw ↦ by
    have hwv : w ≠ v := fun h ↦ by
      have := hw.2.1
      rw [h] at this
      exact Finset.disjoint_singleton.1 this rfl
    simp [V₀, hwv, hw]
  have hLX : IsPLManifoldSet (m + 1) L.space := fun x hx ↦ by
    obtain ⟨U, f, hf, hxU, -⟩ := exists_interior_chart_of_plSphere hφ hx
    exact ⟨U, f, hf, hxU⟩
  obtain ⟨⟨B₁, hB₁⟩, B₂, hB₂⟩ := ih d hd V₀ (isConeOrdered_of_cone hlk haV ha hcone)
  have hr₁ := rim_derivedNhd_eq hlk hd hLX (plBoundary_eq_empty_of_plSphere hφ) hB₁
  have hr₂ := rim_derivedNhd_eq hlk hd hLX (plBoundary_eq_empty_of_plSphere hφ) hB₂
  rw [compl_compl, inter_comm] at hr₂
  subst hr₁ hr₂
  rw [← hV₀, ← hV₀c] at hB₁ hB₂
  -- carried to the base of the cell
  have hres : ∀ {S : Set E}, S ⊆ L.space → IsPiecewiseAffineBijOn g S (g '' S) := fun hS ↦
    ⟨hg.isPiecewiseAffineOn.mono hS, (hg.bijOn.injOn.mono hS).bijOn_image⟩
  have hins : v ∉ (insert v V)ᶜ := fun h ↦ h (mem_insert v V)
  set H := dualCell T c {v}
  have hA := hB₁.image (hres (derivedNhd_subset_space hd))
  have hA' := hB₂.image (hres (derivedNhd_subset_space hd))
  rw [hgN V hvV] at hA
  rw [hgN _ hins] at hA'
  set A := H ∩ derivedNhd T c V
  set A' := H ∩ derivedNhd T c (insert v V)ᶜ
  set R := g '' (derivedNhd L d V ∩ derivedNhd L d (insert v V)ᶜ)
  have hAA' : A ∩ A' = R := by
    rw [show A = g '' derivedNhd L d V from (hgN V hvV).symm,
      show A' = g '' derivedNhd L d (insert v V)ᶜ from (hgN _ hins).symm]
    exact (hg.bijOn.injOn.image_inter (derivedNhd_subset_space hd)
      (derivedNhd_subset_space hd)).symm
  have hW : IsPLCell (m + 1) H (A ∪ A') := by
    have h := isPLCell_dualCell hT hc hv hφ
    rwa [show (upperLink T c hc {v}).space = A ∪ A' by
      rw [← hg.bijOn.image_eq, ← derivedNhd_union_compl hd (V := V₀), image_union, ← hV₀, ← hV₀c,
        hgN V hvV, hgN _ hins]] at h
  have hX : IsPLManifoldSet (m + 2) T.space := fun x hx ↦ by
    obtain ⟨U, f, hf, hxU, -⟩ := exists_interior_chart_of_plSphere hψ hx
    exact ⟨U, f, hf, hxU⟩
  have hbd : ∀ U : Set E, v ∉ U → H ∩ derivedNhd T c U ⊆ plBoundary (m + 2) (derivedNhd T c U) :=
    fun U hvU y hy ↦ (inter_subset_plBoundary_derivedNhd hT hc hX).1
      ⟨hy.2, subset_biUnion_of_mem (u := fun w ↦ dualCell T c {w}) (show v ∈ Uᶜ from hvU) hy.1⟩
  have h₁ := exists_isPLCell_union_iff (isCompactPolyhedron_derivedNhd (c := c) (V := V) hT)
    hW hA hA' hAA' (inter_comm _ _) (hbd V hvV)
  have h₂ := exists_isPLCell_union_iff
    (isCompactPolyhedron_derivedNhd (c := c) (V := (insert v V)ᶜ) hT)
    (A := A') (A' := A) (union_comm A A' ▸ hW) hA' hA (inter_comm A' A ▸ hAA')
    (inter_comm _ _) (hbd _ hins)
  rw [union_comm, ← derivedNhd_insert] at h₁ h₂
  rw [show insert v (insert v V)ᶜ = Vᶜ by
    ext w
    by_cases h : w = v <;> simp [h, hvV]] at h₂
  exact ⟨h₁.1, h₂.symm⟩

end HandleCalculus
