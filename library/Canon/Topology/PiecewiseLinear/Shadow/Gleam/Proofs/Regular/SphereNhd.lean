/-
Derived neighbourhoods of cone-ordered sets in spheres.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.CircleStep
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Transfer
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Derived neighbourhoods of cone-ordered sets in spheres

In a piecewise-linear sphere the derived neighbourhood of a cone-ordered set of vertices and that
of the other vertices are cells, and their boundary is their common part.

The proof is by induction on the dimension.  A step of an ordering does not matter for the
complementary neighbourhood, so all vertices are alike and it is enough to know one vertex in one
triangulation whose complement is a cell: in the boundary of a simplex the other vertices make a
cone.

## Main results

* `HandleCalculus.exists_cells_of_plSphere`: the cells.
* `HandleCalculus.isPLCell_derivedNhd`: with their boundary.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.StandardSimplex Canon
  Canon.Ends Topology

namespace HandleCalculus

universe u

/-- The property of the complexes on spheres of one dimension that a step of a cone ordering keeps
the neighbourhood a cell and does not matter for the complementary one. -/
def HasCellSteps (m : ℕ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (T : SimplicialComplex ℝ E) (c : Finset E → E) (ψ : (Fin (m + 2) → ℝ) → E) (v a : E)
    (V : Set E), T.faces.Finite → IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space →
    IsCentreMap T c → {v} ∈ T.faces → v ∉ V → a ∈ V → {a} ∈ (T.link {v}).faces →
    (∀ u ∈ (T.link {v}).faces, ↑u ⊆ V → insert a u ∈ (T.link {v}).faces) →
    ((∃ B, IsPLCell m (derivedNhd T c V) B) →
        ∃ B, IsPLCell m (derivedNhd T c (insert v V)) B) ∧
      ((∃ B, IsPLCell m (derivedNhd T c Vᶜ) B) ↔
        ∃ B, IsPLCell m (derivedNhd T c (insert v V)ᶜ) B)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {T : SimplicialComplex ℝ E} {c : Finset E → E} {m : ℕ}
  {ψ : (Fin (m + 2) → ℝ) → E}

/-- With these steps the neighbourhood of a cone-ordered set is a cell. -/
theorem HasCellSteps.exists_cell (hstep : HasCellSteps.{u} m) (hT : T.faces.Finite)
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space) (hc : IsCentreMap T c) {V : Set E}
    (hV : IsConeOrdered T V) : ∃ B, IsPLCell m (derivedNhd T c V) B := by
  induction hV with
  | single hv =>
    obtain ⟨φ, hφ⟩ := exists_link_sphere_of_plSphere hT hψ hv
    exact ⟨_, by simpa [derivedNhd] using isPLCell_dualCell hT hc hv hφ⟩
  | insert _ hv hvV haV ha hcone ih =>
    exact (hstep E T c ψ _ _ _ hT hψ hc hv hvV haV ha hcone).1 ih

/-- With these steps the complementary neighbourhoods of the two ends of an edge are alike. -/
theorem HasCellSteps.compl_cell_of_edge (hstep : HasCellSteps.{u} m) (hT : T.faces.Finite)
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space) (hc : IsCentreMap T c) {x y : E}
    (hxy : x ≠ y) (he : ({x, y} : Finset E) ∈ T.faces)
    (h : ∃ B, IsPLCell m (derivedNhd T c {x}ᶜ) B) :
    ∃ B, IsPLCell m (derivedNhd T c {y}ᶜ) B := by
  have key : ∀ {x y : E}, x ≠ y → ({x, y} : Finset E) ∈ T.faces →
      ((∃ B, IsPLCell m (derivedNhd T c {x}ᶜ) B) ↔
        ∃ B, IsPLCell m (derivedNhd T c ({y, x} : Set E)ᶜ) B) := fun {x y} hxy he ↦ by
    have hx : {x} ∈ T.faces := T.down_closed he (by simp) (Finset.singleton_nonempty x)
    have hy : {y} ∈ T.faces := T.down_closed he (by simp) (Finset.singleton_nonempty y)
    refine (hstep E T c ψ y x {x} hT hψ hc hy (Ne.symm hxy) (mem_singleton x)
      ⟨hx, Finset.disjoint_singleton.2 (Ne.symm hxy),
        by rwa [← Finset.insert_eq, Finset.pair_comm]⟩ fun u hu hux ↦ ?_).2
    obtain ⟨z, hz⟩ := (T.link {y}).nonempty_of_mem_faces hu
    obtain rfl : z = x := hux hz
    rwa [Finset.insert_eq_of_mem hz]
  rw [key hxy he, pair_comm, ← key (Ne.symm hxy) (by rwa [Finset.pair_comm])] at h
  exact h

/-- With these steps the neighbourhood of all vertices but one is a cell. -/
theorem HasCellSteps.compl_cell (hstep : HasCellSteps.{u} m) (hT : T.faces.Finite)
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space) (hc : IsCentreMap T c) {v : E}
    (hv : {v} ∈ T.faces) : ∃ B, IsPLCell m (derivedNhd T c {v}ᶜ) B := by
  classical
  -- the boundary of a simplex
  let up : (Fin (m + 3) → ℝ) ≃ₗ[ℝ] ULift.{u} (Fin (m + 3) → ℝ) := ULift.moduleEquiv.symm
  let F := ULift.{u} (Fin (m + 3) → ℝ)
  have : FiniteDimensional ℝ F := up.finiteDimensional
  let s : Finset F := (verts (m + 2)).image up
  have hs : AffineIndependent ℝ ((↑) : s → F) := by
    have h := ((affineIndependent_verts (m + 2)).map' up.toLinearMap.toAffineMap up.injective).range
    refine h.mono fun z hz ↦ ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨⟨w, hw⟩, rfl⟩
  have hcard : s.card = m + 3 := by
    rw [Finset.card_image_of_injective _ up.injective, card_verts]
  let M : SimplicialComplex ℝ F := properFaceComplex s hs
  have hM : M.faces.Finite := finite_properFaceComplex
  obtain ⟨φ, hφ⟩ := exists_bijOn_plSphere hM
    (isCombinatorialSphere_properFaceComplex (n := m + 1) hs hcard)
  obtain ⟨b, hb, a, ha, hab⟩ : ∃ b ∈ s, ∃ a ∈ s, a ≠ b := by
    obtain ⟨b, hb, a, ha, h⟩ := Finset.one_lt_card.1 (show 1 < s.card by omega)
    exact ⟨b, hb, a, ha, Ne.symm h⟩
  have hsing : ∀ z ∈ s, ({z} : Finset F) ∈ M.faces := fun z hz ↦
    ⟨Finset.singleton_nonempty z, Finset.singleton_subset_iff.2 hz, fun h ↦ by
      have := congrArg Finset.card h
      rw [Finset.card_singleton] at this
      omega⟩
  obtain ⟨d, hd⟩ := GluingSpines.exists_isCentreMap M
  have hmodel : ∃ B, IsPLCell m (derivedNhd M d ({b} : Set F)ᶜ) B := by
    have hcone := isConeOrdered_of_cone hM (V := ({b} : Set F)ᶜ) (a := a) hab (hsing a ha)
      fun u ⟨hne, hus, _⟩ hub ↦ ⟨Finset.insert_nonempty a u, Finset.insert_subset ha hus,
        fun h ↦ by
          rcases Finset.mem_insert.1 (h.symm ▸ hb : b ∈ insert a u) with h' | h'
          · exact hab h'.symm
          · exact hub h' rfl⟩
    rw [derivedNhd_congr (V' := {w : F | w ∈ ({b} : Set F)ᶜ ∧ {w} ∈ M.faces})
      fun w hw ↦ ⟨fun h ↦ ⟨h, hw⟩, fun h ↦ h.1⟩]
    exact hstep.exists_cell hM hφ hd hcone
  -- carried to the complex through common subdivisions
  obtain ⟨r, hr, -⟩ := exists_symm_space (exists_complex_plSphere (m + 1)).choose_spec.1
    ((exists_complex_plSphere (m + 1)).choose_spec.2.symm ▸ hψ)
  rw [(exists_complex_plSphere (m + 1)).choose_spec.2] at hr
  obtain ⟨T₁, M₁, hT₁, hM₁, hsubT, hsubM, hfaces, -⟩ :=
    GluingSpines.exists_common_subdivisions hT hM (hφ.comp hr)
  have hbM₁ : {b} ∈ M₁.faces := singleton_mem_of_isSubdivision hsubM (hsing b hb)
  obtain ⟨x, hxs, hxe⟩ := hfaces.subset hbM₁
  obtain ⟨w, hw, hwe⟩ := Finset.mem_image.1 (hxe.symm ▸ Finset.mem_singleton_self b)
  have hw₁ : {w} ∈ T₁.faces :=
    T₁.down_closed hxs (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)
  have hinj : InjOn (φ ∘ r) T₁.vertices := fun z hz z' hz' h ↦
    (hφ.comp hr).bijOn.injOn
      (hsubT.space_eq ▸ T₁.convexHull_subset_space hz (subset_convexHull ℝ _ (by simp)))
      (hsubT.space_eq ▸ T₁.convexHull_subset_space hz' (subset_convexHull ℝ _ (by simp))) h
  obtain ⟨c₁, hc₁⟩ := GluingSpines.exists_isCentreMap T₁
  obtain ⟨d₁, hd₁⟩ := GluingSpines.exists_isCentreMap M₁
  obtain ⟨g, hg⟩ := exists_bijOn_compl_subdivision hM hM₁ hsubM hd hd₁ (hsing b hb) hbM₁
  obtain ⟨k, hk⟩ := exists_bijOn_compl_image hT₁ hc₁ hd₁ hinj hfaces hw₁
  rw [hwe] at hk
  have hb₁ : ∃ B, IsPLCell m (derivedNhd T₁ c₁ {w}ᶜ) B := by
    obtain ⟨B, hB⟩ := hmodel
    obtain ⟨L, hL, hLs⟩ := isCompactPolyhedron_derivedNhd (c := d₁) (V := ({b} : Set F)ᶜ) hM₁
    obtain ⟨g', hg', -⟩ := exists_symm_space hL (hLs.symm ▸ hg)
    rw [hLs] at hg'
    obtain ⟨L', hL', hLs'⟩ := isCompactPolyhedron_derivedNhd (c := c₁) (V := {w}ᶜ) hT₁
    obtain ⟨k', hk', -⟩ := exists_symm_space hL' (hLs'.symm ▸ hk)
    rw [hLs'] at hk'
    exact ⟨_, (hB.image hg').image hk'⟩
  -- all vertices are alike
  have hψ₁ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T₁.space := hsubT.space_eq.symm ▸ hψ
  have hconn : IsPreconnected T₁.space := by
    rw [← hψ₁.bijOn.image_eq]
    refine IsPreconnected.image ?_ _ hψ₁.isPiecewiseAffineOn.1
    rw [plSphere_eq_sphere]
    refine isPreconnected_sphere ?_ _ _
    rw [rank_fun']
    exact_mod_cast (show 1 < Fintype.card (Fin (m + 2)) by simp)
  have hv₁ : {v} ∈ T₁.faces := singleton_mem_of_isSubdivision hsubT hv
  have hall : ∀ {z}, Relation.ReflTransGen (fun x y ↦ x ≠ y ∧ ({x, y} : Finset E) ∈ T₁.faces) w z →
      ∃ B, IsPLCell m (derivedNhd T₁ c₁ {z}ᶜ) B := fun h ↦ by
    induction h with
    | refl => exact hb₁
    | tail _ he ih => exact hstep.compl_cell_of_edge hT₁ hψ₁ hc₁ he.1 he.2 ih
  obtain ⟨B, hB⟩ := hall (reflTransGen_edge hT₁ hconn hw₁ hv₁)
  obtain ⟨h, hh⟩ := exists_bijOn_compl_subdivision hT hT₁ hsubT hc hc₁ hv hv₁
  exact ⟨_, hB.image hh⟩

/-- With these steps both neighbourhoods of a cone-ordered set are cells. -/
theorem HasCellSteps.exists_cells (hstep : HasCellSteps.{u} m) (hT : T.faces.Finite)
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space) (hc : IsCentreMap T c) {V : Set E}
    (hV : IsConeOrdered T V) : (∃ B, IsPLCell m (derivedNhd T c V) B) ∧
      ∃ B, IsPLCell m (derivedNhd T c Vᶜ) B := by
  refine ⟨hstep.exists_cell hT hψ hc hV, ?_⟩
  induction hV with
  | single hv => exact hstep.compl_cell hT hψ hc hv
  | insert _ hv hvV haV ha hcone ih =>
    exact (hstep E T c ψ _ _ _ hT hψ hc hv hvV haV ha hcone).2.1 ih

/-- The steps hold in all dimensions. -/
theorem hasCellSteps (m : ℕ) : HasCellSteps.{u} m := by
  induction m with
  | zero =>
    intro E _ _ _ _ T c ψ v a V hT hψ hc hv hvV haV ha hcone
    exact exists_cells_step_circle hT hψ hc hv hvV haV ha hcone
  | succ k ih =>
    intro E _ _ _ _ T c ψ v a V hT hψ hc hv hvV haV ha hcone
    obtain ⟨φ, hφ⟩ := exists_link_sphere_of_plSphere hT hψ hv
    exact exists_cells_step hT hψ hc hv hvV haV ha hcone fun d hd W hW ↦
      ih.exists_cells (finite_link hT {v}) hφ hd hW

/-- In a sphere both neighbourhoods of a cone-ordered set are cells. -/
theorem exists_cells_of_plSphere (hT : T.faces.Finite)
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space) (hc : IsCentreMap T c) {V : Set E}
    (hV : IsConeOrdered T V) : (∃ B, IsPLCell m (derivedNhd T c V) B) ∧
      ∃ B, IsPLCell m (derivedNhd T c Vᶜ) B :=
  (hasCellSteps m).exists_cells hT hψ hc hV

/-- **Derived neighbourhoods in a sphere.**  The neighbourhood of a cone-ordered set of vertices
and that of the others are cells bounded by their common part. -/
theorem isPLCell_derivedNhd (hT : T.faces.Finite)
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere (m + 1)) T.space) (hc : IsCentreMap T c) {V : Set E}
    (hV : IsConeOrdered T V) :
    IsPLCell m (derivedNhd T c V) (derivedNhd T c V ∩ derivedNhd T c Vᶜ) ∧
      IsPLCell m (derivedNhd T c Vᶜ) (derivedNhd T c V ∩ derivedNhd T c Vᶜ) := by
  have hX : IsPLManifoldSet (m + 1) T.space := fun x hx ↦ by
    obtain ⟨U, f, hf, hxU, -⟩ := exists_interior_chart_of_plSphere hψ hx
    exact ⟨U, f, hf, hxU⟩
  have he := plBoundary_eq_empty_of_plSphere hψ
  obtain ⟨⟨B, hB⟩, B', hB'⟩ := exists_cells_of_plSphere hT hψ hc hV
  have h := rim_derivedNhd_eq hT hc hX he hB
  have h' := rim_derivedNhd_eq hT hc hX he hB'
  rw [compl_compl, inter_comm] at h'
  exact ⟨h ▸ hB, h' ▸ hB'⟩

end HandleCalculus
