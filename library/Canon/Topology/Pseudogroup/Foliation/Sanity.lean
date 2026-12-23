import Canon.Topology.Pseudogroup.Foliation
import Canon.Lemmas.Topology.Pseudogroup.Foliation
import Canon.Topology.Pseudogroup.Manifold.Sanity
import Canon.Geometry.Manifold.Foliation.Hyperbolic
import Canon.Geometry.GX.Structure
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for foliations with a transverse structure

The pseudogroup on the product: a product of homeomorphisms between open subsets belongs to it
exactly when its second factor belongs to `H`; its members send slices into slices; the shear of
the plane belongs to it, the exchange of the coordinates never does, and the vertical doubling
does not for the translations of the line.

The charts of a structure: they cover the space, their transition maps belong to the
pseudogroup, and they form the largest atlas of the class.

Foliations: two charts cut the same pieces of leaves near each point; in the setting of the
source, with leaves modelled on `ℝⁿ⁻ᵏ` and `N` a manifold of dimension `k`, a foliated space is
a manifold of dimension `n`; the charts of the product
foliation are the members of the pseudogroup on the product, and they give `H` back; the plane
with the atlas of the vertical shifts, which defines the product foliation by the horizontal
lines, and the product of the line with the hyperbolic plane, a hyperbolic foliation; no
foliation for the pseudogroup of the empty maps, and none with the identity and the exchange
of the coordinates among its charts.

The pseudogroup of the restrictions of a group: it contains the restrictions of the elements
and is the smallest such pseudogroup; the doubling of the line is not locally a translation, and
no foliation of the plane with the translations across the leaves has the identity and the
vertical doubling among its charts; the transverse maps of two charts differ near each point by
an element of the group; a structure modelled on `E × N` with a group acting through the second
coordinate gives a foliation.
-/

namespace Topology.Pseudogroup

open Topology Set Filter OpenPartialHomeomorph Topology.PseudogroupSanity
  Topology.PseudogroupManifoldSanity

/-! ### The pseudogroup on the product -/

section Foliated

variable {N : Type*} [TopologicalSpace N] {E : Type*} [TopologicalSpace E]

/-- The product of a homeomorphism between nonempty open subsets of `E` with a homeomorphism `g`
between open subsets of `N` belongs to the pseudogroup on `E × N` exactly when `g` belongs to
`H`: the pseudogroup on the product gives `H` back. -/
theorem prod_mem_foliated_iff {H : Pseudogroup N} {f : OpenPartialHomeomorph E E}
    (hf : f.source.Nonempty) {g : OpenPartialHomeomorph N N} :
    f.prod g ∈ foliated E H ↔ g ∈ H := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hf
    refine mem_of_forall_exists_restr_mem H g fun y hy => ?_
    obtain ⟨g', hg', hy', e⟩ := h (x₀, y) ⟨hx₀, hy⟩
    have e' : ∀ᶠ y' in 𝓝 y, g y' = g' y' :=
      (Continuous.prodMk_right x₀).continuousAt.eventually e
    obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1
      (e'.and ((g.open_source.eventually_mem hy).and (g'.open_source.eventually_mem hy')))
    refine ⟨W, hWo, hyW, H.eqOnSource _ (H.restr g' hg' W hWo fun w hw => (hW w hw).2.2) _
      (show EqOnSource _ _ from ⟨?_, fun w hw => ?_⟩)⟩
    · rw [restr_source' _ _ hWo, restr_source' _ _ hWo,
        inter_eq_right.2 fun w hw => (hW w hw).2.1, inter_eq_right.2 fun w hw => (hW w hw).2.2]
    · rw [restr_source' _ _ hWo] at hw
      exact (hW w hw.2).1
  · intro hg z hz
    exact ⟨g, hg, hz.2, Eventually.of_forall fun _ => rfl⟩

/-- Near each point of its domain, a member of the pseudogroup on the product sends the points
of a slice `E × {y}` into one slice. -/
theorem exists_forall_snd_eq_of_mem_foliated {H : Pseudogroup N}
    {φ : OpenPartialHomeomorph (E × N) (E × N)} (hφ : φ ∈ foliated E H) {z : E × N}
    (hz : z ∈ φ.source) :
    ∃ U ∈ 𝓝 z, ∀ q ∈ U, ∀ q' ∈ U, q.2 = q'.2 → (φ q).2 = (φ q').2 := by
  obtain ⟨g, -, -, e⟩ := hφ z hz
  exact ⟨_, e, fun q hq q' hq' h => by
    rw [show (φ q).2 = g q.2 from hq, show (φ q').2 = g q'.2 from hq', h]⟩

/-- The shear `(x, y) ↦ (x + y, y)` of the plane. -/
def shear : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1 + q.2, q.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The shear of the plane belongs to the pseudogroup on the product: the first coordinate of
a member may depend on both coordinates. -/
theorem shear_mem_foliated {H : Pseudogroup ℝ} (h : OpenPartialHomeomorph.refl ℝ ∈ H) :
    shear.toOpenPartialHomeomorph ∈ foliated ℝ H :=
  fun _ _ => ⟨_, h, mem_univ _, Eventually.of_forall fun _ => rfl⟩

/-- The exchange of the two coordinates of the plane does not belong to the pseudogroup on the
product, whatever `H` is: its second coordinate depends on the first. -/
theorem prodComm_not_mem_foliated (H : Pseudogroup ℝ) :
    (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph ∉ foliated ℝ H := by
  intro h
  obtain ⟨g, -, -, e⟩ := h (0, 0) (mem_univ _)
  have e' : ∀ᶠ t in 𝓝 (0 : ℝ), t = g 0 :=
    (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually e
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 e'
  have h0 : (0 : ℝ) = g 0 := hball (by rw [dist_self]; exact hε)
  have h1 : ε / 2 = g 0 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  linarith

end Foliated

/-! ### The charts of a structure -/

section Charts

variable {H : Type*} [TopologicalSpace H] {X : Type*} [TopologicalSpace X] {G : Pseudogroup H}

/-- The charts of a foliation cover the space, and the transition map between two of them
belongs to the pseudogroup on the product: locally it has the shape
`(x, y) ↦ (f (x, y), g y)` with `g` in `H`. -/
theorem Foliation.exists_mem_charts_and_symm_trans_mem {N : Type*} [TopologicalSpace N]
    {E : Type*} [TopologicalSpace E] {H : Pseudogroup N} (F : Foliation E H X) :
    (∀ x : X, ∃ φ ∈ F.charts, x ∈ φ.source) ∧
      ∀ φ ∈ F.charts, ∀ ψ ∈ F.charts, φ.symm.trans ψ ∈ foliated E H :=
  ⟨F.exists_mem_charts, fun _ hφ _ hψ => F.symm_trans_mem hφ hψ⟩

/-- The charts of a structure form an atlas of its class, the largest one. -/
theorem Manifold.exists_atlas_charts_eq (F : G.Manifold X) :
    ∃ A : G.Atlas X, Quot.mk _ A = F.atlasClass ∧ A.charts = F.charts := by
  obtain ⟨B, hB⟩ := Quot.exists_rep F.atlasClass
  refine ⟨⟨F.charts, F.exists_mem_charts, fun φ hφ ψ hψ => F.symm_trans_mem hφ hψ⟩, ?_, rfl⟩
  rw [← hB]
  refine Quot.sound ?_
  rintro φ (hφ | hφ) ψ (hψ | hψ)
  · exact F.symm_trans_mem hφ hψ
  · exact F.symm_trans_mem hφ ⟨B, hB, hψ⟩
  · exact F.symm_trans_mem ⟨B, hB, hφ⟩ hψ
  · exact F.symm_trans_mem ⟨B, hB, hφ⟩ ⟨B, hB, hψ⟩

end Charts

/-! ### Foliations -/

section Foliations

variable {N : Type*} [TopologicalSpace N] {E : Type*} [TopologicalSpace E] {M : Type*}
  [TopologicalSpace M]

/-- Near each point where two charts of a foliation overlap, the points that one chart sends
into one slice `E × {y}` are those that the other sends into one slice: the pieces of the leaves
in a chart do not depend on the chart. -/
theorem Foliation.exists_forall_snd_eq_iff {H : Pseudogroup N} (F : Foliation E H M)
    {φ ψ : OpenPartialHomeomorph M (E × N)} (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {x : M}
    (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U, (φ y).2 = (φ y').2 ↔ (ψ y).2 = (ψ y').2 := by
  have hz : φ x ∈ (φ.symm.trans ψ).source := by
    rw [trans_source, symm_source]
    exact ⟨φ.map_source hx.1, by rw [mem_preimage, φ.left_inv hx.1]; exact hx.2⟩
  obtain ⟨g, -, hzg, e⟩ := F.symm_trans_mem hφ hψ (φ x) hz
  have h1 : ∀ᶠ y in 𝓝 x, (ψ y).2 = g (φ y).2 ∧ (φ y).2 ∈ g.source := by
    filter_upwards [(φ.continuousAt hx.1).eventually e, φ.open_source.mem_nhds hx.1,
      (continuous_snd.continuousAt.comp (φ.continuousAt hx.1)).eventually
        (g.open_source.eventually_mem hzg)] with y hy hy' hy''
    refine ⟨?_, hy''⟩
    rw [← hy, coe_trans, Function.comp_apply, φ.left_inv hy']
  refine ⟨_, h1, fun y hy y' hy' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hy.1, hy'.1, h]
  · rw [hy.1, hy'.1] at h
    exact g.injOn hy.2 hy'.2 h

/-- In the setting of the source a foliated space is a manifold: when the leaves are modelled on
`ℝⁿ⁻ᵏ`, with `k ≤ n`, and `N` is a manifold of dimension `k`, with charts in `ℝᵏ`, a space `M`
with an `H`-foliation is a manifold of dimension `n`: it is a Hausdorff space with a countable
basis in which every point has a neighbourhood that is homeomorphic to an open subset of
`ℝⁿ`. -/
theorem Foliation.exists_openPartialHomeomorph_euclideanSpace {n k : ℕ} (hk : k ≤ n)
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) N] {H : Pseudogroup N}
    (F : Foliation (EuclideanSpace ℝ (Fin (n - k))) H M) :
    T2Space M ∧ SecondCountableTopology M ∧
      ∀ x : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ ψ.source := by
  refine ⟨F.t2Space, F.secondCountableTopology, fun x => ?_⟩
  obtain ⟨φ, -, hx⟩ := Manifold.exists_mem_charts F x
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, Nat.sub_add_cancel hk]
  refine ⟨(φ.trans ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (n - k)))).prod
    (chartAt (EuclideanSpace ℝ (Fin k)) (φ x).2))).trans
    (ContinuousLinearEquiv.ofFinrankEq hrank).toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ, OpenPartialHomeomorph.trans_source]
  exact ⟨hx, ⟨mem_univ _, mem_chart_source _ _⟩⟩

/-- The charts of the product foliation are the homeomorphisms between open subsets of `E × N`
that belong to the pseudogroup on the product. -/
theorem Foliation.mem_charts_product_iff (H : Pseudogroup N)
    (h : OpenPartialHomeomorph.refl N ∈ H) [T2Space (E × N)]
    [SecondCountableTopology (E × N)] (φ : OpenPartialHomeomorph (E × N) (E × N)) :
    φ ∈ (Foliation.product E H h).charts ↔ φ ∈ foliated E H := by
  constructor
  · intro hφ
    have h1 := (Foliation.product E H h).symm_trans_mem
      (Foliation.refl_mem_charts_product H h) hφ
    rwa [refl_symm, refl_trans] at h1
  · intro hφ
    refine Foliation.mem_charts_product H h (S := {OpenPartialHomeomorph.refl (E × N), φ})
      (Or.inl rfl) ?_ (Or.inr rfl)
    rintro χ (rfl | rfl) ψ (rfl | rfl)
    · rw [refl_symm, refl_trans]
      exact refl_mem_foliated h
    · rwa [refl_symm, refl_trans]
    · rw [trans_refl]
      exact (foliated E H).symm _ hφ
    · exact (foliated E H).comp _ hφ _ ((foliated E H).symm _ hφ)

/-- The product of a homeomorphism between nonempty open subsets of `E` with a homeomorphism `g`
between open subsets of `N` is a chart of the product foliation exactly when `g` belongs to `H`:
the charts of the product foliation give `H` back. -/
theorem Foliation.prod_mem_charts_product_iff {H : Pseudogroup N}
    (h : OpenPartialHomeomorph.refl N ∈ H) [T2Space (E × N)] [SecondCountableTopology (E × N)]
    {f : OpenPartialHomeomorph E E} (hf : f.source.Nonempty) {g : OpenPartialHomeomorph N N} :
    f.prod g ∈ (Foliation.product E H h).charts ↔ g ∈ H :=
  (Foliation.mem_charts_product_iff H h _).trans (prod_mem_foliated_iff hf)

/-- The shear of the plane is a chart of the product foliation by the horizontal lines. -/
theorem Foliation.shear_mem_charts_product {H : Pseudogroup ℝ}
    (h : OpenPartialHomeomorph.refl ℝ ∈ H) :
    shear.toOpenPartialHomeomorph ∈ (Foliation.product ℝ H h).charts :=
  (Foliation.mem_charts_product_iff H h _).2 (shear_mem_foliated h)

/-- The product of the line with the hyperbolic plane, foliated by the lines `ℝ × {y}` with the
local isometries of the hyperbolic plane across the leaves: a hyperbolic foliation of
codimension `2` with one chart. -/
noncomputable def hyperbolicProduct :
    Foliation ℝ (ofStructureGroupoid (SpaceForm.localIsometries 2))
      (ℝ × SpaceForm.quadricSheet .neg 2) :=
  Foliation.product ℝ _ (refl_mem_ofStructureGroupoid _)

/-- A nonempty space has no foliation for the pseudogroup of the maps with empty domain, which
allows no transition map. -/
theorem isEmpty_atlas_emptyMaps [Nonempty M] : IsEmpty ((foliated E (emptyMaps N)).Atlas M) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨φ, hφ, hx⟩ := Atlas.cover A x
  have hz : φ x ∈ (φ.symm.trans φ).source := by
    rw [trans_source, symm_source]
    exact ⟨φ.map_source hx, by rw [mem_preimage, φ.left_inv hx]; exact hx⟩
  obtain ⟨g, hg, hzg, -⟩ := Atlas.compatible A hφ hφ (φ x) hz
  rw [show g.source = ∅ from hg] at hzg
  exact hzg

/-- No atlas of a foliation of the plane contains both the identity and the exchange of the two
coordinates: the exchange does not send horizontal lines into horizontal lines. -/
theorem not_exists_atlas_refl_prodComm (H : Pseudogroup ℝ) :
    ¬ ∃ A : (foliated ℝ H).Atlas (ℝ × ℝ), OpenPartialHomeomorph.refl (ℝ × ℝ) ∈ A.charts ∧
      (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph ∈ A.charts := by
  rintro ⟨A, h1, h2⟩
  have h := Atlas.compatible A h1 h2
  rw [refl_symm, refl_trans] at h
  exact prodComm_not_mem_foliated H h

/-- A nonempty space has no foliation whose transverse structure is given by the pseudogroup
of the maps with empty domain. -/
theorem Foliation.isEmpty_emptyMaps [Nonempty M] : IsEmpty (Foliation E (emptyMaps N) M) :=
  ⟨fun F => by
    obtain ⟨A, -⟩ := Quot.exists_rep F.atlasClass
    exact isEmpty_atlas_emptyMaps.elim A⟩

/-- No foliation of the plane has both the identity and the exchange of the two coordinates
among its charts, whatever the transverse pseudogroup. -/
theorem Foliation.prodComm_not_mem_charts (H : Pseudogroup ℝ) (F : Foliation ℝ H (ℝ × ℝ))
    (h : OpenPartialHomeomorph.refl (ℝ × ℝ) ∈ F.charts) :
    (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph ∉ F.charts := fun h' => by
  have h1 := F.symm_trans_mem h h'
  rw [refl_symm, refl_trans] at h1
  exact prodComm_not_mem_foliated H h1

end Foliations

/-! ### The pseudogroup of the restrictions of a group -/

section Restrictions

variable {J N E M M' : Type*} [Group J] [TopologicalSpace N] [MulAction J N] [TopologicalSpace E]
  [TopologicalSpace M] [TopologicalSpace M']

/-- When the group acts by homeomorphisms, the restriction of each of its elements to an open
set belongs to the pseudogroup of its restrictions. -/
theorem restr_smul_mem_restrictions [ContinuousConstSMul J N] (g : J) (W : Set N) :
    (Homeomorph.smul g).toOpenPartialHomeomorph.restr W ∈ restrictions J N :=
  fun _ _ => ⟨g, Eventually.of_forall fun _ => rfl⟩

/-- When the group acts by homeomorphisms, the pseudogroup of its restrictions is the smallest
pseudogroup that contains its elements. -/
theorem restrictions_subset [ContinuousConstSMul J N] (G : Pseudogroup N)
    (h : ∀ g : J, (Homeomorph.smul g).toOpenPartialHomeomorph ∈ G) :
    (restrictions J N).members ⊆ G.members := by
  intro f hf
  refine mem_of_forall_exists_restr_mem G f fun y hy => ?_
  obtain ⟨g, e⟩ := hf y hy
  obtain ⟨W, hW, hWo, hyW⟩ := eventually_nhds_iff.1 (e.and (f.open_source.eventually_mem hy))
  refine ⟨W, hWo, hyW, G.eqOnSource _ (restr_mem G (h g) hWo) _
    (show EqOnSource _ _ from ⟨?_, fun w hw => ?_⟩)⟩
  · rw [restr_source' _ _ hWo, restr_source' _ _ hWo, inter_eq_right.2 fun w hw => (hW w hw).2,
      Homeomorph.toOpenPartialHomeomorph_source, univ_inter]
  · rw [restr_source' _ _ hWo] at hw
    exact (hW w hw.2).1

/-- The doubling of the line is not locally a translation: it does not belong to the pseudogroup
of the restrictions of the translations. -/
theorem mulLeft_two_not_mem_restrictions :
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph ∉
      restrictions (Multiplicative ℝ) ℝ := by
  intro h
  obtain ⟨g, e⟩ := h 0 (mem_univ _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 e
  have h0 : (2 : ℝ) * 0 = Multiplicative.toAdd g + 0 := hball (by rw [dist_self]; exact hε)
  have h1 : (2 : ℝ) * (ε / 2) = Multiplicative.toAdd g + ε / 2 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  linarith

/-- The map `(x, y) ↦ (x, 2 * y)` of the plane does not belong to the pseudogroup on the
product for the pseudogroup of the translations of the line, although its second coordinate
depends on the second coordinate only. -/
theorem prod_mulLeft_two_not_mem_foliated :
    (OpenPartialHomeomorph.refl ℝ).prod
      (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph ∉
        foliated ℝ (restrictions (Multiplicative ℝ) ℝ) :=
  fun h => mulLeft_two_not_mem_restrictions ((prod_mem_foliated_iff ⟨0, mem_univ _⟩).1 h)

/-- No foliation of the plane with the translations of the line across the leaves has both the
identity and the map `(x, y) ↦ (x, 2 * y)` among its charts: the transition map between them
does not follow a translation of the line. -/
theorem Foliation.prod_mulLeft_two_not_mem_charts
    (F : Foliation ℝ (restrictions (Multiplicative ℝ) ℝ) (ℝ × ℝ))
    (h : OpenPartialHomeomorph.refl (ℝ × ℝ) ∈ F.charts) :
    (OpenPartialHomeomorph.refl ℝ).prod
      (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph ∉ F.charts := fun h' => by
  have h1 := F.symm_trans_mem h h'
  rw [refl_symm, refl_trans] at h1
  exact prod_mulLeft_two_not_mem_foliated h1

/-- The plane foliated by the horizontal lines, with the translations of the line across the
leaves: the atlas of all the vertical shifts `(x, y) ↦ (x, y + c)`. -/
def verticalShifts : (foliated ℝ (restrictions (Multiplicative ℝ) ℝ)).Atlas (ℝ × ℝ) :=
  ⟨{φ | ∃ c : ℝ, φ = ((Homeomorph.refl ℝ).prodCongr
      (Homeomorph.addRight c)).toOpenPartialHomeomorph},
    fun x => ⟨_, ⟨0, rfl⟩, mem_univ x⟩, by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩ z -
      refine ⟨((Homeomorph.addRight c).symm.trans
        (Homeomorph.addRight c')).toOpenPartialHomeomorph, fun y _ => ?_, mem_univ _,
        Eventually.of_forall fun _ => rfl⟩
      refine ⟨Multiplicative.ofAdd (-c + c'), Eventually.of_forall fun y' => ?_⟩
      show y' + -c + c' = -c + c' + y'
      ring⟩

/-- The atlas of the vertical shifts of the plane defines the product foliation by the
horizontal lines. -/
theorem toManifold_verticalShifts :
    verticalShifts.toManifold =
      Foliation.product ℝ (restrictions (Multiplicative ℝ) ℝ) refl_mem_restrictions := by
  refine (Atlas.toManifold_eq_iff _ _).2 fun φ hφ ψ hψ => ?_
  have key : ∀ χ ∈ verticalShifts.charts ∪ {OpenPartialHomeomorph.refl (ℝ × ℝ)},
      χ ∈ verticalShifts.charts := by
    rintro χ (hχ | rfl)
    · exact hχ
    · have h0 : (Homeomorph.refl ℝ).prodCongr (Homeomorph.addRight (0 : ℝ)) =
          Homeomorph.refl (ℝ × ℝ) := by
        ext q <;> simp
      exact ⟨0, by rw [h0, Homeomorph.refl_toOpenPartialHomeomorph]⟩
  exact Atlas.compatible verticalShifts (key φ hφ) (key ψ hψ)

/-- Where two charts of a foliation whose transverse pseudogroup is that of the restrictions of
a group overlap, the second coordinates of the charts, their transverse maps, differ near each
point by an element of the group. -/
theorem Foliation.exists_eventually_snd_eq_smul_of_mem_charts
    (F : Foliation E (restrictions J N) M) {φ ψ : OpenPartialHomeomorph M (E × N)}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) (x : M) (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ g : J, ∀ᶠ y in 𝓝 x, (ψ y).2 = g • (φ y).2 :=
  F.exists_eventually_snd_eq_smul hφ hψ hx

/-- If an element of `J` is determined by its action on a nonempty open subset of `N`, then an
element of `J` that fixes the values, near a point, of a continuous open map followed by the
transverse map of a chart is the unit. -/
theorem eq_one_of_eventually_smul_snd_chart_eq
    (hJ : ∀ g h : J, ∀ U : Set N, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = h • y) → g = h)
    {p : M' → M} (hp : Continuous p) (hp' : IsOpenMap p) {φ : OpenPartialHomeomorph M (E × N)}
    {e : M'} (he : p e ∈ φ.source) {g : J}
    (h : ∀ᶠ e' in 𝓝 e, g • (φ (p e')).2 = (φ (p e')).2) : g = 1 := by
  obtain ⟨W, hW, hWo, heW⟩ := eventually_nhds_iff.1 h
  have hopen : IsOpen (W ∩ p ⁻¹' φ.source) := hWo.inter (φ.open_source.preimage hp)
  have hsub : p '' (W ∩ p ⁻¹' φ.source) ⊆ φ.source := by
    rintro _ ⟨e', he', rfl⟩
    exact he'.2
  refine hJ g 1 (Prod.snd '' (φ '' (p '' (W ∩ p ⁻¹' φ.source))))
    (isOpenMap_snd _ (φ.isOpen_image_of_subset_source (hp' _ hopen) hsub))
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ⟨heW, he⟩))⟩ ?_
  rintro _ ⟨_, ⟨_, ⟨e', he', rfl⟩, rfl⟩, rfl⟩
  rw [one_smul]
  exact hW e' he'.1

/-- A structure on `M` modelled on `E × N` with a group `G'` that acts on `E × N` through an
action of `J` on the second coordinate gives an atlas of a foliation of `M` with the same
charts, whose transverse pseudogroup is that of the restrictions of `J`. -/
def Foliation.atlasOfStructure [ContinuousConstSMul J N] {G' : Type*} [Group G']
    [MulAction G' (E × N)] (S : GX.Structure G' (E × N) M)
    (hG' : ∀ g' : G', ∃ g : J, ∀ z : E × N, (g' • z).2 = g • z.2) :
    (foliated E (restrictions J N)).Atlas M :=
  ⟨S.atlas, S.exists_mem_atlas, fun φ hφ ψ hψ z hz => by
    rw [trans_source, symm_source] at hz
    obtain ⟨g', hg'⟩ := S.compatible φ hφ ψ hψ (φ.symm z) ⟨φ.map_target hz.1, hz.2⟩
    obtain ⟨g, hg⟩ := hG' g'
    refine ⟨(Homeomorph.smul g).toOpenPartialHomeomorph,
      fun _ _ => ⟨g, Eventually.of_forall fun _ => rfl⟩, mem_univ _, ?_⟩
    filter_upwards [(φ.continuousAt_symm hz.1).eventually hg', φ.open_target.mem_nhds hz.1]
      with q hq hq'
    rw [coe_trans, Function.comp_apply, hq, φ.right_inv hq', hg]
    rfl⟩

end Restrictions

end Topology.Pseudogroup
