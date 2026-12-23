import Canon.Topology.Pseudogroup.CodimensionFoliation
import Canon.Topology.Pseudogroup.Foliation.Sanity
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for foliations of codimension `k`

The pseudogroup: a homeomorphism between open subsets of the product has the local shape
`(x, y) ↦ (f (x, y), g y)`, with `g` a homeomorphism between open subsets, exactly when its
second component and that of its inverse locally depend on the second coordinate alone; it
then sends pieces of horizontal slices into horizontal slices; every product of homeomorphisms
between open subsets is a member, the exchange of the coordinates is not, and when the second
factor is a point every homeomorphism between open subsets is; the pseudogroup of all the
homeomorphisms between open subsets is the largest one.

Foliations: the product foliation of `ℝⁿ⁻ᵏ × ℝᵏ` and its charts; the transition maps of a
foliation send pieces of horizontal planes into horizontal planes, and the horizontal planes of
two charts fit together; the plane foliated by the horizontal and by the vertical lines, two
different foliations of codimension `1`; the shear `(x, y) ↦ (x + y, y)` is a chart of the
first beside the identity, the shear `(x, y) ↦ (x, x + y)` is a chart of no foliation beside the
identity; a space has at most one foliation of codimension `0`; for `k ≤ n` a foliated space is
a manifold of dimension `n`, Hausdorff with a countable basis and locally homeomorphic to `ℝⁿ`,
and it has no isolated point when `n` is positive, so that a one-point space has no foliation;
the cylinder foliated by its circles, with the products of the stereographic projections with
the identity as charts; every foliation with a transverse structure refines one of codimension
`k`.
-/

namespace Topology.Pseudogroup

open Topology Set Filter OpenPartialHomeomorph Topology.PseudogroupSanity
  Topology.PseudogroupManifoldSanity

/-! ### The pseudogroup -/

section Homeomorphs

variable {N : Type*} [TopologicalSpace N] {E : Type*} [TopologicalSpace E]

/-- Every pseudogroup on `N` is contained in the pseudogroup of all the homeomorphisms between
open subsets of `N`. -/
theorem subset_homeomorphs (H : Pseudogroup N) : H.members ⊆ (homeomorphs N).members :=
  fun _ _ => mem_univ _

/-- The pseudogroup of all the homeomorphisms between open subsets is the one of the tests of
pseudogroups. -/
theorem homeomorphs_eq_allHomeomorphs : homeomorphs N = allHomeomorphs N :=
  rfl

/-- The pseudogroup of the homeomorphisms between open subsets of `E × N` of the local shape
`(x, y) ↦ (f (x, y), g y)` is the one that the pseudogroup of all the homeomorphisms between
open subsets of `N` defines on the product. -/
theorem horizontal_eq_foliated : horizontal E N = foliated E (homeomorphs N) :=
  rfl

/-- A homeomorphism between open subsets of `E × N` locally has the shape
`(x, y) ↦ (f (x, y), g y)`, with `g` a homeomorphism between open subsets of `N`, exactly when
its second component and that of its inverse locally depend on the second coordinate alone. -/
theorem mem_horizontal_iff {φ : OpenPartialHomeomorph (E × N) (E × N)} :
    φ ∈ horizontal E N ↔
      (∀ z ∈ φ.source, ∃ U ∈ 𝓝 z, ∀ q ∈ U, ∀ q' ∈ U, q.2 = q'.2 → (φ q).2 = (φ q').2) ∧
        ∀ w ∈ φ.target, ∃ U ∈ 𝓝 w, ∀ q ∈ U, ∀ q' ∈ U, q.2 = q'.2 →
          (φ.symm q).2 = (φ.symm q').2 := by
  constructor
  · intro h
    exact ⟨fun z hz => exists_forall_snd_eq_of_mem_foliated h hz, fun w hw =>
      exists_forall_snd_eq_of_mem_foliated ((horizontal E N).symm φ h) hw⟩
  · rintro ⟨h1, h2⟩ z hz
    obtain ⟨U, hU, hUφ⟩ := h1 z hz
    obtain ⟨U', hU', hUφ'⟩ := h2 (φ z) (φ.map_source hz)
    have hN1 : U ∩ φ.source ∩ φ ⁻¹' U' ∈ 𝓝 z :=
      inter_mem (inter_mem hU (φ.open_source.mem_nhds hz))
        ((φ.continuousAt hz).preimage_mem_nhds hU')
    obtain ⟨A, B, hA, hzA, hB, hzB, hAB⟩ := mem_nhds_prod_iff'.1 hN1
    have hN2 : U' ∩ φ.target ∩ φ.symm ⁻¹' (A ×ˢ B) ∈ 𝓝 (φ z) := by
      refine inter_mem (inter_mem hU' (φ.open_target.mem_nhds (φ.map_source hz))) ?_
      refine (φ.continuousAt_symm (φ.map_source hz)).preimage_mem_nhds ?_
      rw [φ.left_inv hz]
      exact (hA.prod hB).mem_nhds ⟨hzA, hzB⟩
    obtain ⟨A', B', hA', hwA', hB', hwB', hAB'⟩ := mem_nhds_prod_iff'.1 hN2
    have hmk : ∀ y ∈ B, (z.1, y) ∈ A ×ˢ B := fun y hy => ⟨hzA, hy⟩
    have hmk' : ∀ v ∈ B', ((φ z).1, v) ∈ A' ×ˢ B' := fun v hv => ⟨hwA', hv⟩
    have ha : ∀ q ∈ A ×ˢ B, (φ q).2 = (φ (z.1, q.2)).2 := fun q hq =>
      hUφ q (hAB hq).1.1 (z.1, q.2) (hAB (hmk _ hq.2)).1.1 rfl
    have hb : ∀ w ∈ A' ×ˢ B', (φ.symm w).2 = (φ.symm ((φ z).1, w.2)).2 := fun w hw =>
      hUφ' w (hAB' hw).1.1 ((φ z).1, w.2) (hAB' (hmk' _ hw.2)).1.1 rfl
    have hc : ∀ y ∈ B, φ (z.1, y) ∈ A' ×ˢ B' → (φ.symm ((φ z).1, (φ (z.1, y)).2)).2 = y := by
      intro y hy hy'
      rw [← hb _ hy', φ.left_inv (hAB (hmk y hy)).1.2]
    have hd : ∀ v ∈ B', (φ (z.1, (φ.symm ((φ z).1, v)).2)).2 = v := by
      intro v hv
      rw [← ha _ (hAB' (hmk' v hv)).2, φ.right_inv (hAB' (hmk' v hv)).1.2]
    have hcont1 : ContinuousOn (fun y => φ (z.1, y)) B :=
      φ.continuousOn.comp (Continuous.prodMk_right z.1).continuousOn
        fun y hy => (hAB (hmk y hy)).1.2
    have hcont2 : ContinuousOn (fun v => φ.symm ((φ z).1, v)) B' :=
      φ.continuousOn_symm.comp (Continuous.prodMk_right (φ z).1).continuousOn
        fun v hv => (hAB' (hmk' v hv)).1.2
    have hS : IsOpen (B ∩ (fun y => φ (z.1, y)) ⁻¹' (A' ×ˢ B')) :=
      hcont1.isOpen_inter_preimage hB (hA'.prod hB')
    let g : OpenPartialHomeomorph N N :=
      { toFun := fun y => (φ (z.1, y)).2
        invFun := fun v => (φ.symm ((φ z).1, v)).2
        source := B ∩ (fun y => φ (z.1, y)) ⁻¹' (A' ×ˢ B')
        target := B' ∩ (fun v => (φ.symm ((φ z).1, v)).2) ⁻¹'
          (B ∩ (fun y => φ (z.1, y)) ⁻¹' (A' ×ˢ B'))
        map_source' := fun y hy => ⟨hy.2.2, by
          rw [mem_preimage, hc y hy.1 hy.2]
          exact hy⟩
        map_target' := fun v hv => hv.2
        left_inv' := fun y hy => hc y hy.1 hy.2
        right_inv' := fun v hv => hd v hv.1
        open_source := hS
        open_target := (continuous_snd.comp_continuousOn hcont2).isOpen_inter_preimage hB' hS
        continuousOn_toFun := (continuous_snd.comp_continuousOn hcont1).mono inter_subset_left
        continuousOn_invFun := (continuous_snd.comp_continuousOn hcont2).mono inter_subset_left }
    refine ⟨g, mem_univ _, ⟨hzB, ?_⟩, ?_⟩
    · show φ (z.1, z.2) ∈ A' ×ˢ B'
      exact ⟨hwA', hwB'⟩
    · filter_upwards [(hA.prod hB).mem_nhds (show z ∈ A ×ˢ B from ⟨hzA, hzB⟩)] with q hq
      exact ha q hq

/-- Near each point of its domain, a homeomorphism between open subsets of `E × N` of the local
shape `(x, y) ↦ (f (x, y), g y)` sends the piece of each horizontal slice `E × {c}` into a
horizontal slice. -/
theorem exists_image_slice_subset {φ : OpenPartialHomeomorph (E × N) (E × N)}
    (hφ : φ ∈ horizontal E N) {z : E × N} (hz : z ∈ φ.source) :
    ∃ U ∈ 𝓝 z, ∀ c : N, ∃ c' : N, φ '' (U ∩ {q | q.2 = c}) ⊆ {w | w.2 = c'} := by
  obtain ⟨U, hU, h⟩ := exists_forall_snd_eq_of_mem_foliated hφ hz
  refine ⟨U, hU, fun c => ?_⟩
  by_cases hc : (U ∩ {q | q.2 = c}).Nonempty
  · obtain ⟨q₀, hq₀, hq₀c⟩ := hc
    refine ⟨(φ q₀).2, ?_⟩
    rintro _ ⟨q, ⟨hq, hqc⟩, rfl⟩
    exact h q hq q₀ hq₀ (hqc.trans hq₀c.symm)
  · rw [not_nonempty_iff_eq_empty] at hc
    exact ⟨c, by rw [hc, image_empty]; exact empty_subset _⟩

/-- The product of two homeomorphisms between open subsets belongs to the pseudogroup on the
product for all the homeomorphisms between open subsets of `N`. -/
theorem prod_mem_horizontal (f : OpenPartialHomeomorph E E)
    (g : OpenPartialHomeomorph N N) : f.prod g ∈ horizontal E N :=
  fun _ hz => ⟨g, mem_univ _, hz.2, Eventually.of_forall fun _ => rfl⟩

/-- The map `(x, y) ↦ (x, 2 * y)` of the plane has the local shape `(x, y) ↦ (f (x, y), g y)`,
although `g` is not a translation. -/
theorem prod_mulLeft_two_mem_horizontal :
    (OpenPartialHomeomorph.refl ℝ).prod
      (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).toOpenPartialHomeomorph ∈
        horizontal ℝ ℝ :=
  prod_mem_horizontal _ _

/-- The exchange of the two coordinates of `E × E` does not belong to the pseudogroup on the
product, whatever the pseudogroup on `E`, when `E` has a point that is not isolated: it sends a
horizontal slice to a vertical one. -/
theorem prodComm_not_mem_foliated_of_neBot (H : Pseudogroup E) (x₀ : E) [(𝓝[≠] x₀).NeBot] :
    (Homeomorph.prodComm E E).toOpenPartialHomeomorph ∉ foliated E H := by
  intro h
  obtain ⟨g, -, -, e⟩ := h (x₀, x₀) (mem_univ _)
  have e' : ∀ᶠ x in 𝓝 x₀, x = g x₀ :=
    (Continuous.prodMk_left x₀).continuousAt.eventually e
  have h0 : x₀ = g x₀ := e'.self_of_nhds
  have h1 : ∀ᶠ x in 𝓝[≠] x₀, x = x₀ :=
    (e'.filter_mono nhdsWithin_le_nhds).mono fun x hx => hx.trans h0.symm
  have h2 : ∀ᶠ x in 𝓝[≠] x₀, x ≠ x₀ := eventually_mem_nhdsWithin
  obtain ⟨x, hx, hx'⟩ := (h1.and h2).exists
  exact hx' hx

/-- When `N` has at most one point, every homeomorphism between open subsets of `E × N` has the
local shape `(x, y) ↦ (f (x, y), g y)`. -/
theorem mem_horizontal_of_subsingleton [Subsingleton N]
    (φ : OpenPartialHomeomorph (E × N) (E × N)) : φ ∈ horizontal E N :=
  fun _ _ => ⟨OpenPartialHomeomorph.refl N, mem_univ _, mem_univ _,
    Eventually.of_forall fun _ => Subsingleton.elim _ _⟩

end Homeomorphs

/-! ### Foliations of codimension `k` -/

section Foliations

variable {n k : ℕ} {M : Type*} [TopologicalSpace M]

/-- A foliation of codimension `k` is a foliation with leaves modelled on `ℝⁿ⁻ᵏ` and a
transverse structure for the pseudogroup of all the homeomorphisms between open subsets of
`ℝᵏ`. -/
theorem CodimensionFoliation.eq_foliation (n k : ℕ) (M : Type*) [TopologicalSpace M] :
    CodimensionFoliation n k M =
      Foliation (EuclideanSpace ℝ (Fin (n - k))) (homeomorphs (EuclideanSpace ℝ (Fin k))) M :=
  rfl

/-- The product foliation of `ℝⁿ⁻ᵏ × ℝᵏ` by the horizontal planes `ℝⁿ⁻ᵏ × {y}`, a foliation of
codimension `k`: its atlas has the identity as its one chart. -/
noncomputable def CodimensionFoliation.product (n k : ℕ) :
    CodimensionFoliation n k (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) :=
  Foliation.product _ _ (mem_univ _)

/-- The charts of the product foliation of `ℝⁿ⁻ᵏ × ℝᵏ` are the homeomorphisms between open
subsets whose second component, and that of the inverse, locally depend on the second
coordinate alone. -/
theorem CodimensionFoliation.mem_charts_product_iff (n k : ℕ)
    (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))
      (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))) :
    φ ∈ (CodimensionFoliation.product n k).charts ↔
      (∀ z ∈ φ.source, ∃ U ∈ 𝓝 z, ∀ q ∈ U, ∀ q' ∈ U, q.2 = q'.2 → (φ q).2 = (φ q').2) ∧
        ∀ w ∈ φ.target, ∃ U ∈ 𝓝 w, ∀ q ∈ U, ∀ q' ∈ U, q.2 = q'.2 →
          (φ.symm q).2 = (φ.symm q').2 :=
  (Foliation.mem_charts_product_iff _ _ φ).trans mem_horizontal_iff

/-- Near each point where two charts of a foliation of codimension `k` overlap, the points that
one chart sends into one horizontal plane are those that the other sends into one horizontal
plane: the horizontal planes of the charts fit together to the leaves. -/
theorem CodimensionFoliation.exists_forall_snd_eq_iff (F : CodimensionFoliation n k M)
    {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) {x : M} (hx : x ∈ φ.source ∩ ψ.source) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U, (φ y).2 = (φ y').2 ↔ (ψ y).2 = (ψ y').2 :=
  Foliation.exists_forall_snd_eq_iff F hφ hψ hx

/-- Every product of a homeomorphism between open subsets of `ℝⁿ⁻ᵏ` with one between open
subsets of `ℝᵏ` is a chart of the product foliation of `ℝⁿ⁻ᵏ × ℝᵏ`. -/
theorem CodimensionFoliation.prod_mem_charts_product (n k : ℕ)
    (f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n - k))) (EuclideanSpace ℝ (Fin (n - k))))
    (g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))) :
    f.prod g ∈ (CodimensionFoliation.product n k).charts :=
  (Foliation.mem_charts_product_iff _ _ _).2 (prod_mem_horizontal f g)

/-- Near each point of its domain, the transition map between two charts of a foliation of
codimension `k` sends the piece of each horizontal plane `ℝⁿ⁻ᵏ × {c}` into a horizontal
plane. -/
theorem CodimensionFoliation.exists_image_slice_subset (F : CodimensionFoliation n k M)
    {φ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))}
    (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts)
    {z : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)}
    (hz : z ∈ (φ.symm.trans ψ).source) :
    ∃ U ∈ 𝓝 z, ∀ c : EuclideanSpace ℝ (Fin k), ∃ c' : EuclideanSpace ℝ (Fin k),
      (φ.symm.trans ψ) '' (U ∩ {q | q.2 = c}) ⊆ {w | w.2 = c'} :=
  Topology.Pseudogroup.exists_image_slice_subset (F.symm_trans_mem hφ hψ) hz

/-- The line has a foliation of codimension `0`: `ℝ¹ × ℝ⁰` is its own model. -/
theorem CodimensionFoliation.nonempty_one_zero :
    Nonempty (CodimensionFoliation 1 0
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0))) :=
  ⟨CodimensionFoliation.product 1 0⟩

/-- The foliation of the plane `ℝ¹ × ℝ¹` by the vertical lines `{x} × ℝ¹`, a foliation of
codimension `1`: its one chart is the exchange of the two coordinates. -/
noncomputable def CodimensionFoliation.vertical :
    CodimensionFoliation 2 1 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  Atlas.toManifold (singleChart _ (refl_mem_foliated (mem_univ _))
    (Homeomorph.prodComm (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))))

/-- The foliations of the plane by the horizontal lines and by the vertical lines are
different foliations of codimension `1`: the exchange of the coordinates, a chart of the
second, is not a chart of the first. -/
theorem CodimensionFoliation.product_ne_vertical :
    CodimensionFoliation.product 2 1 ≠ CodimensionFoliation.vertical := by
  intro h
  have h1 : (Homeomorph.prodComm (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph ∈
        (CodimensionFoliation.product 2 1).charts := by
    rw [h]
    exact Atlas.charts_subset_charts_toManifold _ rfl
  exact prodComm_not_mem_foliated_of_neBot _ (0 : EuclideanSpace ℝ (Fin 1))
    ((Foliation.mem_charts_product_iff _ _ _).1 h1)

/-- The plane has more than one foliation of codimension `1`. -/
theorem CodimensionFoliation.exists_ne :
    ∃ F F' : CodimensionFoliation 2 1 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      F ≠ F' :=
  ⟨_, _, CodimensionFoliation.product_ne_vertical⟩

/-- The identity and the shear `(x, y) ↦ (x + y, y)` of the plane, which sends each horizontal
line to itself, are charts of one foliation of codimension `1` of the plane: the first
component of a transition map may depend on both coordinates. -/
theorem CodimensionFoliation.exists_refl_mem_charts_and_shear_mem_charts :
    ∃ (F : CodimensionFoliation 2 1 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))),
      OpenPartialHomeomorph.refl _ ∈ F.charts ∧ ψ ∈ F.charts ∧ ψ.source = univ ∧
        ∀ q, ψ q = (q.1 + q.2, q.2) := by
  let s : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ≃ₜ
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun q => (q.1 + q.2, q.2)
      invFun := fun q => (q.1 - q.2, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨CodimensionFoliation.product 2 1, s.toOpenPartialHomeomorph,
    (Foliation.mem_charts_product_iff _ _ _).2 (refl_mem_foliated (mem_univ _)),
    (Foliation.mem_charts_product_iff _ _ _).2 fun _ _ => ?_, rfl, fun _ => rfl⟩
  exact ⟨OpenPartialHomeomorph.refl _, mem_univ _, mem_univ _, Eventually.of_forall fun _ => rfl⟩

/-- The shear `(x, y) ↦ (x, x + y)` of the plane, which sends the horizontal lines to the lines
of slope `1`, is not a chart of a foliation of codimension `1` that has the identity as a
chart: the second component of a transition map depends on the second coordinate alone. -/
theorem CodimensionFoliation.shearAddRight_notMem_charts
    (F : CodimensionFoliation 2 1 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    (h : OpenPartialHomeomorph.refl _ ∈ F.charts) :
    (Homeomorph.shearAddRight (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph ∉
      F.charts := by
  intro h'
  obtain ⟨U, hU, hUφ⟩ := exists_forall_snd_eq_of_mem_foliated (F.symm_trans_mem h h')
    (z := (0, 0)) (by simp)
  obtain ⟨A, B, hA, h0A, hB, h0B, hAB⟩ := mem_nhds_prod_iff'.1 hU
  obtain ⟨x, hxA, hx0⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds h0A))
      (self_mem_nhdsWithin (a := (0 : EuclideanSpace ℝ (Fin 1))) (s := {0}ᶜ)))
  have h1 := hUφ (x, 0) (hAB ⟨hxA, h0B⟩) (0, 0) (hAB ⟨h0A, h0B⟩) rfl
  simp only [coe_trans, Function.comp_apply, refl_symm, refl_apply, id_eq,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.shearAddRight_coe, add_zero] at h1
  exact hx0 h1

/-- A space has at most one foliation of codimension `0`: all its atlases of charts in
`ℝⁿ × ℝ⁰` are compatible. -/
theorem CodimensionFoliation.subsingleton_zero : Subsingleton (CodimensionFoliation n 0 M) := by
  refine ⟨fun F F' => ?_⟩
  obtain ⟨t, s, c⟩ := F
  obtain ⟨t', s', c'⟩ := F'
  have h : c = c' := by
    induction c using Quot.ind with
    | _ A =>
      induction c' using Quot.ind with
      | _ B => exact Quot.sound fun _ _ _ _ => mem_horizontal_of_subsingleton _
  subst h
  rfl

/-- For `k ≤ n` a space with a foliation of codimension `k` is a manifold of dimension `n`: it
is a Hausdorff space with a countable basis in which every point has a neighbourhood that is
homeomorphic to an open subset of `ℝⁿ`, by a chart of the foliation followed by a linear
homeomorphism from `ℝⁿ⁻ᵏ × ℝᵏ` onto `ℝⁿ`. -/
theorem CodimensionFoliation.exists_openPartialHomeomorph_euclideanSpace (hk : k ≤ n)
    (F : CodimensionFoliation n k M) :
    T2Space M ∧ SecondCountableTopology M ∧
      ∀ x : M, ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ ψ.source := by
  refine ⟨F.t2Space, F.secondCountableTopology, fun x => ?_⟩
  obtain ⟨φ, -, hx⟩ := Manifold.exists_mem_charts F x
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, Nat.sub_add_cancel hk]
  refine ⟨φ.trans (ContinuousLinearEquiv.ofFinrankEq
    hrank).toHomeomorph.toOpenPartialHomeomorph, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]
  exact hx

/-- A space with an isolated point has no foliation of codimension `k` when `n` is positive:
a chart would send the point to an isolated point of `ℝⁿ⁻ᵏ × ℝᵏ`. -/
theorem CodimensionFoliation.isEmpty_of_isOpen_singleton (hn : 0 < n) {x : M}
    (hx : IsOpen ({x} : Set M)) : IsEmpty (CodimensionFoliation n k M) := by
  refine ⟨fun F => ?_⟩
  obtain ⟨φ, -, hxφ⟩ := Manifold.exists_mem_charts F x
  have h1 : IsOpen ({φ x} : Set (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k))) := by
    have h := φ.isOpen_image_of_subset_source hx (singleton_subset_iff.2 hxφ)
    rwa [image_singleton] at h
  have h2 : Nontrivial (EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : Nonempty (Fin (n - 0)) := ⟨⟨0, hn⟩⟩
      exact nontrivial_prod_left
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      exact nontrivial_prod_right
  exact (isOpen_singleton_iff_punctured_nhds _).not.2 (NeBot.ne inferInstance) h1

/-- A one-point space has no foliation of codimension `k` when `n` is positive. -/
theorem CodimensionFoliation.isEmpty_punit (hn : 0 < n) :
    IsEmpty (CodimensionFoliation n k PUnit) :=
  CodimensionFoliation.isEmpty_of_isOpen_singleton hn (x := PUnit.unit) (isOpen_discrete _)

/-- The product of a Hausdorff, second countable space `X` with charts in `ℝⁿ⁻ᵏ` and the space
`ℝᵏ` has a foliation of codimension `k` with the leaves `X × {y}`: the product of any chart of
`X` with the identity of `ℝᵏ` is a chart of it. -/
theorem CodimensionFoliation.exists_forall_prod_refl_mem_charts (n k : ℕ) (X : Type*)
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n - k))) X] :
    ∃ F : CodimensionFoliation n k (X × EuclideanSpace ℝ (Fin k)),
      ∀ φ ∈ atlas (EuclideanSpace ℝ (Fin (n - k))) X,
        φ.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin k))) ∈ F.charts := by
  let A : (horizontal (EuclideanSpace ℝ (Fin (n - k)))
      (EuclideanSpace ℝ (Fin k))).Atlas (X × EuclideanSpace ℝ (Fin k)) :=
    ⟨{ψ | ∃ φ ∈ atlas (EuclideanSpace ℝ (Fin (n - k))) X,
        ψ = φ.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin k)))},
      fun p => ⟨_, ⟨chartAt _ p.1, chart_mem_atlas _ p.1, rfl⟩,
        ⟨mem_chart_source _ p.1, mem_univ _⟩⟩, by
      rintro _ ⟨φ, -, rfl⟩ _ ⟨ψ, -, rfl⟩
      rw [prod_symm_trans_prod]
      exact prod_mem_horizontal _ _⟩
  exact ⟨A.toManifold, fun φ hφ => A.charts_subset_charts_toManifold ⟨φ, hφ, rfl⟩⟩

/-- The cylinder `S¹ × ℝ¹` is foliated by the circles `S¹ × {y}`, a foliation of codimension
`1`: the products of the stereographic projections of the circle from its points with the
identity of `ℝ¹` are charts of it. -/
theorem CodimensionFoliation.exists_forall_prod_refl_mem_charts_circle :
    ∃ F : CodimensionFoliation 2 1 (Circle × EuclideanSpace ℝ (Fin 1)),
      ∀ φ ∈ atlas (EuclideanSpace ℝ (Fin 1)) Circle,
        φ.prod (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 1))) ∈ F.charts :=
  @CodimensionFoliation.exists_forall_prod_refl_mem_charts 2 1 Circle _ _ _
    (inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle))

/-- A foliation with leaves modelled on `ℝⁿ⁻ᵏ` and a transverse structure for any pseudogroup
on `ℝᵏ` refines a foliation of codimension `k`, which has all its charts. -/
theorem Foliation.exists_codimensionFoliation {H : Pseudogroup (EuclideanSpace ℝ (Fin k))}
    (F : Foliation (EuclideanSpace ℝ (Fin (n - k))) H M) :
    ∃ F' : CodimensionFoliation n k M, F.charts ⊆ F'.charts := by
  obtain ⟨A, -, hA⟩ := Manifold.exists_atlas_charts_eq F
  let A' : (horizontal (EuclideanSpace ℝ (Fin (n - k)))
      (EuclideanSpace ℝ (Fin k))).Atlas M :=
    ⟨A.charts, Atlas.cover A, fun φ hφ ψ hψ z hz => by
      obtain ⟨g, -, hzg, e⟩ := Atlas.compatible A hφ hψ z hz
      exact ⟨g, mem_univ _, hzg, e⟩⟩
  exact ⟨⟨F.t2Space, F.secondCountableTopology, Quot.mk _ A'⟩, fun φ hφ =>
    ⟨A', rfl, hA ▸ hφ⟩⟩

end Foliations

end Topology.Pseudogroup
