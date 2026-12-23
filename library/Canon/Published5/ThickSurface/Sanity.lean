import Canon.Published5.ThickSurface
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Published5.HoledTorusEuclidean
import Canon.Lemmas.Published5.HoledTorusEuler
import Canon.Lemmas.Published5.ThickSurface

/-!
# Tests for thick Seifert surfaces of genus one
-/

namespace Published5.ThickSurfaceSanity

open Set
open scoped Manifold ContDiff

/-- Property: the torus with one hole is a surface of genus one with one boundary circle. -/
theorem isOfType_holedTorus : Surface.IsOfType holedTorus 1 1 0 := Published5.isOfType_holedTorus

/-- Value: the Euler characteristic of the torus with one hole is `-1`. -/
theorem eulerCharacteristic_holedTorus : AlgebraicTopology.eulerCharacteristic ↥holedTorus = -1 :=
  HoledTorus.eulerCharacteristic_eq

/-- Property: the boundary of the torus with one hole is the circle of the points
`(exp (i x), exp (i y))` with `cos x + cos y = 1`. -/
theorem frontier_eq : frontier holedTorus = {p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} :=
  frontier_holedTorus

/-- Values: the hole is around the point `(1, 1)`; the torus with one hole contains its boundary. -/
theorem mem_holedTorus : ((1, 1) : Circle × Circle) ∉ holedTorus ∧
    (Circle.exp (Real.pi / 2), 1) ∈ holedTorus ∧ (-1, 1) ∈ holedTorus := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [holedTorus]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K K' : Knot.Link (𝓡 3) M 1}
  {e : (Circle × Circle) × ℝ → M}

/-- Property: the middle level of a thick surface of `K` is a Seifert surface of `K`, of genus
one. -/
theorem isSeifertSurface_middle (h : IsThickSurface o K e) :
    Knot.IsSeifertSurface K (e '' (holedTorus ×ˢ {0})) ∧
      Surface.IsOfType ↥(e '' (holedTorus ×ˢ {0})) 1 1 0 :=
  ⟨h.isSeifertSurface_middle, h.isOfType_middle⟩

/-- Property: a knot with a thick surface has genus at most one. -/
theorem genus_le_one (h : IsThickSurface o K e) : Knot.genus K ≤ 1 :=
  Nat.sInf_le ⟨_, isSeifertSurface_middle h⟩

/-- Property: different levels of a thick surface are disjoint, so that the knot and its surface can
be pushed off the surface on both sides. -/
theorem disjoint_levels (h : IsThickSurface o K e) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1)
    (hst : s ≠ t) : Disjoint (e '' (holedTorus ×ˢ {s})) (e '' (holedTorus ×ˢ {t})) := by
  rw [disjoint_left]
  rintro _ ⟨⟨p, s'⟩, ⟨hp, hs'⟩, rfl⟩ ⟨⟨q, t'⟩, ⟨hq, ht'⟩, hpq⟩
  obtain rfl : s' = s := hs'
  obtain rfl : t' = t := ht'
  exact hst (congrArg Prod.snd (h.injOn ⟨hq, abs_le.1 ht⟩ ⟨hp, abs_le.1 hs⟩ hpq)).symm

/-- Property: a thick surface is compact. -/
theorem isCompact_image (h : IsThickSurface o K e) :
    IsCompact (e '' (holedTorus ×ˢ Icc (-1) 1)) :=
  (isCompact_holedTorus.prod isCompact_Icc).image_of_continuousOn fun p hp =>
    (h.isLocalDiffeomorphAt p hp).1.contMDiffAt.continuousAt.continuousWithinAt

/-- Property: a thick surface is a neighbourhood of its inner points. -/
theorem isOpen_image (h : IsThickSurface o K e) :
    IsOpen (e '' (interior holedTorus ×ˢ Ioo (-1) 1)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← (h.isLocalDiffeomorphAt p
    (prod_mono interior_subset Ioo_subset_Icc_self hp)).1.map_nhds_eq']
  exact Filter.image_mem_map ((isOpen_interior.prod isOpen_Ioo).mem_nhds hp)

/-- Property: an orientation-preserving embedding of the product of the torus with one hole and the
interval is a thick surface of a knot. -/
theorem exists_isThickSurface [T2Space M] (hinj : InjOn e (holedTorus ×ˢ Icc (-1) 1))
    (he : ∀ p ∈ holedTorus ×ˢ Icc (-1 : ℝ) 1,
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p ∧
        (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt o e p) :
    ∃ K, IsThickSurface o K e := by
  have h0 : frontier holedTorus ×ˢ {(0 : ℝ)} ⊆ holedTorus ×ˢ Icc (-1) 1 :=
    prod_mono isCompact_holedTorus.isClosed.frontier_subset (by norm_num)
  rw [frontier_holedTorus] at h0
  obtain ⟨K, hK⟩ := HoledTorus.exists_knot (hinj.mono h0) fun q hq => (he q (h0 hq)).1
  exact ⟨K, hinj, he, by rw [hK, frontier_holedTorus]⟩

/-- Property: a thick surface has only one boundary. -/
theorem carrier_unique (h : IsThickSurface o K e) (h' : IsThickSurface o K' e) :
    K.carrier = K'.carrier := h.image_frontier.symm.trans h'.image_frontier

/-- Property: a thick surface preserves orientation, so that it is none for the opposite
orientation of the ambient space. -/
theorem not_isThickSurface_neg (h : IsThickSurface o K e) : ¬ IsThickSurface (-o) K e := by
  intro h'
  have hp : ((-1, 1), (0 : ℝ)) ∈ holedTorus ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨mem_holedTorus.2.2, by norm_num⟩
  exact (h.isLocalDiffeomorphAt _ hp).2.not_neg (h'.isLocalDiffeomorphAt _ hp).2

/-- Property: the surface may be turned over: exchange of the two circles reverses the torus with
one hole, and the interval is reversed with it. -/
theorem turn_over (h : IsThickSurface o K e) :
    IsThickSurface o K (e ∘ Prod.map Prod.swap Neg.neg) := by
  have hmaps : ∀ q ∈ holedTorus ×ˢ Icc (-1 : ℝ) 1,
      Prod.map Prod.swap Neg.neg q ∈ holedTorus ×ˢ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨(add_comm (q.1.2 : ℂ).re (q.1.1 : ℂ).re).trans_le hq.1, neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
  have hline : Manifold3.realLine.Preserves (-Manifold3.realLine) (Neg.neg : ℝ → ℝ) := fun t =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg t)
      (by norm_num) _
  let d := (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph
  have ho := Manifold.Orientation.Preserves.prodMap Surface.reverses_torusOrientation_swap hline
    ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).mdifferentiable (by simp))
    differentiable_neg.mdifferentiable
  rw [Manifold.Orientation.neg_prod_neg] at ho
  refine ⟨h.injOn.comp (Prod.swap_injective.prodMap neg_injective).injOn hmaps, fun q hq => ?_, ?_⟩
  · have hq' := h.isLocalDiffeomorphAt _ (hmaps q hq)
    refine ⟨(d.isLocalDiffeomorph q).comp _ _ hq'.1, ?_⟩
    exact hq'.2.comp (ho q) (hq'.1.mdifferentiableAt (by simp)) (d.mdifferentiable (by simp) q)
  · rw [← h.image_frontier, image_comp, frontier_holedTorus, prodMap_image_prod, image_singleton,
      neg_zero, image_swap_eq_preimage_swap]
    simp only [preimage_ofPred_eq, Prod.fst_swap, Prod.snd_swap, add_comm]

/-- Real example: the torus of revolution in Euclidean space, minus a disc, is the middle level of a
thick surface of a knot. -/
theorem exists_isThickSurface_euclidean : ∃ K,
    IsThickSurface (Manifold.Orientation.euclidean 3) K Skein.TorusChart.thickTorusEmbedding :=
  exists_isThickSurface Skein.TorusChart.injective_thickTorusEmbedding.injOn fun p _ =>
    ⟨HoledTorus.isLocalDiffeomorphAt_thickTorusEmbedding p,
      Skein.TorusChart.preserves_thickTorusEmbedding p⟩

end Published5.ThickSurfaceSanity
