/-
The covolume of the holonomy of a deformed figure-eight structure with an integral coefficient.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Developing
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealTetrahedron.Walls
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Volume.Reparametrization

/-!
# The covolume of a completed figure-eight structure

When the developing map of the two tetrahedra is, up to an equivariant bijection, a developing
pair with developed ends, two points with one image differ by the kernel of the holonomy and only
the translates of the axis are missed.  The developing map carries each open cell onto the open
ideal tetrahedron of its four cusp vectors, so the two tetrahedra are a fundamental domain of the
group of the holonomy, and its covolume is the sum of their measures.

## Main results

* `WRT.FigureEightAsymptotics.developing_image_openCell`: the image of an open cell.
* `WRT.FigureEightAsymptotics.isFundamentalDomain_cells`: the fundamental domain.
* `WRT.FigureEightAsymptotics.exists_isDevelopedEnds_covolume`: the covolume.
-/

noncomputable section

open Matrix Set Filter Topology MeasureTheory
open scoped MatrixGroups Pointwise
open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight

namespace WRT.FigureEightAsymptotics

open Canon.UpperHalfSpace3.FigureEight.Parameters Canon.DeformedEnd EisensteinInt

variable {P : Parameters}

/-- The null forms of the cusp vectors of a positive pair are independent. -/
theorem isIndependent_cusp (hP : P.IsPositive) (i : Fin 2) :
    IdealTetrahedron.IsIndependent (P.cusp i) := by
  obtain ⟨n, rfl⟩ : ∃ n, cycleTile n = i := by
    fin_cases i
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  refine Fintype.linearIndependent_iff.1 (linearIndependent_nullForm hP 0 n) g ?_
  change IdealTetrahedron.nullSum (P.cusp (cycleTile n)) g = 0 at hg
  change IdealTetrahedron.nullSum (fun k => (cycleElt P.pairing 0 n).1 *ᵥ P.cusp (cycleTile n) k) g
    = 0
  rw [IdealTetrahedron.nullSum_mulVec, hg, mul_zero, zero_mul]

/-- **The image of an open cell** of a positive pair is the open ideal tetrahedron of its cusp
vectors. -/
theorem developing_image_openCell (hP : P.IsPositive) (i : Fin 2) :
    P.developing '' openCell i = IdealTetrahedron.cell (P.cusp i) := by
  classical
  have hR := hP.toIsRiley
  have hv := isIndependent_cusp hP i
  have hdev : ∀ u, IsWeight u →
      P.developing (develop i u) = IdealTetrahedron.cellPoint (P.cusp i)
        (IdealTetrahedron.weightTwist (P.shift i) u) := fun u hu => by
    have h := developing_smul_develop hR 1 i hu
    rw [one_smul, map_one] at h
    exact h
  have hsub : P.developing '' openCell i ⊆ IdealTetrahedron.cell (P.cusp i) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hpos, rfl⟩ := (mem_openCell_iff i x).1 hx
    refine ⟨IdealTetrahedron.weightTwist (P.shift i) u,
      fun k => ((IdealTetrahedron.weightTwist_mem hu.mem_stdSimplex).1 k).lt_of_ne'
      fun h => (hpos k).ne' ((IdealTetrahedron.weightTwist_eq_zero_iff hu.mem_stdSimplex).1 h), ?_⟩
    exact (hdev u hu).symm
  have hopen : IsOpen (P.developing '' openCell i) := hP.isLocalHomeomorph_developing.isOpenMap _
    (isOpen_regularIdealTetrahedron.preimage (frame i).continuous)
  have hconv : Convex ℝ {w : Fin 4 → ℝ | ∀ k, 0 < w k} := fun a ha b hb s t hs ht hst k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [show t = 1 by linarith]; simpa using hb k
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' (ha k)) (mul_nonneg ht (hb k).le)
  have hcontN : Continuous (IdealTetrahedron.nullSum (P.cusp i)) :=
    (LinearMap.continuous_of_finiteDimensional
      (IdealTetrahedron.nullSumLinear (P.cusp i))).congr
        (IdealTetrahedron.nullSumLinear_apply (P.cusp i))
  have hconn : IsPreconnected (IdealTetrahedron.cell (P.cusp i)) :=
    hconv.isPreconnected.image _ (IdealTetrahedron.continuousOn_formPoint.comp hcontN.continuousOn
      fun w hw => IdealTetrahedron.nullSum_pos (fun k => (hw k).le) (hw 0) (hw 1)
        (sub_ne_zero.1 (IdealTetrahedron.vecDet_ne_zero hv (by decide))))
  refine Subset.antisymm hsub (hconn.subset_of_closure_inter_subset hopen ?_ ?_)
  · have hq : IsWeight fun _ : Fin 4 => (1 / 4 : ℝ) :=
      ⟨fun _ => by norm_num, by norm_num [Finset.sum_const], fun _ => by norm_num⟩
    have hx : develop i (fun _ => (1 / 4 : ℝ)) ∈ openCell i :=
      (mem_openCell_iff i _).2 ⟨_, hq, fun _ => by norm_num, rfl⟩
    exact ⟨_, hsub (mem_image_of_mem _ hx), mem_image_of_mem _ hx⟩
  rintro y ⟨hycl, hy⟩
  -- the weights of a limit of images are twisted weights
  have hclosed : ∀ {p}, p ∈ IdealTetrahedron.cell (P.cusp i) →
      p ∈ IdealTetrahedron.closedCell (P.cusp i) := fun hp k => by
    rw [IdealTetrahedron.cell_eq hv] at hp
    exact (hp k).le
  set W := IdealTetrahedron.weightTwist (P.shift i) '' stdSimplex ℝ (Fin 4)
  have hW : IsClosed W := ((isCompact_stdSimplex ℝ (Fin 4)).image_of_continuousOn
    IdealTetrahedron.continuousOn_weightTwist).isClosed
  have hmaps : MapsTo (IdealTetrahedron.cellWeight (P.cusp i)) (P.developing '' openCell i) W := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, -, rfl⟩ := (mem_openCell_iff i x).1 hx
    refine ⟨u, hu.mem_stdSimplex, ?_⟩
    rw [hdev u hu, IdealTetrahedron.cellWeight_cellPoint hv
      ⟨IdealTetrahedron.weightTwist_mem hu.mem_stdSimplex, fun k hk =>
        hu.ne_one k ((IdealTetrahedron.weightTwist_eq_one_iff hu.mem_stdSimplex).1 hk)⟩]
  have hat : ContinuousAt (IdealTetrahedron.cellWeight (P.cusp i)) y :=
    (IdealTetrahedron.continuousOn_cellWeight hv).continuousAt
      (mem_of_superset ((IdealTetrahedron.isOpen_cell hv).mem_nhds hy) fun _ hp => hclosed hp)
  have hyW : IdealTetrahedron.cellWeight (P.cusp i) y ∈ W :=
    hW.closure_subset (hat.continuousWithinAt.mem_closure hycl hmaps)
  obtain ⟨u, hu, hue⟩ := hyW
  have hwpos : ∀ k, 0 < IdealTetrahedron.cellWeight (P.cusp i) y k := fun k => by
    have hy' := hy
    rw [IdealTetrahedron.cell_eq hv] at hy'
    exact mul_pos (inv_pos.2 (IdealTetrahedron.sum_pointCoord_pos hv (hclosed hy))) (hy' k)
  have hupos : ∀ k, 0 < u k := fun k => (hu.1 k).lt_of_ne' fun h => by
    have := hwpos k
    rw [← hue, (IdealTetrahedron.weightTwist_eq_zero_iff hu).2 h] at this
    exact this.false
  have hu' : IsWeight u := ⟨hu.1, hu.2, fun k hk => by
    obtain ⟨l, hl⟩ := exists_ne k
    have h := Finset.add_le_sum (f := u) (s := Finset.univ) (fun m _ => hu.1 m)
      (Finset.mem_univ k) (Finset.mem_univ l) hl.symm
    rw [hu.2, hk] at h
    linarith [hupos l]⟩
  refine ⟨develop i u, (mem_openCell_iff i _).2 ⟨u, hu', hupos, rfl⟩, ?_⟩
  rw [hdev u hu', hue, IdealTetrahedron.cellPoint_cellWeight hv (hclosed hy)]

/-- An element of the group that moves a point of an open cell into an open cell is trivial, and
the cells are the same. -/
theorem eq_one_of_smul_mem_openCell {γ : figureEightGroup} {i j : Fin 2} {a : UpperHalfSpace3}
    (ha : a ∈ openCell i) (hb : γ • a ∈ openCell j) : γ = 1 ∧ i = j := by
  obtain ⟨u, hu, hpos, rfl⟩ := (mem_openCell_iff i a).1 ha
  obtain ⟨u', hu', -, hj⟩ := (mem_openCell_iff j _).1 hb
  obtain ⟨g, hg, hgγ⟩ := exists_riley_of_mem γ.2
  have hmove : toSL g • develop i u = develop j u' := by
    rw [hj, ← toIsometry_apply, hgγ]
    rfl
  obtain ⟨hij, hg', -⟩ := eq_of_smul_develop_of_pos hg hu hu' (fun k => (hpos k).ne') hmove
  refine ⟨Subtype.ext ?_, hij⟩
  change (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) = 1
  rw [← hgγ]
  rcases hg' with rfl | rfl
  exacts [map_one _, toIsometry_neg_one]

/-- The axis of an end has measure zero. -/
theorem hyperbolicMeasure_endCore {ι : Type*} (k : ι → SL(2, ℂ)) (u : ι → ℂ) (i : ι) :
    hyperbolicMeasure (endCore k u i) = 0 := by
  rcases eq_or_ne (u i) 0 with h | h
  · rw [show endCore k u i = ∅ by ext w; simp [endCore, core, h], measure_empty]
  refine measure_mono_null (fun w hw => ?_) ((measurePreserving_isometryEquiv
    (toIsometryEquiv (translationMatrix (u i)⁻¹ * (k i)⁻¹))).quasiMeasurePreserving.preimage_null
      hyperbolicMeasure_base_eq_zero)
  change u i * ((k i)⁻¹ • w).base + 1 = 0 at hw
  rw [mem_preimage, mem_ofPred_eq, toIsometryEquiv_apply, mul_smul, translationMatrix_smul_base]
  field_simp
  linear_combination hw

/-- **The fundamental domain.**  If two points with one developed image differ by the kernel of
the holonomy and almost every point is developed, the two open tetrahedra are a fundamental domain
of the group of the holonomy, and they are disjoint. -/
theorem isFundamentalDomain_cells (hP : P.IsPositive)
    (hinj : ∀ {x y}, P.developing x = P.developing y →
      ∃ κ : figureEightGroup, P.holonomy κ = 1 ∧ κ • y = x)
    (hrange : hyperbolicMeasure (range P.developing)ᶜ = 0) :
    IsFundamentalDomain P.holonomy.range
        (IdealTetrahedron.cell (P.cusp 0) ∪ IdealTetrahedron.cell (P.cusp 1)) hyperbolicMeasure ∧
      Disjoint (IdealTetrahedron.cell (P.cusp 0)) (IdealTetrahedron.cell (P.cusp 1)) := by
  have hR := hP.toIsRiley
  have := isUniformizingGroup_figureEightGroup.countable
  have : Countable P.holonomy.range := P.holonomy.rangeRestrict_surjective.countable
  have hcell : ∀ {z}, z ∈ IdealTetrahedron.cell (P.cusp 0) ∪ IdealTetrahedron.cell (P.cusp 1) →
      ∃ i, ∃ a ∈ openCell i, P.developing a = z := by
    rintro z (hz | hz) <;> rw [← developing_image_openCell hP] at hz
    exacts [⟨0, hz⟩, ⟨1, hz⟩]
  -- a coincidence of translates of the open cells is trivial
  have key : ∀ {δ : figureEightGroup} {i j : Fin 2} {a b : UpperHalfSpace3}, a ∈ openCell i →
      b ∈ openCell j → P.holonomy δ (P.developing a) = P.developing b →
        P.holonomy δ = 1 ∧ i = j := by
    intro δ i j a b ha hb h
    rw [← developing_smul hR] at h
    obtain ⟨κ, hκ, hκb⟩ := hinj h.symm
    obtain ⟨h1, hij⟩ := eq_one_of_smul_mem_openCell (γ := κ * δ) ha
      (by rw [mul_smul, hκb]; exact hb)
    have h2 := congrArg P.holonomy h1
    rw [map_mul, hκ, one_mul, map_one] at h2
    exact ⟨h2, hij⟩
  have hm : ∀ i, MeasurableSet (IdealTetrahedron.cell (P.cusp i)) := fun i =>
    (IdealTetrahedron.isOpen_cell (isIndependent_cusp hP i)).measurableSet
  refine ⟨IsFundamentalDomain.mk'' ((hm 0).union (hm 1)).nullMeasurableSet ?_ ?_ fun e =>
    (measurePreserving_isometryEquiv e.1).quasiMeasurePreserving, ?_⟩
  · have hnull : hyperbolicMeasure ((range P.developing)ᶜ ∪ ⋃ δ : figureEightGroup,
        ⋃ i : Fin 2, ⋃ k : Fin 4,
          P.holonomy δ ⁻¹' {p | IdealTetrahedron.pointCoord (P.cusp i) p k = 0}) = 0 := by
      refine measure_union_null hrange (measure_iUnion_null fun δ => measure_iUnion_null fun i =>
        measure_iUnion_null fun k => ?_)
      exact (measurePreserving_isometryEquiv (P.holonomy δ)).quasiMeasurePreserving.preimage_null
        (IdealTetrahedron.hyperbolicMeasure_wall (isIndependent_cusp hP i) k)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
    obtain ⟨x, rfl⟩ : z ∈ range P.developing := by
      by_contra h
      exact hz (Or.inl h)
    obtain ⟨⟨δ, i⟩, u, hu, rfl⟩ := exists_mem_tile x
    rw [developing_smul_develop hR δ i hu] at hz
    have hback : P.holonomy δ⁻¹ (P.developing (δ • develop i u)) = P.developing (develop i u) := by
      rw [← developing_smul hR, inv_smul_smul]
    by_cases hall : ∀ k, 0 < u k
    · refine ⟨⟨_, δ⁻¹, rfl⟩, ?_⟩
      show P.holonomy δ⁻¹ (P.developing (δ • develop i u)) ∈ _
      rw [hback]
      have := mem_image_of_mem P.developing ((mem_openCell_iff i _).2 ⟨u, hu, hall, rfl⟩)
      rw [developing_image_openCell hP] at this
      fin_cases i
      exacts [Or.inl this, Or.inr this]
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      refine absurd (Or.inr (mem_iUnion.2 ⟨δ⁻¹, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, ?_⟩⟩⟩)) hz
      show IdealTetrahedron.pointCoord (P.cusp i)
        (P.holonomy δ⁻¹ (P.holonomy δ (P.cellPoint i u))) k = 0
      rw [← IsometryEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      change IdealTetrahedron.pointCoord (P.cusp i) (IdealTetrahedron.cellPoint (P.cusp i)
        (IdealTetrahedron.weightTwist (P.shift i) u)) k = 0
      rw [IdealTetrahedron.pointCoord_cellPoint (isIndependent_cusp hP i)
        ⟨IdealTetrahedron.weightTwist_mem hu.mem_stdSimplex, fun l hl =>
          hu.ne_one l ((IdealTetrahedron.weightTwist_eq_one_iff hu.mem_stdSimplex).1 hl)⟩]
      simp [(IdealTetrahedron.weightTwist_eq_zero_iff (d := P.shift i) hu.mem_stdSimplex).2
        (le_antisymm hk (hu.nonneg k))]
  · rintro ⟨e, δ, rfl⟩ he
    refine Disjoint.aedisjoint (disjoint_left.2 fun z hz hz' => he (Subtype.ext ?_))
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨i, a, ha, rfl⟩ := hcell hy
    obtain ⟨j, b, hb, hbz⟩ := hcell hz'
    exact (key ha hb hbz.symm).1
  · refine disjoint_left.2 fun z hz hz' => ?_
    rw [← developing_image_openCell hP] at hz hz'
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, hba⟩ := hz'
    exact absurd (key (δ := 1) ha hb (by rw [map_one, hba]; rfl)).2 (by decide)

/-- **The covolume of the completed structure.**  For `v` in the strip with
`p m(v) + 2v = 2π i`, where `m` is the meridian, some developing pair with the holonomy of the pair
of `v` has an exact end of coefficient `(p, 1)`, and the covolume of its holonomy group is the sum
of the measures of the two ideal tetrahedra of the pair. -/
theorem exists_isDevelopedEnds_covolume {p : ℤ} {v : ℂ} (hv : v ∈ Surgery.strip)
    (he : (p : ℂ) * Surgery.meridian v + 2 * v = 2 * Real.pi * Complex.I) :
    ∃ (D : HyperbolicDevelopingPair figureEightGroup) (H₀ : Unit → ℝ) (k : Unit → SL(2, ℂ))
      (T u : Unit → ℂ),
      IsDevelopedEnds Surgery.isHoroballTruncationBy_truncatedCore.meridianFrame
          (fun _ => toComplex longitude) H₀ D k T u ∧
        u () * ((p : ℂ) + ((1 : ℤ) : ℂ) * T ()) = 2 * Real.pi * Complex.I ∧
        D.holonomy = (Parameters.ofStrip v).holonomy ∧
        ∀ s, IsFundamentalDomain D.holonomy.range s hyperbolicMeasure →
          hyperbolicMeasure s =
            hyperbolicMeasure (IdealTetrahedron.cell ((Parameters.ofStrip v).cusp 0)) +
              hyperbolicMeasure (IdealTetrahedron.cell ((Parameters.ofStrip v).cusp 1)) := by
  have hv0 : v ≠ 0 := fun h => by
    rw [h, Surgery.meridian_zero] at he
    simp [Real.pi_ne_zero] at he
  obtain ⟨φ, D, k, T, H₀, hT, hmul, hhol, hφ, hdev, hhigh⟩ :=
    exists_reparametrization (Surgery.isEndPath_pathParameter hv hv0)
  have h1v : Surgery.pathParameter v 1 = v := by simp [Surgery.pathParameter]
  rw [h1v] at hmul hhol hhigh
  simp only [h1v] at hdev
  have hkey : Surgery.meridian v * ((p : ℂ) + ((1 : ℤ) : ℂ) * T) = 2 * Real.pi * Complex.I := by
    push_cast
    linear_combination he + hmul
  set H := Surgery.isHoroballTruncationBy_truncatedCore
  have hframe : ∀ (i : Unit) (x : UpperHalfSpace3), H.meridianFrame i • x = x := fun i x => by
    obtain ⟨h2, h3⟩ := H.base_and_height_meridianFrame i x
    simp only [inv_one, one_smul, one_mul, norm_one] at h2 h3
    exact UpperHalfSpace3.ext h2 h3
  have hE : IsDevelopedEnds H.meridianFrame (fun _ => toComplex longitude) (fun _ => H₀) D
      (fun _ => k) (fun _ => T) (fun _ => Surgery.meridian v) :=
    ⟨fun _ => hT, fun i x hx => by rw [hframe]; exact hhigh x hx,
      fun _ => .inr ⟨p, 1, isCoprime_one_right, hkey⟩⟩
  refine ⟨D, fun _ => H₀, fun _ => k, fun _ => T, fun _ => Surgery.meridian v, hE, hkey, hhol,
    fun s hs => ?_⟩
  have := isUniformizingGroup_figureEightGroup.countable
  have hC := H.isCuspData (h' := fun _ => 2) fun i => by simp
  have hE' : IsDevelopedEnds H.meridianFrame (fun _ : Unit => toComplex longitude / (1 : ℂ))
      (fun _ => H₀) D (fun _ => k) (fun _ => T) (fun _ => Surgery.meridian v) := by
    simpa only [div_one] using hE
  have hP := Parameters.isPositive_ofStrip hv
  obtain ⟨hF, hdisj⟩ := isFundamentalDomain_cells hP (fun {x y} h => by
      obtain ⟨κ, hκ, e⟩ := hE'.exists_smul_eq_of_developingMap_eq hC
        (p := φ.symm x) (q := φ.symm y) (by simp only [hdev, Equiv.apply_symm_apply, h])
      refine ⟨κ, by rw [← hhol, hκ], ?_⟩
      have := congrArg φ e
      rwa [hφ, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this)
    (measure_mono_null (fun z hz => by
        have hz' : z ∉ range D.developingMap := fun ⟨x, hx⟩ => hz ⟨φ x, (hdev x).symm.trans hx⟩
        rw [IsDevelopedEnds.mem_range_developingMap_iff hC hE'] at hz'
        push Not at hz'
        obtain ⟨i, δ, hδ⟩ := hz'
        exact mem_iUnion.2 ⟨δ, mem_iUnion.2 ⟨i, hδ⟩⟩)
      (measure_iUnion_null fun δ : figureEightGroup => measure_iUnion_null fun i : Unit =>
        (measurePreserving_isometryEquiv (D.holonomy δ)).quasiMeasurePreserving.preimage_null
          (hyperbolicMeasure_endCore (fun _ => k) (fun _ => Surgery.meridian v) i)))
  rw [← hhol] at hF
  rw [(hE'.isUniformizingGroup_range hC).measure_eq hs hF, measure_union hdisj
    (IdealTetrahedron.isOpen_cell (isIndependent_cusp hP 1)).measurableSet]

end WRT.FigureEightAsymptotics

end
