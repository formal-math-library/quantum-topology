/-
Tests for the arc graph.
-/
import Canon.Lemmas.Links2.ArcGraph.MarkedArcs
import Canon.Lemmas.Links2.ArcGraph.RayLoop
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassTransport
import Canon.MarkedSurface.TaggedArc.Complex
import Canon.Published2.ArcGraph
import Canon.Surface.Intersection
import Canon.Teichmuller.IdealArc.Sanity

/-!
# Tests for the arc graph

* The edges of an ideal triangulation of a punctured surface are vertices of the arc graph, and any two of them
  are neighbours (`exists_arcClass_edgeSet`, `adj_edgeSet`).
* In the plane without `0` and `1` the half-line from `1` to infinity and the loop at `0` about `1` meet once
  and are in minimal position, so that these ideal arcs are no neighbours (`inMinimalPosition_ray_loop`,
  `intersectionNumber_ray_loop`, `isIdealArc_ray`, `isIdealArc_loop`, `not_adj_ray_loop`).
* Without punctures the arc graph has no vertices (`isEmpty_arcClass`).
* The arc graph is the 1-skeleton of the arc complex `MarkedSurface.arcComplex` (`adj_iff_mem_arcComplex`).
* Two classes can be made disjoint exactly when their intersection number is zero, and different classes are
  then neighbours (`intersectionNumber_eq_zero`, `adj_iff`).
* Isotopies with compact support give no smaller number (`intersectionNumber_le_geometricIntersection`).
* Two lines of the plane that cross are not in minimal position (`not_inMinimalPosition_lines`).
-/

namespace Published2.ArcGraph.Sanity

open Set Teichmuller Teichmuller.DecoratedSpace Surface.PointPush
open Teichmuller.DecoratedSanity Teichmuller.IdealArcSanity

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-! ### Ideal triangulations -/

/-- The edges of an ideal triangulation are vertices of the arc graph. -/
theorem exists_arcClass_edgeSet {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    {F E : Type*} (T : Surface.IdealTriangulation S F E) (e : E) :
    ∃ a : ArcClass ι, a.1 = IsotopyClass.mk (T.edgeSet e) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := T.exists_embedding_edgeSet hS e
  exact ⟨⟨_, T.edgeSet e, ⟨a, ha, hr, h0, h1, T.not_exists_disc_edgeSet hS e⟩, rfl⟩, rfl⟩

/-- Different edges of an ideal triangulation are neighbours. -/
theorem adj_edgeSet {ι : S → Sbar} {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {F E : Type*}
    (T : Surface.IdealTriangulation S F E) {e e' : E} (h : e ≠ e') {a b : ArcClass ι}
    (ha : a.1 = IsotopyClass.mk (T.edgeSet e)) (hb : b.1 = IsotopyClass.mk (T.edgeSet e')) :
    (arcGraph ι).Adj a b := by
  classical
  refine ⟨fun hc => ?_, _, _, ha.symm, hb.symm, T.edgeSet_disjoint h⟩
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  let y : E → {r : ℝ // 0 < r} := Function.update (fun _ => ⟨1, one_pos⟩) e ⟨2, two_pos⟩
  have h1 := signedLength_eq_of_mk_eq hS (Ψ.symm y) (ha.symm.trans ((congrArg Subtype.val hc).trans hb))
  have h2 : (y e : ℝ) = y e' := by
    rw [← Ψ.apply_symm_apply y, hΨ, hΨ, h1]
  simp [y, h.symm] at h2

/-! ### A half-line and a loop -/

/-- No isotopy separates the half-line and the loop: their intersection number is one. -/
theorem intersectionNumber_ray_loop :
    intersectionNumber (IsotopyClass.mk (range ray)) (IsotopyClass.mk (range loop)) = 1 := by
  refine le_antisymm ?_ (le_iInf fun A => le_iInf fun B => le_iInf fun h => ?_)
  · exact encard_ray_inter_loop ▸ iInf_le_of_le _ (iInf_le_of_le _ (iInf_le _ ⟨rfl, rfl⟩))
  · exact one_le_encard_iff_nonempty.2 (inter_nonempty h.1 h.2)

/-- The half-line and the loop are in minimal position. -/
theorem inMinimalPosition_ray_loop : InMinimalPosition (range ray) (range loop) :=
  ⟨finite_of_encard_eq_coe encard_ray_inter_loop,
    encard_ray_inter_loop.trans intersectionNumber_ray_loop.symm⟩

/-- The half-line is an ideal arc, the image of the negative real axis under `w ↦ 1 - w`. -/
theorem isIdealArc_ray : IsIdealArc incl (range ray) := by
  let h : twicePuncturedPlane ≃ₜ twicePuncturedPlane :=
    (Homeomorph.subLeft (1 : ℂ)).subtype fun w => by
      rw [mem_twicePuncturedPlane, mem_twicePuncturedPlane, and_comm]
      simp [sub_eq_zero, eq_comm (a := w)]
  have hr : range ray = h '' negativeAxis := by
    rw [range_ray]
    ext w
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h w, ⟨?_, ?_⟩, Subtype.ext (sub_sub_cancel _ _)⟩
      · simp [h, h1]
      · simpa [h] using h2
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      refine ⟨by simp [h, h1], ?_⟩
      show 1 < (1 - (w : ℂ)).re
      rw [Complex.sub_re, Complex.one_re]
      linarith
  rw [hr]
  exact (isIdealArc_image_iff h (Homeomorph.subLeft (1 : ℂ)).onePointCongr (fun _ => rfl) _).2
    isIdealArc_negativeAxis

/-- The loop is an ideal arc. -/
theorem isIdealArc_loop : IsIdealArc incl (range loop) :=
  range_loop ▸ isIdealArc_bigLoop

/-- The half-line and the loop are no neighbours in the arc graph. -/
theorem not_adj_ray_loop {a b : ArcClass incl} (ha : a.1 = IsotopyClass.mk (range ray))
    (hb : b.1 = IsotopyClass.mk (range loop)) : ¬ (arcGraph incl).Adj a b := by
  rintro ⟨-, A, B, hA, hB, h⟩
  exact (inter_nonempty (hA.trans ha) (hB.trans hb)).ne_empty h.inter_eq

/-- Without punctures there are no ideal arcs. -/
theorem isEmpty_arcClass {ι : S → Sbar} (h : Function.Surjective ι) : IsEmpty (ArcClass ι) :=
  ⟨fun ⟨_, A, hA, _⟩ => not_isIdealArc_of_forall_mem_range ι h A hA⟩

/-- The arc graph of a closed surface without a finite set `M` of points is the 1-skeleton of the arc complex of
the surface with the marked points `M`. -/
theorem adj_iff_mem_arcComplex {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H S] [BoundarylessManifold I S] [CompactSpace S] [T2Space S]
    [LocallyConnectedSpace S] (M : Finset S) :
    ∃ f : MarkedSurface.Arc I M ≃ ArcClass (Subtype.val : ↥(M : Set S)ᶜ → S), ∀ x y, x ≠ y →
      ∀ s : Finset (MarkedSurface.Arc I M), (s : Set (MarkedSurface.Arc I M)) = {x, y} →
        ((arcGraph _).Adj (f x) (f y) ↔ s ∈ (MarkedSurface.arcComplex I M).faces) := by
  refine ⟨Equiv.ofBijective _ (bijective_unmark I), fun x y hxy s hs => ?_⟩
  have hsymm : x.Compatible y → y.Compatible x := by
    rintro (h | ⟨C, C', hC, hC', h⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨C', C, hC', hC, inter_comm C C' ▸ h⟩
  have hne : s.Nonempty := ⟨x, by rw [← Finset.mem_coe, hs]; exact mem_insert _ _⟩
  show (arcGraph _).Adj (unmark I x) (unmark I y) ↔
    s.Nonempty ∧ (s : Set (MarkedSurface.Arc I M)).Pairwise MarkedSurface.Arc.Compatible
  rw [adj_unmark_iff, hs, pairwise_pair, and_iff_right hxy, and_iff_right hne]
  exact ⟨fun h _ => ⟨h, hsymm h⟩, fun h => (h hxy).1⟩

/-! ### Intersection numbers -/

/-- Two classes can be made disjoint exactly when their intersection number is zero. -/
theorem intersectionNumber_eq_zero {a b : IsotopyClass S} : intersectionNumber a b = 0 ↔
    ∃ A B : Set S, IsotopyClass.mk A = a ∧ IsotopyClass.mk B = b ∧ Disjoint A B := by
  constructor
  · intro h
    by_contra! hne
    have h1 : 1 ≤ intersectionNumber a b := le_iInf fun A => le_iInf fun B => le_iInf fun hAB =>
      one_le_encard_iff_nonempty.2 (not_disjoint_iff_nonempty_inter.1 (hne A B hAB.1 hAB.2))
    simp [h] at h1
  · rintro ⟨A, B, hA, hB, h⟩
    refine le_antisymm (iInf_le_of_le A (iInf_le_of_le B (iInf_le_of_le ⟨hA, hB⟩ ?_))) zero_le
    rw [h.inter_eq, encard_empty]

/-- Neighbours in the arc graph are different classes with the intersection number zero. -/
theorem adj_iff {ι : S → Sbar} {a b : ArcClass ι} :
    (arcGraph ι).Adj a b ↔ a ≠ b ∧ intersectionNumber a.1 b.1 = 0 :=
  and_congr_right' intersectionNumber_eq_zero.symm

/-- A continuous family of homeomorphisms that begins with the identity is an isotopy. -/
private theorem isotopicB_of_family {k : unitInterval → S ≃ₜ S}
    (hk : Continuous fun p : unitInterval × S => k p.1 p.2) (h0 : k 0 = Homeomorph.refl S) :
    (k 1).IsotopicB (Homeomorph.refl S) :=
  ContinuousMap.HomotopicWith.symm ⟨⟨⟨⟨fun p => k p.1 p.2, hk⟩, fun x => by simp [h0], fun _ => rfl⟩,
    fun t => (k t).isHomeomorph⟩⟩

/-- Isotopies with compact support give no smaller number of common points. -/
theorem intersectionNumber_le_geometricIntersection (A B : Set S) :
    intersectionNumber (IsotopyClass.mk A) (IsotopyClass.mk B) ≤ Surface.geometricIntersection A B := by
  have key {C D : Set S} (h : Surface.IsotopicWithCompactSupport C D) :
      IsotopyClass.mk D = IsotopyClass.mk C := by
    obtain ⟨k, hk, h0, -, rfl⟩ := h
    exact mk_image_eq (k 1) (isotopicB_of_family hk h0) C
  exact le_iInf fun A' => le_iInf fun B' => le_iInf fun hA => le_iInf fun hB =>
    iInf_le_of_le A' (iInf_le_of_le B' (iInf_le _ ⟨key hA, key hB⟩))

/-- Two lines of the plane that cross are not in minimal position: one of them can be turned and moved off the
other. -/
theorem not_inMinimalPosition_lines :
    ¬ InMinimalPosition {z : ℂ | z.im = 0} {z : ℂ | z.re = 0} := by
  intro h
  let k (t : unitInterval) : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ (Complex.exp ((t : ℝ) * (Real.pi / 2 * Complex.I))) (Complex.exp_ne_zero _)).trans
      (Homeomorph.addRight ((t : ℝ) * Complex.I))
  have hk : Continuous fun p : unitInterval × ℂ => k p.1 p.2 := by
    show Continuous fun p : unitInterval × ℂ =>
      Complex.exp (((p.1 : ℝ) : ℂ) * (Real.pi / 2 * Complex.I)) * p.2 + ((p.1 : ℝ) : ℂ) * Complex.I
    fun_prop
  have h0 : k 0 = Homeomorph.refl ℂ := Homeomorph.ext fun z => by simp [k]
  have h1 : Disjoint {z : ℂ | z.im = 0} (k 1 '' {z : ℂ | z.re = 0}) := by
    rw [disjoint_left]
    rintro _ hz ⟨w, hw : w.re = 0, rfl⟩
    have h2 : k 1 w = Complex.I * w + Complex.I := by
      show Complex.exp (((1 : unitInterval) : ℝ) * (Real.pi / 2 * Complex.I)) * w +
        (((1 : unitInterval) : ℝ) : ℂ) * Complex.I = _
      simp [Complex.exp_pi_div_two_mul_I]
    have h3 : (k 1 w).im = 0 := hz
    rw [h2] at h3
    simp [hw] at h3
  have h2 : intersectionNumber (IsotopyClass.mk {z : ℂ | z.im = 0}) (IsotopyClass.mk {z : ℂ | z.re = 0}) = 0 :=
    intersectionNumber_eq_zero.2 ⟨_, _, rfl, mk_image_eq (k 1) (isotopicB_of_family hk h0) _, h1⟩
  exact eq_empty_iff_forall_notMem.1 (encard_eq_zero.1 (h.2.trans h2)) 0 ⟨rfl, rfl⟩

end Published2.ArcGraph.Sanity
