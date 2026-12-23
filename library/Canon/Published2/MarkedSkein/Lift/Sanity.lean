/-
Tests for the tangles over the links of a marked surface.
-/
import Canon.Export.Skein.SimpleDiagramTangle
import Canon.Lemmas.Links2.Skein.CrossedFork
import Canon.Published2.MarkedSkein.Lift
import Mathlib.Topology.Separation.Connected

/-!
# Tests for lifted tangles

The points of the tangle, its projection, the order of its strands; any two lifts of one link are
isotopic; two crossed arcs of the half-plane; a link with simultaneous ends has no lift.
-/

namespace Published2.MarkedSkein.LiftTests

noncomputable section

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {L : MulticurveLink I M}

/-- The hypothesis on the marked points holds in the setting of the source: finitely many points
are isolated. -/
theorem isTotallyDisconnected_of_finite [T1Space S] (h : M.Finite) : IsTotallyDisconnected M :=
  fun _ ht hp => not_nontrivial_iff.1 fun hn =>
    IsPreconnected.infinite_of_nontrivial hp hn (h.subset ht)

open Classical in
/-- **The points of the tangle**: those over a point of a curve, at a distance of at most `r` from
the height there. -/
theorem mem_liftedTangle_iff (hM : IsTotallyDisconnected M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ I.boundary S ↔ x.toFun t ∈ M)
    {η : L.curves → ℝ → ℝ} {r : ℝ} (h : IsAdmissible L η r) (q : S × ℝ) :
    q ∈ (liftedTangle L hM hL h).1.1 ↔
      ∃ x : L.curves, ∃ t ∈ MarkedCurve.domain x.1.loop, x.1.toFun t = q.1 ∧ |q.2 - η x t| ≤ r := by
  refine mem_iUnion.trans (exists_congr fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨t, v⟩, ht, rfl⟩
    refine ⟨t, ht.1, rfl, ?_⟩
    rw [show (verticalBand x.1.toFun (η x) r (t, v)).2 - η x t = r * v by simp [verticalBand],
      abs_mul, abs_of_pos h.1]
    exact mul_le_of_le_one_right h.1.le (abs_le.2 ht.2)
  · rintro ⟨t, ht, h1, h2⟩
    have hr := h.1
    refine ⟨(t, (q.2 - η x t) / r), ⟨ht, abs_le.1 ?_⟩, Prod.ext h1 ?_⟩
    · rwa [abs_div, abs_of_pos hr, div_le_one hr]
    · show η x t + r * ((q.2 - η x t) / r) = q.2
      field_simp
      ring

open Classical in
/-- **The projection of the tangle** to the surface consists of the curves of the link. -/
theorem image_fst_liftedTangle (hM : IsTotallyDisconnected M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ I.boundary S ↔ x.toFun t ∈ M)
    {η : L.curves → ℝ → ℝ} {r : ℝ} (h : IsAdmissible L η r) :
    Prod.fst '' (liftedTangle L hM hL h).1.1 = ⋃ x : L.curves, range x.1.toFun := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, t, -, hx, -⟩ := (mem_liftedTangle_iff hM hL h q).1 hq
    exact mem_iUnion.2 ⟨x, t, hx⟩
  · intro hp
    obtain ⟨x, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, e⟩ : ∃ s ∈ MarkedCurve.domain x.1.loop, x.1.toFun s = x.1.toFun t := by
      cases hx : x.1.loop
      · exact ⟨_, (projIcc (0 : ℝ) 1 zero_le_one t).2, (x.1.2.2.1 hx t).symm⟩
      · exact ⟨t, mem_univ t, rfl⟩
    refine ⟨(x.1.toFun t, η x s), (mem_liftedTangle_iff hM hL h _).2 ⟨x, s, hs, e, ?_⟩, rfl⟩
    rw [sub_self, abs_zero]
    exact h.1.le

open Classical in
/-- **The upper strand is higher**: if the strand `a` passes over another strand `b`, then every
point of the band of `a` over their common point lies above every point of the band of `b`. -/
theorem lt_of_over {η : L.curves → ℝ → ℝ} {r : ℝ} (h : IsAdmissible L η r) {a b : L.curves × ℝ}
    (hab : L.Over a b) (hne : a ≠ b) {u v : ℝ} (hu : |u - η a.1 a.2| ≤ r)
    (hv : |v - η b.1 b.2| ≤ r) : v < u := by
  have := h.2.2 a b hab hne
  linarith [(abs_le.1 hu).1, (abs_le.1 hv).2]

open Classical in
/-- **Simultaneous ends cannot be lifted**: a link with two different strands each of which is at
or above the other has no admissible heights. -/
theorem not_isAdmissible_of_simultaneous {a b : L.curves × ℝ} (hab : L.Over a b)
    (hba : L.Over b a) (hne : a ≠ b) (η : L.curves → ℝ → ℝ) (r : ℝ) : ¬IsAdmissible L η r :=
  fun h => by linarith [h.2.2 a b hab hne, h.2.2 b a hba hne.symm, h.1]

open Classical in
/-- On the way from one system of admissible heights to another all heights are admissible. -/
theorem isAdmissible_lerp {η η' : L.curves → ℝ → ℝ} {r r' : ℝ} (h : IsAdmissible L η r)
    (h' : IsAdmissible L η' r') {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsAdmissible L (fun x t => (1 - u) * η x t + u * η' x t) ((1 - u) * r + u * r') := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := by
    intro a b ha hb
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) ha.le) (mul_pos h0 hb)
  refine ⟨key _ _ h.1 h'.1, fun x => ⟨?_, fun hx t => ?_⟩, fun a b hab hne => ?_⟩
  · exact (contDiffOn_const.mul (h.2.1 x).1).add (contDiffOn_const.mul (h'.2.1 x).1)
  · show (1 - u) * η x (t + 1) + u * η' x (t + 1) = _
    rw [(h.2.1 x).2 hx t, (h'.2.1 x).2 hx t]
  · have := key _ _ (sub_pos.2 (h.2.2 a b hab hne)) (sub_pos.2 (h'.2.2 a b hab hne))
    linarith

open Classical in
/-- **Two lifts of one link are isotopic**, whatever the heights and the widths. -/
theorem isotopicB_liftedTangle (hM : IsTotallyDisconnected M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ I.boundary S ↔ x.toFun t ∈ M)
    {η η' : L.curves → ℝ → ℝ} {r r' : ℝ} (h : IsAdmissible L η r) (h' : IsAdmissible L η' r') :
    (liftedTangle L hM hL h).IsotopicB (liftedTangle L hM hL h') := by
  let e := (Fintype.equivFin {x : L.curves // x.1.loop = true}).symm
  let f := (Fintype.equivFin {x : L.curves // x.1.loop = false}).symm
  have hsm : ∀ (x : L.curves) (D : Set (ℝ × ℝ)), D ⊆ Prod.fst ⁻¹' MarkedCurve.domain x.1.loop →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ × ℝ =>
        verticalBand x.1.toFun (fun t => (1 - p.1) * η x t + p.1 * η' x t)
          ((1 - p.1) * r + p.1 * r') p.2) (univ ×ˢ D) := by
    intro x D hD
    have hmap : MapsTo (fun p : ℝ × ℝ × ℝ => p.2.1) (univ ×ˢ D) (MarkedCurve.domain x.1.loop) :=
      fun p hp => hD hp.2
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
    have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    refine (x.1.2.2.2.1.comp hc.contMDiff.contMDiffOn hmap).prodMk ?_
    refine ContDiffOn.contMDiffOn ?_
    exact (((contDiff_const.sub hu).contDiffOn.mul ((h.2.1 x).1.comp hc.contDiffOn hmap)).add
      (hu.contDiffOn.mul ((h'.2.1 x).1.comp hc.contDiffOn hmap))).add
      ((((contDiff_const.sub hu).mul contDiff_const).add (hu.mul contDiff_const)).mul hv).contDiffOn
  refine ⟨_, _, fun u i => verticalBand (e i).1.1.toFun
      (fun t => (1 - u) * η (e i).1 t + u * η' (e i).1 t) ((1 - u) * r + u * r'),
    fun u j => verticalBand (f j).1.1.toFun
      (fun t => (1 - u) * η (f j).1 t + u * η' (f j).1 t) ((1 - u) * r + u * r'),
    fun _ _ => (), ⟨fun i => ?_, fun j => ?_⟩, fun u hu => ?_, ?_, ?_⟩
  · refine contMDiffOn_univ.1 (univ_prod_univ ▸ hsm (e i).1 univ fun p _ => ?_)
    show p.1 ∈ MarkedCurve.domain (e i).1.1.loop
    rw [(e i).2]
    exact mem_univ _
  · refine hsm (f j).1 bandRect fun p hp => ?_
    show p.1 ∈ MarkedCurve.domain (f j).1.1.loop
    rw [(f j).2]
    exact hp.1
  · have hA := isAdmissible_lerp h h' hu
    exact MulticurveBands.isTangleParam hM hL hA.1 (fun x => (hA.2.1 x).1)
      (fun x => (hA.2.1 x).2) hA.lt_abs_sub e f
  · have h1 := MulticurveBands.bandSystemSet_eq η r e f
    have h2 := MulticurveBands.bandEnds_eq η r f
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact Prod.ext h1.symm (funext fun _ => h2.symm)
  · have h1 := MulticurveBands.bandSystemSet_eq η' r' e f
    have h2 := MulticurveBands.bandEnds_eq η' r' f
    simp only [sub_self, one_mul, zero_mul, zero_add]
    exact Prod.ext h1.symm (funext fun _ => h2.symm)

end General

section Simple

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {M : Set S} {L : MulticurveLink (𝓡∂ 2) M}

open Classical in
/-- The lifts of a link without crossings are the tangles over simple diagrams of
`Export.IsSimpleDiagramTangle`, if the arcs leave the boundary transversely. -/
theorem isSimpleDiagramTangle_liftedTangle (hM : IsTotallyDisconnected M)
    (hL : ∀ x ∈ L.curves, ∀ t, x.toFun t ∈ (𝓡∂ 2).boundary S ↔ x.toFun t ∈ M)
    {η : L.curves → ℝ → ℝ} {r : ℝ} (h : IsAdmissible L η r) (hS : IsSimpleMulticurve L.curves)
    (ht : ∀ x : L.curves, x.1.loop = false → ∀ t ∈ ({0, 1} : Set ℝ),
      (x.1.outward t : EuclideanSpace ℝ (Fin 2)) 0 ≠ 0) {n : ℕ} (e : Fin n ≃ L.curves) :
    Export.IsSimpleDiagramTangle (liftedTangle L hM hL h) (fun i => (e i).1.loop)
      fun i => (e i).1.toFun := by
  refine ⟨⟨fun i => (e i).1, fun i => ⟨rfl, rfl⟩, ?_, fun i => ht (e i)⟩, fun i => η (e i), r,
    h.1, fun i => h.2.1 _, ?_⟩
  · have h1 : (Finset.univ.val.map fun i => (e i).1) = L.curves := by
      rw [← Function.comp_def (fun x : L.curves => x.1) e, ← Multiset.map_map]
      have h2 := congrArg Finset.val (Finset.map_univ_equiv e)
      rw [Finset.map_val] at h2
      exact (congrArg _ h2).trans (Multiset.map_univ_coe L.curves)
    rw [h1]
    exact hS
  · exact (e.surjective.iUnion_comp fun x : L.curves => verticalBand x.1.toFun (η x) r ''
      (MarkedCurve.domain x.1.loop ×ˢ Icc (-1) 1)).symm

end Simple

section CrossedFork

attribute [local instance] CrossedFork.fact_finrank

open Classical in
/-- Heights for the crossed arcs of the half-plane: the upper one is at height `3`, the lower one
at height `0`. -/
def height (x : CrossedFork.link.curves) (_ : ℝ) : ℝ :=
  if x.1 = CrossedFork.arc true then 3 else 0

/-- The heights are admissible for bands of half-width `1`. -/
theorem isAdmissible_height : IsAdmissible CrossedFork.link height 1 := by
  classical
  refine ⟨one_pos, fun _ => ⟨contDiffOn_const, fun _ _ => rfl⟩, fun a b hab hne => ?_⟩
  obtain ⟨⟨p, ha, hb⟩, hor⟩ := hab
  have hdiff : a.1.1 ≠ b.1.1 := fun e => hne (CrossArcs.injOn_strands_pair rfl rfl
    CrossedFork.arc_ne (CrossedFork.injOn_arc _) (CrossedFork.injOn_arc _) p ha hb e)
  have hb' : b.1.1 ≠ CrossedFork.arc true := fun e => hdiff ((hor e).trans e.symm)
  have ha' : a.1.1 = CrossedFork.arc true := by
    rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e
    · exact e
    · rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
      · exact absurd e' hb'
      · exact absurd (e.trans e'.symm) hdiff
  rw [height, height, if_pos ha', if_neg hb']
  norm_num

/-- The tangle over the two crossed arcs of the half-plane. -/
def forkTangle : MarkedTangle (𝓡∂ 2) CrossedFork.marked :=
  liftedTangle CrossedFork.link CrossedFork.isTotallyDisconnected_marked
    (fun _ hx t => CrossedFork.mem_boundary_iff hx t) isAdmissible_height

/-- **Two crossed arcs**: the upper arc stands between the heights `2` and `4`, the lower one
between `-1` and `1`. -/
theorem mem_forkTangle_iff (q : EuclideanHalfSpace 2 × ℝ) :
    q ∈ forkTangle.1.1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ((CrossedFork.arc true).toFun t = q.1 ∧ |q.2 - 3| ≤ 1) ∨
        ((CrossedFork.arc false).toFun t = q.1 ∧ |q.2| ≤ 1) := by
  classical
  refine (mem_liftedTangle_iff _ _ _ q).trans ⟨?_, ?_⟩
  · rintro ⟨x, t, ht, h1, h2⟩
    rcases CrossArcs.eq_or_eq_of_pair x with e | e
    · rw [e] at ht h1
      rw [height, if_pos e] at h2
      exact ⟨t, ht, Or.inl ⟨h1, h2⟩⟩
    · rw [e] at ht h1
      rw [height, if_neg (e.trans_ne CrossedFork.arc_ne.symm), sub_zero] at h2
      exact ⟨t, ht, Or.inr ⟨h1, h2⟩⟩
  · have hmem : ∀ b, ∃ x : CrossedFork.link.curves, x.1 = CrossedFork.arc b := fun b =>
      PlaneMarkedCurve.exists_coe_eq (show CrossedFork.arc b ∈
        ({CrossedFork.arc true, CrossedFork.arc false} : Multiset _) by cases b <;> simp)
    rintro ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨x, hx⟩ := hmem true
      refine ⟨x, t, ?_, ?_, ?_⟩
      · rw [hx]; exact ht
      · rw [hx]; exact h1
      · rw [height, if_pos hx]; exact h2
    · obtain ⟨x, hx⟩ := hmem false
      refine ⟨x, t, ?_, ?_, ?_⟩
      · rw [hx]; exact ht
      · rw [hx]; exact h1
      · rw [height, if_neg (hx.trans_ne CrossedFork.arc_ne.symm), sub_zero]; exact h2

/-- The tangle has two ends over the origin, at the heights `0` and `3`. -/
theorem mem_ends_forkTangle_iff (z : ℝ) :
    (CrossedFork.origin, z) ∈ forkTangle.1.2 () ↔ |z - 3| ≤ 1 ∨ |z| ≤ 1 := by
  refine (and_iff_left CrossedFork.origin_mem).trans ((mem_forkTangle_iff _).trans ⟨?_, ?_⟩)
  · rintro ⟨t, -, h | h⟩
    exacts [Or.inl h.2, Or.inr h.2]
  · exact fun h => ⟨0, left_mem_Icc.2 zero_le_one,
      h.imp (fun h => ⟨CrossedFork.arc_zero _, h⟩) fun h => ⟨CrossedFork.arc_zero _, h⟩⟩

end CrossedFork

end

end Published2.MarkedSkein.LiftTests
