import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningDirections
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# Carrying crossing data to a diagram which differs in a closed set

Let a diagram have the same points as a link outside a closed set without marked points, and no
crossing inside it. Then there are heights on the diagram which give it the crossing data of the
link outside that set.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A function on a finite set of a metric space extends to a continuous function. -/
lemma exists_continuous_eqOn {X : Type*} [MetricSpace X] {P : Set X} (hP : P.Finite) (f : X → ℝ) :
    ∃ g : X → ℝ, Continuous g ∧ EqOn g f P := by
  classical
  refine ⟨fun x => ∑ q ∈ hP.toFinset, f q * ∏ r ∈ hP.toFinset.erase q, dist x r / dist q r,
    by fun_prop, fun p hp => ?_⟩
  show ∑ q ∈ hP.toFinset, f q * ∏ r ∈ hP.toFinset.erase q, dist p r / dist q r = f p
  rw [Finset.sum_eq_single p]
  · rw [Finset.prod_eq_one fun r hr => ?_, mul_one]
    exact div_self (dist_ne_zero.2 (Finset.ne_of_mem_erase hr).symm)
  · intro q _ hqp
    rw [Finset.prod_eq_zero (i := p) (Finset.mem_erase.2 ⟨hqp.symm, hP.mem_toFinset.2 hp⟩)
      (by rw [dist_self, zero_div]), mul_zero]
  · exact fun h => absurd (hP.mem_toFinset.2 hp) h

/-- A velocity of a loop does not change when the parameter is moved by an integer. -/
lemma CurveDiagram.isStrandDirection_add_int (D : CurveDiagram S) {i : Fin D.numCurves}
    (hi : D.isArc i = false) (t : ℝ) (k : ℤ) (u : EuclideanSpace ℝ (Fin 2)) :
    D.IsStrandDirection i (t + k) u ↔ D.IsStrandDirection i t u := by
  simp [CurveDiagram.IsStrandDirection, hi, D.curveVelocityWithin_add_int hi t k]

namespace Link

variable {L : Link S}

/-- Two strands at one point with different heights meet at a crossing or at a marked point. -/
lemma IsOver.mem_crossingPoints_or_marked {x : S.carrier} {u w : EuclideanSpace ℝ (Fin 2)}
    (h : L.IsOver x u w) : x ∈ L.crossingPoints ∪ S.marked := by
  obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, -, -⟩ := h
  by_cases hm : x ∈ S.marked
  · exact .inr hm
  have hs' := CurveDiagram.mem_innerDomain_of_notMem_marked hs (hi ▸ hm)
  have ht' := CurveDiagram.mem_innerDomain_of_notMem_marked ht (hj ▸ hm)
  refine .inl ⟨i, j, s, hs', t, ht', hi, hj, ?_⟩
  rintro ⟨rfl, k, rfl⟩
  refine hlt.ne ?_
  cases hai : L.isArc i
  · simpa using (L.periodic_height i hai).int_mul k s
  · rw [hai] at hs' ht'
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht'.2, hs'.1]
    have h2 : (((-1 : ℤ)) : ℝ) < k := by push_cast; linarith [ht'.1, hs'.2]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    simp

variable (L) in
/-- The heights of the strands of `L` which share a direction with the strand of `D` at one
parameter. -/
def sharedHeights (D : CurveDiagram S) (i : Fin D.numCurves) (t : ℝ) : Set ℝ :=
  {y | ∃ j, ∃ s ∈ paramDomain (L.isArc j), ∃ u, L.curve j s = D.curve i t ∧
    D.IsStrandDirection i t u ∧ L.IsStrandDirection j s u ∧ L.height j s = y}

/-- The strands of `L` which share a direction with one strand have one height. -/
lemma sharedHeights_subsingleton {D : CurveDiagram S} {i : Fin D.numCurves} {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i)) : (L.sharedHeights D i t).Subsingleton := by
  rintro _ ⟨j, s, hs, u, hx, hu, hu', rfl⟩ _ ⟨k, r, hr, w, hy, hw, hw', rfl⟩
  exact height_eq (hu.transfer hw hu' ht hx.symm) hw' hs hr (hx.trans hy.symm)

/-- A diagram which has the same points as a link outside a closed set without marked points, and
no crossing in it, carries heights with the crossing data of the link outside that set. -/
theorem exists_link_of_image_sdiff_eq (L : Link S) {D : CurveDiagram S} {W : Set S.carrier}
    (hW : IsClosed W) (hWm : ∀ y ∈ S.marked, y ∉ W) (himg : D.image \ W = L.image \ W)
    (hcr : Disjoint D.crossingPoints W) :
    ∃ L' : Link S, L'.toCurveDiagram = D ∧ ∀ x ∉ W, L'.IsOver x = L.IsOver x := by
  classical
  set P : Set S.carrier := D.crossingPoints ∪ S.marked
  have hP : P.Finite := D.finite_crossingPoints.union (Set.toFinite _)
  have hPW : ∀ x ∈ P, x ∉ W := fun x hx =>
    hx.elim (fun h => disjoint_left.1 hcr h) (hWm x)
  have hdir : ∀ x ∉ W, D.directions x = L.directions x := fun x hx =>
    CurveDiagram.directions_eq_of_image_sdiff_eq hW himg hx
  let f : Fin D.numCurves → ℝ → ℝ := fun i t => Classical.epsilon (· ∈ L.sharedHeights D i t)
  have hQ : ∀ i, ({t ∈ Icc (0 : ℝ) 1 | D.curve i t ∈ P}).Finite := fun i => by
    refine (hP.biUnion fun x _ => D.finite_fibre i x).subset fun t ⟨ht, hx⟩ => ?_
    exact mem_iUnion₂.2 ⟨_, hx, ht, rfl⟩
  have key : ∀ i, ∃ h : ℝ → ℝ, Continuous h ∧ (D.isArc i = false → Function.Periodic h 1) ∧
      ∀ t ∈ paramDomain (D.isArc i), D.curve i t ∈ P → h t = f i t := by
    intro i
    cases hi : D.isArc i
    · have hf : Function.Periodic (f i) 1 := fun t => by
        have hc := D.isTransverse.periodic hi t
        have hd := fun u => D.isStrandDirection_add_int hi t 1 u
        simp only [Int.cast_one] at hd
        refine congrArg Classical.epsilon (funext fun y => ?_)
        simp only [sharedHeights, mem_ofPred_eq, hc, hd]
      obtain ⟨g, hg, hgf⟩ := exists_continuous_eqOn
        ((hQ i).image ((↑) : ℝ → AddCircle (1 : ℝ))) hf.lift
      refine ⟨fun t => g t, hg.comp (AddCircle.continuous_mk' 1),
        fun _ t => by simp, fun t _ hx => ?_⟩
      obtain ⟨k, hk, -, hek⟩ := CurveDiagram.exists_unit_translate i
        (show t ∈ innerDomain (D.isArc i) by simp [hi, innerDomain])
      have e : ((t + k : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by simp
      have := hgf (mem_image_of_mem _ (show t + k ∈ {t ∈ Icc (0 : ℝ) 1 | D.curve i t ∈ P} from
        ⟨hk, by rwa [hek]⟩))
      rw [e] at this
      exact this.trans (Function.Periodic.lift_coe hf t)
    · obtain ⟨g, hg, hgf⟩ := exists_continuous_eqOn (hQ i) (f i)
      exact ⟨g, hg, fun h => Bool.noConfusion h, fun t ht hx => hgf ⟨ht, hx⟩⟩
  choose h hc hper hval using key
  have hstar : ∀ i, ∀ t ∈ paramDomain (D.isArc i), D.curve i t ∈ P →
      ∀ j, ∀ s ∈ paramDomain (L.isArc j), ∀ u, L.curve j s = D.curve i t →
        D.IsStrandDirection i t u → L.IsStrandDirection j s u → h i t = L.height j s := by
    intro i t ht hx j s hs u he hu hu'
    have hy : L.height j s ∈ L.sharedHeights D i t := ⟨j, s, hs, u, he, hu, hu', rfl⟩
    rw [hval i t ht hx]
    exact sharedHeights_subsingleton ht (Classical.epsilon_spec (p := (· ∈ L.sharedHeights D i t))
      ⟨_, hy⟩) hy
  let L' : Link S :=
    { toCurveDiagram := D
      height := h
      continuous_height := hc
      periodic_height := hper
      height_ne := fun i j s hs t ht he hne => by
        have hx : D.curve i s ∈ D.crossingPoints := ⟨i, j, s, hs, t, ht, rfl, he.symm, hne⟩
        obtain ⟨k, l, a, ha, b, hb, hax, hbx, hne', hu, hw⟩ :=
          CurveDiagram.exists_crossing_of_directions_subset (hdir _ (hPW _ (.inl hx))).le hs ht rfl
            he.symm hne
        rw [hstar i s (innerDomain_subset _ hs) (.inl hx) k a (innerDomain_subset _ ha) _ hax
            (by simpa using CurveDiagram.isStrandDirection_smul hs one_ne_zero) hu,
          hstar j t (innerDomain_subset _ ht) (by rw [← he]; exact .inl hx) l b
            (innerDomain_subset _ hb) _ (hbx.trans he)
            (by simpa using CurveDiagram.isStrandDirection_smul ht one_ne_zero) hw]
        exact L.height_ne k l a ha b hb (hax.trans hbx.symm) hne' }
  refine ⟨L', rfl, fun x hx => ?_⟩
  funext u w
  refine propext ⟨fun hov => ?_, fun hov => ?_⟩
  · have hxP : x ∈ P := hov.mem_crossingPoints_or_marked
    obtain ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩ := hov
    obtain ⟨k, a, ha, hax, hu'⟩ := (hdir x hx).le ⟨i, s, hs, hi, hu⟩
    obtain ⟨l, b, hb, hbx, hw'⟩ := (hdir x hx).le ⟨j, t, ht, hj, hw⟩
    refine ⟨k, a, ha, l, b, hb, hax, hbx, ?_, hu', hw'⟩
    rwa [← hstar i s hs (hi.symm ▸ hxP) k a ha u (hax.trans hi.symm) hu hu',
      ← hstar j t ht (hj.symm ▸ hxP) l b hb w (hbx.trans hj.symm) hw hw']
  · have hxP : x ∈ P := by
      refine hov.mem_crossingPoints_or_marked.imp (fun hc' => ?_) id
      exact ((CurveDiagram.crossingPoints_sdiff_eq hW himg).ge ⟨hc', hx⟩).1
    obtain ⟨k, a, ha, l, b, hb, hax, hbx, hlt, hu', hw'⟩ := hov
    obtain ⟨i, s, hs, hi, hu⟩ := (hdir x hx).ge ⟨k, a, ha, hax, hu'⟩
    obtain ⟨j, t, ht, hj, hw⟩ := (hdir x hx).ge ⟨l, b, hb, hbx, hw'⟩
    refine ⟨i, s, hs, j, t, ht, hi, hj, ?_, hu, hw⟩
    show h j t < h i s
    rwa [hstar i s hs (hi.symm ▸ hxP) k a ha u (hax.trans hi.symm) hu hu',
      hstar j t ht (hj.symm ▸ hxP) l b hb w (hbx.trans hj.symm) hw hw']

end Link

end Canon.MarkedSurface

end
