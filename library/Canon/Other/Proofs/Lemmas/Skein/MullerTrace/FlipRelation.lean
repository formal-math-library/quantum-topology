import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.EdgeLink
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.FlipSeed
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningRelations
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpanningResolution
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SpineCrossing

/-!
# The exchange relation of the two diagonals

In the Muller algebra the product of the two diagonals of a quadrilateral is a combination of the
two products of opposite sides, with powers of `v` as coefficients. The crossing is resolved by
the Kauffman relation, and the two smoothings differ from the superpositions of opposite sides
only in the orders of their ends.

## Main results

* `Canon.IdealTriangulation.IsSmoothQuad.exists_exchange_links`
-/

noncomputable section

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace MarkedSurface

variable {S : MarkedSurface}

/-- Links on diagrams without crossings with the same points have the same crossing data away from
the ends. -/
lemma Link.sameCrossings_of_isCrossingless (hb : S.BoundaryMarked) {L L' : Link S}
    (hL : L.IsCrossingless) (h : L.image = L'.image) : L.SameCrossings L' := by
  have hL' : L'.IsCrossingless := (CurveDiagram.isCrossingless_iff_of_image_eq h).1 hL
  refine ⟨h, fun x hx => ?_⟩
  have hm : x ∉ S.marked := hx.elim id fun h' h'' => h' (hb h'')
  have key : ∀ K : Link S, K.IsCrossingless → ∀ u w, ¬K.IsOver x u w := fun K hK u w ho => by
    rcases ho.mem_crossingPoints_or_marked with h' | h'
    · rw [CurveDiagram.crossingPoints_eq_empty_iff.2 hK] at h'
      exact h'
    · exact hm h'
  exact funext₂ fun u w => propext (iff_of_false (key L hL u w) (key L' hL' u w))

/-- A link with simultaneous ends is not changed by reversing its crossing data. -/
lemma CurveDiagram.IsCrossingless.flatLink_reverse {G : CurveDiagram S} (hG : G.IsCrossingless) :
    hG.flatLink.reverse = hG.flatLink := by
  simp [IsCrossingless.flatLink, Link.reverse, Link.ofHeights]

/-- Of two curves, the higher lies over the lower. -/
lemma Link.isSuperposition_pair {D : CurveDiagram S} {c : Fin D.numCurves → ℝ}
    (hc : ∀ i j, ∀ s ∈ innerDomain (D.isArc i), ∀ t ∈ innerDomain (D.isArc j),
      D.curve i s = D.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) → c i ≠ c j)
    {i j : Fin D.numCurves} (hij : i ≠ j) (hcov : ∀ k, k = i ∨ k = j) (hlt : c j < c i)
    (hi : (D.single i).IsCrossingless) (hj : (D.single j).IsCrossingless) :
    Link.IsSuperposition hi.flatLink hj.flatLink (Link.ofHeights D c hc) := by
  refine ⟨⟨?_, fun x => disjoint_left.2 fun u ⟨_, s, hs, hx, hu⟩ ⟨_, t, ht, hy, hw⟩ => ?_⟩,
    fun x u w => ⟨?_, ?_⟩⟩
  · show D.image = (D.single i).image ∪ (D.single j).image
    rw [CurveDiagram.image_single, CurveDiagram.image_single]
    ext x
    simp only [CurveDiagram.image, mem_iUnion, mem_union]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => h.elim (fun h => ⟨i, h⟩) fun h => ⟨j, h⟩⟩
    rcases hcov k with rfl | rfl
    exacts [.inl hk, .inr hk]
  · exact hij (CurveDiagram.IsStrandDirection.unique (D := D) (i := i) (j := j) hu hw hs ht
      (hx.trans hy.symm)).1
  · rintro ⟨a, s, hs, b, t, ht, ha, hb', hlt', hu, hw⟩
    replace hlt' : c b < c a := hlt'
    rcases hcov a with rfl | rfl <;> rcases hcov b with rfl | rfl
    · exact absurd hlt' (lt_irrefl _)
    · exact .inr (.inr ⟨⟨(0 : Fin 1), s, hs, ha, hu⟩, ⟨(0 : Fin 1), t, ht, hb', hw⟩⟩)
    · exact absurd hlt' hlt.not_gt
    · exact absurd hlt' (lt_irrefl _)
  · rintro (h | h | ⟨⟨_, s, hs, hx, hu⟩, ⟨_, t, ht, hy, hw⟩⟩)
    · rw [hi.flatLink_isOver] at h; exact h.elim
    · rw [hj.flatLink_isOver] at h; exact h.elim
    · exact ⟨i, s, hs, j, t, ht, hx, hy, hlt, hu, hw⟩

namespace MullerAlgebra

/-- For two curves without crossing there is an integer, the twist of the first over the second,
through which links on their union and the product in the other order compare with their
product. -/
lemma exists_twist_pair (hb : S.BoundaryMarked) {D : CurveDiagram S} (hD : D.IsCrossingless)
    {i j : Fin D.numCurves} (hij : i ≠ j) (hcov : ∀ k, k = i ∨ k = j)
    (hi : (D.single i).IsCrossingless) (hj : (D.single j).IsCrossingless) :
    ∃ σ : ℤ, ∀ (R : Type*) [CommRing R] (v : Rˣ),
      (∀ L : Link S, L.image = D.image → mk R v L = ((v ^ (L.endpointTwist - σ) : Rˣ) : R) •
        (mk R v hi.flatLink * mk R v hj.flatLink)) ∧
      mk R v hi.flatLink * mk R v hj.flatLink = ((v ^ (2 * σ) : Rˣ) : R) •
        (mk R v hj.flatLink * mk R v hi.flatLink) := by
  let c : Fin D.numCurves → ℝ := fun k => if k = i then 1 else 0
  have hc : c j < c i := by simp [c, hij.symm]
  have hh : ∀ a b, ∀ s ∈ innerDomain (D.isArc a), ∀ t ∈ innerDomain (D.isArc b),
      D.curve a s = D.curve b t → ¬(a = b ∧ ∃ k : ℤ, t = s + k) → c a ≠ c b :=
    fun a b s hs t ht e hne => absurd (hD a b s hs t ht e) hne
  set P := Link.ofHeights D c hh
  have hP := Link.isSuperposition_pair hh hij hcov hc hi hj
  refine ⟨P.endpointTwist, fun R _ v => ?_⟩
  have hprod := mk_mul_mk_of_isSuperposition (R := R) (v := v) hP
  have h1 : ∀ L : Link S, L.image = D.image → mk R v L =
      ((v ^ (L.endpointTwist - P.endpointTwist) : Rˣ) : R) •
        (mk R v hi.flatLink * mk R v hj.flatLink) := fun L hL => by
    rw [hprod]
    exact mk_eq_smul_of_sameCrossings
      ((Link.sameCrossings_of_isCrossingless hb
        ((CurveDiagram.isCrossingless_iff_of_image_eq hL).2 hD)
        hL : L.SameCrossings P))
  refine ⟨h1, ?_⟩
  have hrev := hP.reverse
  rw [hi.flatLink_reverse, hj.flatLink_reverse] at hrev
  rw [mk_mul_mk_of_isSuperposition hrev, h1 P.reverse rfl, smul_smul, ← Units.val_mul, ← zpow_add,
    Link.reverse_endpointTwist, show 2 * P.endpointTwist + (-P.endpointTwist - P.endpointTwist) = 0
      by ring, zpow_zero, Units.val_one, one_smul]

end MullerAlgebra

end MarkedSurface

namespace IdealTriangulation.IsSmoothQuad

open MarkedSurface discSurface

variable {S : MarkedSurface} {T : IdealTriangulation S} {f₁ f₂ : Fin T.numFaces} {k₁ k₂ : Fin 3}
  {Φ : ℝ × ℝ → S.carrier} (hQ : T.IsSmoothQuad f₁ k₁ f₂ k₂ Φ) (hne : f₁ ≠ f₂)
  (h : T.side f₁ k₁ = T.side f₂ k₂) (hb : S.BoundaryMarked) {g : Fin 4 → ℝ → S.carrier}
  (hg : StraightenedEnds (quadRadius Φ) (9 / 10) (quadCore Φ) g)

/-- A single curve of a diagram on the spine has no crossing. -/
lemma single_spine_isCrossingless {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {k : Fin n → Bool → Fin 4} (hc : ∀ i, IsSpineArc (c i) (k i))
    (hk : Function.Injective (Function.uncurry k))
    (hp : IsPlaneMulticurve cardinalPoints (fun _ => true) c) (i : Fin n) :
    ((hQ.spineDiagram hne h hb hg hc hk hp).single i).IsCrossingless :=
  fun a b s hs t ht e => ⟨Subsingleton.elim (α := Fin 1) a b, 0, by
    simp [(hc i).isPlaneArc.injOn hs ht
      (hQ.spineMap_injOn hg ((hc i).mem_spineSet hs) ((hc i).mem_spineSet ht) e)]⟩

/-- The smoothings of the crossing on the spine have no crossing. -/
lemma smoothSpine_isCrossingless {η : ℝ} (hη : η = 1 ∨ η = -1) :
    (hQ.smoothSpine hne h hb hg hη).IsCrossingless := by
  intro (i : Fin 2) (j : Fin 2) s (hs : s ∈ Ioo (0 : ℝ) 1) t (ht : t ∈ Ioo (0 : ℝ) 1) e
  have hc := isSpineArc_smoothing hη
  have e' := hQ.spineMap_injOn hg ((hc i).mem_spineSet hs) ((hc j).mem_spineSet ht) e
  suffices hij : i = j ∧ t = s from ⟨hij.1, 0, by simp [hij.2]⟩
  fin_cases i <;> fin_cases j
  · exact ⟨rfl, ((hc 0).isPlaneArc.injOn hs ht e').symm⟩
  · exact absurd e' (smoothArc_ne hη hs ht)
  · exact absurd e'.symm (smoothArc_ne hη ht hs)
  · exact ⟨rfl, ((hc 1).isPlaneArc.injOn hs ht e').symm⟩

include hQ hb hg in
/-- A smoothed arc on the spine is arc homotopic to the side at its quarter of the circle. -/
lemma exists_smoothSide_isArcHomotopic {η ε : ℝ} (hη : η = 1 ∨ η = -1) (hε : ε = 1 ∨ ε = -1)
    {e : IdealArc S} (he : BijOn Φ (quarterArc ε (-(ε * η))) e.inner) :
    ∃ b : Bool, IsArcHomotopic (spineMap Φ g ∘ smoothArc η ε)
      fun t => e.toFun (bif b then 1 - t else t) := by
  let τ : ℝ → ℝ := fun t => (1 - ε) / 2 + ε * t
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    planePoint (ε * √(τ t)) (-(ε * η) * √(1 - τ t))
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  have hτ : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    rcases hε with rfl | rfl <;> constructor <;> simp only [τ] <;> linarith [ht.1, ht.2]
  have hτi : ∀ t ∈ Ioo (0 : ℝ) 1, τ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases hε with rfl | rfl <;> constructor <;> simp only [τ] <;> linarith [ht.1, ht.2]
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖q t‖ = 1 := fun t ht => norm_planePoint_eq_one (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (hτ t ht).1, Real.sq_sqrt (sub_nonneg.2 (hτ t ht).2)]
    linear_combination (τ t + (1 - τ t) * η * η) * hε2 + (1 - τ t) * hη2)
  have hqc : Continuous q := by
    simp only [q, τ]
    exact continuous_planePoint (by fun_prop) (by fun_prop)
  have hquarter : ∀ t ∈ Ioo (0 : ℝ) 1, planePair (q t) ∈ quarterArc ε (-(ε * η)) := fun t ht => by
    have h1 := Real.sqrt_pos.2 (hτi t ht).1
    have h2 := Real.sqrt_pos.2 (sub_pos.2 (hτi t ht).2)
    refine ⟨?_, ?_, ?_⟩
    · simp only [q, planePair_apply, planePoint_zero]
      rw [← mul_assoc, hε2, one_mul]
      exact h1
    · simp only [q, planePair_apply, planePoint_one]
      rw [← mul_assoc, show -(ε * η) * -(ε * η) = (ε * ε) * (η * η) by ring, hε2, hη2, one_mul,
        one_mul]
      exact h2
    · have := norm_sq_plane (q t)
      rw [hnorm t (Ioo_subset_Icc_self ht), one_pow] at this
      exact this.symm
  have hqm : ∀ t ∈ Ioo (0 : ℝ) 1, Φ (planePair (q t)) ∉ S.marked := fun t ht => by
    obtain ⟨u, hu, hue⟩ := he.mapsTo (hquarter t ht)
    exact hue ▸ e.notMem_marked u hu
  obtain ⟨b, hb'⟩ := e.exists_isArcHomotopic (σ := fun t => Φ (planePair (q t)))
    (hQ.continuousOn_quadPoint.comp hqc.continuousOn fun t ht =>
      mem_closedBall_zero_iff.2 (hnorm t ht).le)
    (fun s hs t ht e' => by
      have h1 := congrArg Prod.fst (he.injOn (hquarter s hs) (hquarter t ht) e')
      simp only [q, planePair_apply, planePoint_zero] at h1
      have h2 : √(τ s) = √(τ t) := by
        rcases hε with rfl | rfl <;> linarith
      rw [Real.sqrt_inj (hτi s hs).1.le (hτi t ht).1.le] at h2
      rcases hε with rfl | rfl <;> simp only [τ] at h2 <;> linarith)
    (by
      rw [← he.image_eq]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact mem_image_of_mem Φ (hquarter t ht)
      · rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, rfl⟩
        simp only at hx hy hxy
        have hy0 : y ≠ 0 := fun e => by simp [e] at hy
        have hx0' : x ≠ 0 := fun e => by simp [e] at hx
        have hy2 : 0 < y ^ 2 := by positivity
        have hx2 : x ^ 2 < 1 := by linarith
        have hx0 : 0 < x ^ 2 := by positivity
        refine ⟨ε * (x ^ 2 - (1 - ε) / 2), ?_, congrArg Φ ?_⟩
        · rcases hε with rfl | rfl <;> constructor <;> linarith
        have hτx : τ (ε * (x ^ 2 - (1 - ε) / 2)) = x ^ 2 := by
          show (1 - ε) / 2 + ε * (ε * (x ^ 2 - (1 - ε) / 2)) = x ^ 2
          linear_combination (x ^ 2 - (1 - ε) / 2) * hε2
        simp only [q, planePair_apply, planePoint_zero, planePoint_one, hτx, Prod.mk.injEq]
        rw [show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
        rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> constructor <;>
          cases abs_cases x <;> cases abs_cases y <;> linarith)
  refine ⟨b, ((hQ.isArcHomotopic_spine hb hg (isSpineArc_smoothArc hη hε)).trans ?_).trans hb'⟩
  refine hQ.isArcHomotopic_of_sameEnds ?_ hqc.continuousOn
    (fun t ht => (isSpineArc_smoothArc hη hε).norm_le_one ht) (fun t ht => (hnorm t ht).le)
    (isPlaneArc_smoothArc hη hε).inner_norm hqm ?_ ?_
  · exact (isPlaneArc_smoothArc hη hε).smooth.continuous.continuousOn
  all_goals
    have h0 := smoothArc_end (η := η) (ε := ε) (by rw [sq]; exact hη2) false
    have h1 := smoothArc_end (η := η) (ε := ε) (by rw [sq]; exact hη2) true
    simp only [endParam, Bool.cond_false, Bool.cond_true] at h0 h1
    first | rw [h0] | rw [h1]
    rcases hη with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num [q, τ]

include hQ hb in
/-- **The exchange relation.** There are links on the two diagonals of the quadrilateral and on
its four sides whose classes satisfy it, with exponents independent of the ground ring. -/
theorem exists_exchange_links : ∃ (X Y A B C D : Link S) (τ σ₁ σ₂ : ℤ),
    T.ExchangeLinks f₁ k₁ f₂ k₂ X Y A B C D τ σ₁ σ₂ ∧
      ∀ (T' : IdealTriangulation S) (i' : Fin T'.numEdges), T'.edge i' = hQ.diagonal hne h →
        T'.IsEdgeLink i' Y := by
  obtain ⟨g, hg⟩ := hQ.exists_straightenedRadii hne h hb
  have hcl := fun {n : ℕ} {c : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {k : Fin n → Bool → Fin 4} => hQ.single_spine_isCrossingless hne h hb hg (c := c) (k := k)
  -- the two diagonals, the first over the second
  set K := hQ.crossSpine hne h hb hg
  have hX : (K.single (0 : Fin 2)).IsCrossingless :=
    hcl isSpineArc_cross crossEnd_injective crossDiagram_isPlane 0
  have hY : (K.single (1 : Fin 2)).IsCrossingless :=
    hcl isSpineArc_cross crossEnd_injective crossDiagram_isPlane 1
  let c : Fin K.numCurves → ℝ := (![1, 0] : Fin 2 → ℝ)
  have hc : ∀ i j, ∀ s ∈ innerDomain (K.isArc i), ∀ t ∈ innerDomain (K.isArc j),
      K.curve i s = K.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) → c i ≠ c j := by
    intro (i : Fin 2) (j : Fin 2) s hs t ht e hne' hij
    obtain rfl : i = j := by
      fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
    exact hne' ⟨rfl, 0, by simp [(isSpineArc_cross i).isPlaneArc.injOn hs ht
      (hQ.spineMap_injOn hg ((isSpineArc_cross i).mem_spineSet hs)
        ((isSpineArc_cross i).mem_spineSet ht) e)]⟩
  set L := Link.ofHeights K c hc
  have hsup : Link.IsSuperposition hX.flatLink hY.flatLink L :=
    Link.isSuperposition_pair hc (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide : (0 : Fin 2) ≠ 1)
      (fun k => (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k) (by simp [c]) hX hY
  have hrev := hsup.reverse
  rw [hX.flatLink_reverse, hY.flatLink_reverse] at hrev
  -- the first axis of the window is over the second
  have hover : L.IsOver (quadWindow Φ 0)
      (mfderiv (𝓡 2) (𝓡∂ 2) (quadWindow Φ) 0 (EuclideanSpace.single 0 1))
      (mfderiv (𝓡 2) (𝓡∂ 2) (quadWindow Φ) 0 (EuclideanSpace.single 1 1)) := by
    have hhalf : (1 / 2 : ℝ) ∈ paramDomain true := ⟨by norm_num, by norm_num⟩
    have hmid : |2 * (1 / 2 : ℝ) - 1| < 9 / 10 := by norm_num
    have hval : ∀ i : Fin 2, ![hLine, vLine] i (1 / 2) = compress 0 := by
      intro i; fin_cases i <;> refine plane_ext ?_ ?_ <;> simp [hLine, vLine, compress]
    have hK : ∀ i : Fin 2, spineMap Φ g (![hLine, vLine] i (1 / 2)) = quadWindow Φ 0 := fun i => by
      rw [hval, spineMap, if_pos (by norm_num [compress, planePoint_eq_zero.2])]
      rfl
    have hdir : ∀ (i : Fin 2), K.IsStrandDirection i (1 / 2)
        (mfderiv (𝓡 2) (𝓡∂ 2) (quadWindow Φ) 0 (EuclideanSpace.single i 1)) := fun i => by
      refine ⟨1 / 2, by norm_num, fun _ => ⟨fun e => by norm_num at e, fun e => by norm_num at e⟩,
        ?_⟩
      show _ = (1 / 2 : ℝ) • curveVelocityWithin S true (spineMap Φ g ∘ ![hLine, vLine] i) (1 / 2)
      rw [hQ.velocity_spine_middle (isSpineArc_cross i) hmid, hQ.mfderiv_quadWindow_zero, hval]
      refine Eq.trans (congrArg _ ?_) (map_smul _ _ _)
      fin_cases i <;> simp [deriv_hLine, deriv_vLine] <;>
        exact Prod.ext (by show _ = (2⁻¹ : ℝ) * _; norm_num) (by show _ = (2⁻¹ : ℝ) * _; norm_num)
    refine ⟨(0 : Fin 2), 1 / 2, hhalf, (1 : Fin 2), 1 / 2, hhalf, hK 0, hK 1, ?_, hdir 0, hdir 1⟩
    show c (1 : Fin 2) < c (0 : Fin 2)
    simp [c]
  obtain ⟨LA, LB, htri, hA, hB, htA, htB⟩ := Link.exists_isKauffmanTriple_of_isOver
    (hQ.isResolution_spine hne h hb hg)
    (by rw [CurveDiagram.crossingPoints_eq_empty_iff.2
          (hQ.smoothSpine_isCrossingless hne h hb hg _)]
        exact empty_disjoint _)
    (by rw [CurveDiagram.crossingPoints_eq_empty_iff.2
          (hQ.smoothSpine_isCrossingless hne h hb hg _)]
        exact empty_disjoint _) hover
  -- the two pairs of opposite sides
  set P := hQ.smoothSpine hne h hb hg (η := 1) (.inl rfl)
  set M := hQ.smoothSpine hne h hb hg (η := -1) (.inr rfl)
  have hP : ∀ i : Fin 2, (P.single i).IsCrossingless :=
    hcl (isSpineArc_smoothing (.inl rfl)) (smoothEnd_injective (.inl rfl))
      (smoothing_isPlane 1 (.inl rfl))
  have hM : ∀ i : Fin 2, (M.single i).IsCrossingless :=
    hcl (isSpineArc_smoothing (.inr rfl)) (smoothEnd_injective (.inr rfl))
      (smoothing_isPlane (-1) (.inr rfl))
  obtain ⟨σ₂, hσ₂⟩ := MullerAlgebra.exists_twist_pair hb
    (hQ.smoothSpine_isCrossingless hne h hb hg (η := 1) (.inl rfl)) (i := (1 : Fin 2))
    (j := (0 : Fin 2)) (by decide : (1 : Fin 2) ≠ 0)
    (fun k => (show ∀ k : Fin 2, k = 1 ∨ k = 0 by decide) k) (hP 1) (hP 0)
  obtain ⟨σ₁, hσ₁⟩ := MullerAlgebra.exists_twist_pair hb
    (hQ.smoothSpine_isCrossingless hne h hb hg (η := -1) (.inr rfl)) (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (by decide : (0 : Fin 2) ≠ 1)
    (fun k => (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) k) (hM 0) (hM 1)
  have hside : ∀ {η ε : ℝ} (hη : η = 1 ∨ η = -1) (hε : ε = 1 ∨ ε = -1) {a : Fin T.numEdges}
      {G : CurveDiagram S} (hG : G.IsCrossingless) (_ : G.numCurves = 1)
      (_ : ∀ j, G.isArc j = true) (_ : ∀ j, G.curve j = spineMap Φ g ∘ smoothArc η ε),
      BijOn Φ (quarterArc ε (-(ε * η))) (T.edge a).inner → T.IsEdgeLink a hG.flatLink :=
    fun {η ε} hη hε {a G} hG hn harc hcur hbij => T.isEdgeLink_of_isArcHomotopic hn hG
      (fun j => ⟨harc j, fun _ => rfl⟩) fun j => by
        show ∃ b : Bool, IsArcHomotopic (G.curve j) _
        rw [hcur j]
        exact hQ.exists_smoothSide_isArcHomotopic hb hg hη hε hbij
  refine ⟨hX.flatLink, hY.flatLink, (hM 0).flatLink, (hP 1).flatLink, (hM 1).flatLink,
    (hP 0).flatLink, L.endpointTwist, σ₁, σ₂, ⟨?_, ?_, ?_, ?_, ?_, fun R _ v => ?_⟩, ?_⟩
  · refine T.isEdgeLink_of_isArcHomotopic rfl hX (fun _ => ⟨rfl, fun _ => rfl⟩) fun _ => ?_
    obtain ⟨b, hb'⟩ := hQ.exists_equator_isArcHomotopic
    exact ⟨b, ((hQ.isArcHomotopic_spine hb hg isSpineArc_hLine).congr_right
      fun t _ => by simp [hLine]).trans hb'⟩
  · refine hside (η := -1) (ε := 1) (.inr rfl) (.inl rfl) (hM 0) rfl (fun _ => rfl)
      (fun _ => rfl) ?_
    simpa using hQ.northEast
  · refine hside (η := 1) (ε := -1) (.inl rfl) (.inr rfl) (hP 1) rfl (fun _ => rfl)
      (fun _ => rfl) ?_
    simpa using hQ.northWest
  · refine hside (η := -1) (ε := -1) (.inr rfl) (.inr rfl) (hM 1) rfl (fun _ => rfl) (fun _ => rfl)
      ?_
    simpa using hQ.southWest
  · refine hside (η := 1) (ε := 1) (.inl rfl) (.inl rfl) (hP 0) rfl (fun _ => rfl) (fun _ => rfl) ?_
    simpa using hQ.southEast
  · have key : ∀ {X : Link S} {G : CurveDiagram S}, X.toCurveDiagram = G → X.image = G.image :=
      fun e => by rw [← e]
    intro m
    simp only [m]
    obtain ⟨hP₁, hP₂⟩ := hσ₂ R v
    obtain ⟨hM₁, hM₂⟩ := hσ₁ R v
    refine ⟨?_, ?_, hM₂, hP₂⟩
    · rw [MullerAlgebra.mk_mul_mk_of_isSuperposition hsup, MullerAlgebra.mk_kauffman htri,
        hP₁ LA (key hA), hM₁ LB (key hB), smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul,
        ← zpow_add, ← zpow_add, htA, htB]
      ring_nf
    · rw [MullerAlgebra.mk_mul_mk_of_isSuperposition hrev, MullerAlgebra.mk_kauffman htri.reverse,
        hM₁ LB.reverse (key hB), hP₁ LA.reverse (key hA), smul_smul, smul_smul, ← Units.val_mul,
        ← Units.val_mul, ← zpow_add, ← zpow_add, Link.reverse_endpointTwist,
        Link.reverse_endpointTwist, htA, htB]
      ring_nf
  · intro T' i' hi'
    refine T'.isEdgeLink_of_isArcHomotopic rfl hY (fun _ => ⟨rfl, fun _ => rfl⟩)
      fun _ => ⟨false, ?_⟩
    rw [hi']
    exact (hQ.isArcHomotopic_spine hb hg isSpineArc_vLine).congr_right
      fun t _ => by simp [vLine, diagonal]

end IdealTriangulation.IsSmoothQuad

end Canon
