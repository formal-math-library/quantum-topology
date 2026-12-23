/-
Tests for the second Reidemeister move on link diagrams on a surface.
-/
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Lemmas.Virtual.TorusLift
import Canon.Published3.Diagram.PlaneMoveParts.Sanity
import Canon.Published3.Virtual.SurfaceBigon
import Canon.Virtual.SurfaceLink.Sanity

/-!
# Tests for the second Reidemeister move on a surface
-/

namespace Published3.SurfaceLink

open Set Virtual Virtual.Witnesses Diagram Diagram.PlaneDiagram Diagram.Witness
open scoped Manifold ContDiff

/-! ### The number of crossings -/

/-- The crossings of a link diagram on a surface. -/
def crossings (P : Virtual.SurfaceLink) : Set P.S :=
  {x | ∃ i s, P.proj i s = x ∧ IsOver P i s}

/-- A regular link diagram on a surface has finitely many crossings. -/
theorem finite_crossings {P : Virtual.SurfaceLink} (h : P.IsRegular) : (crossings P).Finite := by
  refine ((Virtual.SurfaceLink.Sanity.finite_crossingParams_of_isRegular h).image
    fun x => P.proj x.1 x.2).subset ?_
  rintro _ ⟨i, s, rfl, j, t, h1, h2⟩
  have hs := toIcoMod_mem_Ico' Real.two_pi_pos s
  have h3 : P.link i (toIcoMod Real.two_pi_pos 0 s) = P.link i s :=
    (P.link.periodic i).sub_zsmul_eq _
  have h4 : P.proj i (toIcoMod Real.two_pi_pos 0 s) = P.proj i s := congrArg Prod.fst h3
  have h5 : P.height i (toIcoMod Real.two_pi_pos 0 s) = P.height i s :=
    congrArg (fun x => (x.2 : ℝ)) h3
  exact ⟨(i, toIcoMod Real.two_pi_pos 0 s), ⟨hs, j, t, h4.trans h1.symm, h5.trans_ne h2.ne'⟩, h4⟩

/-- In the disc of a second move only the two arcs can cross. -/
theorem MeetsInTwoArcs.crossings_inter {P : Virtual.SurfaceLink} {D : Set P.S} {i j : Fin P.n}
    {a b c d : ℝ} (h : MeetsInTwoArcs P D i j a b c d) :
    crossings P ∩ D ⊆ arcCrossings P i j a b c d := by
  have key {k : Fin P.n} {s t : ℝ} {a b : ℝ} (hk : InjOn (P.proj k) (Icc a b)) {m m' : ℤ}
      (hs : s + m * (2 * Real.pi) ∈ Icc a b) (ht : t + m' * (2 * Real.pi) ∈ Icc a b)
      (h : P.proj k t = P.proj k s) : P.height k t = P.height k s := by
    have h1 (m : ℤ) (s : ℝ) : P.link k (s + m * (2 * Real.pi)) = P.link k s :=
      (P.link.periodic k).int_mul m s
    have h2 := hk ht hs ((congrArg Prod.fst (h1 m' t)).trans
      (h.trans (congrArg Prod.fst (h1 m s)).symm))
    exact congrArg (fun x => (x.2 : ℝ)) ((h1 m' t).symm.trans ((congrArg _ h2).trans (h1 m s)))
  have per (k : Fin P.n) (m : ℤ) (s : ℝ) : P.proj k (s + m * (2 * Real.pi)) = P.proj k s :=
    congrArg Prod.fst ((P.link.periodic k).int_mul m s)
  rintro _ ⟨⟨k, s, rfl, l, t, h1, h2⟩, h3⟩
  rcases (h.1 k s).mp h3 with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;>
    rcases (h.1 l t).mp (h1 ▸ h3) with ⟨rfl, m', hm'⟩ | ⟨rfl, m', hm'⟩
  · exact absurd (key h.2.2.1 hm hm' h1) h2.ne
  · exact ⟨⟨_, hm, per _ _ _⟩, _, hm', (per _ _ _).trans h1⟩
  · exact ⟨⟨_, hm', (per _ _ _).trans h1⟩, _, hm, per _ _ _⟩
  · exact absurd (key h.2.2.2 hm hm' h1) h2.ne

/-- A second move that adds two crossings raises the number of crossings by two. -/
theorem AddsBigon.ncard_crossings {P Q : Virtual.SurfaceLink} (h : AddsBigon P Q) :
    (crossings Q).ncard = (crossings P).ncard + 2 := by
  obtain ⟨L, h₁, h₂, D, i, j, a, b, c, d, rfl, hP, hQ, hD, hA, hA', h, h0, h2, ho⟩ := h
  have h3 : crossings (P.withLink L h₁ h₂) =
      crossings P ∪ arcCrossings (P.withLink L h₁ h₂) i j a b c d := by
    ext x
    constructor
    · rintro hx
      by_cases hxD : x ∈ D
      · exact Or.inr (hA'.crossings_inter ⟨hx, hxD⟩)
      · obtain ⟨k, s, rfl, hs⟩ := hx
        have h4 := h k s fun h' =>
          hxD ((hA'.1 k s).mpr ((hA.1 k s).mp (interior_subset h')))
        exact Or.inl ⟨k, s, h4.1.symm, h4.2.mp hs⟩
    · rintro (hx | ⟨⟨s, hs, rfl⟩, hx⟩)
      · obtain ⟨k, s, rfl, hs⟩ := id hx
        have h4 := h k s fun h' => notMem_empty _ (h0 ▸ hA.crossings_inter ⟨hx, interior_subset h'⟩)
        exact ⟨k, s, h4.1, h4.2.mpr hs⟩
      · exact ⟨i, s, rfl, ho s hs ⟨⟨s, hs, rfl⟩, hx⟩⟩
  rw [h3, ← h2]
  refine ncard_union_eq (disjoint_left.mpr fun x hx hx' => ?_) (finite_crossings hP)
    (finite_of_ncard_ne_zero (by rw [h2]; decide))
  obtain ⟨⟨s, hs, rfl⟩, -⟩ := hx'
  exact notMem_empty _ (h0 ▸ hA.crossings_inter
    ⟨hx, (hA'.1 i s).mpr (Or.inl ⟨rfl, 0, by simpa using hs⟩)⟩)

/-- After a second move that adds two crossings one strand passes over another one twice. -/
theorem AddsBigon.exists_isOver {P Q : Virtual.SurfaceLink} (h : AddsBigon P Q) :
    ∃ i s t, IsOver Q i s ∧ IsOver Q i t ∧ Q.proj i s ≠ Q.proj i t := by
  obtain ⟨L, h₁, h₂, D, i, j, a, b, c, d, rfl, -, -, -, -, -, -, -, h, ho⟩ := h
  obtain ⟨x, y, hxy, h⟩ := ncard_eq_two.mp h
  obtain ⟨⟨s, hs, rfl⟩, hs'⟩ := h ▸ mem_insert x {y}
  obtain ⟨⟨t, ht, rfl⟩, ht'⟩ := h ▸ mem_insert_of_mem _ (mem_singleton y)
  exact ⟨i, s, t, ho s hs ⟨⟨s, hs, rfl⟩, hs'⟩, ho t ht ⟨⟨t, ht, rfl⟩, ht'⟩, hxy⟩

/-! ### The move on plane diagrams -/

/-- The map of the plane into the torus is open. -/
theorem isOpenMap_planeToTorus : IsOpenMap planeToTorus := by
  have h1 : IsOpenMap Real.arctan :=
    isOpen_Ioo.isOpenMap_subtype_val.comp Real.tanOrderIso.symm.toHomeomorph.isOpenMap
  have h2 : IsOpenMap fun x : ℝ => 2 * x := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap
  have h3 : IsOpenMap fun x => Circle.exp (wrapAngle x) :=
    isLocalHomeomorph_circleExp.isOpenMap.comp (h2.comp h1)
  have h4 : IsOpenMap fun p : EuclideanSpace ℝ (Fin 2) => (p 0, p 1) :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow).isOpenMap
  have h : planeToTorus = Prod.map (fun x => Circle.exp (wrapAngle x))
      (fun x => Circle.exp (wrapAngle x)) ∘ fun p => (p 0, p 1) := funext fun p => rfl
  rw [h]
  exact (h3.prodMap h3).comp h4

theorem contMDiff_planeToTorus : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ planeToTorus :=
  (contMDiff_circleExp.comp (contDiff_wrapAngle_coord 0).contMDiff).prodMk
    (contMDiff_circleExp.comp (contDiff_wrapAngle_coord 1).contMDiff)

/-- The image of a round disc is a smooth disc on the torus. -/
theorem isSmoothDisc_planeToTorus (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    IsSmoothDisc ((𝓡 1).prod (𝓡 1)) (planeToTorus '' Metric.closedBall x r) := by
  have hs : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => x + r • z := by fun_prop
  have hd (z : EuclideanSpace ℝ (Fin 2)) : HasMFDerivAt (𝓡 2) (𝓡 2)
      (fun z : EuclideanSpace ℝ (Fin 2) => x + r • z) z
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (((hasFDerivAt_id z).const_smul r).const_add x).hasMFDerivAt
  refine ⟨fun z => planeToTorus (x + r • z), contMDiff_planeToTorus.comp hs.contMDiff,
    fun z w h => ?_, fun z v w h => ?_, ?_⟩
  · exact smul_right_injective _ hr.ne' (add_left_cancel (planeToTorus_injective h))
  · have h1 := ((contMDiff_planeToTorus.mdifferentiable (by simp) (x + r • z)).hasMFDerivAt.comp z
      (hd z)).mfderiv
    have h2 (v : EuclideanSpace ℝ (Fin 2)) :
        (mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) (fun z => planeToTorus (x + r • z)) z v :
          EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
        mfderiv (𝓡 2) ((𝓡 1).prod (𝓡 1)) planeToTorus (x + r • z) (r • v) :=
      congrArg (fun f => f v) h1
    have h3 := (h2 v).symm.trans (h.trans (h2 w))
    rw [mfderiv_planeToTorus_apply, mfderiv_planeToTorus_apply] at h3
    have h4 (a : ℝ) (e : EuclideanSpace ℝ (Fin 1)) (he : e ≠ 0) (u u' : ℝ)
        (h : (2 / (1 + a ^ 2) * (r * u)) • e = (2 / (1 + a ^ 2) * (r * u')) • e) : u = u' := by
      have := smul_left_injective ℝ he h
      have h5 : 2 / (1 + a ^ 2) ≠ 0 := by positivity
      exact mul_left_cancel₀ hr.ne' (mul_left_cancel₀ h5 this)
    refine PiLp.ext fun k => ?_
    fin_cases k
    · exact h4 _ _ (Manifold.circleExpVelocity_ne_zero _) _ _ (Prod.mk.inj h3).1
    · exact h4 _ _ (Manifold.circleExpVelocity_ne_zero _) _ _ (Prod.mk.inj h3).2
  · rw [← Set.image_image planeToTorus]
    congr 1
    rw [← affinity_unitClosedBall hr.le x, ← Set.image_smul, ← Set.image_vadd, Set.image_image]
    rfl

variable {n : ℕ}
  {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
  {D D' : Diagram.PlaneDiagram (n + 1)}

theorem isRegular_torusLift (hL : D.IsProjectionOf L) : (torusLift L).IsRegular := by
  obtain ⟨G, ends, θ, h⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  exact ((torusLift_gaussDiagram_iff L D hL G).mpr ⟨ends, θ, h⟩).1

theorem proj_torusLift (hL : D.IsProjectionOf L) (i : Fin (n + 1)) (t : ℝ) :
    (torusLift L).proj i t = planeToTorus (D i t) := by
  rw [hL.1]
  rfl

theorem isOver_torusLift_iff (hL : D.IsProjectionOf L) (i : Fin (n + 1)) (s : ℝ) :
    IsOver (torusLift L) i s ↔ D.IsOver i s := by
  constructor
  · rintro ⟨j, t, h1, h2⟩
    change Fin (n + 1) at j
    rw [proj_torusLift hL, proj_torusLift hL] at h1
    have h3 : L j t 2 < L i s 2 := liftLevel_lt_iff.mp h2
    refine (hL.2 i j s t (planeToTorus_injective h1).symm ?_).mpr h3
    rintro ⟨rfl, k, hk⟩
    have h4 : L i s = L i t := by
      rw [show s = t + k * (2 * Real.pi) by linarith]
      exact (L.periodic i).int_mul k t
    exact h3.ne (by rw [h4])
  · intro h
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing' i s h
    refine ⟨j, t, ?_, liftLevel_lt_iff.mpr ((hL.2 i j s t h1 h2).mp h)⟩
    rw [proj_torusLift hL, proj_torusLift hL]
    exact congrArg _ h1.symm

theorem interior_image_planeToTorus (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : r ≠ 0) :
    interior (planeToTorus '' Metric.closedBall x r) = planeToTorus '' Metric.ball x r := by
  rw [← interior_closedBall x hr]
  refine Subset.antisymm (fun y hy => ?_) (isOpenMap_planeToTorus.image_interior_subset _)
  obtain ⟨z, -, rfl⟩ := interior_subset hy
  exact ⟨z, interior_mono (preimage_image_eq _ planeToTorus_injective).subset
    (preimage_interior_subset_interior_preimage contMDiff_planeToTorus.continuous hy), rfl⟩

theorem injOn_of_arcSelfMeet {k : Fin (n + 1)} {a b : ℝ} (h : D.arcSelfMeet k a b = ∅) :
    InjOn (D k) (Icc a b) := fun s hs t ht hst => by
  rcases lt_trichotomy s t with hlt | heq | hlt
  · exact absurd (show (s, t) ∈ D.arcSelfMeet k a b from ⟨hs, ht, hlt, hst⟩) (h ▸ notMem_empty _)
  · exact heq
  · exact absurd (show (t, s) ∈ D.arcSelfMeet k a b from ⟨ht, hs, hlt, hst.symm⟩)
      (h ▸ notMem_empty _)

theorem meetsInTwoArcs_torusLift (hL : D.IsProjectionOf L) {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : r ≠ 0) {i j : Fin (n + 1)} {a b c d : ℝ}
    (h : D.MeetsDisc x r (fun k u => OnArc i a b k u ∨ OnArc j c d k u)
      fun k u => InArc i a b k u ∨ InArc j c d k u)
    (h' : D.arcSelfMeet i a b = ∅) (h'' : D.arcSelfMeet j c d = ∅) :
    MeetsInTwoArcs (torusLift L) (planeToTorus '' Metric.closedBall x r) i j a b c d := by
  have inj {k : Fin (n + 1)} {a b : ℝ} (h : D.arcSelfMeet k a b = ∅) :
      InjOn ((torusLift L).proj k) (Icc a b) := fun s hs t ht hst =>
    injOn_of_arcSelfMeet h hs ht (planeToTorus_injective
      ((proj_torusLift hL k s).symm.trans (hst.trans (proj_torusLift hL k t))))
  exact ⟨fun k u => (congrArg (· ∈ planeToTorus '' Metric.closedBall x r)
      (proj_torusLift hL k u)).to_iff.trans (planeToTorus_injective.mem_set_image.trans (h.1 k u)),
    fun k u => (congrArg₂ (· ∈ ·) (proj_torusLift hL k u)
      (interior_image_planeToTorus x hr)).to_iff.trans
        (planeToTorus_injective.mem_set_image.trans (h.2 k u)), inj h', inj h''⟩

theorem arcCrossings_torusLift (hL : D.IsProjectionOf L) (i j : Fin (n + 1)) (a b c d : ℝ) :
    arcCrossings (torusLift L) i j a b c d =
      (fun p : ℝ × ℝ => planeToTorus (D i p.1)) '' D.arcMeet i a b j c d := by
  have h (k : Fin (n + 1)) (s : ℝ) : (torusLift L).proj k s = planeToTorus (D k s) :=
    proj_torusLift hL k s
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨s, hs, rfl⟩, t, ht, h1⟩
    exact ⟨(s, t), ⟨hs, ht, planeToTorus_injective ((h i s).symm.trans (h1.symm.trans (h j t)))⟩,
      (h i s).symm⟩
  · rintro _ ⟨p, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨⟨p.1, h1, h i p.1⟩, p.2, h2, (h j p.2).trans (congrArg _ h3.symm)⟩

/-- A second move on plane diagrams is a second move on the torus, into which the plane is
embedded. -/
theorem addsBigon_torusLift (hL : D.IsProjectionOf L) (hL' : D'.IsProjectionOf L')
    (h : PlaneDiagram.AddsBigon D D') : AddsBigon (torusLift L) (torusLift L') := by
  obtain ⟨x, r, i, j, a, b, c, d, p, q, ⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, hpq, hp, hq⟩ := h
  have hp' : p ∈ D'.arcMeet i a b j c d := h9 ▸ mem_insert p _
  have hq' : q ∈ D'.arcMeet i a b j c d := h9 ▸ mem_insert_of_mem p rfl
  have hne : D' i p.1 ≠ D' i q.1 := fun h => hpq.ne (injOn_of_arcSelfMeet h7 hp'.1 hq'.1 h)
  have hr : 0 < r := by
    have h10 := (h3.1 i p.1).mpr (Or.inl ⟨rfl, 0, by simpa using hp'.1⟩)
    have h11 := (h3.1 i q.1).mpr (Or.inl ⟨rfl, 0, by simpa using hq'.1⟩)
    refine (Metric.nonempty_closedBall.mp ⟨_, h10⟩).lt_of_ne fun h => hne ?_
    rw [← h, Metric.closedBall_zero] at h10 h11
    exact h10.trans h11.symm
  have h10 := arcCrossings_torusLift hL' i j a b c d
  rw [h9, image_pair] at h10
  refine ⟨torusLiftLink L', fun i t => liftLevel_mem_Ioo (L' i t 2), (torusLift L').meets,
    planeToTorus '' Metric.closedBall x r, i, j, a, b, c, d, rfl, isRegular_torusLift hL,
    isRegular_torusLift hL', isSmoothDisc_planeToTorus x hr,
    meetsInTwoArcs_torusLift hL hr.ne' h2 h4 h5, meetsInTwoArcs_torusLift hL' hr.ne' h3 h7 h8,
    fun k u hku => ?_, ?_, ?_, fun s hs hs' => ?_⟩
  · rw [(meetsInTwoArcs_torusLift hL hr.ne' h2 h4 h5).2.1] at hku
    have h11 := h1 k u hku
    refine ⟨(proj_torusLift hL' k u).trans
      ((congrArg _ h11.1).trans (proj_torusLift hL k u).symm), ?_⟩
    exact (isOver_torusLift_iff hL' k u).trans (h11.2.trans (isOver_torusLift_iff hL k u).symm)
  · exact (arcCrossings_torusLift hL i j a b c d).trans (by rw [h6]; exact image_empty _)
  · exact (congrArg ncard h10).trans (ncard_pair fun h => hne (planeToTorus_injective h))
  · refine (isOver_torusLift_iff hL' i s).mpr ?_
    have h11 : planeToTorus (D' i s) = planeToTorus (D' i p.1) ∨
        planeToTorus (D' i s) = planeToTorus (D' i q.1) := by
      rw [← proj_torusLift hL']
      exact h10.subset hs'
    rcases h11 with h11 | h11
    · rwa [injOn_of_arcSelfMeet h7 hs hp'.1 (planeToTorus_injective h11)]
    · rwa [injOn_of_arcSelfMeet h7 hs hq'.1 (planeToTorus_injective h11)]

/-- A finger pushed over a circle on the torus. -/
theorem addsBigon_finger
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : (bigonDiagram false true true).IsProjectionOf L)
    (hL' : (bigonDiagram true true true).IsProjectionOf L') :
    AddsBigon (torusLift L) (torusLift L') :=
  addsBigon_torusLift hL hL' (PlaneDiagram.addsBigon_bigonDiagram_cases true true).1

/-- A clasp, in which the finger passes over the circle at one crossing and under it at the other,
does not arise by a second move. -/
theorem not_addsBigon_clasp (P : Virtual.SurfaceLink)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : (bigonDiagram true true false).IsProjectionOf L) : ¬ AddsBigon P (torusLift L) := by
  intro h
  obtain ⟨i, s, t, hs, ht, hst⟩ := h.exists_isOver
  change Fin 2 at i
  rw [isOver_torusLift_iff hL] at hs ht
  refine hst ((proj_torusLift hL i s).trans ((congrArg _ ?_).trans (proj_torusLift hL i t).symm))
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 := Real.sin_sq_add_cos_sq t
  have key {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (h : u ^ 2 = v ^ 2) : u = v :=
    (sq_eq_sq₀ hu.le hv.le).mp h
  rw [bigonDiagram_eq_self_iff]
  fin_cases i
  · obtain ⟨-, hs, hs'⟩ := (bigonDiagram_isOver_zero_iff _ _ _ _).mp hs
    obtain ⟨-, ht, ht'⟩ := (bigonDiagram_isOver_zero_iff _ _ _ _).mp ht
    simp only [bigonHeight_one, boolSign, cond_true, cond_false] at hs' ht'
    have h3 := key (u := -Real.sin s) (v := -Real.sin t) (by linarith) (by linarith)
      (by rw [hs] at h1; rw [ht] at h2; linarith)
    exact ⟨neg_injective h3, hs.trans ht.symm⟩
  · obtain ⟨-, hs, hs'⟩ := (bigonDiagram_isOver_one_iff _ _ _ _).mp hs
    obtain ⟨-, ht, ht'⟩ := (bigonDiagram_isOver_one_iff _ _ _ _).mp ht
    simp only [bigonHeight_one, boolSign, cond_true, cond_false] at hs' ht'
    exact ⟨key (by linarith) (by linarith) (by rw [hs] at h1; rw [ht] at h2; linarith),
      hs.trans ht.symm⟩

end Published3.SurfaceLink
