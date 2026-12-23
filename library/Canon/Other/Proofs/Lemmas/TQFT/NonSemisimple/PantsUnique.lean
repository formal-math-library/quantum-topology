import Canon.Other.Proofs.Lemmas.Manifold.PlanarDiffeomorphism
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.InSpace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsPlanarReading
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarClass
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.TransportInSpace

/-!
# Pants read as nets are diffeomorphic

Pants with readings as nets in the slice are diffeomorphic: a motion of the round pants carries
the one net to the other with the fields to the left, and the class is decided by the graph.

## Main results

* `Canon.RoundPants.exists_motion_slots`: a motion between two nets with the ends of the round
  pants.
* `Canon.RoundPants.exists_diffeomorph_motion`: the diffeomorphism over a motion.
* `Canon.RoundPants.IsReading.isCarriedBy`: it carries the graph of pants onto a graph read as the
  second net.
* `Canon.RoundPants.IsReading.isDiffeomorphic`
-/

noncomputable section

open Set Function Filter Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A field that is pointwise a positive multiple of the first field of a transverse homotopy may
replace it. -/
private theorem isTransverselyHomotopic_of_pos_smul {c m n n' : ℝ → E3}
    (h : IsTransverselyHomotopic c n n') (hm : ContDiffOn ℝ ∞ m (Icc 0 1))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ m t = a • n t) :
    IsTransverselyHomotopic c m n' := by
  have hn := h.contDiffOn_left
  have h' := h
  obtain ⟨F, -, hli, he, -⟩ := h'
  refine (IsTransverselyHomotopic.of_linear hm hn (fun u hu t ht ↦ ?_) fun t ht ↦ ?_).trans h
  · obtain ⟨a, ha, e⟩ := hpos t ht
    have hc : 0 < (1 - u) * a + u := by
      rcases hu.1.eq_or_lt with rfl | h0
      · simpa
      · nlinarith [hu.2]
    rw [e, smul_smul, ← add_smul, ← (he t ht).1]
    refine LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_
    rw [smul_smul] at hxy
    obtain ⟨h1, h2⟩ :=
      LinearIndependent.pair_iff.1 (hli 0 (left_mem_Icc.2 zero_le_one) t ht) _ _ hxy
    exact ⟨h1, (mul_eq_zero.1 h2).resolve_right hc.ne'⟩
  · obtain ⟨a, ha, e⟩ := hpos t (by rcases ht with rfl | rfl <;> simp)
    exact ⟨a⁻¹, inv_pos.2 ha, by rw [e, inv_smul_smul₀ ha.ne']⟩

namespace RoundPants

/-- The levels through which the nets are straightened, apart from the slots. -/
private def slotLevel : Fin 6 → ℝ := ![-2, -3, -4, -1, 1, 2]

variable {k l : ℤ} {r : ℕ} [r.AtLeastTwo] {M M' : DecoratedCobordism (source k l r) (target k l r)}
  {ι : M.Carrier → E3} {ι' : M'.Carrier → E3}
  {e : Fin (slots k l).length ≃ Fin M.graph.numEdges}
  {e' : Fin (slots k l).length ≃ Fin M'.graph.numEdges} {sq sq' : ℝ × ℝ → ℂ}
  {arc arc' : Fin (slots k l).length → ℝ → ℂ} {pos pos' : Fin (slots k l).length → ℝ × ℝ}

/-- The fields of a graph are smooth in space. -/
private theorem contDiffOn_field {B : Bordism (source k l r).surface (target k l r).surface}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) B.carrier} {κ : B.carrier → E3}
    (hκ : ContMDiff (collarModel 2) (𝓡 3) ∞ κ) (j : Fin G.numEdges) :
    ContDiffOn ℝ ∞ (fun t ↦ differential (collarModel 2) (𝓡 3) κ (G.curve (.inr j) t)
      (G.band (.inr j) t).2) (Icc 0 1) :=
  ((contMDiff_snd_tangentBundle_modelSpace E3 𝓘(ℝ, E3)).comp_contMDiffOn
    ((hκ.contMDiff_tangentMap (m := ∞) le_rfl).comp_contMDiffOn
      (G.smooth_edge j))).contDiffOn

/-- Two nets in the slots of the round pants, with their free ends and directions and with equal
places, are carried onto each other by a motion, through levels that part the arcs. -/
theorem exists_motion_slots (hN : IsPlaneNet sq arc (fun i ↦ slotPort (slot k l i)) pos)
    (hN' : IsPlaneNet sq' arc' (fun i ↦ slotPort (slot k l i)) pos)
    (hf : ∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
      arc i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)) ∧ ∃ a : ℝ, 0 < a ∧
        deriv (arc i) (b : ℕ) = a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ)))
    (hf' : ∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
      arc' i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)) ∧ ∃ a : ℝ, 0 < a ∧
        deriv (arc' i) (b : ℕ) = a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ))) :
    ∃ (Ψ : E3 → E3) (ρ : ℝ × ℝ → ℝ × ℝ) (g : Fin (slots k l).length → IntervalReparam),
      IsHalfSpaceMotion region Ψ ∧
      (ContDiff ℝ ∞ ρ ∧ BijOn ρ (Icc 0 1) (Icc 0 1) ∧
        EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪
          {p | ∃ i, ∃ b, slotPort (slot k l i) = some b ∧ pos i = p})) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, Ψ (slicePoint (sq p)) = slicePoint (sq' (ρ p))) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        Ψ (slicePoint (arc i t)) = slicePoint (arc' i ((g i).toFun t))) ∧
      ∀ i, IsTransverselyHomotopic (fun t ↦ slicePoint (arc' i ((g i).toFun t)))
        (fun t ↦ fderiv ℝ Ψ (slicePoint (arc i t)) (slicePoint (I * deriv (arc i) t)))
        (fun t ↦ slicePoint (I * deriv (arc' i) ((g i).toFun t))) := by
  have hget := (nodup_slots k l).injective_get
  refine IsPlaneNet.exists_motion hN hN' (fun i b hb ↦ ⟨(hf' i b hb).1.trans
      (hf i b hb).1.symm, ?_⟩)
    (lev := fun i ↦ slotLevel (slot k l i)) (fun i j hij ↦ hget ?_) (fun i ↦ ?_) (fun i j ↦ ?_)
    fun i j m ↦ ?_
  · obtain ⟨-, a, ha, ea⟩ := hf i b hb
    obtain ⟨-, a', ha', ea'⟩ := hf' i b hb
    exact ⟨a' / a, div_pos ha' ha, by rw [ea, ea', smul_smul, div_mul_cancel₀ _ ha.ne']⟩
  · show slot k l i = slot k l j
    revert hij
    dsimp only
    generalize slot k l i = a
    generalize slot k l j = b
    fin_cases a <;> fin_cases b <;> norm_num [slotLevel]
  · generalize slot k l i = a
    fin_cases a <;> simp [slotLevel]
  · generalize slot k l i = a
    generalize slot k l j = b
    fin_cases a <;> fin_cases b <;> norm_num [slotLevel, slotPort]
  · intro h1 h2 h3 h4 h5 h6
    refine hget ?_
    show slot k l j = slot k l m
    revert h1 h2 h3 h4 h5 h6
    generalize slot k l i = a
    generalize slot k l j = b
    generalize slot k l m = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [slotLevel, slotPort]

/-- A point of the three faces is on the frontier. -/
private theorem mem_frontier {v : E3} (hv : v ∈ region)
    (h : ‖v‖ = 4 ∨ ‖v - leftCentre‖ = 1 ∨ ‖v - rightCentre‖ = 1) : v ∈ frontier region := by
  rw [isClosed_region.frontier_eq]
  refine ⟨hv, fun hi ↦ ?_⟩
  rw [interior_region] at hi
  obtain ⟨a, b, c⟩ := hi
  rcases h with h | h | h <;> linarith

/-- A motion of the round pants read in two ways gives a diffeomorphism over it, which keeps
orientation and faces. -/
theorem exists_diffeomorph_motion {Ψ : E3 → E3} (hΨ : IsHalfSpaceMotion region Ψ)
    (hι : M.IsPlanarIn region ι)
    (hl : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    {B : Bordism (source k l r).surface (target k l r).surface} {κ : B.carrier → E3}
    (hκs : ContMDiff (collarModel 2) (𝓡 3) ∞ κ) (hκi : Injective κ)
    (hκd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) κ x))
    (hκo : IsOrientationPreserving B.orientation (standardOrientation 3) κ)
    (hrange' : range κ = region)
    (hl' : ∀ x, κ (B.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr' : ∀ x, κ (B.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho' : ∀ y, κ (B.outFace y) = (4 : ℝ) • Subtype.val y) :
    ∃ φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier,
      IsOrientationPreserving M.bordism.orientation B.orientation φ ∧
      (∀ x, φ (M.bordism.inFace x) = B.inFace x) ∧
      (∀ y, φ (M.bordism.outFace y) = B.outFace y) ∧ ∀ x, κ (φ x) = Ψ (ι x) := by
  obtain ⟨Φ, -, -, -, hΦ, C, hC, hCU, hout⟩ := hΨ.1
  have hΨ1 : ⇑(Φ 1) = Ψ := hΦ
  obtain ⟨hιs, hιinj, hιd, hιor, hrange, -, -, -⟩ := id hι
  have hfix : ∀ x v, ι x = v → (‖v‖ = 4 ∨ ‖v - leftCentre‖ = 1 ∨ ‖v - rightCentre‖ = 1) →
      Ψ (ι x) = v := fun x v hx hv ↦ by
    rw [hx]
    exact hΨ.2.2 v (mem_frontier (hrange.le ⟨x, hx⟩) hv)
  refine M.exists_diffeomorph_inSpace B (g := Ψ ∘ ι) (hΨ.contDiff.contMDiff.comp hιs)
    ((hΨ1 ▸ (Φ 1).injective).comp hιinj) (fun x ↦ ?_) (fun x ↦ ?_) hκs hκi hκd hκo
    (by rw [range_comp, hrange, hΨ.2.1, hrange']) (fun x ↦ ?_) fun y ↦ ?_
  · have hc := mfderiv_comp x ((hΨ.contDiff.contMDiff (ι x)).mdifferentiableAt (by simp))
      ((hιs x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    rw [show differential (collarModel 2) (𝓡 3) (Ψ ∘ ι) x = _ from hc]
    exact (hΨ.injective_fderiv _).comp (hιd x)
  · rw [← hΨ1]
    exact PreservesOrientationAt.comp (g := Φ 1) (f := ι)
      (isOrientationPreserving_of_eventually_eq_id
        (mem_cocompact.2 ⟨C, hC, fun p hp ↦ hout 1 p hp⟩) (ι x)) (hιor x)
      ((Φ 1).mdifferentiable (by simp) _) ((hιs x).mdifferentiableAt (by simp))
  · rcases x with x | x
    · exact (hfix _ _ (hl x) (.inr (.inl (by
        rw [add_sub_cancel_left]; exact norm_eq_of_mem_sphere x)))).trans (hl' x).symm
    · exact (hfix _ _ (hr x) (.inr (.inr (by
        rw [add_sub_cancel_left]; exact norm_eq_of_mem_sphere x)))).trans (hr' x).symm
  · exact (hfix _ _ (ho y) (.inl (by
      rw [norm_smul, norm_eq_of_mem_sphere y]; norm_num))).trans (ho' y).symm

/-- The diffeomorphism over a motion from the net of pants to a second net carries their graph
onto one that lies in space as the second net, with the fields to the left. -/
theorem IsReading.isCarriedBy (h : IsReading M ι e sq arc pos) (hι : M.IsPlanarIn region ι)
    (hL : M.graph.numLoops = 0) (hNC : M.graph.numCoupons = 1)
    {B : Bordism (source k l r).surface (target k l r).surface} {κ : B.carrier → E3}
    {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) B.carrier}
    (hκs : ContMDiff (collarModel 2) (𝓡 3) ∞ κ) (hκi : Injective κ)
    (hκd : ∀ x, Injective (differential (collarModel 2) (𝓡 3) κ x))
    (hL' : G.numLoops = 0) (hNC' : G.numCoupons = 1)
    {e' : Fin (slots k l).length ≃ Fin G.numEdges}
    (hcol : ∀ i, G.edgeColour (e' i) = colour k l r (slot k l i))
    (hlab : ∀ c, G.label c = label k l r)
    (hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, κ (G.coupon c p) = slicePoint (sq' p))
    (hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, κ (G.curve (.inr (e' i)) t) = slicePoint (arc' i t))
    (hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, differential (collarModel 2) (𝓡 3) κ
      (G.curve (.inr (e' i)) t) (G.velocity (.inr (e' i)) t) = slicePoint (deriv (arc' i) t))
    (hband : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧ differential (collarModel 2) (𝓡 3) κ
      (G.curve (.inr (e' i)) t) (G.band (.inr (e' i)) t).2 =
        a • slicePoint (I * deriv (arc' i) t))
    (harc' : ∀ i, ContDiff ℝ ∞ (arc' i)) {Ψ : E3 → E3} (hΨ : IsHalfSpaceMotion region Ψ)
    {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρb : BijOn ρ (Icc 0 1) (Icc 0 1))
    (hρfix : EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪
      {p | ∃ i, ∃ b, slotPort (slot k l i) = some b ∧ pos i = p}))
    {g : Fin (slots k l).length → IntervalReparam}
    (hsq : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Ψ (slicePoint (sq p)) = slicePoint (sq' (ρ p)))
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      Ψ (slicePoint (arc i t)) = slicePoint (arc' i ((g i).toFun t)))
    (hfield : ∀ i, IsTransverselyHomotopic (fun t ↦ slicePoint (arc' i ((g i).toFun t)))
      (fun t ↦ fderiv ℝ Ψ (slicePoint (arc i t)) (slicePoint (I * deriv (arc i) t)))
      (fun t ↦ slicePoint (I * deriv (arc' i) ((g i).toFun t))))
    {φ : M.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier}
    (hφ : ∀ x, κ (φ x) = Ψ (ι x)) : EmbeddedRibbonGraph.IsCarriedBy φ M.graph G := by
  obtain ⟨hιs, -⟩ := id hι
  have hbij : ∀ x, Bijective (differential (collarModel 2) (𝓡 3) κ x) := fun x ↦
    ⟨hκd x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (differential (collarModel 2) (𝓡 3) κ x).toLinearMap) (by simp)).1 (hκd x)⟩
  have hφd : ∀ x w, differential (collarModel 2) (𝓡 3) κ (φ x)
      (differential (collarModel 2) (collarModel 2) φ x w) =
        fderiv ℝ Ψ (ι x) (differential (collarModel 2) (𝓡 3) ι x w) := fun x w ↦ by
    have hc := mfderiv_comp x ((hκs (φ x)).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
    rw [show κ ∘ φ = Ψ ∘ ι from funext hφ] at hc
    have hd := mfderiv_comp x ((hΨ.contDiff.contMDiff (ι x)).mdifferentiableAt (by simp))
      ((hιs x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    exact (DFunLike.congr_fun (hc.symm.trans hd) w :)
  have : IsEmpty (Fin M.graph.numLoops) := by rw [hL]; infer_instance
  refine ⟨finCongr (hL.trans hL'.symm), e.symm.trans e', finCongr (hNC.trans hNC'.symm),
    isEmptyElim, fun j ↦ ?_, fun c ↦ (hlab _).trans (h.label_eq c).symm, fun c ↦ ?_,
    isEmptyElim, fun j ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, hcol, h.edgeColour_eq]
  · have hr0 : range (M.graph.label c).portPoint = range (label k l r).portPoint :=
      congrArg (fun L : CouponLabel (UnrolledWeightModule r)
        (CouponColour (UnrolledWeightModule r)) ↦ range L.portPoint) (h.label_eq c)
    refine ⟨ρ, hρ, hρb, hρfix.mono (union_subset_union_right _ ?_), fun p hp ↦ hκi ?_⟩
    · rw [hr0, h.port_range]
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
      exact ⟨i, b, hb, rfl⟩
    · rw [hφ, h.coupon_eq c p hp, hcoupon _ _ (hρb.1 hp), hsq p hp]
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    have hgI : ∀ t ∈ Icc (0 : ℝ) 1, (g i).toFun t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ (g i).mem_Icc ht
    have hcur : ∀ t ∈ Icc (0 : ℝ) 1, φ (M.graph.curve (.inr (e i)) t) =
        G.curve (.inr (e' i)) ((g i).toFun t) := fun t ht ↦ hκi (by
      rw [hφ, h.curve_eq i t ht, hcurve i _ (hgI t ht), harc i t ht])
    refine ⟨g i, EmbeddedRibbonGraph.exists_carriesStrand_of_isTransverselyHomotopic hκs hbij
      (c := fun t ↦ slicePoint (arc' i ((g i).toFun t)))
      (n := fun t ↦ fderiv ℝ Ψ (slicePoint (arc i t)) (differential (collarModel 2) (𝓡 3) ι
        (M.graph.curve (.inr (e i)) t) (M.graph.band (.inr (e i)) t).2))
      (n' := fun t ↦ differential (collarModel 2) (𝓡 3) κ
        (G.curve (.inr (e' i)) ((g i).toFun t)) (G.band (.inr (e' i)) ((g i).toFun t)).2)
      (slicePoint.contDiff.comp ((harc' i).comp (g i).smooth)) hcur
      (fun t ht ↦ hcurve i _ (hgI t ht)) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t _ ↦ rfl) ?_⟩
    · refine ⟨deriv (g i).toFun t, ((g i).deriv_pos t).ne', ?_⟩
      rw [hvel i _ (hgI t ht), ← map_smul]
      exact (slicePoint.hasFDerivAt.comp_hasDerivAt t
        (((harc' i).differentiable (by simp) _).hasDerivAt.scomp t
          ((g i).differentiable t).hasDerivAt)).deriv
    · rw [← h.curve_eq i t ht]
      exact (hφd _ _).symm
    · have hn : ContDiffOn ℝ ∞ (fun t ↦ fderiv ℝ Ψ (slicePoint (arc i t))
          (differential (collarModel 2) (𝓡 3) ι (M.graph.curve (.inr (e i)) t)
            (M.graph.band (.inr (e i)) t).2)) (Icc 0 1) :=
        ((hΨ.contDiff.fderiv_right (m := ∞) (by simp)).comp
          (slicePoint.contDiff.comp (h.net.contDiff_arc i))).contDiffOn.clm_apply
            (contDiffOn_field hιs (e i))
      refine (isTransverselyHomotopic_of_pos_smul
        (isTransverselyHomotopic_of_pos_smul (hfield i) hn fun t ht ↦ ?_).symm
        ((contDiffOn_field hκs (e' i)).comp (g i).smooth.contDiffOn hgI) fun t ht ↦ ?_).symm
      · obtain ⟨a, ha, ea⟩ := h.band_eq i t ht
        exact ⟨a, ha, by rw [ea, map_smul]⟩
      · exact hband i _ (hgI t ht)

/-- Pants with readings as nets are diffeomorphic. -/
theorem IsReading.isDiffeomorphic (h : IsReading M ι e sq arc pos)
    (h' : IsReading M' ι' e' sq' arc' pos') (hM : M.IsPants k l) (hM' : M'.IsPants k l)
    (hι : M.IsPlanarIn region ι)
    (hl : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    (hι' : M'.IsPlanarIn region ι')
    (hl' : ∀ x, ι' (M'.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr' : ∀ x, ι' (M'.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho' : ∀ y, ι' (M'.bordism.outFace y) = (4 : ℝ) • Subtype.val y) :
    M.IsDiffeomorphic M' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h'.net
  have hnet' : IsPlaneNet sq' arc' (fun i ↦ slotPort (slot k l i)) pos :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun i b hb ↦ by
      rw [← IsReading.pos_eq h h' hb]
      exact h10 i b hb⟩
  obtain ⟨Ψ, ρ, g, hΨ, ⟨hρ, hρb, hρfix⟩, hsq, harc, hfield⟩ :=
    exists_motion_slots h.net hnet' h.free_end h'.free_end
  obtain ⟨-, hw, hL, hNC, -⟩ := id hM
  obtain ⟨-, hw', hL', hNC', -⟩ := id hM'
  obtain ⟨hι's, hι'inj, hι'd, hι'or, hrange', -⟩ := id hι'
  obtain ⟨φ, hor, hin, houtf, hφ⟩ := exists_diffeomorph_motion hΨ hι hl hr ho hι's hι'inj hι'd
    hι'or hrange' hl' hr' ho'
  have hcarried : EmbeddedRibbonGraph.IsCarriedBy φ M.graph M'.graph :=
    h.isCarriedBy hι hL hNC hι's hι'inj hι'd hL' hNC' h'.edgeColour_eq h'.label_eq h'.coupon_eq
      h'.curve_eq h'.velocity_eq h'.band_eq h'.net.contDiff_arc hΨ hρ hρb hρfix hsq harc hfield hφ
  -- the class
  have himg : ∀ x ∈ M.graph.imageᶜ, φ x ∈ M'.graph.imageᶜ := fun x hx hm ↦ by
    obtain ⟨y, hy, ey⟩ := hcarried.image_eq.symm.subset hm
    exact hx (φ.injective ey ▸ hy)
  let f : C(M.Complement, M'.Complement) :=
    ⟨fun z ↦ ⟨φ z.1, himg z.1 z.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M'.basePoints) := by
    rintro z (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    exacts [Or.inl ⟨x, hx, (hin x).symm.trans (congrArg φ e)⟩,
      Or.inr ⟨x, hx, (houtf x).symm.trans (congrArg φ e)⟩]
  exact ⟨hw.trans hw'.symm, φ, hor, hin, houtf, hcarried, f, hf, fun _ ↦ rfl,
    hM.map_omega_eq hι hl hr ho hι' φ hor hcarried (fun x hx ↦ by
      rwa [hφ, hΨ.apply_of_nonpos hx]) f hf fun _ ↦ rfl⟩

end RoundPants

end Canon

end
