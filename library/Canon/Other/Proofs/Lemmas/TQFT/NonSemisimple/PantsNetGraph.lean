import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsExistence
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsUnique
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Transport

/-!
# Pants drawn as a given net

A net in the slice in the slots of the round pants, with their free ends and places, is a ribbon
graph in the round pants with the fields to the left of its arcs, and pants of different degrees
are diffeomorphic to pants that read as this net exactly.

## Main definitions

* `Canon.RoundPants.netGraph`: the graph of a net.

## Main results

* `Canon.RoundPants.IsReading.exists_reading_of_net`
-/

noncomputable section

open Set Function Metric Complex
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k l : ℤ} {r : ℕ} [r.AtLeastTwo] {sq : ℝ × ℝ → ℂ}
  {arc : Fin (slots k l).length → ℝ → ℂ} {pos : Fin (slots k l).length → ℝ × ℝ}

/-- The band of an arc of a net, to its left. -/
def netBand (arc : Fin (slots k l).length → ℝ → ℂ) (i : Fin (slots k l).length) (t : ℝ) :
    TangentBundle (collarModel 2) domain.Space :=
  domain.lift (slicePoint (arc i t)) (slicePoint (I * deriv (arc i) t))

section

variable (hN : IsPlaneNet sq arc (fun i ↦ slotPort (slot k l i)) pos) (i : Fin (slots k l).length)
include hN

theorem val_netBand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    domain.val (netBand arc i t).proj = slicePoint (arc i t) :=
  domain.val_lift_proj (hN.arc_mem_or i ht).2 _

theorem differential_val_netBand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) domain.val (netBand arc i t).proj (netBand arc i t).2 =
      slicePoint (I * deriv (arc i) t) :=
  domain.differential_val_lift (hN.arc_mem_or i ht).2 _

theorem differential_val_velocity_netBand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) domain.val (netBand arc i t).proj
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (netBand arc i s).proj) (Icc 0 1) t (1 : ℝ)) =
        slicePoint (deriv (arc i) t) :=
  (domain.differential_val_mfderivWithin (slicePoint.contDiff.comp (hN.contDiff_arc i)).contDiffOn
    (fun _ hs ↦ (hN.arc_mem_or i hs).2) (uniqueDiffOn_Icc one_pos) ht).trans
    ((slicePoint.hasFDerivAt.comp_hasDerivAt t ((hN.contDiff_arc i).differentiable
      (by simp) t).hasDerivAt).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht))

theorem linearIndependent_netBand {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (netBand arc i s).proj)
      (Icc 0 1) t (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (netBand arc i t).2] := by
  refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
  have h := congrArg (differential (collarModel 2) (𝓡 3) domain.val (netBand arc i t).proj) hab
  have e : a • slicePoint (deriv (arc i) t) + b • slicePoint (I * deriv (arc i) t) = 0 := by
    rw [← differential_val_netBand hN i ht, ← differential_val_velocity_netBand hN i ht]
    refine Eq.trans ?_ (h.trans (map_zero _))
    erw [map_add, map_smul, map_smul]
  rw [← map_smul, ← map_smul, ← map_add, ← map_zero slicePoint] at e
  have hz := slicePoint_injective e
  rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, mul_eq_zero,
    or_iff_left (hN.deriv_ne_zero i t ht)] at hz
  exact ⟨by simpa using congrArg Complex.re hz, by simpa using congrArg Complex.im hz⟩

end

/-- The graph of a net in the round pants. -/
@[reducible]
def netGraph (hN : IsPlaneNet sq arc (fun i ↦ slotPort (slot k l i)) pos)
    (hsq : ∀ q, sq q ∈ slice)
    (hpos : ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
      pos i = (label k l r).portPoint p) :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) domain.Space where
  numLoops := 0
  numEdges := (slots k l).length
  numCoupons := 1
  numEnds := (source k l r).numPoints + (target k l r).numPoints
  loop := Fin.elim0
  edge := netBand arc
  coupon := fun _ q ↦ domain.retract (slicePoint (sq q))
  loopColour := Fin.elim0
  edgeColour i := colour k l r (slot k l i)
  label := fun _ ↦ label k l r
  endpoint := endpoint k l r
  isFramedLinkBand :=
    { smooth := Fin.rec0
      periodic := Fin.rec0
      independent := Fin.rec0
      injective := fun i ↦ i.elim0 }
  smooth_edge i := by
    have hd : ContDiff ℝ ∞ (deriv (arc i)) := by
      simpa using (hN.contDiff_arc i).iterate_deriv 1
    exact domain.contMDiffOn_lift (slicePoint.contDiff.comp (hN.contDiff_arc i)).contDiffOn
      (slicePoint.contDiff.comp (contDiff_const.mul hd)).contDiffOn
      fun _ ht ↦ (hN.arc_mem_or i ht).2
  independent_edge i _ ht := linearIndependent_netBand hN i ht
  smooth_coupon _ :=
    domain.contMDiffOn_retract.comp_contMDiff
      (slicePoint.contDiff.comp hN.contDiff_square).contMDiff
      fun q ↦ interior_subset (slicePoint_mem_interior (hsq q)).1
  immersed_coupon _ p hp := by
    have hm : ∀ q, slicePoint (sq q) ∈ region := fun q ↦
      interior_subset (slicePoint_mem_interior (hsq q)).1
    intro a b hab
    have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞
        fun q ↦ domain.retract (slicePoint (sq q)) :=
      domain.contMDiffOn_retract.comp_contMDiff
        (slicePoint.contDiff.comp hN.contDiff_square).contMDiff hm
    have h := mfderiv_comp p ((domain.contMDiff_val _).mdifferentiableAt (by simp))
      ((hc p).mdifferentiableAt (by simp))
    rw [show domain.val ∘ (fun q ↦ domain.retract (slicePoint (sq q))) = slicePoint ∘ sq from
      funext fun q ↦ domain.val_retract (hm q), mfderiv_eq_fderiv,
      fderiv_comp p slicePoint.differentiableAt (hN.contDiff_square.differentiable (by simp) p),
      slicePoint.fderiv] at h
    have ha : slicePoint (fderiv ℝ sq p a) = slicePoint (fderiv ℝ sq p b) :=
      (DFunLike.congr_fun h a).trans ((congrArg (differential (collarModel 2) (𝓡 3) domain.val _)
        hab).trans (DFunLike.congr_fun h b).symm)
    exact hN.injective_fderiv p hp (slicePoint_injective ha)
  injOn_edge := by
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht h
    exact hN.injOn_arc (x₁ := (i, s)) hs (x₂ := (j, t)) ht (slicePoint_injective
      ((val_netBand hN i hs).symm.trans ((congrArg domain.val h).trans (val_netBand hN j ht))))
  injOn_coupon := by
    rintro ⟨c, p⟩ hp ⟨c', q⟩ hq h
    have hm : ∀ q, slicePoint (sq q) ∈ region := fun q ↦
      interior_subset (slicePoint_mem_interior (hsq q)).1
    exact Prod.ext (Subsingleton.elim c c') (hN.injOn_square hp hq (slicePoint_injective
      ((domain.val_retract (hm p)).symm.trans
        ((congrArg domain.val h).trans (domain.val_retract (hm q))))))
  loop_ne_edge i := i.elim0
  loop_notMem_coupon i := i.elim0
  edge_notMem_coupon i t ht := by
    rintro c ⟨q, hq, h⟩
    exact (hN.arc_mem i t ht).2 ⟨q, hq, slicePoint_injective
      ((domain.val_retract (interior_subset (slicePoint_mem_interior (hsq q)).1)).symm.trans
        ((congrArg domain.val h).trans (val_netBand hN i (Ioo_subset_Icc_self ht))))⟩
  end_notMem_coupon i b e he := by
    rintro c ⟨q, hq, h⟩
    refine hN.notMem_square i (arcEnd_mem_Icc b) (fun b' hb' e' ↦ ?_) ⟨q, hq, slicePoint_injective
      ((domain.val_retract (interior_subset (slicePoint_mem_interior (hsq q)).1)).symm.trans
        ((congrArg domain.val h).trans (val_netBand hN i (arcEnd_mem_Icc b))))⟩
    obtain rfl : b' = b := Fin.ext (by exact_mod_cast e'.symm)
    exact slotPort_of_endpoint_inr he hb'
  attached i b c p h := by
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain ⟨hcol, hdir, -⟩ := (graph k l r).attached i b 0 p h
    have hb := slotPort_of_endpoint_inl h
    obtain ⟨-, -, hval, ⟨a, ha, hd⟩, κ, hκ, hturn⟩ := hN.port_end i b hb
    have hm : ∀ q, slicePoint (sq q) ∈ region := fun q ↦
      interior_subset (slicePoint_mem_interior (hsq q)).1
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
    rw [hpos i b p h] at hval hd hturn
    set q := (label k l r).portPoint p
    have hp : (netBand arc i (b : ℕ)).proj = domain.retract (slicePoint (sq q)) :=
      congrArg (fun z ↦ domain.retract (slicePoint z)) hval
    have hc : ∀ v, differential (collarModel 2) (𝓡 3) domain.val
        (domain.retract (slicePoint (sq q))) (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2)
          (fun x ↦ domain.retract (slicePoint (sq x))) q v) = slicePoint (fderiv ℝ sq q v) :=
      fun v ↦ by
        have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) (collarModel 2) ∞
            fun x ↦ domain.retract (slicePoint (sq x)) :=
          domain.contMDiffOn_retract.comp_contMDiff
            (slicePoint.contDiff.comp hN.contDiff_square).contMDiff hm
        have h := mfderiv_comp q ((domain.contMDiff_val _).mdifferentiableAt (by simp))
          ((hc q).mdifferentiableAt (by simp))
        rw [show domain.val ∘ (fun x ↦ domain.retract (slicePoint (sq x))) = slicePoint ∘ sq from
          funext fun x ↦ domain.val_retract (hm x), mfderiv_eq_fderiv,
          fderiv_comp q slicePoint.differentiableAt (hN.contDiff_square.differentiable (by simp) q),
          slicePoint.fderiv] at h
        exact (DFunLike.congr_fun h v).symm
    have hup : ((label k l r).portEnd p).2 = true := by
      rcases p with j | j
      · exact congrArg Prod.snd (label_lower k l r j).2.1
      · exact congrArg Prod.snd (label_upper k l r j).2.1
    refine ⟨hcol, hdir, hp, a, -(a / κ), by rwa [if_pos hup],
      mul_neg_of_pos_of_neg ha (neg_neg_of_pos (div_pos ha hκ)),
      (domain.bijective_differential_val (domain.retract (slicePoint (sq q)))).1 ?_,
      (domain.bijective_differential_val (domain.retract (slicePoint (sq q)))).1 ?_⟩
    · refine ((congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp).symm.trans
        (differential_val_velocity_netBand hN i hbI)).trans (Eq.trans ?_
          (map_smul (differential (collarModel 2) (𝓡 3) domain.val _) a _).symm)
      rw [hc, hd, map_smul]
    · refine ((congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp).symm.trans
        (differential_val_netBand hN i hbI)).trans (Eq.trans ?_
          (map_smul (differential (collarModel 2) (𝓡 3) domain.val _) (-(a / κ)) _).symm)
      rw [hc, hd]
      refine Eq.trans (congrArg slicePoint ?_) (map_smul slicePoint _ _)
      have hI : fderiv ℝ sq q (0, 1) = κ⁻¹ • (I * fderiv ℝ sq q (1, 0)) := by
        rw [hturn, inv_smul_smul₀ hκ.ne']
      rw [hI, mul_smul_comm, mul_smul_comm, ← mul_assoc, I_mul_I, neg_one_mul, smul_smul,
        smul_neg, neg_smul, div_eq_mul_inv]

/-- Pants of different degrees are diffeomorphic to pants that read as a given net with the free
ends and places of the round pants. -/
theorem IsReading.exists_reading_of_net
    {M : DecoratedCobordism (source k l r) (target k l r)} {ι : M.Carrier → E3}
    {e : Fin (slots k l).length ≃ Fin M.graph.numEdges} {sq' : ℝ × ℝ → ℂ}
    {arc' : Fin (slots k l).length → ℝ → ℂ} {pos' : Fin (slots k l).length → ℝ × ℝ}
    (h : IsReading M ι e sq arc pos) (hM : M.IsPants k l) (hkl : k ≠ l)
    (hι : M.IsPlanarIn region ι)
    (hl : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    (hN : IsPlaneNet sq' arc' (fun i ↦ slotPort (slot k l i)) pos') (hsq : ∀ q, sq' q ∈ slice)
    (hfree : ∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
      arc' i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)) ∧ ∃ a : ℝ, 0 < a ∧
        deriv (arc' i) (b : ℕ) = a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ)))
    (hpos : ∀ i b p, endpoint k l r (i, b) = Sum.inl ⟨0, p⟩ →
      pos' i = (label k l r).portPoint p) :
    ∃ (M' : DecoratedCobordism (source k l r) (target k l r)) (ι' : M'.Carrier → E3)
      (e' : Fin (slots k l).length ≃ Fin M'.graph.numEdges),
      M.IsDiffeomorphic M' ∧ M'.IsPlanarIn region ι' ∧
      (∀ x, ι' (M'.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x) ∧
      (∀ x, ι' (M'.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x) ∧
      (∀ y, ι' (M'.bordism.outFace y) = (4 : ℝ) • Subtype.val y) ∧
      IsReading M' ι' e' sq' arc' pos' := by
  have hp : ∀ i b, slotPort (slot k l i) = some b → pos' i = pos i := fun i b hb ↦ by
    obtain ⟨p, hp⟩ := exists_endpoint_eq_inl (r := r) hb
    rw [hpos i b p hp, h.pos_of_ne hkl i b p hp]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := id hN
  have hN' : IsPlaneNet sq' arc' (fun i ↦ slotPort (slot k l i)) pos :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, fun i b hb ↦ hp i b hb ▸ h10 i b hb⟩
  obtain ⟨Ψ, ρ, g, hΨ, ⟨hρ, hρb, hρfix⟩, hsqΨ, harcΨ, hfield⟩ :=
    exists_motion_slots h.net hN' h.free_end hfree
  obtain ⟨-, -, hL, hNC, -⟩ := id hM
  obtain ⟨φ, hor, hin, hout, hφ⟩ := exists_diffeomorph_motion (B := bordism) hΨ hι hl hr ho
    domain.contMDiff_val domain.val_injective (fun x ↦ (domain.bijective_differential_val x).1)
    domain.isOrientationPreserving_val domain.range_val val_inFace_inl val_inFace_inr val_outFace
  have hm : ∀ q, slicePoint (sq' q) ∈ region := fun q ↦
    interior_subset (slicePoint_mem_interior (hsq q)).1
  have hband : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, 0 < a ∧
      differential (collarModel 2) (𝓡 3) domain.val (netBand arc' i t).proj
        (netBand arc' i t).2 = a • slicePoint (I * deriv (arc' i) t) := fun i t ht ↦
    ⟨1, one_pos, by rw [differential_val_netBand hN i ht, one_smul]⟩
  have hcar : EmbeddedRibbonGraph.IsCarriedBy φ M.graph (netGraph (r := r) hN hsq hpos) :=
    h.isCarriedBy hι hL hNC (B := bordism) (G := netGraph hN hsq hpos) domain.contMDiff_val
      domain.val_injective (fun x ↦ (domain.bijective_differential_val x).1) rfl rfl
      (e' := Equiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ p _ ↦ domain.val_retract (hm p))
      (fun i t ht ↦ val_netBand hN i ht)
      (fun i t ht ↦ differential_val_velocity_netBand hN i ht) hband hN.contDiff_arc hΨ hρ hρb
      hρfix hsqΨ harcΨ hfield hφ
  refine ⟨M.transport hor hin hout hcar, domain.val, Equiv.refl _,
    M.isDiffeomorphic_transport hor hin hout hcar, ?_, val_inFace_inl, val_inFace_inr, val_outFace,
    hN, fun _ p _ ↦ domain.val_retract (hm p), fun i t ht ↦ val_netBand hN i ht,
    fun i t ht ↦ differential_val_velocity_netBand hN i ht, hband, hfree, fun _ ↦ rfl,
    fun _ ↦ rfl, ?_, fun i b hb ↦ hp i b hb ▸ h.pos_snd i b hb, fun _ ↦ hpos⟩
  · refine ⟨domain.contMDiff_val, domain.val_injective,
      fun x ↦ (domain.bijective_differential_val x).1, domain.isOrientationPreserving_val,
      domain.range_val, fun x hx ↦ ?_, fun s t ht ↦ ?_, fun p q γ hp' hq hγ ↦ ?_⟩
    · rcases hx with hx | hx
      · obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.1 hx
        rcases s with i | i
        · exact i.elim0
        · show domain.val (netBand arc' i t).proj 1 = 0 ∧ 0 < domain.val (netBand arc' i t).proj 2
          rw [val_netBand hN i ht]
          exact ⟨slicePoint_one _, by rw [slicePoint_two]; exact (hN.arc_mem_or i ht).1⟩
      · obtain ⟨c, q, -, rfl⟩ := mem_iUnion.1 hx
        show domain.val (domain.retract (slicePoint (sq' q))) 1 = 0 ∧
          0 < domain.val (domain.retract (slicePoint (sq' q))) 2
        rw [domain.val_retract (hm q)]
        exact ⟨slicePoint_one _, by
          rw [slicePoint_two]; exact (slicePoint_mem_interior (hsq q)).2⟩
    · rcases s with i | i
      · exact i.elim0
      · refine ⟨1, one_pos, ?_⟩
        rw [one_smul]
        exact (differential_val_netBand hN i ht).trans
          ((RoundPants.planeFraming_slicePoint _).symm.trans
            (congrArg planeFraming (differential_val_velocity_netBand hN i ht).symm))
    · refine DecoratedCobordism.pathValue_transport_eq_zero M hor hin hout hcar
        (s := {x | ι x 2 ≤ 0}) hι.2.2.2.2.2.2.2 γ hp' hq fun t ↦ ?_
      show ι (φ.symm (γ t).1) 2 ≤ 0
      by_contra hc
      have hpos' : 0 < ι (φ.symm (γ t).1) 2 := not_le.1 hc
      obtain ⟨Ψ', hΨ', hl', -⟩ := hΨ.exists_inverse
      have hz : domain.val (γ t).1 = Ψ (ι (φ.symm (γ t).1)) := by
        rw [← hφ, φ.apply_symm_apply]
      have := hΨ'.apply_of_nonpos (hγ t)
      rw [hz, hl'] at this
      rw [this, ← hz] at hpos'
      exact (hγ t).not_gt hpos'
  · rw [h.port_range]
    refine image_congr fun i hi ↦ ?_
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hi
    exact (hp i b hb).symm

end Canon.RoundPants

end
