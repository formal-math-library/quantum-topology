import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutPosition

/-!
# The parity of the crossings of a cut

The angle round a hole maps the standard handlebodies to the circle and takes the cut through the
hole to the point `i`. The parity of the winding of a link under it is an invariant of isotopy and
of the points outside a box, and it is the parity of the transversal crossings of the cut. The
vectors of links with few crossings and a given parity span the steps of the reduction at a cut.

## Main results

* `Canon.BHMVPlanar.windingSign_holeAngle_eq`
* `Canon.BHMVPlanar.cutSpan`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

namespace BHMVPlanar

variable {genera : List ℕ} (q : Hole genera)

open Classical in
/-- The vector from the centre of a hole, in its handlebody. -/
def holeVec (x : standardHandlebodyUnion genera) : ℂ :=
  if (x : EuclideanSpace ℝ (Fin 3)) 2 - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 then
    planeCoord (x : EuclideanSpace ℝ (Fin 3)) - holeX q.1 q.2 else 1

lemma holeVec_ne_zero (x : standardHandlebodyUnion genera) : holeVec q x ≠ 0 := by
  rw [holeVec]
  split_ifs with hz
  · obtain ⟨k, -, hb, hc⟩ := mem_standardHandlebodyUnion.1 x.2
    have hk : k = q.1 := by
      have e1 : ((k : ℕ) : ℝ) < (q.1 : ℕ) + 1 := by linarith [hc.1, hz.2]
      have e2 : ((q.1 : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith [hc.2, hz.1]
      exact Fin.ext (by norm_cast at e1 e2; omega)
    subst hk
    intro e
    have h := hb q.2
    rw [sub_eq_zero.1 e] at h
    norm_num [holeX] at h
  · exact one_ne_zero

/-- The angle round a hole. -/
def holeAngle (x : standardHandlebodyUnion genera) : Circle :=
  ⟨holeVec q x / (‖holeVec q x‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (holeVec_ne_zero q x))])⟩

/-- The point of the circle over the cut. -/
def upPoint : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

/-- The angle is upwards exactly on the cut. -/
lemma holeAngle_eq_upPoint_iff (x : standardHandlebodyUnion genera) :
    holeAngle q x = upPoint ↔ (x : EuclideanSpace ℝ (Fin 3)) ∈ cutPlane q.1 q.2 := by
  set v := holeVec q x
  have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 (holeVec_ne_zero q x)
  have key : holeAngle q x = upPoint ↔ v.re = 0 ∧ 0 < v.im := by
    rw [← Circle.coe_inj]
    show v / (‖v‖ : ℂ) = Complex.I ↔ _
    rw [div_eq_iff (Complex.ofReal_ne_zero.2 hn.ne')]
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp at hre him
      exact ⟨hre, him.symm ▸ hn⟩
    · rintro ⟨hre, him⟩
      have hvn : ‖v‖ = v.im := by
        rw [Complex.norm_eq_sqrt_sq_add_sq, hre]
        simpa using Real.sqrt_sq him.le
      apply Complex.ext <;> simp [hre, hvn]
  rw [key]
  by_cases hz : (x : EuclideanSpace ℝ (Fin 3)) 2 - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · simp only [v, holeVec, if_pos hz, planeCoord_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, sub_eq_zero]
    exact ⟨fun h => mem_cutPlane_of_mem x.2 ⟨h.1, h.2.le, Ioo_subset_Icc_self hz⟩,
      fun h => ⟨h.1, by linarith [h.2.1]⟩⟩
  · simp only [v, holeVec, if_neg hz, Complex.one_re, one_ne_zero, false_and, false_iff]
    exact fun h => hz h.2.2

/-- Near a point of its handlebody the vector from a hole is affine, elsewhere it is constant. -/
lemma eventuallyEq_holeVec (x : standardHandlebodyUnion genera) :
    (holeVec q =ᶠ[𝓝 x] fun y =>
      planeCoord (y : EuclideanSpace ℝ (Fin 3)) - holeX q.1 q.2) ∨
      holeVec q =ᶠ[𝓝 x] fun _ => 1 := by
  have hcont : Continuous fun y : standardHandlebodyUnion genera =>
      (y : EuclideanSpace ℝ (Fin 3)) 2 - 2 * (q.1 : ℝ) :=
    ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).sub continuous_const
  obtain ⟨k, -, -, hc⟩ := mem_standardHandlebodyUnion.1 x.2
  have ho : ∀ᶠ y : standardHandlebodyUnion genera in 𝓝 x,
      (y : EuclideanSpace ℝ (Fin 3)) 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    (((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).sub
      continuous_const).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hc)
  by_cases hk : k = q.1
  · refine .inl ?_
    filter_upwards [ho] with y hy
    rw [holeVec, if_pos (hk ▸ hy)]
  · refine .inr ?_
    filter_upwards [ho] with y hy
    rw [holeVec, if_neg]
    intro hy'
    refine hk (Fin.ext ?_)
    have e1 : ((k : ℕ) : ℝ) < (q.1 : ℕ) + 1 := by linarith [hy.1, hy'.2]
    have e2 : ((q.1 : ℕ) : ℝ) < (k : ℕ) + 1 := by linarith [hy.2, hy'.1]
    norm_cast at e1 e2
    omega

lemma contMDiff_holeVec : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (holeVec q) := fun x => by
  rcases eventuallyEq_holeVec q x with h | h
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ h
    exact ((planeCoord.contDiff.sub contDiff_const).contMDiff.comp contMDiff_subtype_val) x
  · exact contMDiffAt_const.congr_of_eventuallyEq h

lemma mdifferentiable_holeAngle :
    MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ) fun x => (holeAngle q x : ℂ) := fun x => by
  have h : ContDiffAt ℝ ∞ (fun v : ℂ => v / (‖v‖ : ℂ)) (holeVec q x) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_norm ℝ (holeVec_ne_zero q x))).inv
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (holeVec_ne_zero q x))))
  exact ((h.contMDiffAt.comp x (contMDiff_holeVec q x)).mdifferentiableAt (by simp) :)

lemma continuous_holeAngle : Continuous (holeAngle q) :=
  Topology.IsInducing.subtypeVal.continuous_iff.2 (mdifferentiable_holeAngle q).continuous

/-- Links that cross a cut transversally have the parity of their numbers of crossings. -/
theorem windingSign_holeAngle_eq (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (ht : IsTransversalAt q (inSpace L)) {n : ℕ}
    (hn : ((inSpace L).image ∩ cutPlane q.1 q.2).encard = n) :
    L.windingSign (holeAngle q) = (-1) ^ n := by
  have hγ : ∀ i, MDifferentiable 𝓘(ℝ) (𝓡 3) (L.curve i) := fun i =>
    (L.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp)
  rw [L.windingSign_eq_neg_one_pow_ncard (c := upPoint)
    (fun i => mdifferentiable_iff_differentiable.1 ((mdifferentiable_holeAngle q).comp (hγ i)))
    fun i t e => ?_]
  · congr 1
    rw [ncard_def, ← Subtype.val_injective.injOn.encard_image]
    have : Subtype.val '' (L.image ∩ holeAngle q ⁻¹' {upPoint}) =
        (inSpace L).image ∩ cutPlane q.1 q.2 := by
      rw [inSpace, FramedLink.image_map]
      ext x
      simp [holeAngle_eq_upPoint_iff]
    rw [this, hn, ENat.toNat_natCast]
  · have hmem : (inSpace L).curve i t ∈ cutPlane q.1 q.2 := (holeAngle_eq_upPoint_iff q _).1 e
    set γ := (inSpace L).curve i
    have hd : HasDerivAt γ (deriv γ t) t :=
      ((((inSpace L).contMDiff_curve i).contDiff).differentiable (by simp) t).hasDerivAt
    set w : ℝ → ℂ := fun s => planeCoord (γ s) - holeX q.1 q.2
    have hwd : HasDerivAt w (planeCoord (deriv γ t)) t :=
      (planeCoord.hasFDerivAt.comp_hasDerivAt t hd).sub_const _
    have hwt : w t ≠ 0 := fun h => by
      have h1 := hmem.2.1
      have := congrArg Complex.im h
      simp [w, planeCoord_apply] at this
      linarith
    have hev : (fun s => (holeAngle q (L.curve i s) : ℂ)) =ᶠ[𝓝 t]
        fun s => w s / (‖w s‖ : ℂ) := by
      have hc : Continuous fun s => γ s 2 - 2 * (q.1 : ℝ) :=
        ((PiLp.continuous_apply 2 _ 2).comp ((inSpace L).contMDiff_curve i).continuous).sub
          continuous_const
      filter_upwards [hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hmem.2.2)] with s hs
      show holeVec q (L.curve i s) / (‖holeVec q (L.curve i s)‖ : ℂ) = _
      rw [holeVec, if_pos (show ((L.curve i s : EuclideanSpace ℝ (Fin 3)) 2 - 2 * (q.1 : ℝ)) ∈
        Ioo (0 : ℝ) 1 from hs)]
      rfl
    rw [hev.deriv_eq]
    have hnorm : DifferentiableAt ℝ (fun s => ‖w s‖) t :=
      hwd.differentiableAt.norm ℝ hwt
    set ν := fun s => ‖w s‖⁻¹
    have hν : HasDerivAt ν (deriv ν t) t :=
      (hnorm.inv (norm_ne_zero_iff.2 hwt)).hasDerivAt
    have heq : (fun s => w s / (‖w s‖ : ℂ)) = fun s => ν s • w s := funext fun s => by
      simp [ν, Complex.real_smul, div_eq_inv_mul]
    rw [heq, (hν.fun_smul hwd).deriv]
    intro h0
    have hre := congrArg Complex.re h0
    have hre0 : (w t).re = 0 := by simp [w, planeCoord_apply, hmem.1]
    simp [hre0, planeCoord_apply, ν, norm_ne_zero_iff.2 hwt] at hre
    refine ht i t hmem ?_
    rw [show (fun u => (inSpace L).curve i u 0) = fun u => γ u 0 from rfl,
      (show HasDerivAt (fun u => γ u 0) (deriv γ t 0) t from
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).deriv]
    exact hre

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The span of the vectors of links that miss given cuts. -/
def freeSpan (S : Finset (Hole genera)) : Submodule R (bhmvStateSpace R A genera) :=
  Submodule.span R (bhmvStateSpace.vector R A '' {L | MissesCuts S (inSpace L)})

/-- The span of the vectors of links that miss given cuts and meet a further one in at most `n`
points, with a given parity of winding round its hole. -/
def cutSpan (S : Finset (Hole genera)) (n : ℕ) (s : ℤˣ) :
    Submodule R (bhmvStateSpace R A genera) :=
  Submodule.span R (bhmvStateSpace.vector R A '' {L | MissesCuts S (inSpace L) ∧
    ((inSpace L).image ∩ cutPlane q.1 q.2).encard ≤ n ∧ L.windingSign (holeAngle q) = s})

variable {R A}

lemma cutSpan_mono {S : Finset (Hole genera)} {m n : ℕ} (h : m ≤ n) (s : ℤˣ) :
    cutSpan q R A S m s ≤ cutSpan q R A S n s :=
  Submodule.span_mono (image_mono fun _ hL =>
    ⟨hL.1, hL.2.1.trans (by exact_mod_cast h), hL.2.2⟩)

/-- The links that do not meet a further cut miss it. -/
lemma cutSpan_zero_le {S : Finset (Hole genera)} (s : ℤˣ) :
    cutSpan q R A S 0 s ≤ freeSpan R A (insert q S) := by
  refine Submodule.span_mono (image_mono fun L hL p hp => ?_)
  rcases Finset.mem_insert.1 hp with rfl | hp
  · exact disjoint_iff_inter_eq_empty.2 (encard_eq_zero.1 (nonpos_iff_eq_zero.1 hL.2.1))
  · exact hL.1 p hp

end BHMVPlanar

end Canon
