import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.PositiveFrame
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Torus.Corner
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Frame
import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Analysis.Calculus.Darboux

/-!
# Tubes about the strands of a crossing

A line in space whose framed points a positive embedding puts on a framed link lies on one of its
components. Around that component there is a periodic tube with a positive frame that follows
given coordinates of the line near its middle part.
-/

noncomputable section

open Bundle Function Module Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

open Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The point beside a line with the two normal coordinates `w`. -/
def besideLine (P : ℝ → EuclideanSpace ℝ (Fin 3)) (d : EuclideanSpace ℝ (Fin 3)) (x : ℝ)
    (w : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  P x + w 0 • vertical + w 1 • d

lemma contDiff_besideLine {P : ℝ → EuclideanSpace ℝ (Fin 3)} (hP : ContDiff ℝ ∞ P)
    (d : EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) => besideLine P d q.1 q.2 := by
  unfold besideLine
  fun_prop

/-- A component of a link through the image of a line, with its parameter along the line and a
tube about it that follows the normal coordinates beside the middle of the line. -/
structure Strand (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) (L : FramedLink I M)
    (F : EuclideanSpace ℝ (Fin 3) → M) (P : ℝ → EuclideanSpace ℝ (Fin 3))
    (d : EuclideanSpace ℝ (Fin 3)) where
  /-- The number of the component. -/
  index : Fin L.numComponents
  /-- The component, directed along the line. -/
  band : ℝ → TangentBundle I M
  /-- The parameter of the component along the line. -/
  param : ℝ → ℝ
  /-- The tube. -/
  tube : ℝ × (Fin 2 → ℝ) → M
  /-- The width in which the tube follows the line. -/
  radius : ℝ
  radius_pos : 0 < radius
  contDiff_param : ContDiff ℝ ∞ param
  deriv_param_pos : ∀ x, 0 < deriv param x
  param_lt : ∀ x y, param y < param x + 1
  periodic_band : Periodic band 1
  range_band : range band = range (L.band index)
  injective_band : ∀ s t, (band s).proj = (band t).proj → ∃ k : ℤ, t = s + k
  band_param : ∀ x, band (param x) = tangentMap (𝓡 3) I F ⟨P x, vertical⟩
  contMDiff_tube : ContMDiff 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ tube
  periodic_tube : ∀ t w, tube (t + 1, w) = tube (t, w)
  tube_zero : ∀ t, tube (t, 0) = (band t).proj
  differential_tube : ∀ t,
    differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => tube (t, w)) 0 ![1, 0] = ((band t).2 : E)
  positive_tube : ∀ t, IsPositiveFrame (o.orient (band t).proj)
    (triple hE (curveVelocity I (fun u => (band u).proj) t : E) ((band t).2 : E)
      (differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => tube (t, w)) 0 ![0, 1]))
  tube_param : ∀ x ∈ Icc (-2 : ℝ) 2, ∀ w, ‖w‖ < radius →
    tube (param x, w) = F (besideLine P d x w)

variable {F : EuclideanSpace ℝ (Fin 3) → M} {P : ℝ → EuclideanSpace ℝ (Fin 3)}
  {d : EuclideanSpace ℝ (Fin 3)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The velocity of the image of a line. -/
lemma curveVelocity_image_line (hF : ContMDiff (𝓡 3) I ∞ F) (hP : ContDiff ℝ ∞ P) (x : ℝ) :
    (curveVelocity I (F ∘ P) x : E) = differential (𝓡 3) I F (P x) (deriv P x) := by
  rw [curveVelocity, mfderiv_comp x (hF.mdifferentiableAt (by simp))
    (hP.differentiable (by simp) x).mdifferentiableAt, mfderiv_eq_fderiv]
  exact congrArg (differential (𝓡 3) I F (P x)) (fderiv_apply_one_eq_deriv (f := P) (x := x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The derivative of the coordinates beside a line across it. -/
lemma differential_besideLine (hF : ContMDiff (𝓡 3) I ∞ F) (x : ℝ) (v : Fin 2 → ℝ) :
    differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => F (besideLine P d x w)) 0 v =
      differential (𝓡 3) I F (P x) (v 0 • vertical + v 1 • d) := by
  have h1 : HasFDerivAt (fun w => besideLine P d x w)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight vertical +
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight d)
      (0 : Fin 2 → ℝ) :=
    (((hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Fin 2 → ℝ)).smul_const vertical).const_add (P x)).add
      ((hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Fin 2 → ℝ)).smul_const d)
  have h2 : MDifferentiableAt (𝓡 3) I F (besideLine P d x 0) := hF.mdifferentiableAt (by simp)
  rw [differential, show (fun w => F (besideLine P d x w)) = F ∘ fun w => besideLine P d x w from
    rfl, (h2.hasMFDerivAt.comp (0 : Fin 2 → ℝ) h1.hasMFDerivAt).mfderiv,
    show besideLine P d x 0 = P x by simp [besideLine]]
  rfl

omit [FiniteDimensional ℝ E] in
/-- A line whose framed points lie on a framed link lies on one component, which can be directed
along it and given a parameter increasing along it by less than one period. -/
lemma exists_param [T2Space M] (L : FramedLink I M) (hF : ContMDiff (𝓡 3) I ∞ F)
    (hFinj : Injective F) (hP : ContDiff ℝ ∞ P) (hPinj : Injective P)
    (hv : ∀ x, curveVelocity I (F ∘ P) x ≠ 0)
    (hmem : ∀ x, tangentMap (𝓡 3) I F ⟨P x, vertical⟩ ∈ L.support) :
    ∃ (i : Fin L.numComponents) (b : ℝ → TangentBundle I M) (u : ℝ → ℝ),
      ContMDiff 𝓘(ℝ) I.tangent ∞ b ∧ Periodic b 1 ∧ range b = range (L.band i) ∧
      (∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2]) ∧
      (∀ s t, (b s).proj = (b t).proj → ∃ k : ℤ, t = s + k) ∧
      ContDiff ℝ ∞ u ∧ (∀ x, 0 < deriv u x) ∧ (∀ x y, u y < u x + 1) ∧
      ∀ x, b (u x) = tangentMap (𝓡 3) I F ⟨P x, vertical⟩ := by
  have hγ : ContMDiff 𝓘(ℝ) I ∞ (F ∘ P) := hF.comp hP.contMDiff
  obtain ⟨i, hi⟩ := FramedLink.exists_component_of_range_subset (L' := L) hγ.continuous
    (range_subset_iff.2 fun x => ⟨_, hmem x, rfl⟩)
  obtain ⟨G, hG, hGγ, hG0⟩ := exists_lift_of_range_subset hγ (L.contMDiff_curve i)
    (L.periodic_curve i) hv (L.curveVelocity_ne_zero i)
    (fun s t e => (L.isFramedLinkBand.injective i i s t e).2) hi
  obtain ⟨s, hs1, hs⟩ : ∃ s : ℝ, s * s = 1 ∧ ∀ x, 0 < s * deriv G x := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
      (fun x _ => (hG.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      (m := 0) fun x _ => hG0 x with h | h
    · exact ⟨-1, by norm_num, fun x => by linarith [h x (mem_univ x)]⟩
    · exact ⟨1, by norm_num, fun x => by linarith [h x (mem_univ x)]⟩
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs1
  have hband : ∀ x, L.band i (G x) = tangentMap (𝓡 3) I F ⟨P x, vertical⟩ := fun x => by
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 (hmem x)
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective i j (G x) w
      ((hGγ x).trans (congrArg TotalSpace.proj hw).symm)
    rw [← hw, hk]
    simpa using ((L.isFramedLinkBand.periodic i).int_mul k (G x)).symm
  set b : ℝ → TangentBundle I M := fun t => L.band i (s * t)
  set u : ℝ → ℝ := fun x => s * G x
  have hbu : ∀ x, b (u x) = tangentMap (𝓡 3) I F ⟨P x, vertical⟩ := fun x => by
    simp only [b, u, ← mul_assoc, hs1, one_mul, hband]
  have hbper : Periodic b 1 := fun t => by
    rcases mul_self_eq_one_iff.1 hs1 with rfl | rfl
    · simpa [b] using L.isFramedLinkBand.periodic i t
    · show L.band i (-1 * (t + 1)) = L.band i (-1 * t)
      rw [show (-1 : ℝ) * (t + 1) = -1 * t - 1 by ring]
      exact (L.isFramedLinkBand.periodic i).sub_eq _
  have hbinj : ∀ x y, (b x).proj = (b y).proj → ∃ k : ℤ, y = x + k := fun x y h => by
    obtain ⟨k, hk⟩ := (L.isFramedLinkBand.injective i i _ _ h).2
    rcases mul_self_eq_one_iff.1 hs1 with rfl | rfl
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩
  have hbind : ∀ t, LinearIndependent ℝ ![curveVelocity I (fun u => (b u).proj) t, (b t).2] :=
    fun t => by
      have hvel : (curveVelocity I (fun u => (b u).proj) t : E) =
          s • (curveVelocity I (L.curve i) (s * t) : E) := by
        have h := curveVelocity_comp (I := I) (γ := L.curve i) (h := fun t => s * t) (t := t)
          ((L.contMDiff_curve i).mdifferentiableAt (by simp)) (by fun_prop)
        rwa [show deriv (fun t => s * t) t = s by simp] at h
      have key : ∀ X Y : E, LinearIndependent ℝ ![X, Y] → LinearIndependent ℝ ![s • X, Y] :=
        fun X Y hli => LinearIndependent.pair_iff.2 fun p q h => by
          obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli (p * s) q (by rw [mul_smul]; exact h)
          exact ⟨(mul_eq_zero.1 h1).resolve_right hs0, h2⟩
      show LinearIndependent ℝ (M := E)
        ![(curveVelocity I (fun u => (b u).proj) t : E), ((b t).2 : E)]
      rw [hvel]
      exact key _ _ (L.isFramedLinkBand.independent i (s * t))
  have hu : ContDiff ℝ ∞ u := contDiff_const.mul hG
  have hu' : ∀ x, 0 < deriv u x := fun x => by
    simp only [u, deriv_const_mul_field']
    exact hs x
  have hmono := strictMono_of_deriv_pos hu'
  refine ⟨i, b, u, (L.isFramedLinkBand.smooth i).comp (contDiff_const.mul contDiff_id).contMDiff,
    hbper, ?_, hbind, hbinj, hu, hu', fun x y => ?_, hbu⟩
  · exact (show Surjective (fun t : ℝ => s * t) from
      fun t => ⟨s * t, by simp [← mul_assoc, hs1]⟩).range_comp (L.band i)
  · by_contra hle
    push Not at hle
    have hxy : x ≤ y := (hmono.le_iff_le).1 (by linarith)
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc hxy hu.continuous.continuousOn
      (show u x + 1 ∈ Icc (u x) (u y) from ⟨by linarith, hle⟩)
    have h := (hbu z).symm.trans ((congrArg b hz).trans ((hbper (u x)).trans (hbu x)))
    obtain rfl := hPinj (hFinj (congrArg TotalSpace.proj h))
    linarith

variable [I.Boundaryless]

/-- **Strands.** Along a line whose framed points lie on a framed link there is a strand, once the
velocity, the upward vector and the sideways one make positive frames. -/
theorem nonempty_strand [T2Space M] (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (L : FramedLink I M) (hF : ContMDiff (𝓡 3) I ∞ F) (hFinj : Injective F)
    (hP : ContDiff ℝ ∞ P) (hPinj : Injective P)
    (hmem : ∀ x, tangentMap (𝓡 3) I F ⟨P x, vertical⟩ ∈ L.support)
    (hframe : ∀ x, IsPositiveFrame (o.orient (F (P x))) (triple hE
      (differential (𝓡 3) I F (P x) (deriv P x)) (differential (𝓡 3) I F (P x) vertical)
      (differential (𝓡 3) I F (P x) d))) :
    Nonempty (Strand hE o L F P d) := by
  have hv : ∀ x, curveVelocity I (F ∘ P) x ≠ 0 := fun x h0 => by
    refine (linearIndependent_of_isPositiveFrame_triple (hframe x)).ne_zero 0 ?_
    rw [Matrix.cons_val_zero, ← curveVelocity_image_line hF hP x]
    exact h0
  obtain ⟨i, b, u, hb, hbper, hbr, hbind, hbinj, hu, hu', hlt, hbu⟩ :=
    exists_param L hF hFinj hP hPinj hv hmem
  have hmono := strictMono_of_deriv_pos hu'
  set a := u (-4)
  -- the points of one period of the component that belong to the middle of the line
  set Θ : Set ℝ := ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' ((↑) '' Ioo a (u 4))
  have hΘ : IsOpen Θ :=
    (QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo).preimage (AddCircle.continuous_mk' 1)
  have hΘmod : ∀ t, t ∈ Θ → toIcoMod one_pos a t ∈ Ioo a (u 4) := by
    rintro t ⟨y, hy, hyt⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 hyt)
    rwa [show toIcoMod one_pos a t = y from (toIcoMod_eq_iff _).2
      ⟨⟨hy.1.le, by linarith [hy.2, hlt (-4) 4]⟩, k, by linarith⟩]
  set back : ℝ → ℝ := invFun u with hback_def
  have hback : ∀ x, back (u x) = x := leftInverse_invFun hmono.injective
  have hbacks : ∀ y ∈ Ioo a (u 4), ContDiffAt ℝ ∞ back y := fun y hy => by
    obtain ⟨x, -, rfl⟩ := intermediate_value_Ioo (show (-4 : ℝ) ≤ 4 by norm_num)
      hu.continuous.continuousOn hy
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hd : HasFDerivAt u ((ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 _ (hu' x).ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) x :=
      (hu.differentiable (by simp) x).hasDerivAt.hasFDerivAt.congr_fderiv (by ext; simp)
    refine (hu.contDiffAt.to_localInverse hd hn).congr_of_eventuallyEq ?_
    filter_upwards [(hu.contDiffAt.hasStrictFDerivAt' hd hn).eventually_right_inverse] with z hz
    exact (congrArg back hz).symm.trans (hback _)
  set θ : ℝ × (Fin 2 → ℝ) → M := fun q =>
    F (besideLine P d (back (toIcoMod one_pos a q.1)) q.2) with hθ_def
  have hθ : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I ∞ θ (Θ ×ˢ univ) := fun q hq => by
    have hy := hΘmod q.1 hq.1
    set k := toIcoDiv one_pos a q.1
    have he : (fun t => toIcoMod one_pos a t) =ᶠ[𝓝 q.1] fun t => t - k • (1 : ℝ) := by
      have hh : toIcoMod one_pos a q.1 = q.1 - k • (1 : ℝ) := rfl
      rw [hh] at hy
      filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds hy)] with t ht
      change t - k • (1 : ℝ) ∈ Ioo a (u 4) at ht
      exact (toIcoMod_eq_iff _).2 ⟨⟨ht.1.le, by linarith [ht.2, hlt (-4) 4]⟩, k, by simp⟩
    have hm : ContDiffAt ℝ ∞ (fun t => back (toIcoMod one_pos a t)) q.1 :=
      (hbacks _ hy).comp q.1 ((contDiffAt_id.sub contDiffAt_const).congr_of_eventuallyEq he)
    exact (hF.contMDiffAt.comp q ((contDiff_besideLine hP d).contDiffAt.comp q
      ((hm.comp q contDiffAt_fst).prodMk contDiffAt_snd)).contMDiffAt).contMDiffWithinAt
  have hθper : ∀ t w, θ (t + 1, w) = θ (t, w) := fun t w => by
    simp only [hθ_def, toIcoMod_add_right]
  have hbmod : ∀ t, b (toIcoMod one_pos a t) = b t := fun t => by
    rw [toIcoMod]
    exact hbper.sub_zsmul_eq _
  -- over the middle of the line the component is the line
  have hline : ∀ t ∈ Θ, ∃ x, toIcoMod one_pos a t = u x ∧ back (toIcoMod one_pos a t) = x ∧
      b t = tangentMap (𝓡 3) I F ⟨P x, vertical⟩ := fun t ht => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Ioo (show (-4 : ℝ) ≤ 4 by norm_num)
      hu.continuous.continuousOn (hΘmod t ht)
    exact ⟨x, hx.symm, by rw [← hx, hback], by rw [← hbmod, ← hx, hbu]⟩
  have h3 : u (-4) < u (-3) := hmono (by norm_num)
  have h2 : 0 < u (-2) - u (-3) := sub_pos.2 (hmono (by norm_num))
  have h2' : 0 < u 3 - u 2 := sub_pos.2 (hmono (by norm_num))
  set f : ℝ → ℝ := fun t => smoothTransition ((t - u (-3)) / (u (-2) - u (-3))) *
    smoothTransition ((u 3 - t) / (u 3 - u 2)) with hf_def
  set β := periodize a one_pos f with hβ_def
  have hf : ContDiff ℝ ∞ f :=
    (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hf0 : ∀ t, f t ≠ 0 → t ∈ Ioo (u (-3)) (u 3) := fun t ht => by
    by_contra h
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    apply ht
    rcases h with h | h
    · simp [hf_def, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) h2.le)]
    · simp [hf_def, smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) h2'.le)]
  have hβ : ContDiff ℝ ∞ β := by
    refine contDiff_periodize one_pos hf ?_
    filter_upwards [Iio_mem_nhds h3, Ioi_mem_nhds (show u 3 - 1 < a by linarith [hlt (-4) 3])]
      with t ht ht'
    rw [show f t = 0 from not_not.1 fun h => not_lt.2 (hf0 t h).1.le ht,
      show f (t + 1) = 0 from not_not.1 fun h => by linarith [(hf0 _ h).2, mem_Ioi.1 ht']]
  have hsupp : tsupport β ⊆ Θ := by
    have hcl : IsClosed (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' ((↑) '' Icc (u (-3)) (u 3))) :=
      (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.preimage
          (AddCircle.continuous_mk' 1)
    refine (closure_minimal (fun t ht => ?_) hcl).trans (preimage_mono (image_mono
      (Icc_subset_Ioo h3 (hmono (by norm_num)))))
    refine ⟨_, Ioo_subset_Icc_self (hf0 _ ht), QuotientAddGroup.eq.2 ?_⟩
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨toIcoDiv one_pos a t, by rw [toIcoMod]; abel⟩
  obtain ⟨ψ, hψ, hψper, hψ0, hψ1, hψpos, η, hη, hψeq⟩ := exists_tube hE o hb hbper hbind hβ
    (periodic_periodize a one_pos f) (fun t => ⟨mul_nonneg (smoothTransition.nonneg _)
      (smoothTransition.nonneg _), mul_le_one₀ (smoothTransition.le_one _)
      (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩)
    (hΘ.prod isOpen_univ) (fun t ht => ⟨hsupp ht, mem_univ _⟩) hθ hθper
    (fun t ht => by
      obtain ⟨x, -, hxb, hbx⟩ := hline t ht.1
      rw [hbx]
      simp [hθ_def, hxb, besideLine, tangentMap])
    (fun t ht => by
      obtain ⟨x, -, hxb, hbx⟩ := hline t (hsupp ht)
      show differential 𝓘(ℝ, Fin 2 → ℝ) I
        (fun w => F (besideLine P d (back (toIcoMod one_pos a t)) w)) 0 ![1, 0] = _
      rw [hxb, differential_besideLine hF, hbx]
      simp [tangentMap, differential]
      rfl)
    (fun t ht => by
      obtain ⟨x, hxt, hxb, hbx⟩ := hline t (hsupp ht)
      have hvel : deriv u x • (curveVelocity I (fun u => (b u).proj) t : E) =
          differential (𝓡 3) I F (P x) (deriv P x) := by
        rw [← curveVelocity_image_line hF hP x]
        have hγ : ContMDiff 𝓘(ℝ) I ∞ (fun u => (b u).proj) :=
          (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp hb
        have hcomp : ((fun u => (b u).proj) ∘ fun y => u y + toIcoDiv one_pos a t) = F ∘ P := by
          funext y
          simpa [tangentMap, hbu] using congrArg TotalSpace.proj
            (hbper.int_mul (toIcoDiv one_pos a t) (u y))
        have htx : u x + toIcoDiv one_pos a t = t := by
          rw [← hxt, toIcoMod]
          simp
        have h := curveVelocity_comp (I := I) (γ := fun u => (b u).proj)
          (h := fun y => u y + toIcoDiv one_pos a t) (t := x)
          (hγ.mdifferentiableAt (by simp)) ((hu.differentiable (by simp) x).add_const _)
        rw [hcomp, deriv_add_const] at h
        change (curveVelocity I (F ∘ P) x : E) = deriv u x •
          (curveVelocity I (fun u => (b u).proj) (u x + toIcoDiv one_pos a t) : E) at h
        rw [htx] at h
        exact h.symm
      show IsPositiveFrame _ (triple hE _ _ (differential 𝓘(ℝ, Fin 2 → ℝ) I
        (fun w => F (besideLine P d (back (toIcoMod one_pos a t)) w)) 0 ![0, 1]))
      rw [hxb, differential_besideLine hF]
      have key : ∀ (r : ℝ) (A V W Q : E) (y : M), 0 < r → r • A = V →
          IsPositiveFrame (o.orient y) (triple hE V W Q) →
          IsPositiveFrame (o.orient y) (triple hE A W Q) := fun r A V W Q y hr hA h => by
        simpa [← hA, smul_smul, inv_mul_cancel₀ hr.ne'] using
          isPositiveFrame_triple_smul (inv_pos.2 hr) one_pos one_pos h
      refine key _ _ _ _ _ _ (hu' x) hvel ?_
      rw [hbx]
      simp only [tangentMap, differential, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul,
        one_smul, zero_add]
      exact hframe x)
  refine ⟨⟨i, b, u, ψ, η, hη, hu, hu', hlt, hbper, hbr, hbinj, hbu, hψ, hψper, hψ0, hψ1, hψpos,
    fun x hx w hw => ?_⟩⟩
  have hux : u x ∈ Ico a (a + 1) := ⟨hmono.monotone (by linarith [hx.1]), hlt _ _⟩
  have hβx : β (u x) = 1 := by
    rw [hβ_def, periodize_of_mem a one_pos f hux, hf_def]
    simp only
    rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ h2']
      linarith [hmono.monotone hx.2]
    · rw [le_div_iff₀ h2]
      linarith [hmono.monotone hx.1]
  rw [hψeq _ w hw hβx]
  simp only [hθ_def, (toIcoMod_eq_self one_pos).2 hux, hback]

end Canon.Skein.Plumbing

end
