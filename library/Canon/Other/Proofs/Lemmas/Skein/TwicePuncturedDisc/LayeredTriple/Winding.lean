import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Skein.WindingGrading
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.DiscLink
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.StandardLoops

/-!
# A connected embedded diagram is known by its windings

A vertically framed link of the thickened twice-punctured disc with connected image and embedded
projection projects to one simple closed curve. Seen from the two punctures the parities of its
windings tell which of the loops it is: the loop round the left puncture is the one that winds
oddly round the left puncture and evenly round the right one.

## Main results

* `Canon.Skein.TwicePuncturedDisc.LayeredTriple.mk_eq_loopLeft`
-/

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace Canon.Skein.TwicePuncturedDisc.LayeredTriple

lemma loopSign_const (c : Circle) : loopSign (fun _ => c) = 1 := by
  rw [loopSign_eq_negOnePow (k := 0) (hasLogShift_of_angle (θ := fun _ => Complex.arg c)
    continuous_const (fun _ => Circle.exp_arg c) fun t => by simp), Int.negOnePow_zero]

/-- The direction seen from a puncture is differentiable. -/
lemma mdifferentiable_punctureDirection {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc) :
    MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) fun q => (punctureDirection ha q : ℂ) := by
  intro q
  have e : (fun q => (punctureDirection ha q : ℂ)) =
      (fun v : ℝ × ℝ => axisOffset a v / (‖axisOffset a v‖ : ℂ)) ∘ Subtype.val := rfl
  rw [e]
  refine MDifferentiableAt.comp q ?_ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  refine DifferentiableAt.mdifferentiableAt ?_
  have h1 : DifferentiableAt ℝ (axisOffset a) q.1 :=
    Complex.equivRealProdCLM.symm.differentiableAt.comp q.1
      (f := fun v : ℝ × ℝ => (v.1 - a, v.2)) (by fun_prop)
  have hne := axisOffset_ne_zero ha q
  have h2 : DifferentiableAt ℝ (fun v => (‖axisOffset a v‖ : ℂ)) q.1 :=
    Complex.ofRealCLM.differentiableAt.comp q.1 (h1.norm ℝ hne)
  simp only [div_eq_mul_inv]
  exact h1.mul (h2.inv (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)))

/-- The curve of a disc winds evenly. -/
lemma loopSign_eq_one_of_boundsDisc {dir : twicePuncturedDisc → Circle} (hdir : Continuous dir)
    {γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc} (h : γ.BoundsDisc) :
    loopSign (fun t => dir (γ t)) = 1 := by
  obtain ⟨f, hf, hfr⟩ := h
  have hpre : ∀ t, ∃ z : closedBall (0 : ℂ) 1, f z = γ t := fun t => by
    obtain ⟨z, -, hz⟩ := hfr.symm.subset (show γ t ∈ γ.range from ⟨t, rfl⟩)
    exact ⟨z, hz⟩
  choose g hg using hpre
  have hgc : Continuous g := hf.continuous_iff.2 (by
    rw [show f ∘ g = γ.toFun from funext hg]
    exact γ.continuous)
  have hgp : Periodic g 1 := fun t => hf.injective (by rw [hg, hg]; exact γ.periodic t)
  let G : ℝ × ℝ → Circle := fun p => dir (f ⟨(projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) • (g p.2 : ℂ),
    by
      have h1 := (projIcc (0 : ℝ) 1 zero_le_one p.1).2
      have h2 := mem_closedBall_zero_iff.1 (g p.2).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h1.1]
      exact mul_le_one₀ h1.2 (norm_nonneg _) h2⟩)
  have hG : Continuous G := hdir.comp <| hf.continuous.comp <| Continuous.subtype_mk (by fun_prop) _
  have hh := loopSign_eq_of_homotopy hG (fun s t => by simp only [G, hgp t]) 1 0
  simp only [G, projIcc_of_le_left _ (le_refl (0 : ℝ)), projIcc_of_right_le _ (le_refl (1 : ℝ)),
    one_smul, zero_smul, Subtype.coe_eta, hg] at hh
  exact hh.trans (loopSign_const (dir (f ⟨0, by simp⟩)))

/-- The winding sign of a flat lift is that of the curve. -/
lemma windingSign_flatLift (dir : twicePuncturedDisc → Circle)
    (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    γ.flatLift.windingSign (fun x => dir x.1) = loopSign fun t => dir (γ t) :=
  Fin.prod_univ_one _

/-- A circle winds oddly round a point inside. -/
lemma loopSign_circleCurve_inside {a c r : ℝ} (hr : 0 < r) (hb : |c| + r < 4) (h₁ : |2 - c| ≠ r)
    (h₂ : |-2 - c| ≠ r) (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc) (hin : |c - a| < r) :
    loopSign (fun t => punctureDirection ha (circleCurve c r hr hb h₁ h₂ t)) = -1 := by
  set γ := circleCurve c r hr hb h₁ h₂
  have h := hasLogShift_axisOffset_of_abs_lt (p := a) hin
  have hg : Continuous fun t => ((‖axisOffset a (γ t).1‖ : ℝ) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp ((continuous_axisOffset a).comp γ.continuous).norm).inv₀
      fun t => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (axisOffset_ne_zero ha _))
  rw [loopSign_eq_negOnePow (k := 1), Int.negOnePow_one]
  have h' := h.mul_slitPlane hg (fun t => by rw [γ.periodic t]) fun t => by
    rw [← Complex.ofReal_inv, Complex.ofReal_mem_slitPlane]
    exact inv_pos.2 (norm_pos_iff.2 (axisOffset_ne_zero ha _))
  refine (congrArg (HasLogShift · 1) (funext fun t => ?_)).mp h'
  rw [inv_mul_eq_div]
  rfl

/-- A circle winds evenly round a point outside. -/
lemma loopSign_circleCurve_outside {a c r : ℝ} (hr : 0 < r) (hb : |c| + r < 4) (h₁ : |2 - c| ≠ r)
    (h₂ : |-2 - c| ≠ r) (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc) (hout : r < |c - a|) :
    loopSign (fun t => punctureDirection ha (circleCurve c r hr hb h₁ h₂ t)) = 1 := by
  set γ := circleCurve c r hr hb h₁ h₂
  have h := hasLogShift_axisOffset_of_lt_abs (p := a) hr.le hout
  have hg : Continuous fun t => ((‖axisOffset a (γ t).1‖ : ℝ) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp ((continuous_axisOffset a).comp γ.continuous).norm).inv₀
      fun t => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (axisOffset_ne_zero ha _))
  rw [loopSign_eq_negOnePow (k := 0), Int.negOnePow_zero]
  have h' := h.mul_slitPlane hg (fun t => by rw [γ.periodic t]) fun t => by
    rw [← Complex.ofReal_inv, Complex.ofReal_mem_slitPlane]
    exact inv_pos.2 (norm_pos_iff.2 (axisOffset_ne_zero ha _))
  refine (congrArg (HasLogShift · 0) (funext fun t => ?_)).mp h'
  rw [inv_mul_eq_div]
  rfl

/-- The parities of the windings of the three loops round the two punctures. -/
theorem loopSign_standardLoop :
    loopSign (fun t => punctureDirection notMem_puncture_left (loopLeft t)) = -1 ∧
    loopSign (fun t => punctureDirection notMem_puncture_right (loopLeft t)) = 1 ∧
    loopSign (fun t => punctureDirection notMem_puncture_left (loopRight t)) = 1 ∧
    loopSign (fun t => punctureDirection notMem_puncture_right (loopRight t)) = -1 ∧
    loopSign (fun t => punctureDirection notMem_puncture_left (loopOuter t)) = -1 ∧
    loopSign (fun t => punctureDirection notMem_puncture_right (loopOuter t)) = -1 :=
  ⟨loopSign_circleCurve_inside _ _ _ _ _ (by norm_num),
    loopSign_circleCurve_outside _ _ _ _ _ (by norm_num),
    loopSign_circleCurve_outside _ _ _ _ _ (by norm_num),
    loopSign_circleCurve_inside _ _ _ _ _ (by norm_num),
    loopSign_circleCurve_inside _ _ _ _ _ (by norm_num),
    loopSign_circleCurve_inside _ _ _ _ _ (by norm_num)⟩

/-- A link with connected image has one component. -/
lemma numComponents_eq_one {L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)}
    (h : IsPreconnected L.image) (hne : L.image.Nonempty) : L.numComponents = 1 := by
  rw [FramedLink.image_eq_iUnion] at hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, -⟩ := mem_iUnion.1 hx
  suffices ∀ j, j = i from by
    have hs : Subsingleton (Fin L.numComponents) := ⟨fun a b => (this a).trans (this b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.2 hs
    rw [Fintype.card_fin] at this
    have := i.isLt
    omega
  intro j
  by_contra hj
  have hmem : ∀ k, L.curve k 0 ∈ L.image := fun k => by
    rw [FramedLink.image_eq_iUnion]
    exact mem_iUnion.2 ⟨k, 0, rfl⟩
  have h1 : L.curve j 0 ∈ connectedComponentIn L.image (L.curve i 0) :=
    h.subset_connectedComponentIn (hmem i) Subset.rfl (hmem j)
  rw [L.connectedComponentIn_image] at h1
  exact Set.disjoint_left.1 (L.disjoint_range_curve hj) ⟨0, rfl⟩ h1

/-- **Recognition of the left loop.** A vertically framed link with connected image and embedded
projection that winds oddly round the left puncture and evenly round the right one is the loop
round the left puncture. -/
theorem mk_eq_loopLeft (R : Type*) [CommRing R] (A : Rˣ)
    {L : FramedLink discModel (twicePuncturedDisc × openUnitInterval)} (hL : L.IsVerticallyFramed)
    (hconn : IsPreconnected L.image) (hne : L.image.Nonempty)
    (hinj : ∀ x ∈ L.image, ∀ y ∈ L.image, x.1 = y.1 → x = y)
    (hleft : L.windingSign (fun x => punctureDirection notMem_puncture_left x.1) = -1)
    (hright : L.windingSign (fun x => punctureDirection notMem_puncture_right x.1) = 1) :
    SkeinAlgebra.mk orientation R A L = SkeinAlgebra.mk orientation R A loopLeft.flatLift := by
  obtain ⟨c, hc, hd⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed hL fun i j s t e => by
    have hmem : ∀ k u, L.curve k u ∈ L.image := fun k u => by
      rw [FramedLink.image_eq_iUnion]
      exact mem_iUnion.2 ⟨k, u, rfl⟩
    exact L.isFramedLinkBand.injective i j s t (hinj _ (hmem i s) _ (hmem j t) e)
  have hmk := SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed orientation R A hL c hc hd
  obtain ⟨n, band, hb⟩ := L
  obtain rfl : n = 1 := numComponents_eq_one hconn hne
  rw [hmk]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
  have hsign : ∀ dir : twicePuncturedDisc → Circle,
      FramedLink.windingSign (fun x => dir x.1) ⟨1, band, hb⟩ = loopSign fun t => dir (c 0 t) :=
    fun dir => by
      refine (Fin.prod_univ_one _).trans (congrArg loopSign (funext fun t => ?_))
      exact congrArg dir (hc 0 t).symm
  rw [hsign] at hleft hright
  have hnd : ¬(c 0).BoundsDisc := fun hb' => by
    rw [loopSign_eq_one_of_boundsDisc (continuous_punctureDirection notMem_puncture_left) hb']
      at hleft
    exact absurd hleft (by decide)
  obtain ⟨i, hi⟩ := exists_isIsotopic_standardLoop (c 0) hnd
  have hiso := hi.flatLift
  have hsame : ∀ {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc),
      loopSign (fun t => punctureDirection ha (c 0 t)) =
        loopSign fun t => punctureDirection ha (standardLoop i t) := fun ha => by
    rw [← windingSign_flatLift, ← windingSign_flatLift]
    exact FramedLink.windingSign_eq_of_isIsotopic
      ((continuous_punctureDirection ha).comp continuous_fst) hiso
  rw [hsame] at hleft hright
  obtain ⟨l1, l2, r1, r2, o1, o2⟩ := loopSign_standardLoop
  fin_cases i
  · exact SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hiso
  · exact absurd (r1.symm.trans hleft) (by decide)
  · exact absurd (o2.symm.trans hright) (by decide)

end Canon.Skein.TwicePuncturedDisc.LayeredTriple

end
