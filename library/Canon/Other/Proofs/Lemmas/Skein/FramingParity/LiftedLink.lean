import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.FramingParity.FrameSpace
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TwoArcLink
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The sign of the framings of a link in space

A framed link in space lifts to framed lines by its points, framing vectors and tangent lines. Round
each component of the lift the spinor covering has monodromy `±1`, so the trace of the link in the
diagonal representation is a nonzero real number, whose sign is invariant under isotopy.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff

namespace Canon.Skein.FrameParity

lemma contDiffAt_frameArray {p : E3 × E3} (h : LinearIndependent ℝ ![p.1, p.2]) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 => frameArray q.1 q.2) p := by
  have hv : p.1 ≠ 0 := by simpa using h.ne_zero 0
  have hn : ContDiffAt ℝ ∞ (fun q : E3 × E3 => ‖q.1‖) p :=
    ((contDiffAt_norm ℝ hv).comp p contDiffAt_fst)
  have hco : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun q : E3 × E3 => ((q.1 k : ℝ) : ℂ)) p ∧
      ContDiffAt ℝ ∞ (fun q : E3 × E3 => ((q.2 k : ℝ) : ℂ)) p := fun k =>
    ⟨(ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
        contDiff_fst)).contDiffAt,
      (ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp
        contDiff_snd)).contDiffAt⟩
  have hn' : ContDiffAt ℝ ∞ (fun q : E3 × E3 => ((‖q.1‖ : ℝ) : ℂ)) p :=
    ofRealCLM.contDiff.contDiffAt.comp p hn
  have h0 := (hco 0).1
  have h1 := (hco 1).1
  have h2 := (hco 2).1
  have h0' := (hco 0).2
  have h1' := (hco 1).2
  have h2' := (hco 2).2
  have hc : ∀ i k, ContDiffAt ℝ ∞ (fun q : E3 × E3 => projector q.1 i k) p := fun i k => by
    simp only [projector_eq]
    fin_cases i <;> fin_cases k <;> simp [crossMatrix] <;> fun_prop
  have hz : ∀ i, ContDiffAt ℝ ∞ (fun q : E3 × E3 => normalNull q.1 q.2 i) p := fun i => by
    simp only [normalNull, Fin.sum_univ_three]
    fun_prop
  have hs : ∀ i, ContDiffAt ℝ ∞ (fun q : E3 × E3 => normSq (normalNull q.1 q.2 i)) p := fun i => by
    simp only [Complex.normSq_eq_norm_sq]
    exact (hz i).norm_sq ℝ
  unfold frameArray
  refine ContDiffAt.smul (ContDiffAt.inv (𝕜' := ℝ)
    (f := fun q : E3 × E3 => vecSq (normalNull q.1 q.2)) ?_
    (vecSq_pos (normalNull_ne_zero h)).ne') ?_
  · exact ((hs 0).add (hs 1)).add (hs 2)
  · exact contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => (hz i).mul (hz j)

/-- The frame of two smoothly varying vectors varies smoothly. -/
lemma contDiffAt_frameArray_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → E3} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (h : LinearIndependent ℝ ![f x, g x]) : ContDiffAt ℝ ∞ (fun y => frameArray (f y) (g y)) x :=
  have key : ∀ G : E3 → E3 → Array3, ContDiffAt ℝ ∞ (fun q : E3 × E3 => G q.1 q.2) (f x, g x) →
      ContDiffAt ℝ ∞ (fun y => G (f y) (g y)) x := fun G hG =>
    ContDiffAt.comp (g := fun q : E3 × E3 => G q.1 q.2) x hG (hf.prodMk hg)
  key frameArray (contDiffAt_frameArray (p := (f x, g x)) h)

/-- The frame of two continuously varying vectors varies continuously. -/
lemma continuous_frameArray_comp {X : Type*} [TopologicalSpace X] {f g : X → E3}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ x, LinearIndependent ℝ ![f x, g x]) :
    Continuous fun y => frameArray (f y) (g y) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun y => (f y, g y))
      (contDiffAt_frameArray (p := (f x, g x)) (h x)).continuousAt (hf.prodMk hg).continuousAt

/-- A point of space with a framing vector and a tangent vector, as a framed line. -/
def framedLine (x : E3) {v T : E3} (h : LinearIndependent ℝ ![v, T]) : framedLines :=
  ⟨(x, v, frameArray v T), frame_mem_framedLines x h⟩

lemma retract_framedLine (x : E3) {v T : E3} (h : LinearIndependent ℝ ![v, T]) :
    (retract (framedLine x h) : Array3) = frameArray v T :=
  retract_frame h

lemma contMDiff_framedLines {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace F] [ChartedSpace X F] {f : F → framedLines}
    (h : ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Ambient) ∞ fun x => (f x : Ambient)) :
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, Ambient) ∞ f := fun x =>
  (ContMDiffAt.subtypeVal_comp_iff framedLines f x).1 (h x)

section Links

variable (L : FramedLink (𝓡 3) E3)

/-- The framing vector of a component of a link in space. -/
def framing (i : Fin L.numComponents) (t : ℝ) : E3 := (L.band i t).2

/-- The tangent vector of a component of a link in space. -/
def tangent (i : Fin L.numComponents) (t : ℝ) : E3 := deriv (L.curve i) t

lemma independent_framing (i : Fin L.numComponents) (t : ℝ) :
    LinearIndependent ℝ ![framing L i t, tangent L i t] := by
  have h := L.isFramedLinkBand.independent i t
  have e : (curveVelocity (𝓡 3) (fun u => (L.band i u).proj) t : E3) = tangent L i t :=
    curveVelocity_eq_deriv _ t
  rw [← e]
  exact LinearIndependent.pair_symm_iff.1 h

lemma contDiff_curve (i : Fin L.numComponents) : ContDiff ℝ ∞ (L.curve i) :=
  (L.contMDiff_curve i).contDiff

lemma contDiff_framing (i : Fin L.numComponents) : ContDiff ℝ ∞ (framing L i) :=
  ((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) E3 (𝓡 3)).comp
    (L.isFramedLinkBand.smooth i)).contDiff

lemma contDiff_tangent (i : Fin L.numComponents) : ContDiff ℝ ∞ (tangent L i) :=
  (contDiff_infty_iff_deriv.1 (contDiff_curve L i)).2

lemma periodic_framing (i : Fin L.numComponents) : Function.Periodic (framing L i) 1 := fun t =>
  congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (L.isFramedLinkBand.periodic i t)

lemma periodic_tangent (i : Fin L.numComponents) : Function.Periodic (tangent L i) 1 := fun t => by
  rw [tangent, tangent, ← deriv_comp_add_const]
  exact congrFun (congrArg deriv (funext (L.periodic_curve i))) t

/-- The band of framed lines over a component. -/
def sweep (i : Fin L.numComponents) (p : ℝ × ℝ) : framedLines :=
  framedLine (L.curve i p.1 + p.2 • framing L i p.1) (independent_framing L i p.1)

lemma contMDiff_sweep (i : Fin L.numComponents) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Ambient) ∞ (sweep L i) := by
  have hx := (contDiff_curve L i).comp (contDiff_fst (E := ℝ) (F := ℝ))
  have hv := (contDiff_framing L i).comp (contDiff_fst (E := ℝ) (F := ℝ))
  have hT := (contDiff_tangent L i).comp (contDiff_fst (E := ℝ) (F := ℝ))
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((L.curve i p.1 + p.2 • framing L i p.1, framing L i p.1,
      frameArray (framing L i p.1) (tangent L i p.1)) : Ambient) :=
    (hx.add (contDiff_snd.smul hv)).prodMk (hv.prodMk (contDiff_iff_contDiffAt.2 fun p =>
      contDiffAt_frameArray_comp hv.contDiffAt hT.contDiffAt (independent_framing L i p.1)))
  exact contMDiff_framedLines (f := sweep L i) h.contMDiff

/-- The lift of a component: the band of framed lines moved along the framing. -/
def liftBand (i : Fin L.numComponents) (t : ℝ) : TangentBundle 𝓘(ℝ, Ambient) framedLines :=
  tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Ambient) (sweep L i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩

lemma proj_liftBand (i : Fin L.numComponents) (t : ℝ) :
    (liftBand L i t).proj = framedLine (L.curve i t) (independent_framing L i t) := by
  refine Subtype.ext ?_
  simp [liftBand, tangentMap, sweep, framedLine]

lemma isFramedLinkBand_liftBand : IsFramedLinkBand (liftBand L) := by
  refine ⟨fun i => ?_, fun i t => ?_, fun i j s t h => ?_, fun i t => ?_⟩
  · refine ((contMDiff_sweep L i).contMDiff_tangentMap (by simp)).comp ?_
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, ℝ × ℝ))).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contMDiff
  · have e : sweep L i ∘ (fun p : ℝ × ℝ => (p.1 + 1, p.2)) = sweep L i := funext fun p =>
      Subtype.ext (by
        simp [sweep, framedLine, (L.periodic_curve i) p.1, (periodic_framing L i) p.1,
          (periodic_tangent L i) p.1])
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + 1, p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (t, 0) := by
      exact ((hasFDerivAt_fst.add_const (1 : ℝ)).prodMk hasFDerivAt_snd).congr_fderiv
        (by ext <;> simp)
    conv_rhs => rw [liftBand, ← e]
    rw [tangentMap_comp_at _ (((contMDiff_sweep L i) _).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt]
    simp [liftBand, tangentMap, mfderiv_eq_fderiv, hd.fderiv]
    rfl
  · rw [proj_liftBand, proj_liftBand] at h
    exact L.isFramedLinkBand.injective i j s t (congrArg (fun p : framedLines => p.1.1) h)
  · let π : framedLines → E3 := fun p => p.1.1
    have hπ : ContMDiff 𝓘(ℝ, Ambient) 𝓘(ℝ, E3) ∞ π :=
      (contDiff_fst (E := E3) (F := E3 × Array3)).contMDiff.comp contMDiff_subtype_val
    have hg := ((contMDiff_sweep L i) (t, 0)).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, Ambient) (fun u => (liftBand L i u).proj) t :=
      (((contMDiff_sweep L i).comp (contDiff_id.prodMk contDiff_const).contMDiff) t)
        |>.mdifferentiableAt (by simp)
    let D : Ambient →L[ℝ] E3 := mfderiv 𝓘(ℝ, Ambient) 𝓘(ℝ, E3) π (liftBand L i t).proj
    have e1 : D (curveVelocity 𝓘(ℝ, Ambient) (fun u => (liftBand L i u).proj) t) =
        tangent L i t := by
      have h := mfderiv_comp_apply t ((hπ _).mdifferentiableAt (by simp)) hc (1 : ℝ)
      rw [show π ∘ (fun u => (liftBand L i u).proj) = L.curve i from
        funext fun u => by simp [π, proj_liftBand, framedLine]] at h
      rw [mfderiv_eq_fderiv] at h
      exact h.symm.trans (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := L.curve i) (x := t))
    have e2 : D (liftBand L i t).2 = framing L i t := by
      have h := mfderiv_comp_apply ((t, 0) : ℝ × ℝ) ((hπ _).mdifferentiableAt (by simp)) hg
        ((0 : ℝ), (1 : ℝ))
      rw [mfderiv_eq_fderiv] at h
      refine h.symm.trans ?_
      let F : ℝ × ℝ → E3 := fun p => L.curve i p.1 + p.2 • framing L i p.1
      have hF : ContDiff ℝ ∞ F := ((contDiff_curve L i).comp contDiff_fst).add
        (contDiff_snd.smul ((contDiff_framing L i).comp contDiff_fst))
      have hline : HasDerivAt (fun u : ℝ => F (t, u)) (framing L i t) 0 := by
        simpa [F] using ((hasDerivAt_id (0 : ℝ)).smul_const (framing L i t)).const_add (L.curve i t)
      exact (((hF.differentiable (by simp) (t, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (HasDerivAt.prodMk (hasDerivAt_const 0 t) (hasDerivAt_id 0)))).unique hline
    refine LinearIndependent.of_comp D.toLinearMap ?_
    have e : D.toLinearMap ∘
      ![(curveVelocity 𝓘(ℝ, Ambient) (fun u => (liftBand L i u).proj) t : Ambient),
        (liftBand L i t).2] = ![tangent L i t, framing L i t] := by
      funext k
      fin_cases k
      exacts [e1, e2]
    exact e ▸ LinearIndependent.pair_symm_iff.1 (independent_framing L i t)

/-- The link of framed lines over a link in space. -/
def liftLink : FramedLink 𝓘(ℝ, Ambient) framedLines :=
  ⟨L.numComponents, liftBand L, isFramedLinkBand_liftBand L⟩

lemma curve_liftLink (i : Fin L.numComponents) (t : ℝ) :
    (liftLink L).curve i t = framedLine (L.curve i t) (independent_framing L i t) :=
  proj_liftBand L i t

/-- Round a component the monodromy of the spinor covering is `1` or `-1`. -/
lemma gain_component (i : Fin L.numComponents) :
    gain (curveMap (liftLink L) i) 0 1 = 1 ∨ gain (curveMap (liftLink L) i) 0 1 = -1 := by
  set c := curveMap (liftLink L) i
  have hq := isQuotientCoveringMap_frameMap
  obtain ⟨s₀, hs₀⟩ := hq.surjective (retract (c 0))
  obtain ⟨S, ⟨-, hS⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    (retractMap.comp c) 0 s₀ hs₀
  have hS' : ∀ x, frameMap (S x) = retract (c x) := congrFun hS
  have hc1 : c 0 = c 1 := by
    simpa [c, curveMap] using ((liftLink L).periodic_curve i 0).symm
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1
    ((hS' 1).trans ((congrArg retract hc1.symm).trans (hS' 0).symm)))
  let v : C(ℝ, E3) := ⟨framing L i, (contDiff_framing L i).continuous⟩
  let T : C(ℝ, E3) := ⟨tangent L i, (contDiff_tangent L i).continuous⟩
  have hF : ∀ y, (S y).frame = frameArray (v y) (T y) := fun y => by
    have h := congrArg Subtype.val (hS' y)
    rw [show c y = framedLine _ (independent_framing L i y) from curve_liftLink L i y,
      retract_framedLine] at h
    exact h
  have hsq := sq_eq_of_lift S v T (independent_framing L i) hF (y₀ := 0) (y₁ := 1) (σ := 1)
    (one_pow 2) (by simpa [v] using periodic_framing L i 0)
    (by simpa [T] using periodic_tangent L i 0) hg.symm
  rw [gain_eq_inv_of_lift c S hS' hc1 hg.symm]
  simp only [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
  rcases sq_eq_one_iff.1 (hsq.trans Complex.ofReal_one) with h | h <;> simp [h]

/-- The trace of the lifted link in the diagonal representation is a nonzero real number. -/
lemma exists_linkTrace_liftLink :
    ∃ r : ℝ, r ≠ 0 ∧ linkTrace frameRep (liftLink L) = (r : ℂ) := by
  have h : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ -loopTrace frameRep (curveMap (liftLink L) i) = (r : ℂ) :=
    fun i => by
      rcases gain_component L i with h | h
      · exact ⟨-2, by norm_num, by rw [loopTrace, slTrace_transport, h]; norm_num⟩
      · exact ⟨2, two_ne_zero, by rw [loopTrace, slTrace_transport, h]; norm_num⟩
  choose r hr hre using h
  exact ⟨∏ i, r i, Finset.prod_ne_zero_iff.2 fun i _ => hr i, by
    rw [linkTrace, Complex.ofReal_prod]; exact Finset.prod_congr rfl fun i _ => hre i⟩

/-- The sign of the trace of the lifted link. -/
def frameSign : ℤ := if 0 < (linkTrace frameRep (liftLink L)).re then 1 else -1

variable {L}

/-- Isotopic links have lifts of equal trace. -/
theorem linkTrace_liftLink_of_isotopyStep {L' : FramedLink (𝓡 3) E3}
    (h : FramedLink.IsotopyStep L L') :
    linkTrace frameRep (liftLink L) = linkTrace frameRep (liftLink L') := by
  obtain ⟨e, r, Φ, hΦ, hband, h0, h1⟩ := h
  refine Fintype.prod_equiv e _ _ fun i => neg_inj.2 ?_
  let x : ℝ × ℝ → E3 := fun p => (Φ i p).proj
  let v : ℝ × ℝ → E3 := fun p => (Φ i p).2
  let T : ℝ × ℝ → E3 := fun p => fderiv ℝ x p ((0 : ℝ), (1 : ℝ))
  have hx : ContDiff ℝ ∞ x :=
    ((Bundle.contMDiff_proj (TangentSpace (𝓡 3) : E3 → Type _)).comp (hΦ i)).contDiff
  have hv : Continuous v :=
    ((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ) E3 (𝓡 3) (n := ∞)).comp (hΦ i)).continuous
  have hT : Continuous T :=
    (hx.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdT : ∀ s t, deriv (fun u => x (s, u)) t = T (s, t) := fun s t =>
    (((hx.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)))).deriv
  have hind : ∀ p, LinearIndependent ℝ ![v p, T p] := fun p => by
    have h := (hband p.1).independent i p.2
    rw [← hdT, ← curveVelocity_eq_deriv]
    exact LinearIndependent.pair_symm_iff.1 h
  let F : C(ℝ × ℝ, framedLines) := ⟨fun p => framedLine (x p) (hind p),
    Continuous.subtype_mk
      (hx.continuous.prodMk (hv.prodMk (continuous_frameArray_comp hv hT hind))) _⟩
  have hper : ∀ s t, F (s, t + 1) = F (s, t) := fun s t => by
    have e : (fun u => Φ i (s, u + 1)) = fun u => Φ i (s, u) := funext ((hband s).periodic i)
    refine Subtype.ext ?_
    simp only [F, ContinuousMap.coe_mk, framedLine, x, v]
    rw [show Φ i (s, t + 1) = Φ i (s, t) from (hband s).periodic i t, ← hdT, ← hdT,
      ← deriv_comp_add_const]
    simp only [x, congrFun e]
  let u : C(ℝ, ℝ) := ⟨fun t => if r i then -t else t, by cases r i <;> simp <;> fun_prop⟩
  rw [loopTrace_eq_of_homotopy (ρ := frameRep) F hper (c := curveMap (liftLink L) i)
    (c' := (curveMap (liftLink L') (e i)).comp u) (fun t => ?_) (fun t => ?_)]
  · exact loopTrace_comp (isCircuit_curveMap (liftLink L') (e i)).periodic u
      (by cases hr : r i <;> simp [u, hr])
  · refine (curve_liftLink L i t).trans (Subtype.ext ?_)
    have ex : ∀ u, x (0, u) = L.curve i u := fun u => congrArg Bundle.TotalSpace.proj (h0 i u)
    have ev : v (0, t) = framing L i t :=
      congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (h0 i t)
    simp only [F, ContinuousMap.coe_mk, framedLine, ← hdT, ex, ev]
    rfl
  · refine (curve_liftLink L' (e i) (u t)).trans (Subtype.ext ?_)
    have ex : ∀ w, x (1, w) = L'.curve (e i) (u w) := fun w =>
      congrArg Bundle.TotalSpace.proj (h1 i w)
    have ev : v (1, t) = framing L' (e i) (u t) :=
      congrArg (fun p : TangentBundle (𝓡 3) E3 => (p.2 : E3)) (h1 i t)
    simp only [F, ContinuousMap.coe_mk, framedLine, ← hdT, ex, ev]
    cases hr : r i
    · simp only [u, hr, ContinuousMap.coe_mk, Bool.false_eq_true, if_false]
      rfl
    · simp only [u, hr, ContinuousMap.coe_mk, if_true]
      rw [deriv_comp_neg]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      have := frameArray_add_smul (framing L' (e i) (-t)) (tangent L' (e i) (-t))
        (c := -1) (by norm_num) 0
      simpa [tangent] using this.symm

end Links

end Canon.Skein.FrameParity

end
