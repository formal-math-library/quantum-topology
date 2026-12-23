import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Tangle.Higher.TangSimplex
import Canon.Lemmas.TangleGeneral.BoxFamily
import Canon.TangleGeneral.Generation.Proofs.CurveCoordinates
import Canon.TangleGeneral.Higher.Proofs.SheetPatch

/-!
# Framed families of curves on open domains

A smooth family of curves in the coordinates of a box, defined on an open set of parameters, is
injective with nonzero velocity and proper over the compact parts of the boxes: its parameter is
then continuous on its points.  When the curves miss the intervals of the directions before the
last and are transverse to those of the last they cut a family of tangles of dimension one out of
the boxes, framed by hyperplanes orthogonal to vectors turning the velocity to the last unit
vector.  So the arcs whose ends leave their boxes at finite parameters, with their contractions
and zooms, give families of tangles without choices of extensions.

## Main definitions

* `TangleGeneral.Generation.OpenCurve`: the framed families of curves on open domains.
* `TangleGeneral.Generation.OpenCurve.IsPlaced`, `OpenCurve.tangle`: their families of tangles.

## Main results

* `TangleGeneral.Generation.OpenCurve.continuousOn_coord`: the parameter is continuous.
* `TangleGeneral.Generation.OpenCurve.tangle_congr`: independence of the parametrisation.
* `TangleGeneral.Generation.OpenCurve.tangle_reindex`: selections of intervals.
-/

open Set Function Filter HigherBord HigherTangle Module
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- A framed family of curves in the boxes of intervals, on an open set of parameters: smooth,
injective in each member and proper over the compact parts of the boxes, with vectors turning the
velocities to the last unit vector. -/
structure OpenCurve (I : ∀ i, IntSimplex (kk i) l) where
  /-- The parameters, that of the curve first. -/
  dom : Set (ℝ × (Fin (l + 1) → ℝ))
  /-- The parameters form an open set. -/
  isOpen_dom : IsOpen dom
  /-- The curves. -/
  path : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ
  /-- The curves are smooth. -/
  smooth_path : ContDiffOn ℝ ∞ path dom
  /-- Each curve is injective. -/
  injective : ∀ (s : ExtSimplex l) ⦃v w : ℝ⦄, (v, s.1) ∈ dom → (w, s.1) ∈ dom →
    path (v, s.1) = path (w, s.1) → v = w
  /-- The parameters over a compact part of the boxes form a compact set. -/
  proper : ∀ Q ⊆ boxFamily I, IsCompact Q → IsCompact {p : ℝ × ExtSimplex l |
    (p.1, p.2.1) ∈ dom ∧ ((path (p.1, p.2.1), p.2) : _ × _) ∈ Q}
  /-- The turning vectors. -/
  line : ℝ × ExtSimplex l × unitInterval → Fin (k + 1) → ℝ
  /-- The turning vectors are continuous. -/
  continuousOn_line : ContinuousOn line {q | (q.1, q.2.1.1) ∈ dom}
  /-- They do not vanish. -/
  line_ne_zero : ∀ q, (q.1, q.2.1.1) ∈ dom → line q ≠ 0
  /-- They start at the velocity. -/
  line_zero : ∀ v (s : ExtSimplex l), (v, s.1) ∈ dom →
    line (v, s, 0) = fderiv ℝ path (v, s.1) (1, 0)
  /-- They end at the last unit vector. -/
  line_one : ∀ v (s : ExtSimplex l), (v, s.1) ∈ dom →
    line (v, s, 1) = Pi.single (Fin.last k) 1

namespace OpenCurve

variable {I : ∀ i, IntSimplex (kk i) l} (C : OpenCurve I)

/-- The velocity. -/
def velocity (q : ℝ × (Fin (l + 1) → ℝ)) : Fin (k + 1) → ℝ :=
  fderiv ℝ C.path q (1, 0)

/-- The velocity vanishes nowhere. -/
theorem velocity_ne_zero {v : ℝ} {s : ExtSimplex l} (hv : (v, s.1) ∈ C.dom) :
    C.velocity (v, s.1) ≠ 0 := fun e ↦
  C.line_ne_zero (v, s, 0) hv ((C.line_zero v s hv).trans e)

/-- The points of the curves in the boxes. -/
def carrier : Set (Total 0 (k + 1) l) :=
  {x | x.2 ∈ boxFamily I ∧ ∃ v, (v, x.2.2.1) ∈ C.dom ∧ x.2.1 = C.path (v, x.2.2.1)}

open scoped Classical in
/-- The parameter of a point. -/
def coord (q : (Fin (k + 1) → ℝ) × ExtSimplex l) : ℝ :=
  if h : ∃ v, (v, q.2.1) ∈ C.dom ∧ q.1 = C.path (v, q.2.1) then h.choose else 0

/-- The parameter of a point of a curve. -/
theorem coord_path {v : ℝ} {s : ExtSimplex l} (hv : (v, s.1) ∈ C.dom) :
    C.coord (C.path (v, s.1), s) = v := by
  have h : ∃ w, (w, s.1) ∈ C.dom ∧ C.path (v, s.1) = C.path (w, s.1) := ⟨v, hv, rfl⟩
  rw [coord, dif_pos h]
  exact C.injective s h.choose_spec.1 hv h.choose_spec.2.symm

/-- A point has its parameter. -/
theorem coord_spec {x : Total 0 (k + 1) l} (hx : x ∈ C.carrier) :
    (C.coord x.2, x.2.2.1) ∈ C.dom ∧ x.2.1 = C.path (C.coord x.2, x.2.2.1) := by
  obtain ⟨-, v, hv, e⟩ := hx
  have h : C.coord x.2 = v := by
    rw [show x.2 = (C.path (v, x.2.2.1), x.2.2) from Prod.ext e rfl, C.coord_path hv]
  rw [h]
  exact ⟨hv, e⟩

/-- **The parameter is continuous on the points.** -/
theorem continuousOn_coord : ContinuousOn C.coord
    {q | q ∈ boxFamily I ∧ ∃ v, (v, q.2.1) ∈ C.dom ∧ q.1 = C.path (v, q.2.1)} :=
  continuousOn_parameter C.smooth_path.continuousOn C.injective C.proper
    fun _ _ hv ↦ C.coord_path hv

/-- The derivative in the direction of the curve of the family read as one of sheets. -/
theorem fderiv_sheetPath {τ : Fin 1 → ℝ} {s : ExtSimplex l} (hτ : (τ 0, s.1) ∈ C.dom)
    (u : Fin 1 → ℝ) : fderiv ℝ (fun q : (Fin 1 → ℝ) × (Fin (l + 1) → ℝ) ↦ C.path (q.1 0, q.2))
      (τ, s.1) (u, 0) = u 0 • C.velocity (τ 0, s.1) := by
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).prodMap
    (ContinuousLinearMap.id ℝ (Fin (l + 1) → ℝ))
  have h : HasFDerivAt (fun q : (Fin 1 → ℝ) × (Fin (l + 1) → ℝ) ↦ C.path (q.1 0, q.2))
      ((fderiv ℝ C.path (τ 0, s.1)).comp L) (τ, s.1) :=
    ((C.smooth_path.contDiffAt (C.isOpen_dom.mem_nhds hτ)).differentiableAt
      (by simp)).hasFDerivAt.comp (τ, s.1) L.hasFDerivAt
  rw [h.fderiv, velocity, ← map_smul]
  exact congrArg (fderiv ℝ C.path (τ 0, s.1)) (by simp [L])

/-- The conditions on the intervals: the curves in the boxes miss those of the directions before
the last, and move in the last direction over those of the last. -/
structure IsPlaced : Prop where
  /-- No point lies over an interval of a direction before the last. -/
  avoid : ∀ (v : ℝ) (s : ExtSimplex l), (v, s.1) ∈ C.dom → (C.path (v, s.1), s) ∈ boxFamily I →
    ∀ i : Fin k, ∀ j, (I i.castSucc).a j s ≤ C.path (v, s.1) i.castSucc →
      (I i.castSucc).b j s < C.path (v, s.1) i.castSucc
  /-- Over an interval of the last direction the last velocity is not zero. -/
  transverse : ∀ (v : ℝ) (s : ExtSimplex l), (v, s.1) ∈ C.dom →
    (C.path (v, s.1), s) ∈ boxFamily I →
    ∀ j, (I (Fin.last k)).a j s ≤ C.path (v, s.1) (Fin.last k) →
      C.path (v, s.1) (Fin.last k) ≤ (I (Fin.last k)).b j s →
        C.velocity (v, s.1) (Fin.last k) ≠ 0

/-- The whole family is one patch of one-dimensional sheets over an open set cutting out the
boxes. -/
theorem exists_isSheetPatch : ∃ W,
    Higher.IsSheetPatch (n := 1) C.carrier W {q | (q.1 0, q.2) ∈ C.dom}
        (fun q ↦ C.path (q.1 0, q.2)) (fun q _ ↦ C.coord q) ∧
      ∀ x : Total 0 (k + 1) l, x.toAmbient ∈ W ↔ x.2 ∈ boxFamily I := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
  have hp : ContDiff ℝ ∞ fun q : (Fin 1 → ℝ) × (Fin (l + 1) → ℝ) ↦ (q.1 0, q.2) :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).prodMk contDiff_snd
  refine ⟨W, ⟨hW, C.isOpen_dom.preimage hp.continuous,
    C.smooth_path.comp hp.contDiffOn fun _ hq ↦ hq, fun τ s hτ _ u w e ↦ ?_, fun x hx ↦ ?_,
    fun τ s hτ _ ↦ funext fun i ↦ by rw [C.coord_path hτ, Subsingleton.elim i 0], ?_⟩, hWI⟩
  · simp only [C.fderiv_sheetPath hτ] at e
    funext i
    rw [Subsingleton.elim i 0]
    exact smul_left_injective ℝ (C.velocity_ne_zero hτ) e
  · exact ⟨fun h ↦ h.2.elim fun v hv ↦ ⟨fun _ ↦ v, hv⟩,
      fun h ↦ ⟨(hWI x).1 hx, h.elim fun τ hτ ↦ ⟨τ 0, hτ⟩⟩⟩
  · exact continuousOn_pi.2 fun _ ↦ C.continuousOn_coord.mono fun q hq ↦
      ⟨(hWI (0, q)).1 hq.1, hq.2.elim fun τ hτ ↦ ⟨τ 0, hτ⟩⟩

/-- The points over a compact part of the boxes form a compact set. -/
theorem isCompact_inter_preimage {Q : Set ((Fin (k + 1) → ℝ) × ExtSimplex l)}
    (hQ : Q ⊆ boxFamily I) (hQc : IsCompact Q) : IsCompact (C.carrier ∩ Prod.snd ⁻¹' Q) :=
  isCompact_image_inter_preimage C.smooth_path.continuousOn C.proper hQ hQc

/-- **The bordisms of a placed family of curves.** -/
def bordism (hI : C.IsPlaced) : PBordSimplex 0 1 (k + 1) kk l where
  I := I
  M := C.carrier
  subset_box _ hx := hx.1
  isBounded := (Set.toFinite (Prod.fst '' C.carrier)).isBounded
  isClosed _ hx hbox :=
    have := ExtSimplex.isLocallyCompactSpace l
    mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes I)
      (fun _ hQ hQc ↦ C.isCompact_inter_preimage hQ hQc) hx hbox
  proper Q hQ hQc := C.isCompact_inter_preimage hQ hQc
  submersion x hx := by
    obtain ⟨W, h, hWI⟩ := C.exists_isSheetPatch
    exact h.isSubmersiveOnAt hx ((hWI x).2 hx.1)
  cut_submersive i j x hx h₁ h₂ := by
    obtain ⟨W, h, hWI⟩ := C.exists_isSheetPatch
    obtain ⟨hv, hxe⟩ := C.coord_spec hx
    have hbox : (C.path (C.coord x.2, x.2.2.1), x.2.2) ∈ boxFamily I := by rw [← hxe]; exact hx.1
    rw [hxe] at h₁ h₂
    cases i using Fin.lastCases with
    | cast i => exact absurd h₂ (not_le.2 (hI.avoid _ x.2.2 hv hbox i j h₁))
    | last =>
      refine h.isSubmersiveOnAt_cut hx ((hWI x).2 hx.1) fun w ↦
        ⟨fun _ ↦ w ⟨Fin.last k, le_rfl⟩ / C.velocity (C.coord x.2, x.2.2.1) (Fin.last k),
          funext fun ⟨r, hr⟩ ↦ ?_⟩
      obtain rfl : r = Fin.last k := le_antisymm (Fin.le_last r) hr
      dsimp only
      rw [C.fderiv_sheetPath (τ := fun _ ↦ C.coord x.2) hv, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ (hI.transverse _ x.2.2 hv hbox j h₁ h₂)]

/-- Near a point of a member in Euclidean coordinates the member is a curve with the velocity as
tangent vector. -/
theorem fibre_isLocalEquation {s : ExtSimplex l} {x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))}
    (hx : x ∈ HigherTangle.fibre C.carrier s) :
    (∃ F, IsLocalEquation (HigherTangle.fibre C.carrier s) x
      (F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) → Fin (0 + k) → ℝ)) ∧
    tangentSpace (HigherTangle.fibre C.carrier s) x =
      ℝ ∙ boxVector (C.velocity (C.coord (fun i ↦ x (Sum.inr i), s), s.1)) := by
  obtain ⟨W, h, hWI⟩ := C.exists_isSheetPatch
  obtain ⟨hF, hT⟩ := h.fibre_isLocalEquation hx ((hWI (0, fun i ↦ x (Sum.inr i), s)).2 hx.1)
  refine ⟨hF, hT.trans ?_⟩
  have hv : (C.coord (fun i ↦ x (Sum.inr i), s), s.1) ∈ C.dom :=
    (C.coord_spec (x := (fun i ↦ x (Sum.inl i), fun i ↦ x (Sum.inr i), s)) hx).1
  ext w
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨fun ⟨δ, hδ⟩ ↦ ⟨δ 0, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, ?_⟩⟩
  · rw [← hδ, ← boxVectorL_apply, ← map_smul, ← C.fderiv_sheetPath (τ := fun _ ↦ _) hv δ]
    rfl
  · rw [← hc, ← boxVectorL_apply, ← map_smul, ← C.fderiv_sheetPath (τ := fun _ ↦ _) hv fun _ ↦ c]
    rfl

/-- The point of a member and its time give parameters in the domain. -/
theorem lineAt_mem {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l}
    (hq : q.1 ∈ HigherTangle.fibre C.carrier q.2) :
    (C.coord (fun i ↦ q.1 (Sum.inr i), q.2), q.2.1) ∈ C.dom :=
  (C.coord_spec (x := (fun i ↦ q.1 (Sum.inl i), fun i ↦ q.1 (Sum.inr i), q.2)) hq).1

/-- The turning vectors of the points are continuous. -/
theorem continuous_lineAt : Continuous fun p :
    {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l //
      q.1 ∈ HigherTangle.fibre C.carrier q.2} × unitInterval ↦
    boxVector (C.line (C.coord (fun i ↦ p.1.1.1 (Sum.inr i), p.1.1.2), p.1.1.2, p.2)) := by
  have h₁ : Continuous fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l //
      q.1 ∈ HigherTangle.fibre C.carrier q.2} × unitInterval ↦
      ((fun i ↦ p.1.1.1 (Sum.inr i), p.1.1.2) : (Fin (k + 1) → ℝ) × ExtSimplex l) := by
    fun_prop
  have h₂ : Continuous fun p : {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l //
      q.1 ∈ HigherTangle.fibre C.carrier q.2} × unitInterval ↦
      C.coord (fun i ↦ p.1.1.1 (Sum.inr i), p.1.1.2) :=
    C.continuousOn_coord.comp_continuous h₁ fun p ↦ ⟨p.1.2.1, p.1.2.2⟩
  exact (boxVectorL k).continuous.comp (C.continuousOn_line.comp_continuous
    (h₂.prodMk ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      continuous_snd)) fun p ↦ C.lineAt_mem p.1.2)

/-- The turning vectors of the points do not vanish. -/
theorem boxVector_line_ne_zero {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l}
    (hq : q.1 ∈ HigherTangle.fibre C.carrier q.2) (t : unitInterval) :
    boxVector (C.line (C.coord (fun i ↦ q.1 (Sum.inr i), q.2), q.2, t)) ≠ 0 := fun e ↦
  C.line_ne_zero (C.coord (fun i ↦ q.1 (Sum.inr i), q.2), q.2, t) (C.lineAt_mem hq)
    (funext fun i ↦ by simpa [boxVector] using congrArg (fun u ↦ u (Sum.inr i)) e)

/-- The framing of a member. -/
def framing (s : ExtSimplex l) : Framing (StableFraming.self _) (0 + k)
    (HigherTangle.fibre C.carrier s) (basePlane 0 k 1) :=
  Framing.ofEuclidean (fun v hv ↦ (C.fibre_isLocalEquation hv).1)
    (fun v t ↦ Curve.normalPlane (C.boxVector_line_ne_zero (q := (v.1, s)) v.2 t))
    (Curve.continuous_normalPlane (C.continuous_lineAt.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const (y := s))
        ).subtype_mk fun p ↦ p.1.2).prodMk continuous_snd)) fun p ↦
          C.boxVector_line_ne_zero (q := (p.1.1, s)) p.1.2 p.2)
    (fun v ↦ by
      rw [Curve.toSubmodule_normalPlane, C.line_zero _ s (C.lineAt_mem (q := (v.1, s)) v.2),
        (C.fibre_isLocalEquation v.2).2]
      rfl)
    fun v ↦ by
      rw [Curve.toSubmodule_normalPlane, C.line_one _ s (C.lineAt_mem (q := (v.1, s)) v.2)]
      ext w
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [basePlane, boxVector, PiLp.inner_apply, Pi.single_apply, Fin.natAdd, Fin.last]

/-- **The tangles of a placed family of curves.** -/
def tangle (hI : C.IsPlaced) : TangSimplex 0 k 1 kk l where
  toPBordSimplex := C.bordism hI
  framing := C.framing
  continuous_framing := Curve.continuous_normalPlane C.continuous_lineAt
    fun p ↦ C.boxVector_line_ne_zero p.1.2 p.2

/-- **Independence of the parametrisation**: two families with the same points and the same
lines of turning vectors at them give the same tangles. -/
theorem tangle_congr (hI : C.IsPlaced) (C' : OpenCurve I) (hI' : C'.IsPlaced)
    (hM : C.carrier = C'.carrier) (hline : ∀ x ∈ C.carrier, ∀ t,
      (ℝ ∙ C.line (C.coord x.2, x.2.2, t)) = ℝ ∙ C'.line (C'.coord x.2, x.2.2, t)) :
    C.tangle hI = C'.tangle hI' := by
  refine TangSimplex.ext_framing (PBordSimplex.ext rfl hM) fun s v hv hv' t ↦ ?_
  refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff
    (Curve.normalPlane (C.boxVector_line_ne_zero (q := (v, s)) hv t)).2.1
    (Curve.normalPlane (C'.boxVector_line_ne_zero (q := (v, s)) hv' t)).2.1).2 ?_)
  refine (Curve.toSubmodule_normalPlane _).trans ((congrArg Submodule.orthogonal ?_).trans
    (Curve.toSubmodule_normalPlane _).symm)
  have h := congrArg (Submodule.map (boxVectorL k).toLinearMap)
    (hline (fun i ↦ v (Sum.inl i), fun i ↦ v (Sum.inr i), s) hv t)
  rwa [Submodule.map_span, Submodule.map_span, image_singleton, image_singleton] at h

variable {kk' : Fin (k + 1) → ℕ} (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))

/-- The same curves in the boxes of selected intervals. -/
def reindex : OpenCurve fun i ↦ (I i).reindex (g i) :=
  { C with proper := fun Q hQ hQc ↦ C.proper Q (hQ.trans (boxFamily_reindex_subset I g)) hQc }

/-- Placed families stay placed over selected intervals. -/
theorem IsPlaced.reindex (hI : C.IsPlaced) : (C.reindex g).IsPlaced where
  avoid v s hv hbox i j h := hI.avoid v s hv (boxFamily_reindex_subset I g hbox) i (g _ j) h
  transverse v s hv hbox j h h' :=
    hI.transverse v s hv (boxFamily_reindex_subset I g hbox) (g _ j) h h'

/-- **Selecting intervals of the tangles of curves.** -/
theorem tangle_reindex (hI : C.IsPlaced) :
    (C.tangle hI).reindex g = (C.reindex g).tangle (hI.reindex C g) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨boxFamily_reindex_subset I g h.1, h.2⟩, h.1⟩⟩))
    fun _ _ _ _ _ ↦ rfl

end OpenCurve

end TangleGeneral.Generation
