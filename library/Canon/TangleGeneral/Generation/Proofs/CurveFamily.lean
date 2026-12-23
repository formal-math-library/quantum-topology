import Canon.TangleGeneral.Generation.Proofs.OpenCurve

/-!
# Framed families of parametrised curves

A smooth family of curves in the coordinates of a box, with a continuous inverse and nonzero
velocity, is a family of curves on the domain of all parameters, so it cuts a family of tangles
of dimension one out of the boxes as soon as it misses the intervals of the directions before the
last and is transverse to those of the last. A continuous family of nonzero vectors turning the
velocity to the last unit vector frames it by the hyperplanes orthogonal to them.

## Main definitions

* `TangleGeneral.Generation.Curve`: the framed families of curves.
* `TangleGeneral.Generation.Curve.IsPlaced`: the conditions on the intervals.
* `TangleGeneral.Generation.Curve.toOpenCurve`: the curves on the domain of all parameters.
* `TangleGeneral.Generation.Curve.tangle`: the families of tangles.

## Main results

* `TangleGeneral.Generation.Curve.tangle_reindex`, `tangle_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle Module
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ}

/-- A framed family of curves in `k + 1` box coordinates over the extended simplex: the curves
with their parameters as continuous functions of the points, and vectors turning the velocities
to the last unit vector. -/
structure Curve (k l : ℕ) where
  /-- The curves, with the parameter of the curve first. -/
  path : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ
  /-- The parameter of a point. -/
  coord : (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ
  /-- The velocity. -/
  velocity : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ
  /-- The turning vectors. -/
  line : ℝ × ExtSimplex l × unitInterval → Fin (k + 1) → ℝ
  /-- The curves are smooth. -/
  smooth_path : ContDiff ℝ ∞ path
  /-- The parameter is continuous. -/
  continuous_coord : Continuous coord
  /-- It is a left inverse of the curves. -/
  coord_path : ∀ τ (s : ExtSimplex l), coord (path (τ, s.1), s.1) = τ
  /-- The velocity is the derivative. -/
  fderiv_path : ∀ τ (s : ExtSimplex l), fderiv ℝ path (τ, s.1) (1, 0) = velocity (τ, s.1)
  /-- The turning vectors are continuous. -/
  continuous_line : Continuous line
  /-- They do not vanish. -/
  line_ne_zero : ∀ q, line q ≠ 0
  /-- They start at the velocity. -/
  line_zero : ∀ τ (s : ExtSimplex l), line (τ, s, 0) = velocity (τ, s.1)
  /-- They end at the last unit vector. -/
  line_one : ∀ τ (s : ExtSimplex l), line (τ, s, 1) = Pi.single (Fin.last k) 1

namespace Curve

variable (C : Curve k l) {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l}

/-- The points of the curves in the boxes. -/
def carrier (I : ∀ i, IntSimplex (kk i) l) : Set (Total 0 (k + 1) l) :=
  {x | x.2 ∈ boxFamily I ∧ x.2.1 = C.path (C.coord (x.2.1, x.2.2.1), x.2.2.1)}

/-- A point is on a curve when it is a value of it. -/
theorem mem_carrier_iff {x : Total 0 (k + 1) l} :
    x ∈ C.carrier I ↔ x.2 ∈ boxFamily I ∧ ∃ τ, x.2.1 = C.path (τ, x.2.2.1) := by
  refine ⟨fun h ↦ ⟨h.1, _, h.2⟩, fun ⟨h, τ, hτ⟩ ↦ ⟨h, ?_⟩⟩
  rw [hτ, C.coord_path]

/-- The conditions on the intervals: the curves in the boxes miss those of the directions before
the last, and move in the last direction over those of the last. -/
structure IsPlaced (I : ∀ i, IntSimplex (kk i) l) : Prop where
  /-- No point lies over an interval of a direction before the last. -/
  avoid : ∀ (τ : ℝ) (s : ExtSimplex l), (C.path (τ, s.1), s) ∈ boxFamily I →
    ∀ i : Fin k, ∀ j, (I i.castSucc).a j s ≤ C.path (τ, s.1) i.castSucc →
      (I i.castSucc).b j s < C.path (τ, s.1) i.castSucc
  /-- Over an interval of the last direction the last velocity is not zero. -/
  transverse : ∀ (τ : ℝ) (s : ExtSimplex l), (C.path (τ, s.1), s) ∈ boxFamily I →
    ∀ j, (I (Fin.last k)).a j s ≤ C.path (τ, s.1) (Fin.last k) →
      C.path (τ, s.1) (Fin.last k) ≤ (I (Fin.last k)).b j s →
        C.velocity (τ, s.1) (Fin.last k) ≠ 0

/-- **The curves on the domain of all parameters.** -/
def toOpenCurve (I : ∀ i, IntSimplex (kk i) l) : OpenCurve I where
  dom := univ
  isOpen_dom := isOpen_univ
  path := C.path
  smooth_path := C.smooth_path.contDiffOn
  injective s v w _ _ e := by rw [← C.coord_path v s, e, C.coord_path]
  proper Q _ hQc := by
    have hc : Continuous fun q : (Fin (k + 1) → ℝ) × ExtSimplex l ↦ (C.coord (q.1, q.2.1), q.2) :=
      (C.continuous_coord.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd
    have hp : Continuous fun p : ℝ × ExtSimplex l ↦
        ((C.path (p.1, p.2.1), p.2) : (Fin (k + 1) → ℝ) × ExtSimplex l) :=
      (C.smooth_path.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd
    have e : {p : ℝ × ExtSimplex l |
        (p.1, p.2.1) ∈ univ ∧ ((C.path (p.1, p.2.1), p.2) : _ × _) ∈ Q} =
          (fun p : ℝ × ExtSimplex l ↦ ((C.path (p.1, p.2.1), p.2) : _ × _)) ⁻¹' Q :=
      Set.ext fun p ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨trivial, h⟩⟩
    rw [e]
    exact (hQc.image hc).of_isClosed_subset (hQc.isClosed.preimage hp) fun p hp ↦
      ⟨_, hp, Prod.ext (C.coord_path p.1 p.2) rfl⟩
  line := C.line
  continuousOn_line := C.continuous_line.continuousOn
  line_ne_zero q _ := C.line_ne_zero q
  line_zero v s _ := (C.line_zero v s).trans (C.fderiv_path v s).symm
  line_one v s _ := C.line_one v s

/-- The points are the same. -/
theorem carrier_toOpenCurve : (C.toOpenCurve I).carrier = C.carrier I :=
  Set.ext fun _ ↦ ⟨fun ⟨h, τ, _, hτ⟩ ↦ C.mem_carrier_iff.2 ⟨h, τ, hτ⟩,
    fun h ↦ ⟨h.1, _, trivial, h.2⟩⟩

/-- Placed curves are placed on the domain of all parameters. -/
theorem isPlaced_toOpenCurve (hI : C.IsPlaced I) : (C.toOpenCurve I).IsPlaced where
  avoid τ s _ hbox i j h := hI.avoid τ s hbox i j h
  transverse τ s _ hbox j h h' := by
    change fderiv ℝ C.path (τ, s.1) (1, 0) (Fin.last k) ≠ 0
    rw [C.fderiv_path]
    exact hI.transverse τ s hbox j h h'

/-- **The bordisms of a placed family of curves.** -/
def bordism (hI : C.IsPlaced I) : PBordSimplex 0 1 (k + 1) kk l where
  I := I
  M := C.carrier I
  subset_box _ hx := hx.1
  isBounded := (Set.toFinite (Prod.fst '' C.carrier I)).isBounded
  isClosed := by
    rw [← C.carrier_toOpenCurve]
    exact ((C.toOpenCurve I).bordism (C.isPlaced_toOpenCurve hI)).isClosed
  proper := by
    rw [← C.carrier_toOpenCurve]
    exact ((C.toOpenCurve I).bordism (C.isPlaced_toOpenCurve hI)).proper
  submersion := by
    rw [← C.carrier_toOpenCurve]
    exact ((C.toOpenCurve I).bordism (C.isPlaced_toOpenCurve hI)).submersion
  cut_submersive := by
    rw [← C.carrier_toOpenCurve]
    exact ((C.toOpenCurve I).bordism (C.isPlaced_toOpenCurve hI)).cut_submersive

/-- Near a point of a member in Euclidean coordinates the member is a curve with the velocity as
tangent vector. -/
theorem fibre_isLocalEquation {s : ExtSimplex l} {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))}
    (hv : v ∈ HigherTangle.fibre (C.carrier I) s) :
    (∃ F, IsLocalEquation (HigherTangle.fibre (C.carrier I) s) v
      (F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) → Fin (0 + k) → ℝ)) ∧
    tangentSpace (HigherTangle.fibre (C.carrier I) s) v =
      ℝ ∙ boxVector (C.velocity (C.coord (fun i ↦ v (Sum.inr i), s.1), s.1)) := by
  rw [← C.carrier_toOpenCurve] at hv ⊢
  obtain ⟨hF, hT⟩ := (C.toOpenCurve I).fibre_isLocalEquation hv
  refine ⟨hF, hT.trans ?_⟩
  obtain ⟨-, τ, -, hτ⟩ := hv
  replace hτ : (fun i ↦ v (Sum.inr i)) = C.path (τ, s.1) := hτ
  rw [hτ, C.coord_path τ s, show (C.toOpenCurve I).coord (C.path (τ, s.1), s) = τ from
    (C.toOpenCurve I).coord_path (v := τ) trivial]
  exact congrArg (fun w ↦ ℝ ∙ boxVector w) (C.fderiv_path τ s)

/-- The turning vector at a point of a member does not vanish. -/
theorem boxVector_line_ne_zero (q : ℝ × ExtSimplex l × unitInterval) :
    boxVector (C.line q) ≠ 0 := fun e ↦ C.line_ne_zero q
  (funext fun i ↦ by simpa [boxVector] using congrArg (fun u ↦ u (Sum.inr i)) e)

/-- The turning vectors are continuous in the points of the members, the parameters and the
times. -/
theorem continuous_lineAt :
    Continuous fun p : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l) × unitInterval ↦
      boxVector (C.line (C.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1), p.1.2, p.2)) := by
  have h₁ : Continuous fun p : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l) ×
      unitInterval ↦ ((fun i ↦ p.1.1 (Sum.inr i), p.1.2.1) :
        (Fin (k + 1) → ℝ) × (Fin (l + 1) → ℝ)) := by
    fun_prop
  have h₂ : Continuous fun p : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l) ×
      unitInterval ↦ (C.coord (fun i ↦ p.1.1 (Sum.inr i), p.1.2.1), p.1.2, p.2) :=
    (C.continuous_coord.comp h₁).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact (boxVectorL k).continuous.comp (C.continuous_line.comp h₂)

/-- The framing of a member. -/
def framing (I : ∀ i, IntSimplex (kk i) l) (s : ExtSimplex l) :
    Framing (StableFraming.self _) (0 + k) (HigherTangle.fibre (C.carrier I) s) (basePlane 0 k 1) :=
  Framing.ofEuclidean (fun v hv ↦ (C.fibre_isLocalEquation hv).1)
    (fun v t ↦ normalPlane
      (C.boxVector_line_ne_zero (C.coord (fun i ↦ v.1 (Sum.inr i), s.1), s, t)))
    (continuous_normalPlane (C.continuous_lineAt.comp
      (((continuous_subtype_val.comp continuous_fst).prodMk (continuous_const (y := s))).prodMk
        continuous_snd)) fun _ ↦ C.boxVector_line_ne_zero _)
    (fun v ↦ by
      rw [toSubmodule_normalPlane, C.line_zero, (C.fibre_isLocalEquation v.2).2])
    fun v ↦ by
      rw [toSubmodule_normalPlane, C.line_one]
      ext w
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [basePlane, boxVector, PiLp.inner_apply, Pi.single_apply, Fin.natAdd, Fin.last]

/-- **The tangles of a placed family of curves.** -/
def tangle (hI : C.IsPlaced I) : TangSimplex 0 k 1 kk l where
  toPBordSimplex := C.bordism hI
  framing := C.framing I
  continuous_framing := continuous_normalPlane (C.continuous_lineAt.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      fun _ ↦ C.boxVector_line_ne_zero _

/-- A curve gives one tangle over equal intervals. -/
theorem tangle_congr_intervals {I' : ∀ i, IntSimplex (kk i) l} (h : I = I') (hI : C.IsPlaced I)
    (hI' : C.IsPlaced I') : C.tangle hI = C.tangle hI' := by
  subst h
  rfl

/-- Placed families stay placed over selected intervals. -/
theorem IsPlaced.reindex (hI : C.IsPlaced I) {kk' : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) : C.IsPlaced fun i ↦ (I i).reindex (g i) where
  avoid τ s hbox i j h := hI.avoid τ s (boxFamily_reindex_subset I g hbox) i (g _ j) h
  transverse τ s hbox j h h' :=
    hI.transverse τ s (boxFamily_reindex_subset I g hbox) (g _ j) h h'

/-- Selecting intervals of the tangles of curves. -/
theorem tangle_reindex (hI : C.IsPlaced I) {kk' : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) :
    (C.tangle hI).reindex g = C.tangle (hI.reindex C g) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun _ ↦
    ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨boxFamily_reindex_subset I g h.1, h.2⟩, h.1⟩⟩))
    fun _ _ _ _ _ ↦ rfl

/-- The curves over a map of vertices. -/
def spatial {m : ℕ} (C : Curve k l) (f : Fin (m + 1) → Fin (l + 1)) : Curve k m where
  path q := C.path (q.1, ExtSimplex.pushforward f q.2)
  coord p := C.coord (p.1, ExtSimplex.pushforward f p.2)
  velocity q := C.velocity (q.1, ExtSimplex.pushforward f q.2)
  line q := C.line (q.1, ExtSimplex.map f q.2.1, q.2.2)
  smooth_path := C.smooth_path.comp
    (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd))
  continuous_coord := C.continuous_coord.comp
    (continuous_fst.prodMk ((ExtSimplex.pushforward f).continuous.comp continuous_snd))
  coord_path τ s := C.coord_path τ (ExtSimplex.map f s)
  fderiv_path τ s := by
    have h : HasFDerivAt (fun q : ℝ × (Fin (m + 1) → ℝ) ↦
        C.path (q.1, ExtSimplex.pushforward f q.2))
        ((fderiv ℝ C.path (τ, ExtSimplex.pushforward f s.1)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prodMap (ExtSimplex.pushforward f))) (τ, s.1) :=
      (C.smooth_path.differentiable (by simp) _).hasFDerivAt.comp (τ, s.1)
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (ExtSimplex.pushforward f)).hasFDerivAt
    rw [h.fderiv]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap',
      Prod.map_apply, map_zero]
    exact C.fderiv_path τ (ExtSimplex.map f s)
  continuous_line := C.continuous_line.comp (continuous_fst.prodMk
    (((ExtSimplex.continuous_map f).comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))
  line_ne_zero _ := C.line_ne_zero _
  line_zero τ s := C.line_zero τ (ExtSimplex.map f s)
  line_one τ s := C.line_one τ (ExtSimplex.map f s)

/-- Placed families stay placed over a map of vertices. -/
theorem IsPlaced.spatial (hI : C.IsPlaced I) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (C.spatial f).IsPlaced fun i ↦ (I i).spatial f where
  avoid τ s hbox i j h := hI.avoid τ (ExtSimplex.map f s) hbox i j h
  transverse τ s hbox j h h' := hI.transverse τ (ExtSimplex.map f s) hbox j h h'

/-- The tangles of curves over a map of vertices. -/
theorem tangle_spatial (hI : C.IsPlaced I) {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    (C.tangle hI).spatial f = (C.spatial f).tangle (hI.spatial C f) :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl rfl) fun _ _ _ _ _ ↦ rfl

/-- Families with the same curves over the simplex and the same turning vectors have the same
tangles: the parameter does not matter. -/
theorem tangle_congr {C' : Curve k l}
    (hp : ∀ τ (s : ExtSimplex l), C.path (τ, s.1) = C'.path (τ, s.1)) (hl : C.line = C'.line)
    (hI : C.IsPlaced I) (hI' : C'.IsPlaced I) : C.tangle hI = C'.tangle hI' :=
  TangSimplex.ext_framing (PBordSimplex.ext rfl (Set.ext fun x ↦ by
    change x ∈ C.carrier I ↔ x ∈ C'.carrier I
    simp_rw [mem_carrier_iff, hp])) fun s v hv _ t ↦ by
    have e : C'.coord (fun i ↦ v (Sum.inr i), s.1) = C.coord (fun i ↦ v (Sum.inr i), s.1) := by
      obtain ⟨-, τ, hτ⟩ := (C.mem_carrier_iff).1 hv
      replace hτ : (fun i ↦ v (Sum.inr i)) = C.path (τ, s.1) := hτ
      rw [hτ, C.coord_path, hp, C'.coord_path]
    refine normalPlane_congr (hv := C.boxVector_line_ne_zero _)
      (hw := C'.boxVector_line_ne_zero _) (congrArg boxVector ?_)
    show C.line (C.coord _, s, t) = C'.line (C'.coord _, s, t)
    rw [hl, e]

end Curve

end TangleGeneral.Generation
