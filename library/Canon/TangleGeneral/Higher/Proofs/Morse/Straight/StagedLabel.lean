import Canon.Lemmas.TangleGeneral.PlaneShear
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Higher.Proofs.Box.GraphLabelled
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Staged

/-!
# The labels of a straightened saddle

A family of marked tangles to which the graph of a saddle lifts labels every stage of the saddle:
a point is read at the contracted coordinates, its value follows given maps and its path of planes
is pushed by the shear onto the tangent plane of the stage, fading along the path.  So each stage
is a family of marked tangles, naturally in the simplex.

## Main definitions

* `TangleGeneral.Higher.SaddleGraph.stageShear`: the shears onto the stages.
* `TangleGeneral.Higher.SaddleGraph.stagedLabel`: the labels of a stage.
* `TangleGeneral.Higher.SaddleGraph.straightenSaddle`: the stages as families of marked tangles.

## Main results

* `TangleGeneral.Higher.SaddleGraph.IsLift.tangentSpace_point`: the tangent spaces of the family.
* `TangleGeneral.Higher.SaddleGraph.straightenSaddle_spatial`: naturality.
* `TangleGeneral.Higher.SaddleGraph.straightenSaddle_upTo_zero`: the stages start at the family.
* `TangleGeneral.Higher.SaddleGraph.path_stagedLabel`: the paths of the labels.
-/

open Set Filter Function HigherBord HigherTangle Module
open TangleGeneral.Continuous (Plane markProj changeValue pushLabel continuous_pushLabel)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

namespace SaddleGraph

variable {k n j l m : ℕ} (Γ : SaddleGraph k n j l)

/-- The differentials of the displacements along the planes are smooth. -/
theorem contDiff_restSlope : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
    Γ.restSlope q.1 (toSimplex q.2) :=
  ContDiff.fderiv (f := fun (q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)) v ↦
    Γ.rest v (toSimplex q.2)) (n := ∞)
    (Γ.contDiff_rest.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst le_rfl

/-- The Euclidean vector of box coordinates is in a fibre when the point is in the set. -/
theorem euclidVectorL_mem_fibre {N : ℕ} {M : Set (Total 0 N l)} {w : Fin N → ℝ}
    {s : ExtSimplex l} (h : ((0 : Fin 0 → ℝ), w, s) ∈ M) : euclidVectorL N w ∈ fibre M s := by
  rwa [Subsingleton.elim (0 : Fin 0 → ℝ) fun i ↦ euclidVectorL N w (Sum.inl i)] at h

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K₀ K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K₀ l}
  {ρ : ExtSimplex l → ℝ} {near : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}

variable {Γ} in
/-- **Over the balls the tangent spaces of the family are those of the graph.** -/
theorem IsLift.tangentSpace_point (h : Γ.IsLift σ.toPBordSimplex ρ near) {s : ExtSimplex l}
    {v : Fin (n + 1) → ℝ} (hv : ‖v‖ < ρ s) :
    tangentSpace (fibre σ.M s) (euclidVectorL _ (Γ.point v s)) =
      ((euclidVectorL (k + (n + 1))).comp (Γ.frame s + Γ.restSlope v s)).range := by
  have hx := euclidVectorL_mem_fibre (h.point_mem s v hv)
  obtain ⟨F, hF⟩ := σ.isSubmanifold s _ hx
  have hF' := isLocalEquationAt_self_iff.1 hF
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rintro _ ⟨w, rfl⟩
    have hline : HasDerivAt (fun t : ℝ ↦ v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hP : HasDerivAt (fun t : ℝ ↦ Γ.point (v + t • w) s)
        (Γ.frame s w + Γ.restSlope v s w) 0 :=
      (((Γ.frame s).hasFDerivAt.comp_hasDerivAt 0 hline).const_add (Γ.centre s)).add
        ((Γ.hasFDerivAt_rest v s).comp_hasDerivAt_of_eq 0 hline (by simp))
    refine mem_tangentSpace_of_hasDerivAt
      (γ := fun t ↦ euclidVectorL (k + (n + 1)) (Γ.point (v + t • w) s))
      ((euclidVectorL (k + (n + 1))).hasFDerivAt.comp_hasDerivAt 0 hP) (by simp) ?_
    filter_upwards [hline.continuousAt.norm.eventually
      (Iio_mem_nhds (show ‖v + (0 : ℝ) • w‖ < ρ s by simpa using hv))] with t ht
    exact euclidVectorL_mem_fibre (h.point_mem s _ ht)
  · rw [LinearMap.finrank_range_of_inj, finrank_fin_fun, tangentSpace_eq_ker hF' hx]
    · have h₁ := LinearMap.finrank_range_add_finrank_ker
        (fderiv ℝ F (euclidVectorL _ (Γ.point v s))).toLinearMap
      rw [LinearMap.range_eq_top.2 fun w ↦ hF'.2.1 w, finrank_top, finrank_euclideanSpace,
        finrank_fin_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h₁
      omega
    · refine (euclidVectorL_injective _).comp (LeftInverse.injective
        (g := leftInverse (Γ.frame s)) fun w ↦ ?_)
      simp [leftInverse_apply (Γ.injective_frame s), Γ.leftInverse_restSlope]

variable (P : Γ.StraightPath) (ξ : Progress l)

/-- The shear from the tangent plane at the contracted coordinates onto that of the stage, less
the identity. -/
def stageShear (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) :=
  (euclidVectorL (k + (n + 1))).comp
    (((Γ.staged P ξ).restSlope v s - Γ.restSlope ((1 - ξ.step 1 s) • v) s).comp
      ((leftInverse (Γ.frame s)).comp (boxCoords (k + (n + 1)))))

/-- The shear on a Euclidean vector of given coordinates. -/
theorem stageShear_euclidVectorL (v : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    (w : Fin (k + (n + 1)) → ℝ) :
    Γ.stageShear P ξ v s (euclidVectorL _ w) = euclidVectorL _
      (((Γ.staged P ξ).restSlope v s - Γ.restSlope ((1 - ξ.step 1 s) • v) s)
        (leftInverse (Γ.frame s) w)) := by
  rw [stageShear]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show boxCoords (k + (n + 1)) (euclidVectorL _ w) = w from funext fun _ ↦ rfl]

/-- **The shears square to zero.** -/
theorem stageShear_mul_self (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.stageShear P ξ v s * Γ.stageShear P ξ v s = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h : ∀ w, leftInverse (Γ.frame s) ((Γ.staged P ξ).restSlope v s w) = 0 := fun w ↦
    (Γ.staged P ξ).leftInverse_restSlope v w s
  change Γ.stageShear P ξ v s (euclidVectorL _
    (((Γ.staged P ξ).restSlope v s - Γ.restSlope ((1 - ξ.step 1 s) • v) s)
      (leftInverse (Γ.frame s) (boxCoords _ x)))) = 0
  simp [stageShear_euclidVectorL, h, Γ.leftInverse_restSlope]

/-- At the start they vanish. -/
theorem stageShear_upTo_zero (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.stageShear P (Progress.upTo l 0) v s = 0 := by
  rw [stageShear, Γ.staged_upTo_zero P,
    show (1 - (Progress.upTo l 0).step 1 s) • v = v by simp [Progress.upTo], sub_self]
  simp

/-- The shears fading along the paths. -/
def stagePush (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    C(unitInterval, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) :=
  ⟨fun t ↦ 1 + (1 - (t : ℝ)) • Γ.stageShear P ξ v s, by fun_prop⟩

/-- They are injective. -/
theorem stagePush_injective (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) (t : unitInterval)
    (x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))
    (hx : Γ.stagePush P ξ v s t x = 0) : x = 0 :=
  injective_shear (Γ.stageShear_mul_self P ξ v s) _ (hx.trans (map_zero _).symm)

/-- They end at the identity. -/
theorem stagePush_one (v : Fin (n + 1) → ℝ) (s : ExtSimplex l) :
    Γ.stagePush P ξ v s 1 = 1 := by
  simp [stagePush]

/-- The differentials of a saddle over a map of vertices. -/
theorem restSlope_spatial (f : Fin (m + 1) → Fin (l + 1)) (v : Fin (n + 1) → ℝ)
    (s : ExtSimplex m) :
    (Γ.spatial f).restSlope v s = Γ.restSlope v (ExtSimplex.map f s) :=
  rfl

/-- The shears commute with maps of vertices. -/
theorem stagePush_spatial (f : Fin (m + 1) → Fin (l + 1)) (v : Fin (n + 1) → ℝ)
    (s : ExtSimplex m) :
    (Γ.spatial f).stagePush (P.spatial f) (ξ.spatial f) v s =
      Γ.stagePush P ξ v (ExtSimplex.map f s) := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [stagePush, ContinuousMap.coe_mk, stageShear]
  rw [restSlope_spatial, ← staged_spatial, restSlope_spatial]
  rfl

/-- Labels pushed by equal paths are equal. -/
theorem pushLabel_congr {Y : Type} [TopologicalSpace Y] {ψ : C(Y, Plane k (n + 1))}
    {A A' : C(unitInterval, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))} (e : A = A')
    {hA : ∀ τ v, A τ v = 0 → v = 0} {hA' : ∀ τ v, A' τ v = 0 → v = 0} {h₁ : A 1 = 1}
    {h₁' : A' 1 = 1} {z z' : PathSpace ψ} (ez : z = z') :
    pushLabel A hA h₁ z = pushLabel A' hA' h₁' z' := by
  subst e ez
  rfl

variable {I : ∀ i, IntSimplex (K i) l}

/-- The coordinates of a point of a stage. -/
def stagedCoord (p : (Γ.staged P ξ).toGraph.Points I) : Fin (n + 1) → ℝ :=
  (Γ.staged P ξ).coord (fun i ↦ p.1.1 (Sum.inr i)) p.1.2

/-- It is their point, in the boxes. -/
theorem stagedCoord_spec (p : (Γ.staged P ξ).toGraph.Points I) :
    p.1.1 = euclidVectorL _ ((Γ.staged P ξ).point (Γ.stagedCoord P ξ p) p.1.2) ∧
      ((Γ.staged P ξ).point (Γ.stagedCoord P ξ p) p.1.2, p.1.2) ∈ boxFamily I := by
  have e : (fun i ↦ p.1.1 (Sum.inr i)) = (Γ.staged P ξ).point (Γ.stagedCoord P ξ p) p.1.2 :=
    ((Γ.staged P ξ).mem_carrier_iff _ _).1 p.2.2
  refine ⟨(euclidVectorL_eq _).symm.trans (congrArg _ e), ?_⟩
  rw [← e]
  exact p.2.1

/-- The coordinates move continuously. -/
theorem continuous_stagedCoord :
    Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦ (Γ.stagedCoord P ξ p, p.1.2.1) := by
  have hy : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦ p.1.2.1 :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.prodMk ?_ hy
  have hc := (Γ.staged P ξ).contDiff_coord.continuous.comp
    ((continuous_pi fun i ↦ ((EuclideanSpace.proj (Sum.inr i) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) →L[ℝ] ℝ).continuous.comp
        (continuous_fst.comp continuous_subtype_val))).prodMk hy)
  exact hc.congr fun p ↦ by simp [stagedCoord, toSimplex_val]

variable {Γ} (h : Γ.IsLift σ.toPBordSimplex ρ near)
  (hsmall : ∀ s v, ((Γ.staged P ξ).point v s, s) ∈ boxFamily I → ‖(1 - ξ.step 1 s) • v‖ < ρ s)

include hsmall in
/-- The contracted coordinates of a point are in the ball. -/
theorem norm_contract_lt (p : (Γ.staged P ξ).toGraph.Points I) :
    ‖(1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p‖ < ρ p.1.2 :=
  hsmall _ _ (Γ.stagedCoord_spec P ξ p).2

/-- **The point of the family at the contracted coordinates.** -/
def contractedPoint : C((Γ.staged P ξ).toGraph.Points I, points σ.M) where
  toFun p := ⟨(euclidVectorL _ (Γ.point ((1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p) p.1.2),
      p.1.2), euclidVectorL_mem_fibre (h.point_mem _ _ (norm_contract_lt P ξ hsmall p))⟩
  continuous_toFun := by
    have hs : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hv := continuous_fst.comp (Γ.continuous_stagedCoord P ξ (I := I))
    refine (((euclidVectorL _).continuous.comp ?_).prodMk hs).subtype_mk _
    exact ((Γ.contDiff_point.continuous.comp
      ((((continuous_const (y := (1 : ℝ))).sub
        ((ExtSimplex.IsSmooth.continuous (ξ.smooth 1)).comp hs)).smul
        hv).prodMk (continuous_subtype_val.comp hs))).congr fun p ↦ by
          simp [toSimplex_val])

variable (act : C(ExtSimplex l × V, V))

/-- **The labels of a stage.** -/
def stagedLabel : C((Γ.staged P ξ).toGraph.Points I, PathSpace (markProj π V)) where
  toFun p := pushLabel (Γ.stagePush P ξ (Γ.stagedCoord P ξ p) p.1.2)
    (Γ.stagePush_injective P ξ _ _) (Γ.stagePush_one P ξ _ _)
    (changeValue (fun v ↦ act (p.1.2, v)) (σ.label (contractedPoint P ξ h hsmall p)))
  continuous_toFun := by
    have hs : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦ p.1.2 :=
      continuous_snd.comp continuous_subtype_val
    have hv := continuous_fst.comp (Γ.continuous_stagedCoord P ξ (I := I))
    have hy : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦ p.1.2.1 :=
      continuous_subtype_val.comp hs
    refine continuous_pushLabel ?_ ?_ (fun p ↦ Γ.stagePush_injective P ξ _ _)
      (fun p ↦ Γ.stagePush_one P ξ _ _)
    · have hz : Continuous fun p ↦ (σ.label (contractedPoint P ξ h hsmall p)).1 :=
        continuous_subtype_val.comp
          (σ.label.continuous.comp (contractedPoint P ξ h hsmall).continuous)
      exact ((hz.fst.fst.prodMk (act.continuous.comp (hs.prodMk hz.fst.snd))).prodMk
        hz.snd).subtype_mk _
    · have hli : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦
          leftInverse (Γ.frame p.1.2) :=
        (Γ.contDiff_leftInverse_frame.continuous.comp hy).congr fun p ↦ by simp [toSimplex_val]
      have hnew : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦
          (Γ.staged P ξ).restSlope (Γ.stagedCoord P ξ p) p.1.2 :=
        ((Γ.staged P ξ).contDiff_restSlope.continuous.comp (hv.prodMk hy)).congr fun p ↦ by
          simp [toSimplex_val]
      have hold : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦
          Γ.restSlope ((1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p) p.1.2 :=
        (Γ.contDiff_restSlope.continuous.comp ((((continuous_const (y := (1 : ℝ))).sub
          ((ExtSimplex.IsSmooth.continuous (ξ.smooth 1)).comp hs)).smul hv).prodMk hy)).congr
            fun p ↦ by simp [toSimplex_val]
      have hshear : Continuous fun p : (Γ.staged P ξ).toGraph.Points I ↦
          Γ.stageShear P ξ (Γ.stagedCoord P ξ p) p.1.2 :=
        continuous_const.clm_comp ((hnew.sub hold).clm_comp (hli.clm_comp continuous_const))
      exact continuous_const.add
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (hshear.comp continuous_fst))

/-- **They lie over the normal planes of the stage.** -/
theorem toSubmodule_stagedLabel (p : (Γ.staged P ξ).toGraph.Points I) :
    (pathStart (markProj π V) (stagedLabel P ξ h hsmall act p)).toSubmodule =
      ((euclidVectorL (k + (n + 1))).comp ((Γ.staged P ξ).toGraph.tangentAt p)).rangeᗮ := by
  have h0 := σ.toSubmodule_label (contractedPoint P ξ h hsmall p)
  rw [StableFraming.gaussPlane_self] at h0
  change (pushPlane (Γ.stagePush P ξ (Γ.stagedCoord P ξ p) p.1.2 0)
    ((σ.label (contractedPoint P ξ h hsmall p)).1.2 0)
    fun v _ ↦ Γ.stagePush_injective P ξ _ _ 0 v).toSubmodule = _
  rw [toSubmodule_pushPlane]
  change ((pathStart (markProj π V)
    (σ.label (contractedPoint P ξ h hsmall p))).toSubmoduleᗮ.map _)ᗮ = _
  rw [h0, Submodule.orthogonal_orthogonal,
    show tangentSpace (fibre σ.M (contractedPoint P ξ h hsmall p).1.2)
      (contractedPoint P ξ h hsmall p).1.1 = _ from
        h.tangentSpace_point (norm_contract_lt P ξ hsmall p),
    Graph.tangentAt, show (Γ.staged P ξ).toGraph.tangentMap _ = _ from
      (Γ.staged P ξ).tangentMap_toGraph (fun i ↦ p.1.1 (Sum.inr i)) p.1.2]
  congr 1
  have key : ∀ w, Γ.stagePush P ξ (Γ.stagedCoord P ξ p) p.1.2 0 (euclidVectorL _
      (Γ.frame p.1.2 w + Γ.restSlope ((1 - ξ.step 1 p.1.2) • Γ.stagedCoord P ξ p) p.1.2 w)) =
      euclidVectorL _ ((Γ.staged P ξ).frame p.1.2 w +
        (Γ.staged P ξ).restSlope (Γ.stagedCoord P ξ p) p.1.2 w) := fun w ↦ by
    simp [stagePush, stageShear_euclidVectorL, leftInverse_apply (Γ.injective_frame p.1.2),
      Γ.leftInverse_restSlope, staged]
  ext x
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, (key w).symm⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, key w⟩

/-- The mark of a label is that of the family at the contracted coordinates, moved. -/
theorem mark_stagedLabel (p : (Γ.staged P ξ).toGraph.Points I) :
    (stagedLabel P ξ h hsmall act p).1.1.2 =
      act (p.1.2, (σ.label (contractedPoint P ξ h hsmall p)).1.1.2) :=
  rfl

/-- **The path of a label** is that of the family at the contracted coordinates, pushed by the
shears. -/
theorem path_stagedLabel (p : (Γ.staged P ξ).toGraph.Points I) (t : unitInterval) :
    (stagedLabel P ξ h hsmall act p).1.2 t =
      pushPlane (Γ.stagePush P ξ (Γ.stagedCoord P ξ p) p.1.2 t)
        ((σ.label (contractedPoint P ξ h hsmall p)).1.2 t)
        fun v _ ↦ Γ.stagePush_injective P ξ _ _ t v :=
  rfl

/-- The labels of the stages commute with maps of vertices. -/
theorem stagedLabel_spatial (f : Fin (m + 1) → Fin (l + 1))
    {ρ' : ExtSimplex m → ℝ} {near' : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex m)}
    (h' : (Γ.spatial f).IsLift (σ.spatial f).toPBordSimplex ρ' near')
    (hsmall' : ∀ s v, (((Γ.spatial f).staged (P.spatial f) (ξ.spatial f)).point v s, s) ∈
      boxFamily (fun i ↦ (I i).spatial f) → ‖(1 - (ξ.spatial f).step 1 s) • v‖ < ρ' s)
    (act' : C(ExtSimplex m × V, V)) (hact : ∀ s v, act' (s, v) = act (ExtSimplex.map f s, v))
    (p : (Γ.staged P ξ).toGraph.Points I)
    (p' : ((Γ.spatial f).staged (P.spatial f) (ξ.spatial f)).toGraph.Points
      fun i ↦ (I i).spatial f)
    (hp : p.1 = (p'.1.1, ExtSimplex.map f p'.1.2)) :
    stagedLabel P ξ h hsmall act p =
      stagedLabel (P.spatial f) (ξ.spatial f) h' hsmall' act' p' := by
  obtain ⟨⟨x, s⟩, hx⟩ := p
  cases hp
  have hpush : Γ.stagePush P ξ (Γ.stagedCoord P ξ ⟨(p'.1.1, ExtSimplex.map f p'.1.2), hx⟩)
      (ExtSimplex.map f p'.1.2) = (Γ.spatial f).stagePush (P.spatial f) (ξ.spatial f)
        ((Γ.spatial f).stagedCoord (P.spatial f) (ξ.spatial f) p') p'.1.2 :=
    (Γ.stagePush_spatial P ξ f _ _).symm
  have hval : ∀ z z' : PathSpace (markProj π V), z = z' →
      changeValue (fun v ↦ act (ExtSimplex.map f p'.1.2, v)) z =
        changeValue (fun v ↦ act' (p'.1.2, v)) z' := fun z z' e ↦ by
    subst e
    exact Subtype.ext (Prod.ext (Prod.ext rfl (hact _ _).symm) rfl)
  exact pushLabel_congr hpush (h₁ := Γ.stagePush_one P ξ _ _)
    (h₁' := (Γ.spatial f).stagePush_one _ _ _ _) (hval _ _ (σ.label_congr rfl))

variable (hI : (Γ.staged P ξ).toGraph.IsPlacedIn I)

/-- **The stages of a saddle as families of marked tangles.** -/
def straightenSaddle :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l :=
  (Γ.staged P ξ).toGraph.labelled hI (stagedLabel P ξ h hsmall act)
    (toSubmodule_stagedLabel P ξ h hsmall act)

/-- **The stages commute with maps of vertices.** -/
theorem straightenSaddle_spatial (f : Fin (m + 1) → Fin (l + 1))
    {ρ' : ExtSimplex m → ℝ} {near' : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex m)}
    (h' : (Γ.spatial f).IsLift (σ.spatial f).toPBordSimplex ρ' near')
    (hsmall' : ∀ s v, (((Γ.spatial f).staged (P.spatial f) (ξ.spatial f)).point v s, s) ∈
      boxFamily (fun i ↦ (I i).spatial f) → ‖(1 - (ξ.spatial f).step 1 s) • v‖ < ρ' s)
    (act' : C(ExtSimplex m × V, V)) (hact : ∀ s v, act' (s, v) = act (ExtSimplex.map f s, v))
    (hI' : ((Γ.spatial f).staged (P.spatial f) (ξ.spatial f)).toGraph.IsPlacedIn
      fun i ↦ (I i).spatial f) :
    (straightenSaddle P ξ h hsmall act hI).spatial f =
      straightenSaddle (P.spatial f) (ξ.spatial f) h' hsmall' act' hI' := by
  refine Graph.labelled_spatial_of_carrier _ hI _ _ f _ hI' _ _ (fun w s ↦ ?_)
    fun v s hv hv' ↦ stagedLabel_spatial P ξ h hsmall act f h' hsmall' act' hact
      ⟨(v, ExtSimplex.map f s), hv⟩ ⟨(v, s), hv'⟩ rfl
  exact ((Γ.staged P ξ).mem_carrier_iff w (ExtSimplex.map f s)).trans
    (((Γ.spatial f).staged (P.spatial f) (ξ.spatial f)).mem_carrier_iff w s).symm

/-- **The stages start at the family**: at the start one is any family of the same boxes whose
points are those of the family in them, these near the centres, with the same labels. -/
theorem straightenSaddle_upTo_zero (hact : ∀ s v, act (s, v) = v)
    (hsmall₀ : ∀ s v, ((Γ.staged P (Progress.upTo l 0)).point v s, s) ∈ boxFamily I →
      ‖(1 - (Progress.upTo l 0).step 1 s) • v‖ < ρ s)
    (hI₀ : (Γ.staged P (Progress.upTo l 0)).toGraph.IsPlacedIn I)
    (σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l)
    (hσ : σ'.I = I) (hM : ∀ x, x ∈ σ'.M ↔ x.2 ∈ boxFamily I ∧ x ∈ σ.M)
    (hnear : ∀ x ∈ σ'.M, (x.2.1, x.2.2) ∈ near)
    (hlabel : ∀ q hq hq', σ'.label ⟨q, hq⟩ = σ.label ⟨q, hq'⟩) :
    straightenSaddle P (Progress.upTo l 0) h hsmall₀ act hI₀ = σ' := by
  have hpt : ∀ w s, (Γ.staged P (Progress.upTo l 0)).coord w s = Γ.coord w s ∧
      ∀ v, (Γ.staged P (Progress.upTo l 0)).point v s = Γ.point v s := fun w s ↦ by
    rw [Γ.staged_upTo_zero P]
    exact ⟨rfl, fun _ ↦ rfl⟩
  refine Graph.labelled_eq _ _ _ _ σ' hσ.symm (Set.ext fun x ↦ ?_) fun p hp ↦ ?_
  · rw [hM]
    refine and_congr_right fun hx ↦ ?_
    refine ((Γ.staged P (Progress.upTo l 0)).mem_carrier_iff x.2.1 x.2.2).trans ?_
    rw [(hpt x.2.1 x.2.2).1, (hpt x.2.1 x.2.2).2]
    have hr : x = ((0 : Fin 0 → ℝ), x.2.1, x.2.2) := Prod.ext (Subsingleton.elim _ _) rfl
    refine ⟨fun e ↦ ?_, fun e ↦ (h.eq_point x.2.1 x.2.2 (hr ▸ e)
      (hnear x ((hM x).2 ⟨hx, e⟩))).2⟩
    rw [hr, e]
    refine h.point_mem _ _ ?_
    simpa [Progress.upTo] using hsmall₀ x.2.2 (Γ.coord x.2.1 x.2.2) (by
      rw [(hpt x.2.1 x.2.2).2, ← e]
      exact hx)
  · obtain ⟨hp₁, -⟩ := Γ.stagedCoord_spec P (Progress.upTo l 0) p
    rw [(hpt 0 p.1.2).2] at hp₁
    have hone : (1 - (Progress.upTo l 0).step 1 p.1.2) • Γ.stagedCoord P (Progress.upTo l 0) p =
        Γ.stagedCoord P (Progress.upTo l 0) p := by simp [Progress.upTo]
    have e : (contractedPoint P (Progress.upTo l 0) h hsmall₀ p).1 = p.1 :=
      Prod.ext ((congrArg (fun v ↦ euclidVectorL (k + (n + 1)) (Γ.point v p.1.2)) hone).trans
        hp₁.symm) rfl
    have hact' : ∀ z : PathSpace (markProj π V), changeValue (fun v ↦ act (p.1.2, v)) z = z :=
      fun z ↦ Subtype.ext (Prod.ext (Prod.ext rfl (hact _ _)) rfl)
    refine (Continuous.pushLabel_of_fixed (h₁ := Γ.stagePush_one P _ _ _)
      (fun t ↦ by simp [stagePush, stageShear_upTo_zero]) _).trans ?_
    refine (hact' _).trans (Eq.trans ?_
      (hlabel p.1 hp (e ▸ (contractedPoint P (Progress.upTo l 0) h hsmall₀ p).2)).symm)
    exact congrArg σ.label (Subtype.ext e)

end SaddleGraph

end TangleGeneral.Higher

end
