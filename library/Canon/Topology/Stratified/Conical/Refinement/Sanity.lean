/-
Examples of refinements and open maps of conically smooth stratified spaces.
-/
import Canon.Topology.Stratified.Conical.Refinement
import Canon.Lemmas.Topology.Conical.Refinement
import Canon.Models.ConicalMaps

/-!
# Refinements and open maps: examples

Between Euclidean spaces with one stratum a smooth homeomorphism is a refinement exactly when its
derivative is everywhere injective: a diffeomorphism is one and the cube of the line is not, nor
is it an open map. The inclusion of a ball is an open map and not a refinement. The line cut at a
point refines the line; this is not an embedding and its inverse is not conically smooth. The
inclusion of the half-line in the line is neither a refinement nor an open map.
-/

noncomputable section

namespace Topology.Conical

open Set Filter OpenPartialHomeomorph
open scoped NNReal Topology ContDiff

/-! ### Euclidean spaces with one stratum -/

variable {m n : ℕ}

theorem exists_hasFDerivAt_univBall (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (univBall c r) D 0 ∧ Function.Bijective D := by
  have hd := (contDiff_univBall (c := c) (r := r) (n := (⊤ : ℕ∞))).differentiable (by simp) 0
  have hs : ContDiffAt ℝ ∞ (univBall c r).symm (univBall c r 0) :=
    contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds
      (range_univBall c hr ▸ mem_range_self 0))
  have hi : Function.Injective (fderiv ℝ (univBall c r) 0) :=
    injective_of_eventually_leftInverse hd.hasFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt
      (Eventually.of_forall fun v => (univBall c r).left_inv (univBall_source c r ▸ mem_univ v))
  exact ⟨_, hd.hasFDerivAt, hi, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (univBall c r) 0).toLinearMap)).1 hi⟩

theorem exists_hasFDerivAt_univBall_symm (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ Metric.ball c r) :
    ∃ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (univBall c r).symm D q ∧ Function.Injective D := by
  have hs : ContDiffAt ℝ ∞ (univBall c r).symm q :=
    contDiffOn_univBall_symm.contDiffAt (Metric.isOpen_ball.mem_nhds hq)
  refine ⟨_, (hs.differentiableAt (by simp)).hasFDerivAt,
    injective_of_eventually_leftInverse (hs.differentiableAt (by simp)).hasFDerivAt
      ((contDiff_univBall (c := c) (r := r) (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasFDerivAt
      ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds hq] with v hv
  exact (univBall c r).right_inv (univBall_target c hr ▸ hv)

theorem immersesStrata_euclidean_iff {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ ∞ u) :
    ImmersesStrata (X := euclidean m) (Y := euclidean n) u ↔
      ∀ x, Function.Injective (fderiv ℝ u x) := by
  have key : ∀ x, ∃ (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
      (D₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
      (D₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ᶠ p in 𝓝 0, u ((euclideanBall m x 1).map (p, OpenCone.apex)) =
          (euclideanBall n (u x) 1).map (h p, OpenCone.apex)) ∧
        HasFDerivAt h (D₁.comp ((fderiv ℝ u x).comp D₀)) 0 ∧ Function.Bijective D₀ ∧
        Function.Injective D₁ := fun x => by
    obtain ⟨D₀, h0, hb⟩ := exists_hasFDerivAt_univBall x one_pos
    obtain ⟨D₁, h1, hi⟩ := exists_hasFDerivAt_univBall_symm (u x) one_pos
      (Metric.mem_ball_self one_pos)
    refine ⟨(univBall (u x) 1).symm ∘ u ∘ univBall x 1, D₀, D₁, ?_, ?_, hb, hi⟩
    · have hc : ContinuousAt (u ∘ univBall x 1) 0 :=
        hu.continuous.continuousAt.comp h0.continuousAt
      filter_upwards [hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (show (u ∘ univBall x 1) 0 ∈ Metric.ball (u x) 1 by simp))] with p hp
      exact ((univBall (u x) 1).right_inv (univBall_target (u x) one_pos ▸ hp)).symm
    · have hx : univBall x 1 0 = x := univBall_apply_zero x 1
      have h1' : HasFDerivAt (univBall (u x) 1).symm D₁ ((u ∘ univBall x 1) 0) := by
        rwa [Function.comp_apply, hx]
      have h2 : HasFDerivAt u (fderiv ℝ u x) (univBall x 1 0) := by
        rw [hx]
        exact (hu.differentiable (by simp) x).hasFDerivAt
      exact h1'.comp 0 (h2.comp 0 h0)
  refine ⟨fun h x => ?_, fun h =>
    ImmersesStrata.of_forall_exists fun (x : EuclideanSpace ℝ (Fin m)) => ?_⟩
  · obtain ⟨k, D₀, D₁, he, hd, hb, -⟩ := key x
    have := h.injective (euclideanBall_mem x one_pos) (euclideanBall_mem _ one_pos) he hd
    exact Function.Injective.of_comp_right (Function.Injective.of_comp (f := D₁) this :
      Function.Injective (⇑(fderiv ℝ u x) ∘ ⇑D₀)) hb.2
  · obtain ⟨k, D₀, D₁, he, hd, hb, hi⟩ := key x
    exact ⟨_, euclideanBall_mem x one_pos, 0, univBall_apply_zero x 1, _,
      euclideanBall_mem _ one_pos, k, _, he, hd, hi.comp ((h x).comp hb.1)⟩

theorem isRefinement_euclidean_iff {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ ∞ u) :
    IsRefinement (X := euclidean m) (Y := euclidean n) u ↔
      IsHomeomorph u ∧ ∀ x, Function.Injective (fderiv ℝ u x) :=
  ⟨fun h => ⟨h.2.1, (immersesStrata_euclidean_iff hu).1 h.2.2⟩,
    fun h => ⟨isConicallySmoothMap_euclidean hu, h.1, (immersesStrata_euclidean_iff hu).2 h.2⟩⟩

theorem isOpenStratifiedMorphism_euclidean_iff
    {u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hu : ContDiff ℝ ∞ u) :
    IsOpenStratifiedMorphism (X := euclidean m) (Y := euclidean n) u ↔
      IsOpenEmbedding u ∧ ∀ x, Function.Injective (fderiv ℝ u x) :=
  ⟨fun h => ⟨h.2.1, (immersesStrata_euclidean_iff hu).1 h.2.2⟩,
    fun h => ⟨isConicallySmoothMap_euclidean hu, h.1, (immersesStrata_euclidean_iff hu).2 h.2⟩⟩

theorem isRefinement_continuousLinearEquiv
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsRefinement (X := euclidean n) (Y := euclidean n) e :=
  (isRefinement_euclidean_iff e.contDiff).2
    ⟨e.toHomeomorph.isHomeomorph, fun x => by rw [e.fderiv]; exact e.injective⟩

theorem isOpenStratifiedMorphism_univBall :
    IsOpenStratifiedMorphism (X := euclidean n) (Y := euclidean n)
      (univBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isOpenStratifiedMorphism_euclidean_iff contDiff_univBall).2
    ⟨(univBall _ 1).isOpenEmbedding (univBall_source _ 1), fun x =>
      injective_of_eventually_leftInverse (g := (univBall 0 1).symm)
        ((contDiff_univBall (n := (⊤ : ℕ∞))).differentiable (by simp) x).hasFDerivAt
        ((contDiffOn_univBall_symm.contDiffAt (n := (⊤ : ℕ∞)) (Metric.isOpen_ball.mem_nhds
          (range_univBall (0 : EuclideanSpace ℝ (Fin n)) one_pos ▸ mem_range_self x))).differentiableAt
            (by simp)).hasFDerivAt
        (Eventually.of_forall fun v =>
          (univBall 0 1).left_inv (univBall_source (0 : EuclideanSpace ℝ (Fin n)) 1 ▸ mem_univ v))⟩

theorem not_isRefinement_univBall :
    ¬ IsRefinement (X := euclidean 1) (Y := euclidean 1)
      (univBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := fun h => by
  have hb : EuclideanSpace.single (0 : Fin 1) (2 : ℝ) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    range_univBall (0 : EuclideanSpace ℝ (Fin 1)) one_pos ▸ h.2.1.bijective.2 _
  rw [mem_ball_zero_iff, PiLp.norm_single] at hb
  norm_num at hb

theorem fderiv_lineCube_zero : fderiv ℝ lineCube 0 = 0 := by
  have h : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => v 0 ^ 3)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    simpa using ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      (x := 0)).pow 3
  have heq : lineCube = fun v => (v 0 ^ 3) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext v
    ext i
    fin_cases i
    simp [lineCube]
  rw [heq]
  simpa using (h.smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).fderiv

theorem not_injective_fderiv_lineCube : ¬ Function.Injective (fderiv ℝ lineCube 0) := fun h => by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
    (h (a₁ := EuclideanSpace.single 0 1) (a₂ := 0) (by simp [fderiv_lineCube_zero]))
  simp at this

theorem not_isRefinement_lineCube :
    IsConicallySmoothMap (X := euclidean 1) (Y := euclidean 1) lineCube ∧
      ¬ IsRefinement (X := euclidean 1) (Y := euclidean 1) lineCube ∧
      ¬ IsOpenStratifiedMorphism (X := euclidean 1) (Y := euclidean 1) lineCube :=
  ⟨isConicallySmoothMap_euclidean contDiff_lineCube,
    fun h => not_injective_fderiv_lineCube (((isRefinement_euclidean_iff contDiff_lineCube).1 h).2 0),
    fun h => not_injective_fderiv_lineCube
      (((isOpenStratifiedMorphism_euclidean_iff contDiff_lineCube).1 h).2 0)⟩

theorem not_isOpenStratifiedMorphism_point :
    ¬ IsOpenStratifiedMorphism (X := euclidean 0) (Y := euclidean 1) fun _ =>
      (0 : EuclideanSpace ℝ (Fin 1)) := fun h => by
  have h1 : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin 1))) := by
    have hr : range (fun _ : EuclideanSpace ℝ (Fin 0) => (0 : EuclideanSpace ℝ (Fin 1))) = {0} :=
      range_const
    exact hr ▸ h.2.1.isOpen_range
  exact not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 1)) h1

theorem isOpenStratifiedMorphism_emptySpace :
    IsOpenStratifiedMorphism (X := emptySpace) (Y := euclidean 0) PEmpty.elim := by
  have : IsEmpty emptySpace.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (WithUpper emptySpace.toStratifiedSpace.poset) :=
    inferInstanceAs (IsEmpty PEmpty)
  refine ⟨isConicallySmoothMap_of_cover ⟨⟨_, continuous_of_discreteTopology⟩,
      ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩, fun _ => rfl⟩ rfl
      fun x => isEmptyElim x, ?_, fun φ _ p => isEmptyElim (φ.map (p, OpenCone.apex))⟩
  exact .of_continuous_injective_isOpenMap continuous_of_discreteTopology
    (fun a => isEmptyElim a) fun U _ => by
      convert isOpen_empty
      exact eq_empty_of_forall_notMem fun y ⟨a, _⟩ => isEmptyElim a

theorem not_isRefinement_emptySpace :
    ¬ IsRefinement (X := emptySpace) (Y := euclidean 0) PEmpty.elim := fun h => by
  obtain ⟨x, -⟩ := h.2.1.bijective.2 (0 : EuclideanSpace ℝ (Fin 0))
  exact PEmpty.elim x

theorem isRefinement_iff_isOpenStratifiedMorphism {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} :
    IsRefinement f ↔ IsOpenStratifiedMorphism f ∧ Function.Surjective f :=
  ⟨fun h => ⟨⟨h.1, h.2.1.isOpenEmbedding, h.2.2⟩, h.2.1.bijective.2⟩,
    fun ⟨h, hs⟩ => ⟨h.1, ⟨h.2.1.continuous, h.2.1.isOpenMap, h.2.1.injective, hs⟩, h.2.2⟩⟩

/-! ### Lines and half-lines -/

variable {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]

theorem immersesStrata_toLine {s : K → ℝ} (hs : ∀ k, |s k| = 1) :
    ImmersesStrata (X := coneFiniteSet K) (Y := euclidean 1) (toLine s) := by
  refine ImmersesStrata.of_forall_exists fun (x : OpenCone K) => ?_
  rcases OpenCone.eq_apex_or_eq_mk (X := K) x with rfl | ⟨t, k, ht, rfl⟩
  · refine ⟨coneBall K 1, coneBall_mem one_pos, 0, shrink_apex 1, euclideanBall 1 0 1,
      euclideanBall_mem 0 one_pos, fun _ => 0, 0, Eventually.of_forall fun p => ?_,
      hasFDerivAt_const _ _, fun a b _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) a b⟩
    show toLine s (shrink 1 OpenCone.apex) = univBall (0 : EuclideanSpace ℝ (Fin 1)) 1 0
    rw [shrink_apex, univBall_apply_zero]
    rfl
  · let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (Real.log t)
    have hc : c 0 = Real.log t := by simp [c]
    let φ : BasicChart ConicallySmoothStructure (coneFiniteSet K).toStratifiedSpace :=
      BasicChart.mapStr (fun _ => ConicalLevel.toStructure 2) (legChart k c 1)
    let R : ℝ := Real.exp (Real.log t + 1)
    let y : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun p =>
      EuclideanSpace.single 0 (Real.exp (univBall c 1 p 0) * s k)
    have hy : ContDiff ℝ ∞ y := by
      refine (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi' fun i => ?_)
      fin_cases i
      simp only [Fin.isValue, Fin.zero_eta, Pi.single_eq_same]
      exact (Real.contDiff_exp.comp
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp
          contDiff_univBall)).mul contDiff_const
    have hlt : ∀ p, y p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R := fun p => by
      have hp : univBall c 1 p ∈ Metric.ball c 1 := range_univBall c one_pos ▸ mem_range_self p
      have h1 : univBall c 1 p 0 < Real.log t + 1 := by
        have h2 := PiLp.norm_apply_le (p := 2) (univBall c 1 p - c) 0
        rw [Metric.mem_ball, dist_eq_norm] at hp
        rw [PiLp.sub_apply, hc, Real.norm_eq_abs] at h2
        linarith [le_abs_self (univBall c 1 p 0 - Real.log t)]
      rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_mul, hs, mul_one,
        Real.abs_exp]
      exact Real.exp_lt_exp.2 h1
    let h := (univBall (0 : EuclideanSpace ℝ (Fin 1)) R).symm ∘ y
    have hd : DifferentiableAt ℝ h 0 :=
      ((contDiffOn_univBall_symm.contDiffAt (n := (⊤ : ℕ∞)) (Metric.isOpen_ball.mem_nhds (hlt 0))).comp 0
        hy.contDiffAt).differentiableAt (by simp)
    let back : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun q =>
      (univBall c 1).symm
        (EuclideanSpace.single 0 (Real.log (univBall (0 : EuclideanSpace ℝ (Fin 1)) R q 0 * s k)))
    have hyh : ∀ p, univBall (0 : EuclideanSpace ℝ (Fin 1)) R (h p) = y p := fun p =>
      (univBall (0 : EuclideanSpace ℝ (Fin 1)) R).right_inv
        (univBall_target (0 : EuclideanSpace ℝ (Fin 1)) (Real.exp_pos _) ▸ hlt p)
    have hsq : s k * s k = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
    have hlog : ∀ p, univBall (0 : EuclideanSpace ℝ (Fin 1)) R (h p) 0 * s k =
        Real.exp (univBall c 1 p 0) := fun p => by
      rw [hyh]
      simp [y, mul_assoc, hsq]
    have hback : ∀ p, back (h p) = p := fun p => by
      show (univBall c 1).symm (EuclideanSpace.single 0 _) = p
      rw [hlog, Real.log_exp]
      convert (univBall c 1).left_inv (univBall_source c 1 ▸ mem_univ p)
      ext i
      fin_cases i
      simp
    have hbd : DifferentiableAt ℝ back (h 0) := by
      have hmem : EuclideanSpace.single (0 : Fin 1)
          (Real.log (univBall (0 : EuclideanSpace ℝ (Fin 1)) R (h 0) 0 * s k)) ∈
            Metric.ball c 1 := by
        rw [hlog, Real.log_exp, univBall_apply_zero, hc]
        exact Metric.mem_ball_self one_pos
      refine (ContDiffAt.comp (f := fun q : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single
        (0 : Fin 1) (Real.log (univBall (0 : EuclideanSpace ℝ (Fin 1)) R q 0 * s k))) _
        ((contDiffOn_univBall_symm (c := c) (r := 1) (n := (⊤ : ℕ∞))).contDiffAt
          (Metric.isOpen_ball.mem_nhds hmem)) ?_).differentiableAt (by simp)
      refine ContDiffAt.comp (g := (EuclideanSpace.equiv (Fin 1) ℝ).symm) _
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.contDiffAt (contDiffAt_pi' fun i => ?_)
      fin_cases i
      simp only [Fin.isValue, Fin.zero_eta, Pi.single_eq_same]
      refine ContDiffAt.log ((((EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.comp contDiff_univBall).contDiffAt).mul
          contDiffAt_const) ?_
      exact (hlog 0).trans_ne (Real.exp_ne_zero _)
    refine ⟨φ, mem_image_of_mem _ ((exists_coneFiniteSet K).choose_spec
        (Or.inr ⟨k, c, 1, one_pos, rfl⟩)), 0, ?_, euclideanBall 1 0 R,
      euclideanBall_mem 0 (Real.exp_pos _), h, fderiv ℝ h 0, Eventually.of_forall fun p => ?_,
      hd.hasFDerivAt, injective_of_eventually_leftInverse hd.hasFDerivAt hbd.hasFDerivAt
        (Eventually.of_forall hback)⟩
    · show OpenCone.mk (Real.toNNReal (Real.exp
        (univBall c 1 (0 : EuclideanSpace ℝ (Fin 1)) 0))) k = OpenCone.mk t k
      rw [univBall_apply_zero, hc, Real.exp_log (NNReal.coe_pos.2 ht), Real.toNNReal_coe]
    · show toLine s (OpenCone.mk (Real.toNNReal (Real.exp (univBall c 1 p 0))) k) =
        univBall (0 : EuclideanSpace ℝ (Fin 1)) R (h p)
      exact (toLine_mk s _ k).trans ((congrArg _ (congrArg (· * s k)
        (Real.coe_toNNReal _ (Real.exp_pos _).le))).trans (hyh p).symm)

/-- The line cut at a point refines the line. -/
theorem isRefinement_lineSign :
    IsRefinement (X := coneFiniteSet Bool) (Y := euclidean 1) (toLine lineSign) :=
  ⟨isConicallySmoothMap_toLine abs_lineSign, isHomeomorph_toLine_lineSign,
    immersesStrata_toLine abs_lineSign⟩

theorem isOpenStratifiedMorphism_lineSign :
    IsOpenStratifiedMorphism (X := coneFiniteSet Bool) (Y := euclidean 1) (toLine lineSign) :=
  (isRefinement_iff_isOpenStratifiedMorphism.1 isRefinement_lineSign).1

theorem openConeStrat_apex_ne (K : Type) [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    (k : K) : (coneFiniteSet K).toStratifiedSpace.strat OpenCone.apex ≠
      (coneFiniteSet K).toStratifiedSpace.strat (OpenCone.mk 1 k) := fun h => by
  have h₁ : (finiteStratifiedSpace K).openConeStrat (OpenCone.mk (0 : ℝ≥0) k) =
      WithUpper.toUpper (⊥ : WithBot PUnit.{1}) := if_pos rfl
  have h₂ : (finiteStratifiedSpace K).openConeStrat (OpenCone.mk (1 : ℝ≥0) k) =
      WithUpper.toUpper ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1}) := if_neg one_ne_zero
  rw [OpenCone.mk_zero] at h₁
  have h' : WithUpper.toUpper (⊥ : WithBot PUnit.{1}) =
      WithUpper.toUpper ((PUnit.unit : PUnit.{1}) : WithBot PUnit.{1}) :=
    h₁.symm.trans (h.trans h₂)
  exact WithBot.coe_ne_bot (congrArg WithUpper.ofUpper h').symm

theorem not_isConicallySmoothEmbedding_lineSign :
    ¬ IsConicallySmoothEmbedding (X := coneFiniteSet Bool) (Y := euclidean 1)
      (toLine lineSign) := fun h => by
  obtain ⟨-, -, hle, -⟩ := h
  exact openConeStrat_apex_ne Bool true (le_antisymm (hle _ _ le_rfl) (hle _ _ le_rfl))

/-- Refinements compose: the cut line, followed by a linear change of coordinate. -/
theorem isRefinement_lineSign_comp
    (e : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :
    IsRefinement (X := coneFiniteSet Bool) (Y := euclidean 1) (e ∘ toLine lineSign) :=
  (isRefinement_continuousLinearEquiv e).comp isRefinement_lineSign

/-- The inverse of the refinement of the line is no map of stratified spaces. -/
theorem not_isRefinement_inverse_lineSign {g : EuclideanSpace ℝ (Fin 1) → OpenCone Bool}
    (hg : Function.LeftInverse g (toLine lineSign)) :
    ¬ IsRefinement (X := euclidean 1) (Y := coneFiniteSet Bool) g := fun h => by
  obtain ⟨G, hG⟩ := h.1.1
  refine openConeStrat_apex_ne Bool true ?_
  have key : ∀ v, (coneFiniteSet Bool).toStratifiedSpace.strat (g v) =
      G.base (WithUpper.toUpper PUnit.unit) := fun v => by
    subst hG
    exact G.comm v
  exact ((congrArg _ (hg OpenCone.apex).symm).trans (key _)).trans
    ((key _).symm.trans (congrArg _ (hg _)))

/-- The half-line in the line is not open. -/
theorem not_isOpenStratifiedMorphism_halfLine :
    IsConicallySmoothMap (X := coneFiniteSet PUnit) (Y := euclidean 1) (toLine fun _ => 1) ∧
      IsEmbedding (toLine (K := PUnit) fun _ => 1) ∧
      ¬ IsOpenStratifiedMorphism (X := coneFiniteSet PUnit) (Y := euclidean 1)
        (toLine fun _ => 1) ∧
      ¬ IsRefinement (X := coneFiniteSet PUnit) (Y := euclidean 1) (toLine fun _ => 1) := by
  have hnot : ¬ IsOpenStratifiedMorphism (X := coneFiniteSet PUnit) (Y := euclidean 1)
      (toLine fun _ => 1) := fun h => by
    have hmem : range (toLine (K := PUnit) fun _ => 1) ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 1)) :=
      h.2.1.isOpen_range.mem_nhds ⟨OpenCone.apex, rfl⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
    obtain ⟨c, hc⟩ := @hsub (EuclideanSpace.single 0 (-(δ / 2)))
      (by simp [PiLp.norm_single, abs_of_pos hδ]; linarith)
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hc
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, k, -, rfl⟩
    · simp [toLine, legsMap_apex] at this
      linarith
    · simp [toLine_mk] at this
      linarith [t.coe_nonneg]
  refine ⟨isConicallySmoothMap_toLine fun _ => abs_one, ?_, hnot,
    fun h => hnot (isRefinement_iff_isOpenStratifiedMorphism.1 h).1⟩
  refine Function.LeftInverse.isEmbedding
    (f := fun v => OpenCone.mk (Real.toNNReal (v 0)) PUnit.unit) (fun c => ?_) ?_
    (continuous_legsMap _)
  · rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, k, -, rfl⟩
    · simp [toLine, legsMap_apex]
    · simp [toLine_mk]
  · exact OpenCone.continuous_mk.comp ((continuous_real_toNNReal.comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous).prodMk
        continuous_const)

/-! ### The three classes of maps differ -/

theorem exists_homeomorph_not_isRefinement :
    ∃ (X Y : ConicallySmoothStratifiedSpace) (f : X.carrier → Y.carrier),
      IsConicallySmoothMap f ∧ IsHomeomorph f ∧ ¬ IsRefinement f :=
  ⟨euclidean 1, euclidean 1, lineCube, isConicallySmoothMap_euclidean contDiff_lineCube,
    isHomeomorph_lineCube, not_isRefinement_lineCube.2.1⟩

theorem exists_isOpenStratifiedMorphism_not_isRefinement :
    ∃ (X Y : ConicallySmoothStratifiedSpace) (f : X.carrier → Y.carrier),
      IsOpenStratifiedMorphism f ∧ ¬ IsRefinement f :=
  ⟨euclidean 1, euclidean 1, univBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
    isOpenStratifiedMorphism_univBall, not_isRefinement_univBall⟩

/-- A refinement may send a point stratum into a stratum of positive dimension. -/
theorem exists_isRefinement_dim_lt :
    ∃ (X Y : ConicallySmoothStratifiedSpace) (f : X.carrier → Y.carrier),
      IsRefinement f ∧ ∃ φ ∈ X.charts, φ.dim = 0 ∧ ∀ ψ ∈ Y.charts, 0 < ψ.dim := by
  refine ⟨coneFiniteSet Bool, euclidean 1, toLine lineSign, isRefinement_lineSign,
    coneBall Bool 1, coneBall_mem one_pos, rfl, fun ψ hψ => Nat.pos_of_ne_zero fun h => ?_⟩
  have : Subsingleton (EuclideanSpace ℝ (Fin ψ.dim)) := by
    rw [h]
    infer_instance
  have hsub : ∀ z, ψ.map z = ψ.map (0, OpenCone.apex) := fun z => by
    have hz := ((euclidean 1).str.isStratifiedOpenEmbedding_map hψ).snd_eq_apex (z := z)
      (p := 0) rfl
    exact congrArg ψ.map (Prod.ext (Subsingleton.elim _ _) hz)
  have hr : range ψ.map = {ψ.map (0, OpenCone.apex)} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_range_self _, forall_mem_range.2 hsub⟩
  have ho := ((euclidean 1).str.isOpenEmbedding_map hψ).isOpen_range
  rw [hr] at ho
  exact not_isOpen_singleton (X := EuclideanSpace ℝ (Fin 1)) _ ho

theorem exists_isEmbedding_point_not_isOpenStratifiedMorphism :
    ∃ (X Y : ConicallySmoothStratifiedSpace) (f : X.carrier → Y.carrier),
      IsConicallySmoothMap f ∧ Subsingleton X.carrier ∧ IsEmbedding f ∧
        ¬ IsOpenStratifiedMorphism f :=
  ⟨euclidean 0, euclidean 1, fun _ => (0 : EuclideanSpace ℝ (Fin 1)),
    isConicallySmoothMap_euclidean contDiff_const,
    inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0))),
    IsEmbedding.of_subsingleton (X := EuclideanSpace ℝ (Fin 0)) _,
    not_isOpenStratifiedMorphism_point⟩

/-- An open map need not be an embedding of stratified spaces. -/
theorem exists_isOpenStratifiedMorphism_not_isConicallySmoothEmbedding :
    ∃ (X Y : ConicallySmoothStratifiedSpace) (f : X.carrier → Y.carrier),
      IsOpenStratifiedMorphism f ∧ ¬ IsConicallySmoothEmbedding f :=
  ⟨coneFiniteSet Bool, euclidean 1, toLine lineSign, isOpenStratifiedMorphism_lineSign,
    not_isConicallySmoothEmbedding_lineSign⟩

end Topology.Conical

end
