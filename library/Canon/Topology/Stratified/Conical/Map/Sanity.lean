/-
Tests for conically smooth maps and embeddings.
-/
import Canon.Topology.Stratified.Conical.Map
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Maps
import Canon.Lemmas.Topology.Conical.Examples
import Canon.Lemmas.Topology.Conical.GlobalChart
import Canon.Lemmas.Topology.Conical.ConstantLink
import Canon.Lemmas.Topology.Conical.Euclidean
import Canon.Lemmas.Topology.Conical.TwoPoints
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Lemmas.Topology.Conical.ForkedPoints

/-!
# Tests for conically smooth maps and embeddings

* Identities and composites are conically smooth; open embeddings compose.
* Between Euclidean spaces the conically smooth maps are exactly the smooth maps.
* The chart `ℝⁿ → ℝⁿ` onto a ball is an open embedding; the point of a line is an embedding which
  is not open; `p ↦ p³` is smooth and a homeomorphism but no embedding, nor is the cusp; the
  closed half-line is embedded as one leg of the stratified line.
* The identity of two points from incomparable strata to strata one below the other is a smooth
  homeomorphism keeping strata apart, and no embedding: its inverse is not stratified.
  To incomparable strata above a stratum without points it is an embedding.
* On the half-line with its end as a stratum `t ↦ √t` is a stratified homeomorphism which is not
  conically smooth, failing at the cone-locus only, while `t ↦ t √t` is conically smooth; a map with
  a kink at `1` fails away from the cone-locus only.
-/

noncomputable section

namespace Topology

namespace ConicalMapTest

open Set Filter OpenPartialHomeomorph ConicalLevel
open scoped NNReal

/-! ### Formal properties -/

theorem id' (X : ConicallySmoothStratifiedSpace) :
    IsConicallySmoothMap (id : X.carrier → X.carrier) ∧
      IsConicallySmoothOpenEmbedding (id : X.carrier → X.carrier) :=
  ⟨isConicallySmoothMap_id, isConicallySmoothOpenEmbedding_id⟩

theorem comp {X Y Z : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}
    {h : Y.carrier → Z.carrier} (hh : IsConicallySmoothMap h) (hf : IsConicallySmoothMap f) :
    IsConicallySmoothMap (h ∘ f) :=
  hh.comp hf

theorem comp_openEmbedding {X Y Z : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}
    {h : Y.carrier → Z.carrier} (hh : IsConicallySmoothOpenEmbedding h)
    (hf : IsConicallySmoothOpenEmbedding f) : IsConicallySmoothOpenEmbedding (h ∘ f) :=
  hh.comp hf

theorem isOpenEmbedding_of_openEmbedding {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothOpenEmbedding f) :
    IsOpenEmbedding f ∧ IsStratifiedOpenEmbedding X.toStratifiedSpace.strat
      Y.toStratifiedSpace.strat f :=
  ⟨.of_isEmbedding_isOpenMap hf.1.2.1 hf.2, .of_isEmbedding_isOpenMap hf.1.2.1 hf.2, by
    obtain ⟨F, hF⟩ := hf.1.1.1
    refine ⟨F, hF, ?_⟩
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    rw [← F.comm, ← F.comm, hF] at h
    exact le_antisymm (hf.1.2.2.1 x x' h.le) (hf.1.2.2.1 x' x h.ge)⟩

/-- A bijective open embedding is invertible. -/
theorem isConicallySmoothMap_inverse {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} {g : Y.carrier → X.carrier}
    (hf : IsConicallySmoothEmbedding f)
    (G : StratifiedHom Y.toStratifiedSpace.strat X.toStratifiedSpace.strat)
    (hG : ⇑G.toContinuousMap = g) (h : ∀ y, f (g y) = y) : IsConicallySmoothMap g :=
  hf.2.2.2.1 Y g ⟨G, hG⟩ ((funext h : f ∘ g = id) ▸ isConicallySmoothMap_id)

/-- An embedding carries the partition into strata to that of its image. -/
theorem strat_eq_iff_of_embedding {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothEmbedding f) (x x' : X.carrier) :
    Y.toStratifiedSpace.strat (f x) = Y.toStratifiedSpace.strat (f x') ↔
      X.toStratifiedSpace.strat x = X.toStratifiedSpace.strat x' := by
  obtain ⟨F, hF⟩ := hf.1.1
  refine ⟨fun h => le_antisymm (hf.2.2.1 x x' h.le) (hf.2.2.1 x' x h.ge), fun h => ?_⟩
  rw [← hF, F.comm, F.comm, h]

/-- An embedding has a monotone inverse between the strata that are met, for any poset of the
target. -/
theorem strat_le_iff_of_embedding {X Y : ConicallySmoothStratifiedSpace}
    {f : X.carrier → Y.carrier} (hf : IsConicallySmoothEmbedding f) (x x' : X.carrier)
    (h : Y.toStratifiedSpace.strat (f x) ≤ Y.toStratifiedSpace.strat (f x')) :
    X.toStratifiedSpace.strat x ≤ X.toStratifiedSpace.strat x' :=
  hf.2.2.1 x x' h

/-! ### Euclidean spaces -/

/-- The ball chart of a Euclidean space as a member of its atlas. -/
abbrev ball (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    BasicChart ConicallySmoothStructure (Conical.euclidean n).toStratifiedSpace :=
  BasicChart.mapStr (fun _ => toStructure 1) (Conical.ballChart n c r)

theorem ball_mem {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ball n c r ∈ (Conical.euclidean n).charts :=
  mem_image_of_mem _ ((Conical.exists_euclidean n).choose_spec ⟨c, r, hr, rfl⟩)

theorem mem_range_ball {n : ℕ} {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {p : EuclideanSpace ℝ (Fin n)} : p ∈ range (ball n c r).map ↔ p ∈ Metric.ball c r := by
  rw [← Conical.range_univBall c hr]
  exact ⟨fun ⟨x, hx⟩ => ⟨x.1, hx⟩, fun ⟨x, hx⟩ => ⟨(x, OpenCone.apex), hx⟩⟩

/-- The stratified map of a continuous map of Euclidean spaces. -/
def euclideanHom {m n : ℕ} (f : C(EuclideanSpace ℝ (Fin m), EuclideanSpace ℝ (Fin n))) :
    StratifiedHom (Conical.euclidean m).toStratifiedSpace.strat
      (Conical.euclidean n).toStratifiedSpace.strat :=
  ⟨f, ContinuousMap.id _, fun _ => rfl⟩

/-- Smooth maps are conically smooth. -/
theorem of_contDiff {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsConicallySmoothMap (X := Conical.euclidean m) (Y := Conical.euclidean n) f := by
  refine isConicallySmoothMap_of_cover (euclideanHom ⟨f, hf.continuous⟩) rfl
    fun (x : EuclideanSpace ℝ (Fin m)) => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    ((Metric.isOpen_ball (x := f x) (ε := 1)).preimage hf.continuous) x
      (Metric.mem_ball_self one_pos)
  have hmem : ∀ p, f (univBall x r p) ∈ Metric.ball (f x) 1 := fun p =>
    hsub (Conical.range_univBall x hr ▸ mem_range_self p)
  refine ⟨ball m x r, ball_mem x hr, ball n (f x) 1, ball_mem (f x) one_pos,
    (mem_range_ball hr).2 (Metric.mem_ball_self hr),
    fun z => ((univBall (f x) 1).symm (f (univBall x r z.1)), OpenCone.apex),
    funext fun z => (univBall (f x) 1).right_inv (univBall_target (f x) one_pos ▸ hmem z.1), ?_⟩
  have : IsEmpty (ball m x r).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (ball n (f x) 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine smoothOn_of_contDiffOn _ _ isOpen_univ ?_
  exact contDiffOn_univBall_symm.comp (hf.comp contDiff_univBall).contDiffOn fun p _ => hmem p

/-- Conically smooth maps of Euclidean spaces are smooth. -/
theorem contDiff_of_map {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : IsConicallySmoothMap (X := Conical.euclidean m) (Y := Conical.euclidean n) f) :
    ContDiff ℝ (⊤ : ℕ∞) f := by
  obtain ⟨F, hF⟩ := hf.1
  have hc : Continuous f := hF ▸ F.toContinuousMap.continuous
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1
    ((Metric.isOpen_ball (x := f x) (ε := 1)).preimage hc) x (Metric.mem_ball_self one_pos)
  let g : EuclideanSpace ℝ (Fin m) × OpenCone StratifiedSpace.empty.carrier →
      EuclideanSpace ℝ (Fin n) × OpenCone StratifiedSpace.empty.carrier :=
    fun z => ((univBall (f x) 1).symm (f (univBall x r z.1)), OpenCone.apex)
  have hmem : ∀ p, f (univBall x r p) ∈ Metric.ball (f x) 1 := fun p =>
    hsub (Conical.range_univBall x hr ▸ mem_range_self p)
  have hg : ∀ z, (ball n (f x) 1).map (g z) = f ((ball m x r).map z) := fun z =>
    (univBall (f x) 1).right_inv (univBall_target (f x) one_pos ▸ hmem z.1)
  have hs := hf.smoothOn (ball_mem x hr) (ball_mem (f x) one_pos) (g := g) fun z _ => hg z
  have huniv : (f ∘ (ball m x r).map) ⁻¹' range (ball n (f x) 1).map = univ :=
    eq_univ_of_forall fun z => ⟨g z, hg z⟩
  replace hs := hs.mono (huniv.symm ▸ Subset.rfl : univ ⊆ _)
  have : IsEmpty (ball m x r).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (ball n (f x) 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have hgd : ContDiff ℝ (⊤ : ℕ∞) fun p => (g (p, OpenCone.apex)).1 :=
    contDiffOn_univ.1 (contDiffOn_of_smoothOn isOpen_univ hs)
  refine ((((contDiff_univBall (c := f x) (r := (1 : ℝ))).comp hgd).comp_contDiffOn
    contDiffOn_univBall_symm).congr fun y hy => ?_).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (x := x) hr))
  show f y = univBall (f x) 1 ((univBall (f x) 1).symm (f (univBall x r ((univBall x r).symm y))))
  rw [(univBall x r).right_inv (univBall_target x hr ▸ hy),
    (univBall (f x) 1).right_inv (univBall_target (f x) one_pos ▸ hsub hy)]

/-- A manifold test: the absolute value is not conically smooth. -/
theorem not_abs : ¬ IsConicallySmoothMap (X := Conical.euclidean 1) (Y := Conical.euclidean 1)
    (fun p : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 1) |p 0|) := by
  intro h
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ =>
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (EuclideanSpace.single (0 : Fin 1)
          |(t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0|) :=
    (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp
      ((contDiff_of_map h).comp (contDiff_id.smul contDiff_const))
  refine not_differentiableAt_abs_zero
    ((hd.differentiable (by simp)).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))
  simp

/-- The map `p ↦ p³` of the line. -/
abbrev cube (p : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := (p 0) ^ 2 • p

theorem cube_smooth :
    IsConicallySmoothMap (X := Conical.euclidean 1) (Y := Conical.euclidean 1) cube :=
  of_contDiff (((EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.pow 2).smul contDiff_id)

/-- `p ↦ p³` is a homeomorphism and smooth, and no embedding: its inverse is not smooth. -/
theorem not_embedding_cube :
    ¬ IsConicallySmoothEmbedding (X := Conical.euclidean 1) (Y := Conical.euclidean 1) cube := by
  intro hf
  have hmono : StrictMono fun t : ℝ => t ^ 3 := Odd.strictMono_pow (by decide)
  have hsurj : Function.Surjective fun t : ℝ => t ^ 3 := by
    refine (continuous_pow 3).surjective (tendsto_pow_atTop three_ne_zero) ?_
    have h : Tendsto (fun t : ℝ => -(-t) ^ 3) atBot atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop three_ne_zero).comp tendsto_neg_atBot_atTop)
    exact h.congr fun t => by ring
  let c : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective _ hmono hsurj).toHomeomorph
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have he : ∀ p, cube p = e.symm (c (e p)) := fun p => by
    refine e.injective ?_
    rw [Homeomorph.apply_symm_apply]
    show ((p 0) ^ 2 • p) 0 = (p 0) ^ 3
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  let g := (e.trans (c.symm.trans e.symm))
  have hfg : ∀ q, cube (g q) = q := fun q => by simp [he, g]
  have hgf : ∀ p, g (cube p) = p := fun p => by simp [he, g]
  have hg := contDiff_of_map (isConicallySmoothMap_inverse hf
    (euclideanHom ⟨g, g.continuous⟩) rfl hfg)
  have hc : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 1) => (p 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) 0 := by
    simpa using ((EuclideanSpace.proj (0 : Fin 1) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt (x := 0)).pow 2
  have hd : HasFDerivAt cube (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 :=
    (hc.smul (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1)))).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp)
  have hcomp := ((hg.differentiable (by simp)).differentiableAt (x := cube 0)).hasFDerivAt.comp 0 hd
  rw [ContinuousLinearMap.comp_zero] at hcomp
  replace hcomp := hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun p => (hgf p).symm : id =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin 1))] _)
  have heq := DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id 0))
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 1) => p 0) heq

/-- So `p ↦ p³`, an open map, is no open embedding. -/
theorem not_openEmbedding_cube : ¬ IsConicallySmoothOpenEmbedding (X := Conical.euclidean 1)
    (Y := Conical.euclidean 1) cube :=
  fun h => not_embedding_cube h.1

/-- The cusp `t ↦ (t², t³)`. -/
abbrev cusp (p : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  (p 0 ^ 2) • EuclideanSpace.single 0 (1 : ℝ) + (p 0 ^ 3) • EuclideanSpace.single 1 (1 : ℝ)

/-- The cusp is no embedding: in no chart at its tip is its image a linear subspace. -/
theorem not_embedding_cusp :
    ¬ IsConicallySmoothEmbedding (X := Conical.euclidean 1) (Y := Conical.euclidean 2) cusp := by
  intro hf
  have hs := hf.2.2.2.2
  rw [IsStratifiedSubspace] at hs
  obtain ⟨ψ, hψ, V, Z, h0, -, hV, -⟩ :=
    hs (cusp (0 : EuclideanSpace ℝ (Fin 1))) ⟨(0 : EuclideanSpace ℝ (Fin 1)), rfl⟩
  have := Conical.isEmpty_link_euclidean hψ
  have hψe := (Conical.euclidean 2).str.isOpenEmbedding_map hψ
  have h00 : cusp 0 = 0 := by simp [cusp]
  let P : EuclideanSpace ℝ (Fin ψ.dim) → EuclideanSpace ℝ (Fin 2) :=
    fun v => ψ.map (v, OpenCone.apex)
  have hι' := Conical.identityChart_mem_euclidean 2
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := by
    have := Conical.contDiffOn_chart_lift contDiff_id hψ hι'
      (g := fun z => (ψ.map z, OpenCone.apex)) fun z _ => rfl
    exact contDiffOn_univ.1 (this.mono fun v _ => ⟨(ψ.map (v, OpenCone.apex), OpenCone.apex), rfl⟩)
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin ψ.dim) :=
    fun p => (Function.invFun ψ.map p).1
  have hQ : ContDiffOn ℝ (⊤ : ℕ∞) Q (range ψ.map) :=
    (Conical.contDiffOn_chart_lift contDiff_id hι' hψ
      (g := fun z => Function.invFun ψ.map z.1) fun z hz => Function.invFun_eq hz).mono
      fun p hp => hp
  have hQP : ∀ v, Q (P v) = v := fun v =>
    congrArg Prod.fst (hψe.injective (Function.invFun_eq ⟨_, rfl⟩) :
      Function.invFun ψ.map (ψ.map (v, OpenCone.apex)) = (v, OpenCone.apex))
  have hdQ : DifferentiableAt ℝ Q (P 0) :=
    (hQ.differentiableOn (by simp)).differentiableAt (hψe.isOpen_range.mem_nhds ⟨_, rfl⟩)
  have hdP : DifferentiableAt ℝ P 0 := (hP.differentiable (by simp)).differentiableAt
  have hinj : ∀ v, fderiv ℝ P 0 v = 0 → v = 0 := fun v hv => by
    have h := (hdQ.hasFDerivAt.comp 0 hdP.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (hQP w).symm :
        id =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin ψ.dim))] _)
    have := DFunLike.congr_fun (h.unique (hasFDerivAt_id 0)) v
    simpa [hv] using this.symm
  have hVz : ∀ v ∈ V, v = 0 := fun v hv => hinj v <| by
    have hmem : ∀ t : ℝ, ∃ u : EuclideanSpace ℝ (Fin 1), cusp u = P (t • v) := fun t =>
      (hV.symm ▸ ⟨V.smul_mem t hv, Or.inl rfl⟩ :
        ((t • v, OpenCone.apex) : EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) ∈
          ψ.map ⁻¹' range cusp)
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hd := hdP.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (zero_smul ℝ v).symm
    let w := fderiv ℝ P 0 v
    have hi : ∀ i : Fin 2, HasDerivAt (fun t : ℝ => P (t • v) i) (w i) 0 := fun i =>
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    have hP0 : P ((0 : ℝ) • v) = 0 := by
      rw [zero_smul]
      exact h0.trans h00
    have hx : ∀ t : ℝ, ∃ u : ℝ, P (t • v) 0 = u ^ 2 ∧ P (t • v) 1 = u ^ 3 := fun t => by
      obtain ⟨u, hu⟩ := hmem t
      exact ⟨u 0, by rw [← hu]; simp, by rw [← hu]; simp⟩
    have h₀ : w 0 = 0 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall fun t => by
      obtain ⟨u, hu, -⟩ := hx t
      show P ((0 : ℝ) • v) 0 ≤ P (t • v) 0
      rw [hu, hP0]
      simpa using sq_nonneg u) (hi 0)
    have h₁ : w 1 = 0 := by
      have hy := (hi 1).tendsto_slope_zero.pow 2
      have hx₀ := (((hi 0).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).mul ((hi 0).tendsto_slope_zero.pow 2)
      rw [h₀] at hx₀
      have he : (fun t : ℝ => (t⁻¹ • (P ((0 + t) • v) 1 - P ((0 : ℝ) • v) 1)) ^ 2) = fun t : ℝ =>
          P (t • v) 0 * (t⁻¹ • (P ((0 + t) • v) 0 - P ((0 : ℝ) • v) 0)) ^ 2 := funext fun t => by
        obtain ⟨u, hu, hu'⟩ := hx t
        rw [zero_add, hP0, hu, hu']
        simp
        ring
      rw [he] at hy
      simpa [hP0] using tendsto_nhds_unique hy hx₀
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hψe.isOpen_range.preimage
    (by fun_prop : Continuous cusp)) (0 : EuclideanSpace ℝ (Fin 1)) ⟨_, h0⟩
  let u : EuclideanSpace ℝ (Fin 1) := (r / 2) • EuclideanSpace.single 0 (1 : ℝ)
  obtain ⟨⟨z, c⟩, hz⟩ := hsub (show u ∈ Metric.ball 0 r by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single,
      Real.norm_of_nonneg (half_pos hr).le]
    simp [hr])
  have hzV := hV.le (show (z, c) ∈ ψ.map ⁻¹' range cusp from ⟨u, hz.symm⟩)
  obtain rfl := hVz z hzV.1
  obtain rfl : c = OpenCone.apex := (OpenCone.eq_apex_or_eq_mk c).resolve_right
    fun ⟨_, y, _, _⟩ => isEmptyElim y
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) (hz.symm.trans h0)
  simp [u, hr.ne'] at h

/-- The diffeomorphism of `ℝⁿ` with a ball is an open embedding. -/
theorem openEmbedding_ball (n : ℕ) :
    IsConicallySmoothOpenEmbedding (X := Conical.euclidean n) (Y := Conical.euclidean n)
      (univBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hemb := (univBall (0 : EuclideanSpace ℝ (Fin n)) 1).isOpenEmbedding
    (univBall_source _ _)
  refine isConicallySmoothOpenEmbedding_of_localInverse (of_contDiff contDiff_univBall)
    hemb (fun _ _ h => h)
    fun (x : EuclideanSpace ℝ (Fin n)) => ?_
  refine ⟨ball n x 1, ball_mem x one_pos, ball n 0 1, ball_mem 0 one_pos,
    {z | z.1 ∈ Metric.ball x 1}, fun z => ((univBall x 1).symm z.1, OpenCone.apex),
    Metric.isOpen_ball.preimage continuous_fst,
    ⟨(x, OpenCone.apex), Metric.mem_ball_self one_pos, rfl⟩,
    fun z hz => congrArg (univBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      ((univBall x 1).right_inv (univBall_target x one_pos ▸ hz)), ?_⟩
  have : IsEmpty (ball n x 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (ball n 0 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  exact smoothOn_of_contDiffOn _ _ (Metric.isOpen_ball.preimage continuous_fst)
    (contDiffOn_univBall_symm.congr fun p hp => rfl)

/-! ### A point of the line -/

/-! ### A point of the line -/

/-- The inclusion of a point into the line is an embedding which is not open. -/
theorem point_embedding :
    IsConicallySmoothEmbedding (X := Conical.finiteSet PUnit.{1}) (Y := Conical.euclidean 1)
        (fun _ : PUnit.{1} => (0 : EuclideanSpace ℝ (Fin 1))) ∧
      ¬ IsConicallySmoothOpenEmbedding (X := Conical.finiteSet PUnit.{1}) (Y := Conical.euclidean 1)
        (fun _ : PUnit.{1} => (0 : EuclideanSpace ℝ (Fin 1))) := by
  let pt : BasicChart ConicallySmoothStructure (Conical.finiteSet PUnit.{1}).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (Conical.pointChart PUnit.unit)
  have hpt : pt ∈ (Conical.finiteSet PUnit.{1}).charts :=
    mem_image_of_mem _ ((Conical.exists_finiteSet PUnit.{1}).choose_spec ⟨PUnit.unit, rfl⟩)
  have : IsEmpty pt.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty (ball 1 0 1).link.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨⟨isConicallySmoothMap_of_cover
      ⟨⟨fun _ : PUnit.{1} => (0 : EuclideanSpace ℝ (Fin 1)), continuous_const⟩,
        ContinuousMap.id _, fun _ => rfl⟩ rfl fun x =>
      ⟨pt, hpt, ball 1 0 1, ball_mem 0 one_pos, ⟨(0, OpenCone.apex), rfl⟩,
        fun _ => ((0 : EuclideanSpace ℝ (Fin 1)), OpenCone.apex),
        funext fun _ => univBall_apply_zero (0 : EuclideanSpace ℝ (Fin 1)) 1,
        smoothOn_of_contDiffOn _ _ isOpen_univ contDiffOn_const⟩,
    .of_subsingleton (X := PUnit.{1}) _,
    fun _ _ _ => le_rfl,
    fun W g ⟨G, hG⟩ _ => isConicallySmoothMap_of_cover G hG fun w => ?_,
    ?_⟩, fun h => ?_⟩
  · obtain ⟨τ, hτ, q, hq⟩ := W.str.exists_locus_chart w
    exact ⟨τ, hτ, pt, hpt, ⟨_, hq⟩, fun _ => (0, OpenCone.apex),
      funext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _,
      smoothOn_subsingleton (F := EuclideanSpace ℝ (Fin 0)) _ _ _ _⟩
  · rw [IsStratifiedSubspace]
    rintro _ ⟨_, rfl⟩
    refine ⟨ball 1 0 1, ball_mem 0 one_pos, ⊥, ∅,
      univBall_apply_zero (0 : EuclideanSpace ℝ (Fin 1)) 1, isClosed_empty, ?_,
      isStratifiedSubspace_of_isOpen isOpen_empty⟩
    ext ⟨z, c⟩
    have hc : c = OpenCone.apex := (OpenCone.eq_apex_or_eq_mk c).resolve_right
      fun ⟨_, y, _, _⟩ => isEmptyElim y
    subst hc
    constructor
    · rintro ⟨_, h⟩
      have h₁ : univBall (0 : EuclideanSpace ℝ (Fin 1)) 1 z =
          univBall (0 : EuclideanSpace ℝ (Fin 1)) 1 0 :=
        h.symm.trans (univBall_apply_zero (0 : EuclideanSpace ℝ (Fin 1)) 1).symm
      exact ⟨(univBall (0 : EuclideanSpace ℝ (Fin 1)) 1).injOn
        (univBall_source (0 : EuclideanSpace ℝ (Fin 1)) 1 ▸ mem_univ _)
        (univBall_source (0 : EuclideanSpace ℝ (Fin 1)) 1 ▸ mem_univ _) h₁, Or.inl rfl⟩
    · rintro ⟨h, -⟩
      obtain rfl : z = 0 := h
      exact ⟨PUnit.unit, (univBall_apply_zero (0 : EuclideanSpace ℝ (Fin 1)) 1).symm⟩
  · refine not_isOpen_singleton (0 : EuclideanSpace ℝ (Fin 1)) ?_
    have h' : IsOpen ((fun _ : PUnit.{1} => (0 : EuclideanSpace ℝ (Fin 1))) '' univ) :=
      h.2 univ isOpen_univ
    rwa [show (fun _ : PUnit.{1} => (0 : EuclideanSpace ℝ (Fin 1))) '' univ = {0} by simp] at h'

/-! ### Two points with two strata -/

open Conical in
/-- The identity of two points into ordered strata is conically smooth, keeps the strata apart and
has no stratified inverse. -/
theorem not_embedding_ordered :
    IsConicallySmoothMap (X := pointsApart) (Y := pointsOrdered) (fun b : Bool => b) ∧
      (∀ x x' : Bool, pointsOrdered.toStratifiedSpace.strat x =
          pointsOrdered.toStratifiedSpace.strat x' ↔
        pointsApart.toStratifiedSpace.strat x = pointsApart.toStratifiedSpace.strat x') ∧
      ¬ IsConicallySmoothEmbedding (X := pointsApart) (Y := pointsOrdered)
        (fun b : Bool => b) := by
  refine ⟨isConicallySmoothMap_of_cover pointsHom rfl fun (b : Bool) => ?_, fun x x' => ?_,
    fun h => ?_⟩
  · obtain ⟨φ, hφ, hd, hl, hm⟩ := exists_pointChart_apart b
    obtain ⟨ψ, hψ, hd', hl', hm'⟩ := exists_pointChart_ordered b
    have : Subsingleton (EuclideanSpace ℝ (Fin ψ.dim)) := by rw [hd']; infer_instance
    exact ⟨φ, hφ, ψ, hψ, ⟨(0, OpenCone.apex), hm _⟩, fun _ => (0, OpenCone.apex),
      funext fun z => (hm' _).trans (hm z).symm, smoothOn_subsingleton _ _ _ _⟩
  · exact ⟨fun e => by
      obtain rfl : x = x' := congrArg WithUpper.ofUpper e
      rfl, fun e => congrArg (fun a : Antichain₂ => WithUpper.toUpper a.1.1)
        (congrArg WithUpper.ofUpper e)⟩
  · have := h.2.2.1 false true (show false ≤ true from Bool.false_le _)
    exact Bool.false_ne_true (congrArg (fun a : Antichain₂ => a.1.1)
      (antichain₂_eq_of_le (show apart false ≤ apart true from this)))

open Conical in
/-- The identity of two points from incomparable strata to incomparable strata is an embedding,
also when the target has a further stratum below both, without points, so that the identity of the
target is no stratified map to the source. -/
theorem embedding_forked :
    IsConicallySmoothEmbedding (X := pointsApart) (Y := pointsForked) (fun b : Bool => b) := by
  refine ⟨isConicallySmoothMap_of_cover forkedHom rfl fun (b : Bool) => ?_, IsEmbedding.id,
    fun (x : Bool) (x' : Bool) h => ?_, fun W g hG _ => isConicallySmoothMap_iff_smoothOn.2
      ⟨hG, fun φ hφ ψ hψ k hk => ?_⟩, ?_⟩
  · obtain ⟨φ, hφ, hd, hl, hm⟩ := exists_pointChart_apart b
    obtain ⟨ψ, hψ, hd', hl', hm'⟩ := exists_pointChart_forked b
    have : Subsingleton (EuclideanSpace ℝ (Fin ψ.dim)) := by rw [hd']; infer_instance
    exact ⟨φ, hφ, ψ, hψ, ⟨(0, OpenCone.apex), hm _⟩, fun _ => (0, OpenCone.apex),
      funext fun z => (hm' _).trans (hm z).symm, smoothOn_subsingleton _ _ _ _⟩
  · obtain ⟨h₁, h₂⟩ : x ≤ x' ∧ (!x) ≤ (!x') := h
    obtain rfl : x = x' := by revert h₁ h₂; cases x <;> cases x' <;> decide
    exact le_rfl
  · have : IsEmpty ψ.link.carrier := isEmpty_link (K := Bool) ψ.map
      (pointsApart.str.isOpenEmbedding_map hψ).injective
    have : Subsingleton (EuclideanSpace ℝ (Fin ψ.dim)) := by
      have hfin : Finite (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
        Finite.of_injective (β := Bool) ψ.map (pointsApart.str.isOpenEmbedding_map hψ).injective
      by_contra hn
      rw [not_subsingleton_iff_nontrivial] at hn
      have : Infinite (EuclideanSpace ℝ (Fin ψ.dim)) := Module.Free.infinite ℝ _
      have : Infinite (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
        Infinite.of_injective (fun p => (p, OpenCone.apex)) fun _ _ e => congrArg Prod.fst e
      exact not_finite (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier)
    exact smoothOn_subsingleton _ _ _ _
  · rw [IsStratifiedSubspace]
    intro (y : Bool) _
    obtain ⟨ψ, hψ, hd, hl, hm⟩ := exists_pointChart_forked y
    have : Subsingleton (EuclideanSpace ℝ (Fin ψ.dim)) := by rw [hd]; infer_instance
    refine ⟨ψ, hψ, ⊤, ∅, hm _, isClosed_empty, ?_,
      by rw [IsStratifiedSubspace]; exact fun _ h => h.elim⟩
    ext z
    exact ⟨fun _ => ⟨trivial, Or.inl (Subsingleton.elim _ _)⟩, fun _ => ⟨ψ.map z, rfl⟩⟩

/-! ### The cone-locus -/

/-- The map `t ↦ √t` of the half-line. -/
def sqrtMap (c : OpenCone PUnit.{1}) : OpenCone PUnit.{1} :=
  OpenCone.mk (NNReal.sqrt (OpenCone.radius c)) PUnit.unit

theorem sqrtMap_apex : sqrtMap OpenCone.apex = OpenCone.apex :=
  OpenCone.mk_eq_apex_iff.2 (by simp)

/-- The stratified map `t ↦ √t` of the half-line. -/
theorem exists_sqrtHom : ∃ F : StratifiedHom
    (Conical.coneFiniteSet PUnit.{1}).toStratifiedSpace.strat
    (Conical.coneFiniteSet PUnit.{1}).toStratifiedSpace.strat, ⇑F.toContinuousMap = sqrtMap := by
  refine ⟨⟨⟨sqrtMap, OpenCone.continuous_mk.comp ((NNReal.continuous_sqrt.comp
    OpenCone.continuous_radius).prodMk continuous_const)⟩, ContinuousMap.id _, fun c => ?_⟩, rfl⟩
  show (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat (sqrtMap c) =
    (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat c
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, u, ht, rfl⟩
  · rw [sqrtMap_apex]
  · show (if NNReal.sqrt (OpenCone.radius (OpenCone.mk t u)) = 0 then _ else _) =
      if t = 0 then _ else _
    rw [OpenCone.radius_mk, if_neg (NNReal.sqrt_pos.2 ht).ne', if_neg ht.ne']

/-- The square root is a stratified self-map of the half-line which is not conically smooth: its
quotient along the cone-locus diverges. -/
theorem not_sqrt : ¬ IsConicallySmoothMap (X := Conical.coneFiniteSet PUnit.{1})
    (Y := Conical.coneFiniteSet PUnit.{1}) sqrtMap := by
  intro hf
  let φ : BasicChart ConicallySmoothStructure
      (Conical.coneFiniteSet PUnit.{1}).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 2) (Conical.coneBallChart PUnit.{1} 1)
  have hφ : φ ∈ (Conical.coneFiniteSet PUnit.{1}).charts := mem_image_of_mem _
    ((Conical.exists_coneFiniteSet PUnit.{1}).choose_spec (Or.inl ⟨1, one_pos, rfl⟩))
  let g : EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} →
      EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} :=
    fun x => (x.1, Conical.expand 1 (sqrtMap (Conical.shrink 1 x.2)))
  have hlt : ∀ c : OpenCone PUnit.{1},
      (OpenCone.radius (sqrtMap (Conical.shrink 1 c)) : ℝ) < 1 := fun c => by
    have := Conical.radius_shrink_lt one_pos c
    rw [sqrtMap, OpenCone.radius_mk, Real.coe_sqrt]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using this)
  have hg : ∀ x, φ.map (g x) = sqrtMap (φ.map x) := fun x => Conical.shrink_expand (hlt x.2)
  have hs := hf.smoothOn hφ hφ (g := g) fun x _ => hg x
  obtain ⟨W, hW, h0W, hk⟩ := hs.exists_along 0 ⟨g (0, OpenCone.apex), hg _⟩
    (show Conical.expand 1 (sqrtMap (Conical.shrink 1 (OpenCone.apex : OpenCone PUnit.{1}))) = _ by
      rw [Conical.shrink_apex, sqrtMap_apex, Conical.expand_apex]
      rfl)
  obtain ⟨-, -, Dg, -, hD⟩ := hk 1
  let x : (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0)) × OpenCone PUnit.{1} :=
    ((0, 0), OpenCone.mk 1 PUnit.unit)
  have hx : (x.1.1, (OpenCone.apex : OpenCone PUnit.{1})) ∈
      (sqrtMap ∘ φ.map) ⁻¹' range φ.map ∩ W := ⟨⟨g (0, OpenCone.apex), hg _⟩, h0W⟩
  obtain ⟨-, hlim⟩ := hD x hx
  have hι : Tendsto (fun t : ℝ≥0 => (t, x)) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (0, x) {q | 0 < q.1 ∧ (q.2.1.1, (OpenCone.apex : OpenCone PUnit.{1})) ∈
        (sqrtMap ∘ φ.map) ⁻¹' range φ.map ∩ W ∧
          coneRay q ∈ (sqrtMap ∘ φ.map) ⁻¹' range φ.map ∩ W}) := by
    have h₁ : Tendsto (fun t : ℝ≥0 => (t, x)) (nhdsWithin 0 (Ioi 0)) (nhds (0, x)) :=
      ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨h₁, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      ((tendsto_coneRay x).comp h₁).eventually_mem (hW.mem_nhds h0W)] with t ht htW
    exact ⟨ht, hx, ⟨g (coneRay (t, x)), hg _⟩, htW⟩
  have hrad := ((NNReal.continuous_coe.comp
    (OpenCone.continuous_radius.comp continuous_snd)).tendsto _).comp (hlim.comp hι)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = OpenCone.radius (Dg x).2 + 1 := ⟨_, rfl⟩
  have hev := hrad.eventually (eventually_lt_nhds (show _ < M by rw [hM]; exact lt_add_one _))
  have hsmall : ∀ᶠ t : ℝ≥0 in nhdsWithin 0 (Ioi 0), (M + 1) ^ 2 * (t : ℝ) * (1 + t) < 1 := by
    refine (((continuous_const.mul NNReal.continuous_coe).mul
      (continuous_const.add NNReal.continuous_coe)).tendsto' (0 : ℝ≥0) 0 (by simp)).mono_left
        nhdsWithin_le_nhds |>.eventually (eventually_lt_nhds one_pos)
  obtain ⟨t, ht, hlt', ht'⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ≥0)) (s := Ioi 0)).and (hev.and hsmall)).exists
  have ht0 : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  let s : ℝ := Real.sqrt (t / (1 + t))
  have hs1 : s < 1 := (Real.sqrt_lt' one_pos).2 (by
    rw [one_pow, div_lt_one (by positivity)]
    linarith)
  have hval : (OpenCone.radius (coneQuotient g (t, x)).2 : ℝ) = (t : ℝ)⁻¹ * (s / (1 - s)) := by
    have h2 : (OpenCone.radius (OpenCone.scale t (OpenCone.mk 1 PUnit.unit)) : ℝ) = t := by simp
    have h3 : (OpenCone.radius (sqrtMap (Conical.shrink 1
        (OpenCone.scale t (OpenCone.mk 1 PUnit.unit)))) : ℝ) = s := by
      rw [sqrtMap, OpenCone.radius_mk, Real.coe_sqrt, Conical.radius_shrink one_pos, h2, one_mul]
    show (OpenCone.radius (OpenCone.scale t⁻¹ (Conical.expand 1 (sqrtMap (Conical.shrink 1
      (OpenCone.scale t (OpenCone.mk 1 PUnit.unit)))))) : ℝ) = _
    rw [OpenCone.radius_scale, NNReal.coe_mul, NNReal.coe_inv,
      Conical.radius_expand (h3.symm ▸ hs1), h3]
  have hbound : (OpenCone.radius (coneQuotient g (t, x)).2 : ℝ) < M := hlt'
  rw [hval, inv_mul_lt_iff₀ ht0, div_lt_iff₀ (sub_pos.2 hs1)] at hbound
  have hsq : s ^ 2 * (1 + t) = t := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hle : s ≤ t * M := hbound.le.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have h4 : (t : ℝ) ≤ (t * M) ^ 2 * (1 + t) := by
    refine hsq.ge.trans ?_
    gcongr
  have h5 : 0 ≤ (2 * M + 1) * ((t : ℝ) * (1 + t)) := by positivity
  nlinarith

/-- The map `t ↦ t √t` of the half-line. -/
def threeHalvesMap (c : OpenCone PUnit.{1}) : OpenCone PUnit.{1} :=
  OpenCone.scale (NNReal.sqrt (OpenCone.radius c)) c

/-- The map `t ↦ t √t` of the half-line is conically smooth, though not twice differentiable in
the radius: at the cone point only the rescaled limit matters. -/
theorem threeHalves_smooth : IsConicallySmoothMap (X := Conical.coneFiniteSet PUnit.{1})
    (Y := Conical.coneFiniteSet PUnit.{1}) threeHalvesMap := by
  have hm := Conical.identityChart_mem_coneFiniteSet PUnit.{1}
  have hc : Continuous threeHalvesMap := Conical.continuous_scale₂.comp
    ((NNReal.continuous_sqrt.comp OpenCone.continuous_radius).prodMk continuous_id)
  refine isConicallySmoothMap_of_cover (X := Conical.coneFiniteSet PUnit.{1})
    (Y := Conical.coneFiniteSet PUnit.{1})
    ⟨⟨threeHalvesMap, hc⟩, ContinuousMap.id _, fun c => ?_⟩ rfl fun x =>
      ⟨_, hm, _, hm, ⟨(0, x), rfl⟩, fun z => (z.1, threeHalvesMap z.2), rfl, ?_⟩
  · show (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat (threeHalvesMap c) =
      (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat c
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, u, ht, rfl⟩
    · exact congrArg _ (OpenCone.scale_apex _)
    · show (if NNReal.sqrt (OpenCone.radius (OpenCone.mk t u)) * t = 0 then _ else _) =
        if t = 0 then _ else _
      rw [OpenCone.radius_mk, if_neg (mul_pos (NNReal.sqrt_pos.2 ht) ht).ne', if_neg ht.ne']
  · have : CompactSpace (Conical.finiteStratifiedSpace PUnit.{1}).carrier :=
      inferInstanceAs (CompactSpace PUnit.{1})
    refine Conical.smoothOn_radial _ (S := univ) (q := fun r => NNReal.sqrt r) isOpen_univ
      NNReal.continuous_sqrt.continuousOn
      (fun r _ hr => (NNReal.sqrt_pos.2 (pos_iff_ne_zero.2 hr)).ne')
      (ContDiff.contDiffOn ?_) (mapsTo_univ _ _)
    have h : (fun s : ℝ => Real.log ((NNReal.sqrt (Real.toNNReal (Real.exp s)) : ℝ) * Real.exp s)) =
        fun s => s / 2 + s := by
      funext s
      rw [Real.coe_sqrt, Real.coe_toNNReal _ (Real.exp_pos s).le,
        Real.log_mul (Real.sqrt_ne_zero'.2 (Real.exp_pos s)) (Real.exp_pos s).ne',
        Real.log_sqrt (Real.exp_pos s).le, Real.log_exp]
    rw [h]
    exact (contDiff_id.div_const 2).add contDiff_id

/-! ### Away from the cone-locus -/

/-- The chart of the half-line by the identity. -/
abbrev halfLineChart : BasicChart ConicallySmoothStructure
    (Conical.coneFiniteSet PUnit.{1}).toStratifiedSpace :=
  ⟨0, Conical.finiteStratifiedSpace PUnit.{1}, toStructure 2 (Conical.finiteLink₂ PUnit.{1}),
    fun z => z.2⟩

/-- The map of the half-line which is `t` up to `1` and `t²` from there on. -/
def kinkMap (c : OpenCone PUnit.{1}) : OpenCone PUnit.{1} :=
  OpenCone.scale (max 1 (OpenCone.radius c)) c

/-- The kink lies off the end of the half-line: in the chart by the identity the map is `C^k`
along the cone-locus for every `k`, and fails to be conically smooth only away from it. -/
theorem kink_along_not_away :
    (∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin 0)) (EuclideanSpace ℝ (Fin 0)) univ
      fun z : EuclideanSpace ℝ (Fin 0) × OpenCone PUnit.{1} => (z.1, kinkMap z.2)) ∧
    ∀ η ∈ halfLineChart.str.charts, ¬ conicallySmoothLevel.SmoothOn η.str halfLineChart.str
      (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin η.dim)) (EuclideanSpace ℝ (Fin 0)) univ
      fun z => ((η.coneChart (EuclideanSpace ℝ (Fin 0)) z).1,
        kinkMap (η.coneChart (EuclideanSpace ℝ (Fin 0)) z).2) := by
  refine ⟨fun k => Conical.along_radial (q := fun r => max 1 r) (S := univ)
    (continuous_const.max continuous_id).continuousOn (mapsTo_univ _ _), fun η hη h => ?_⟩
  have : IsEmpty η.link.carrier := Conical.isEmpty_link_of_mem (K := PUnit.{1}) hη
  rw [ConicalLevel.SmoothOn.eq_1] at h
  let l : (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin η.dim)) × OpenCone η.link.carrier →
      (EuclideanSpace ℝ (Fin 0) × ℝ × EuclideanSpace ℝ (Fin η.dim)) × OpenCone η.link.carrier :=
    fun z => ((0, z.1.2.1 + max 0 z.1.2.1, 0), OpenCone.apex)
  have hl : ∀ z, η.coneChart (EuclideanSpace ℝ (Fin 0)) (l z) =
      ((η.coneChart (EuclideanSpace ℝ (Fin 0)) z).1,
        kinkMap (η.coneChart (EuclideanSpace ℝ (Fin 0)) z).2) := fun z => by
    refine Prod.ext (Subsingleton.elim _ _) ?_
    show OpenCone.mk (Real.toNNReal (Real.exp (z.1.2.1 + max 0 z.1.2.1))) PUnit.unit =
      OpenCone.scale (max 1 (OpenCone.radius (OpenCone.mk (Real.toNNReal (Real.exp z.1.2.1)) PUnit.unit)))
        (OpenCone.mk (Real.toNNReal (Real.exp z.1.2.1)) PUnit.unit)
    have h₁ : max 1 (Real.toNNReal (Real.exp z.1.2.1)) =
        Real.toNNReal (Real.exp (max 0 z.1.2.1)) := by
      rw [Real.exp_monotone.map_max, Real.exp_zero, Real.toNNReal_monotone.map_max, Real.toNNReal_one]
    rw [OpenCone.radius_mk, OpenCone.scale_mk, h₁, ← Real.toNNReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, add_comm]
  have hs := h.2.2.2 η hη l fun z _ => hl z
  rw [show univ ∩ _ ⁻¹' range (η.coneChart (EuclideanSpace ℝ (Fin 0))) = univ from
    eq_univ_of_forall fun z => ⟨trivial, l z, hl z⟩] at hs
  have hd : ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => s + max 0 s :=
    (contDiffOn_univ.1 (contDiffOn_of_smoothOn isOpen_univ hs)).snd.fst.comp
      (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const) :
        ContDiff ℝ (⊤ : ℕ∞) fun s : ℝ => ((0 : EuclideanSpace ℝ (Fin 0)), s,
          (0 : EuclideanSpace ℝ (Fin η.dim))))
  refine not_differentiableAt_abs_zero ((((hd.differentiable (by simp)).const_mul 2).sub
    (differentiable_id.const_mul 3)).differentiableAt.congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_))
  show |s| = 2 * (s + max 0 s) - 3 * s
  rw [max_def]
  split_ifs with hs0
  · rw [abs_of_nonneg hs0]
    ring
  · rw [abs_of_neg (not_le.1 hs0)]
    ring

/-- So the map is not conically smooth. -/
theorem not_kink : ¬ IsConicallySmoothMap (X := Conical.coneFiniteSet PUnit.{1})
    (Y := Conical.coneFiniteSet PUnit.{1}) kinkMap := by
  intro hf
  have hm := Conical.identityChart_mem_coneFiniteSet PUnit.{1}
  obtain ⟨η, hη, -⟩ := halfLineChart.str.exists_mem_range_map PUnit.unit
  refine kink_along_not_away.2 η hη ?_
  have h := (hf.2 _ hm _ hm (fun p => ⟨0, ?_⟩) (fun z => (z.1, kinkMap z.2)) fun _ _ => rfl).2.2 η hη
  · exact h.mono fun z _ => ⟨(0, kinkMap (η.coneChart (EuclideanSpace ℝ (Fin 0)) z).2), rfl⟩
  · exact (OpenCone.scale_apex _).symm

/-! ### Legs -/

/-- The map of cones on finite sets collapsing to the leg over `a`. -/
def legMap {K L : Type} [TopologicalSpace K] (a : L) (c : OpenCone K) : OpenCone L :=
  OpenCone.mk (OpenCone.radius c) a

theorem legMap_smooth {K L : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    [TopologicalSpace L] [DiscreteTopology L] [Finite L] (a : L) :
    IsConicallySmoothMap (X := Conical.coneFiniteSet K) (Y := Conical.coneFiniteSet L)
      (legMap a) := by
  refine isConicallySmoothMap_of_cover (X := Conical.coneFiniteSet K)
    (Y := Conical.coneFiniteSet L)
    ⟨⟨legMap a, OpenCone.continuous_mk.comp
      (OpenCone.continuous_radius.prodMk continuous_const)⟩, ContinuousMap.id _, fun c => ?_⟩ rfl
    fun x => ⟨_, Conical.identityChart_mem_coneFiniteSet K, _,
      Conical.identityChart_mem_coneFiniteSet L, ⟨(0, x), rfl⟩,
      fun z => (z.1, OpenCone.mk (OpenCone.radius z.2) a), rfl,
      Conical.smoothOn_constLink (K := K) (L := L) a isOpen_univ⟩
  show (Conical.finiteStratifiedSpace L).openConeStrat (legMap a c) =
    (Conical.finiteStratifiedSpace K).openConeStrat c
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, u, ht, rfl⟩
  · rw [legMap, OpenCone.radius_apex, OpenCone.mk_zero]
    rfl
  · show (if OpenCone.radius (OpenCone.mk t u) = 0 then _ else _) = if t = 0 then _ else _
    rw [OpenCone.radius_mk, if_neg ht.ne']

/-- The half-line is embedded as one leg of the stratified line: a proper cone in a singular
chart, which is not open. -/
theorem leg_embedding :
    IsConicallySmoothEmbedding (X := Conical.coneFiniteSet PUnit.{1})
        (Y := Conical.coneFiniteSet Bool) (legMap true) ∧
      ¬ IsOpenMap (legMap true : OpenCone PUnit.{1} → OpenCone Bool) := by
  have hf := legMap_smooth (K := PUnit.{1}) (L := Bool) true
  have hr := legMap_smooth (K := Bool) (L := PUnit.{1}) PUnit.unit
  obtain ⟨F, hF⟩ := hf.1
  have hinv : ∀ c : OpenCone PUnit.{1}, legMap PUnit.unit (legMap true c) = c := fun c => by
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, u, -, rfl⟩ <;>
      simp [legMap, OpenCone.mk_zero]
  refine ⟨⟨hf, Function.LeftInverse.isEmbedding hinv
      (OpenCone.continuous_mk.comp (OpenCone.continuous_radius.prodMk continuous_const))
      (OpenCone.continuous_mk.comp (OpenCone.continuous_radius.prodMk continuous_const)),
    fun x x' h => ?_,
    fun W g _ hg => funext (fun w => hinv (g w)) ▸ hr.comp hg, ?_⟩, fun h => ?_⟩
  · suffices key : ∀ c, (Conical.finiteStratifiedSpace Bool).openConeStrat (legMap true c) =
        (Conical.finiteStratifiedSpace PUnit.{1}).openConeStrat c by
      exact (key x).ge.trans (h.trans (key x').le)
    intro c
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, u, ht, rfl⟩
    · rw [legMap, OpenCone.radius_apex, OpenCone.mk_zero]
      rfl
    · show (if OpenCone.radius (OpenCone.mk t u) = 0 then _ else _) = if t = 0 then _ else _
      rw [OpenCone.radius_mk, if_neg ht.ne']
  · rw [IsStratifiedSubspace]
    rintro _ ⟨x, rfl⟩
    rcases OpenCone.eq_apex_or_eq_mk (X := PUnit.{1}) x with rfl | ⟨t, u, ht, rfl⟩
    · refine ⟨_, Conical.identityChart_mem_coneFiniteSet Bool, ⊤, {true},
        (OpenCone.mk_eq_apex_iff.2 OpenCone.radius_apex).symm, isClosed_discrete _, ?_,
        isStratifiedSubspace_of_isOpen (isOpen_discrete _)⟩
      ext ⟨z, c⟩
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨trivial, Or.inr ⟨OpenCone.radius w, trivial, true, rfl, rfl⟩⟩
      · rintro ⟨-, rfl | ⟨s, -, _, rfl, rfl⟩⟩
        · exact ⟨OpenCone.apex, OpenCone.mk_eq_apex_iff.2 OpenCone.radius_apex⟩
        · exact ⟨OpenCone.mk s PUnit.unit, by simp [legMap]; rfl⟩
    · let N : Set (OpenCone Bool) :=
        {c | ∃ s y, 0 < s ∧ y ∈ ({true} : Set Bool) ∧ c = OpenCone.mk s y}
      have hN : IsOpen N := OpenCone.isOpen_sector (isOpen_discrete _)
      have hxN : legMap true (OpenCone.mk t u) ∈ N :=
        ⟨t, true, ht, rfl, by simp [legMap]⟩
      obtain ⟨τ, hτ, p, hp⟩ :=
        (Conical.coneFiniteSet Bool).str.exists_locus_chart (legMap true (OpenCone.mk t u))
      obtain ⟨ψ, hψ, hψp, hψs⟩ :=
        (Conical.coneFiniteSet Bool).str.exists_chart_subset hτ p hN (hp.symm ▸ hxN)
      refine ⟨ψ, hψ, ⊤, univ, hψp.trans hp, isClosed_univ, ?_, isStratifiedSubspace_univ _⟩
      ext ⟨z, c⟩
      refine ⟨fun _ => ⟨trivial, ?_⟩, fun _ => ?_⟩
      · rcases OpenCone.eq_apex_or_eq_mk c with h | ⟨s, y, -, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨s, trivial, y, trivial, h.symm⟩
      · obtain ⟨s, y, -, rfl, h⟩ := hψs (mem_range_self (z, c))
        refine ⟨OpenCone.mk s PUnit.unit, Eq.trans ?_ h.symm⟩
        simp [legMap]
        rfl
  · obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ≥0, s ≠ 0 ∧
        OpenCone.mk s false ∈ range (legMap true : OpenCone PUnit.{1} → OpenCone Bool) := by
      have hmem : ((0 : ℝ≥0), false) ∈ (fun p : ℝ≥0 × Bool => OpenCone.mk p.1 p.2) ⁻¹'
          range (legMap true : OpenCone PUnit.{1} → OpenCone Bool) :=
        ⟨OpenCone.apex, by simp [legMap, OpenCone.mk_zero]⟩
      have ho := (h.isOpen_range.preimage OpenCone.continuous_mk).preimage
        (continuous_id.prodMk continuous_const : Continuous fun s : ℝ≥0 => (s, false))
      obtain ⟨s, hs, hs0⟩ := (Filter.Eventually.and
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)) (ho.mem_nhds hmem))
        self_mem_nhdsWithin).exists
      exact ⟨s, (ne_of_gt hs0 :), hs⟩
    obtain ⟨w, hw⟩ := hs'
    rcases OpenCone.mk_eq_mk_iff.1 hw with ⟨-, h'⟩ | ⟨h0, h1⟩
    · exact Bool.true_eq_false ▸ h'
    · exact hs h1

end ConicalMapTest

end Topology

end
