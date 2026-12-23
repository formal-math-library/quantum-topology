/-
Tests for the smooth part of the propagator of perturbative Chern-Simons theory on the diagonal.
-/
import Canon.Lemmas.FurtherNotions.SelfLoops.EdgeForm
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DiagonalPart
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarDirections
import Canon.Lemmas.StatementNotions.AxelrodSinger.PolarSmoothPart
import Canon.Lemmas.StatementNotions.AxelrodSinger.SmoothPartClosed
import Canon.Lemmas.StatementNotions.AxelrodSinger.SmoothPartLimit
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalInvariance
import Canon.StatementNotions.SmoothPartOnDiagonal

/-!
# Tests for the smooth part on the diagonal

The smooth parts of a propagator are the sums of one of them and of the real two-forms times the
inner product, and near the diagonal the propagator tends to its smooth part up to a multiple of the
inner product.  Around an acyclic flat connection on a framed manifold every metric has a propagator
with a closed smooth part, antisymmetric in the indices.

Over the quotient of the three-sphere by the group of the eight quaternions `±1, ±i, ±j, ±k` the
smooth parts are the real two-forms times the inner product; over the quotients by some larger
groups zero is no smooth part.  The zero form is not a propagator and has no smooth part.

The form on an edge from a vertex to itself is `ρ_ab T_a ∧ T_b` for every smooth part `ρ` and every
orthonormal basis `T`; a propagator has exactly one.  It is zero over the first quotient, and not
over some of the others.
-/

noncomputable section

namespace StatementNotions.SmoothPartOnDiagonalSanity

set_option maxSynthPendingDepth 3

open Filter Gauge Gauge.AxelrodSinger Manifold Module MulOpposite
open scoped Manifold ContDiff Quaternion Topology

/-- Three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

variable (P E) in
/-- The two-forms on the pairs of points of `M` with values in `ad P ⊠ ad P`. -/
abbrev PairForm : Type :=
  P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)

variable (P E) in
/-- The two-forms on `M` with values in `ad P ⊗ ad P`. -/
abbrev DiagonalForm : Type :=
  P.E → R3 [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)

variable {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {L : PairForm E P} {ρ ρ' : DiagonalForm E P}

/-! ### Properties -/

/-- The antisymmetric part of a bilinear form. -/
def antisymmPart (A : E →L[ℝ] E →L[ℝ] ℝ) (ξ ζ : E) : ℝ :=
  (A ξ ζ - A ζ ξ) / 2

/-- The tangent vector of `M × M` at `(x, y)` whose two components are the vector `v` in the chart
at `x`. -/
def diagonalVector (x y : M) (v : R3) : R3 × R3 :=
  (v, tangentCoordChange (𝓡 3) x y y v)

/-- Property: on vectors tangent to the diagonal the part of the propagator antisymmetric in the
indices tends to that of the smooth part. -/
theorem tendsto_antisymmPart (h : HasSmoothPartOnDiagonal Θ B L ρ) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) (v w : R3) (ξ ζ : E) :
    Tendsto
      (fun y => antisymmPart (L (s x) (s y) ![diagonalVector x y v, diagonalVector x y w]) ξ ζ)
      (𝓝[≠] x) (𝓝 (antisymmPart (ρ (s x) ![v, w]) ξ ζ)) := by
  obtain ⟨_, _, _, _, hL⟩ := h.1
  exact AxelrodSinger.tendsto_antisymm_smoothPart h hL.1.1.eq hs hx v w ξ ζ

/-- The basis `T` is orthonormal for the form `B`. -/
def IsOrthonormal (B : LinearMap.BilinForm ℝ E) {N : ℕ} (T : Basis (Fin N) ℝ E) : Prop :=
  ∀ a b, B (T a) (T b) = if a = b then 1 else 0

/-- The value of the propagator at the point `x` and the point `x + r u`, on the vectors that move
both points by `v` and by `w`, in the chart at `x`. -/
def radialValue (L : PairForm E P) (s : M → P.E) (x : M) (u v w : R3) (r : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  polarPullback x (kernelSectionForm L s s) (extChartAt (𝓡 3) x x, r, u) ![(v, 0, 0), (w, 0, 0)]

/-- Property: in an orthonormal basis of the Lie algebra the components of the propagator tend, as
the second point tends to the first from the direction `u`, to those of the smooth part plus a
multiple of the identity matrix. -/
theorem exists_tendsto_component (h : HasSmoothPartOnDiagonal Θ B L ρ) {N : ℕ}
    {T : Basis (Fin N) ℝ E} (hT : IsOrthonormal B T) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) {u : R3} (hu : u ≠ 0) (v w : R3) :
    ∃ c : ℝ, ∀ a b, Tendsto (fun r => radialValue L s x u v w r (T a) (T b)) (𝓝[>] 0)
      (𝓝 ((if a = b then c else 0) + ρ (s x) ![v, w] (T a) (T b))) := by
  obtain ⟨μ, -, h⟩ := h.2.2 x
  obtain ⟨-, F, hF, hF', hface⟩ := h U s hs
  have h0 : (extChartAt (𝓡 3) x x, 0, u) ∈ chartPairDomain x U := by
    simpa [chartPairDomain, chartPair, polarMap, hu] using hx
  refine ⟨μ (extChartAt (𝓡 3) x x, u) ![(v, 0), (w, 0)], fun a b => ?_⟩
  have h1 := hface _ _ (AxelrodSinger.mem_pairDomain_iff.2 ⟨h0, le_rfl⟩) (v, 0) (w, 0) (T a) (T b)
  rw [hT, AxelrodSinger.formInChartB_self (fun x => ρ (s x)), mul_ite, mul_one, mul_zero] at h1
  have h2 : Continuous fun A : PolarSpace [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) =>
      A ![(v, 0, 0), (w, 0, 0)] (T a) (T b) :=
    ((ContinuousAlternatingMap.apply ℝ _ _ _).continuous.clm_apply continuous_const).clm_apply
      continuous_const
  exact ((h2.tendsto _).comp (AxelrodSinger.tendsto_polarExtension hs.1
    (hF.continuousOn.mono fun q => AxelrodSinger.mem_pairDomain_iff.2)
    (fun q hq h => hF' q (AxelrodSinger.mem_pairDomain_iff.2 ⟨hq, h.le⟩) h) h0)).mono_right
      (congrArg 𝓝 h1).le

/-- Non-example: for a bilinear form that is not positive there are no smooth parts. -/
theorem not_hasSmoothPartOnDiagonal_of_nonpos {ξ : E} (hξ : ξ ≠ 0) (h : B ξ ξ ≤ 0) :
    ¬ HasSmoothPartOnDiagonal Θ B L ρ := by
  rintro ⟨⟨_, _, _, _, hL⟩, -⟩
  exact (hL.1.2.1 ξ hξ).not_ge h

variable [FiniteDimensional ℝ E]

/-- A real two-form times the inner product can be added to a smooth part. -/
theorem hasSmoothPartOnDiagonal_add (h : HasSmoothPartOnDiagonal Θ B L ρ)
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ} (hβ : IsSmoothForm (𝓡 3) β)
    (hρ : ∀ (p : P.E) (v : Fin 2 → R3) (ξ ζ : E),
      ρ' p v ξ ζ = ρ p v ξ ζ + β (P.proj p) v * B ξ ζ) : HasSmoothPartOnDiagonal Θ B L ρ' := by
  obtain ⟨hL, hinv, h⟩ := h
  have hB : IsInvariantUnderAdjointAction I G B := by
    obtain ⟨_, _, _, _, h, -⟩ := hL
    exact h.2.2
  refine ⟨hL, fun a p v ξ ζ => (hρ _ v ξ ζ).trans ((congrArg₂ (· + ·) (hinv a p v ξ ζ)
    (congrArg₂ (· * ·) (congrArg (fun x => (β x : R3 [⋀^Fin 2]→L[ℝ] ℝ) v) (P.proj_smul _ p))
      (hB a ξ ζ).symm)).trans (hρ p v _ _).symm), fun x₀ => ?_⟩
  obtain ⟨μ, hμ, h⟩ := h x₀
  let b : R3 → R3 [⋀^Fin 2]→L[ℝ] ℝ := formInChartB (𝓡 3) x₀ β
  refine ⟨fun q => μ q - (b q.1).compContinuousLinearMap (.fst ℝ R3 R3), hμ.sub
    ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := ℝ) (ι := Fin 2)
      (.fst ℝ R3 R3)).contDiff.comp_contDiffOn ((hβ x₀).comp contDiffOn_fst fun q hq => hq.1)),
    fun U s hs => ?_⟩
  obtain ⟨hσ, F, hF, hpos, hzero⟩ := h U s hs
  let T : ℝ →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := .toSpanSingleton ℝ B.toContinuousBilinearMap
  have hσ' : ∀ z ∈ (extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U,
      formInChartB (𝓡 3) x₀ (fun x => ρ' (s x)) z =
        formInChartB (𝓡 3) x₀ (fun x => ρ (s x)) z + T.compContinuousAlternatingMap (b z) := by
    intro z hz
    refine ContinuousAlternatingMap.ext fun v => ContinuousLinearMap.ext fun ξ =>
      ContinuousLinearMap.ext fun ζ => (hρ _ _ ξ ζ).trans ?_
    exact congrArg (fun x => _ + (β x : R3 [⋀^Fin 2]→L[ℝ] ℝ) _ * B ξ ζ) (hs.2.2 _ hz.2).1
  refine ⟨(hσ.add ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R3 ℝ
    (E →L[ℝ] E →L[ℝ] ℝ) (Fin 2) T).contDiff.comp_contDiffOn ((hβ x₀).mono fun z hz => hz.1))).congr
      hσ', F, hF, hpos, fun z u hq v w ξ ζ => ?_⟩
  have hz : z ∈ (extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U :=
    ⟨hq.1.1, hq.2.1⟩
  have hvw : ⇑(ContinuousLinearMap.fst ℝ R3 R3) ∘ ![v, w] = ![v.1, w.1] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hzero z u hq]
  show _ = (μ (z, u) ![v, w] - b z (⇑(ContinuousLinearMap.fst ℝ R3 R3) ∘ ![v, w])) * B ξ ζ +
    formInChartB (𝓡 3) x₀ (fun x => ρ' (s x)) z ![v.1, w.1] ξ ζ
  rw [hσ' z hz, hvw]
  show _ = _ + (formInChartB (𝓡 3) x₀ (fun x => ρ (s x)) z ![v.1, w.1] ξ ζ +
    b z ![v.1, w.1] * B ξ ζ)
  ring

variable [T2Space G] [CompactSpace G]

/-- Property: the smooth part is determined up to a real two-form times the inner product, and every
such form can be added. -/
theorem hasSmoothPartOnDiagonal_iff (h : HasSmoothPartOnDiagonal Θ B L ρ) :
    HasSmoothPartOnDiagonal Θ B L ρ' ↔
      ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) β ∧
        ∀ (p : P.E) (v : Fin 2 → R3) (ξ ζ : E),
          ρ' p v ξ ζ = ρ p v ξ ζ + β (P.proj p) v * B ξ ζ := by
  refine ⟨fun h' => ?_, fun ⟨β, hβ, hρ⟩ => hasSmoothPartOnDiagonal_add h hβ hρ⟩
  obtain hE | hE := subsingleton_or_nontrivial E
  · refine ⟨fun _ => 0, fun x₀ => (contDiffOn_const (c := (0 : R3 [⋀^Fin 2]→L[ℝ] ℝ))).congr
      fun z _ => rfl, fun p v ξ ζ => ?_⟩
    rw [Subsingleton.elim ξ 0]
    simp
  obtain ⟨hB, hinv⟩ : (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B := by
    obtain ⟨_, _, _, _, h, -⟩ := h.1
    exact h.2
  obtain ⟨ξ₀, h0⟩ := exists_ne (0 : E)
  let A : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (B ξ₀ ξ₀)⁻¹ • (ContinuousLinearMap.apply ℝ ℝ ξ₀ ∘L ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ₀)
  let c : P.E → R3 [⋀^Fin 2]→L[ℝ] ℝ := fun p => A.compContinuousAlternatingMap (ρ' p - ρ p)
  have hc : ∀ p v ξ ζ, ρ' p v ξ ζ = ρ p v ξ ζ + c p v * B ξ ζ := by
    intro p v ξ ζ
    obtain ⟨r, hr⟩ := AxelrodSinger.exists_eq_mul_add_of_hasSmoothPartOnDiagonal h' h p v
    have h1 : c p v = r := by
      show (B ξ₀ ξ₀)⁻¹ * (ρ' p v ξ₀ ξ₀ - ρ p v ξ₀ ξ₀) = r
      rw [hr, add_sub_cancel_right, mul_comm, mul_inv_cancel_right₀ (hB _ h0).ne']
    rw [h1, hr]
    ring
  have hsmul : ∀ (a : G) p v, c (op a • p) v = c p v := by
    intro a p v
    have h1 := (h'.2.1 a p v ξ₀ ξ₀).symm.trans
      ((hc (op a • p) v ξ₀ ξ₀).trans (congrArg (· + _) (h.2.1 a p v ξ₀ ξ₀)))
    exact (mul_right_cancel₀ (hB _ h0).ne' ((congrArg (c p v * ·) (hinv a ξ₀ ξ₀)).symm.trans
      (add_left_cancel ((hc p v _ _).symm.trans h1)))).symm
  choose q hq using P.surjective_proj
  have hqc : ∀ p v, c (q (P.proj p)) v = c p v := fun p v => by
    obtain ⟨a, ha⟩ := P.exists_smul_eq (hq (P.proj p))
    rw [← ha, hsmul, ha]
  refine ⟨fun x => c (q x), fun x₀ z hz => ?_, fun p v ξ ζ =>
    (hc p v ξ ζ).trans (congrArg (fun r => ρ p v ξ ζ + r * B ξ ζ) (hqc p v).symm)⟩
  obtain ⟨U, s, -, hpU, hs, -⟩ := exists_isParallelSection Θ (q ((extChartAt (𝓡 3) x₀).symm z))
    isOpen_univ (Set.mem_univ _)
  rw [hq] at hpU
  obtain ⟨_, -, h⟩ := h.2.2 x₀
  obtain ⟨_, -, h'⟩ := h'.2.2 x₀
  have h1 : ContDiffOn ℝ ∞ (fun z => A.compContinuousAlternatingMap
      (formInChartB (𝓡 3) x₀ (fun x => ρ' (s x)) z - formInChartB (𝓡 3) x₀ (fun x => ρ (s x)) z))
      ((extChartAt (𝓡 3) x₀).target ∩ (extChartAt (𝓡 3) x₀).symm ⁻¹' U) :=
    (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R3 (E →L[ℝ] E →L[ℝ] ℝ) ℝ (Fin 2)
      A).contDiff.comp_contDiffOn ((h' U s hs).1.sub (h U s hs).1)
  refine ((h1.congr fun y hy => ContinuousAlternatingMap.ext fun v => ?_).contDiffAt
    (((continuousOn_extChartAt_symm (I := 𝓡 3) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hs.1).mem_nhds ⟨hz, hpU⟩)).contDiffWithinAt
  have h2 := hqc (s ((extChartAt (𝓡 3) x₀).symm y))
  rw [(hs.2.2 _ hy.2).1] at h2
  exact h2 _

/-- The components of `ρ` in the parallel sections are closed forms on `M`. -/
def HasClosedComponents (Θ : P.flatConnections I I' hP) (ρ : DiagonalForm E P) : Prop :=
  ∀ U s, IsParallelSection Θ U s → ∀ x ∈ U, ∀ ξ ζ,
    extDeriv (𝓡 3) (fun y => (ContinuousLinearMap.apply ℝ ℝ ζ ∘L
      ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ).compContinuousAlternatingMap (ρ (s y))) x = 0

/-- Example: around an acyclic flat connection on a framed manifold every metric has a propagator
with a smooth part on the diagonal that is closed and antisymmetric in the indices. -/
theorem exists_propagator
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction I G B)
    (X : FramedFlatBundle I G) [ConnectedSpace X.manifold.carrier]
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
      (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) :
    ∃ (L : PairForm E X.bundle) (ρ : DiagonalForm E X.bundle),
      IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation B L ∧
      HasSmoothPartOnDiagonal (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B L ρ ∧
      (∀ p v ξ ζ, ρ p v ζ ξ = -ρ p v ξ ζ) ∧
      HasClosedComponents (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ρ := by
  obtain ⟨τ, -, hτ, -⟩ := exists_isFamilyData_of_framing X.manifold.orientation
    X.isLocalFrameOn_framing g g
  obtain ⟨L, ρ, hL, hp⟩ := exists_isPropagatorKernel_isPolarKernel (hP := X.isSmooth) hB hΘ hτ
  exact ⟨L, ρ, hL, AxelrodSinger.hasSmoothPartOnDiagonal_of_isPolarKernel hp fun _ _ _ => rfl,
    hp.antisymm_rho, fun U s hs x hx ξ ζ =>
      AxelrodSinger.extDeriv_diagComponent_eq_zero hp hB.1.eq hs hx ξ ζ⟩

/-! ### Quotients of the three-sphere -/

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- The flat connection over the quotient of the three-sphere by the group of the eight quaternions
`±1, ±i, ±j, ±k` that has this group as holonomy. -/
abbrev quaternionConnection :=
  Berger.connection (Berger.dihedral 1) (Berger.isHolonomyMap_power odd_one 1)

/-- The connection is acyclic. -/
theorem isAcyclic_quaternionConnection : IsAcyclic quaternionConnection :=
  Berger.isAcyclic_power odd_one (by simp; norm_num)

/-- Value: over the quotient by the group of the eight quaternions, for every metric, the smooth
parts of the propagator are the real two-forms times the inner product. -/
theorem hasSmoothPartOnDiagonal_quaternion_iff {g L}
    (hL : IsPropagatorKernel quaternionConnection g
      (Berger.quotientManifold (Berger.dihedral 1)).orientation Berger.bilin L) {ρ} :
    HasSmoothPartOnDiagonal quaternionConnection Berger.bilin L ρ ↔
      ∃ β : (x : (Berger.quotientManifold (Berger.dihedral 1)).carrier) →
          TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ, IsSmoothForm (𝓡 3) β ∧
        ∀ p v ξ ζ, ρ p v ξ ζ = β (PrincipalBundle.proj _ p) v * Berger.bilin ξ ζ := by
  let X := Berger.flatBundle (Berger.dihedral 1) (Berger.isHolonomyMap_power odd_one 1)
  have : ConnectedSpace X.manifold.carrier :=
    (Berger.isRationalHomologySphere_quotientManifold (Berger.dihedral 1)).2.2.2.2.1
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ := AxelrodSinger.exists_isPolarKernel_eq Berger.bilin_props X
    isAcyclic_quaternionConnection hL
  have h := AxelrodSinger.hasSmoothPartOnDiagonal_of_isPolarKernel hp heq
  rw [(Berger.isDevelopment_parallelLift _ _).diagonalPart_eq_zero isAcyclic_quaternionConnection hL
    (fun γ hγ => Berger.power_mem_dihedral_one odd_one dvd_rfl hγ) hp heq] at h
  refine (hasSmoothPartOnDiagonal_iff h).trans (exists_congr fun β => and_congr_right fun _ =>
    forall_congr' fun p => forall_congr' fun v => forall_congr' fun ξ => forall_congr' fun ζ => ?_)
  exact iff_of_eq (congrArg (ρ p v ξ ζ = ·) (zero_add _))

/-- Non-example: over the quotient by some larger group there is an acyclic flat connection with a
metric for whose propagator zero is no smooth part. -/
theorem exists_not_hasSmoothPartOnDiagonal_zero :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)),
      ConnectedSpace X.manifold.carrier ∧
      IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ∧
      (∃ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation Berger.bilin L) ∧
      ∀ L, IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
          X.manifold.orientation Berger.bilin L →
        ¬ HasSmoothPartOnDiagonal (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩
          Berger.bilin L 0 := by
  obtain ⟨X, g, hX, hΘ, hex, h⟩ := Berger.exists_diagonalPart_ne_zero
  refine ⟨X, g, hX, hΘ, hex, fun L hL h0 => ?_⟩
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ :=
    AxelrodSinger.exists_isPolarKernel_eq Berger.bilin_props X hΘ hL
  refine h L L₀ τ hτ ρ₀ hL hp heq (funext fun p => ContinuousAlternatingMap.ext fun v =>
    ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_)
  refine (AxelrodSinger.antisymm_of_hasSmoothPartOnDiagonal hp hL.1.1.eq heq h0 p v ξ ζ).symm.trans
    ?_
  show ((0 : ℝ) - 0) / 2 = 0
  norm_num

/-- Non-example: the zero form is not the propagator of a metric and has no smooth part. -/
theorem not_hasSmoothPartOnDiagonal_zero {ρ} :
    ¬ HasSmoothPartOnDiagonal quaternionConnection Berger.bilin 0 ρ := by
  rintro ⟨⟨_, _, g, o, hL⟩, -⟩
  let X := Berger.flatBundle (Berger.dihedral 1) (Berger.isHolonomyMap_power odd_one 1)
  have : ConnectedSpace X.manifold.carrier :=
    (Berger.isRationalHomologySphere_quotientManifold (Berger.dihedral 1)).2.2.2.2.1
  obtain ⟨τ, -, hτ, -⟩ := exists_isFamilyData_of_framing o X.isLocalFrameOn_framing g g
  obtain ⟨L₀, ρ₀, hL₀, hp⟩ := exists_isPropagatorKernel_isPolarKernel Berger.bilin_props
    isAcyclic_quaternionConnection hτ
  obtain ⟨x⟩ := ‹ConnectedSpace X.manifold.carrier›.toNonempty
  obtain ⟨p, hpx⟩ := X.bundle.surjective_proj x
  obtain ⟨U, s, -, hU, hs, -⟩ := exists_isParallelSection quaternionConnection p isOpen_univ
    (Set.mem_univ _)
  obtain ⟨u, v, w, -, h⟩ := AxelrodSinger.exists_polarExtension_ne_zero hτ hp (L := 0) (fun p q h =>
    eq_of_isPropagatorKernel (fun _ _ hψ => (existsUnique_isTwistedLaplacian Berger.bilin_props
      isAcyclic_quaternionConnection hψ).exists) hL₀ hL h) hs hU
  exact h 0 continuousOn_const (fun q _ _ => rfl) (EuclideanSpace.single 0 1)
    (Berger.bilin_props.2.1 _ (by simp)).ne' rfl

/-! ### Edges from a vertex to itself -/

section SelfLoops

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

variable (P E) in
/-- The two-forms on `M` with values in `Λ²(ad P)`. -/
abbrev EdgeForm : Type :=
  P.E → R3 [⋀^Fin 2]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)

variable {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {L : PairForm E P} {ρ : DiagonalForm E P} {J : EdgeForm E P}

/-- Property: on vectors tangent to the diagonal, twice the part of the propagator antisymmetric in
the indices tends to the form that an edge from a vertex to itself carries. -/
theorem tendsto_selfLoopContraction (h : IsSelfLoopContraction Θ B L J) {U : Set M} {s : M → P.E}
    (hs : IsParallelSection Θ U s) {x : M} (hx : x ∈ U) (v w : R3) (ξ ζ : E) :
    Tendsto (fun y =>
        2 * antisymmPart (L (s x) (s y) ![diagonalVector x y v, diagonalVector x y w]) ξ ζ)
      (𝓝[≠] x) (𝓝 (J (s x) ![v, w] ![ξ, ζ])) :=
  (FurtherNotions.SelfLoops.tendsto_sub_swap h hs hx v w ξ ζ).congr fun _ =>
    (mul_div_cancel₀ _ two_ne_zero).symm

/-- Property: the form turns with the point of the fibre. -/
theorem selfLoopContraction_smul (h : IsSelfLoopContraction Θ B L J) (a : G) (p : P.E)
    (v : Fin 2 → R3) (ξ ζ : E) :
    J (op a • p) v ![ξ, ζ] = J p v ![LieGroup.adjoint I G a ξ, LieGroup.adjoint I G a ζ] :=
  FurtherNotions.SelfLoops.isSelfLoopContraction_smul h a p v ξ ζ

/-- Non-example: for a bilinear form that is not positive nothing is a self-loop contraction. -/
theorem not_isSelfLoopContraction_of_nonpos {ξ : E} (hξ : ξ ≠ 0) (h : B ξ ξ ≤ 0) :
    ¬ IsSelfLoopContraction Θ B L J :=
  fun ⟨_, hρ, _⟩ => not_hasSmoothPartOnDiagonal_of_nonpos hξ h hρ

/-- The element `T_a ∧ T_b` of `Λ²(ad P)`, as an alternating form by the inner product. -/
def wedge (B : LinearMap.BilinForm ℝ E) {N : ℕ} (T : Basis (Fin N) ℝ E) (a b : Fin N) (ξ ζ : E) :
    ℝ :=
  B (T a) ξ * B (T b) ζ - B (T b) ξ * B (T a) ζ

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]

/-- Value: in an orthonormal basis `T` of the Lie algebra the form is `ρ_ab T_a ∧ T_b`, for every
smooth part `ρ` of the propagator. -/
theorem selfLoopContraction_eq_sum (h : IsSelfLoopContraction Θ B L J)
    (hρ : HasSmoothPartOnDiagonal Θ B L ρ) {N : ℕ} {T : Basis (Fin N) ℝ E} (hT : IsOrthonormal B T)
    (p : P.E) (v : Fin 2 → R3) (ξ ζ : E) :
    J p v ![ξ, ζ] = ∑ a, ∑ b, ρ p v (T a) (T b) * wedge B T a b ξ ζ := by
  obtain ⟨ρ', hρ', h⟩ := h
  obtain ⟨_, _, g, o, hL⟩ := hρ.1
  obtain ⟨c, hc⟩ := AxelrodSinger.exists_eq_mul_add_of_hasSmoothPartOnDiagonal hρ' hρ p v
  have hr : ∀ ξ a, T.repr ξ a = B (T a) ξ := fun ξ a => by
    conv_rhs => rw [← T.sum_repr ξ]
    simp only [map_sum, map_smul, smul_eq_mul, hT a]
    simp
  have hexp : ∀ ξ ζ, ρ p v ξ ζ = ∑ a, ∑ b, ρ p v (T a) (T b) * (B (T a) ξ * B (T b) ζ) := by
    intro ξ ζ
    conv_lhs => rw [← T.sum_repr ξ, ← T.sum_repr ζ]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum,
      hr]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      ring)
  rw [h, hc, hc, show B ξ ζ = B ζ ξ from hL.1.1.eq _ _, add_sub_add_left_eq_sub, hexp, hexp ζ]
  simp only [wedge, mul_sub, Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

/-- Example: around an acyclic flat connection on a framed manifold every propagator has exactly one
self-loop contraction. -/
theorem existsUnique_isSelfLoopContraction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}
    (X : FramedFlatBundle 𝓘(ℝ, E) G) [ConnectedSpace X.manifold.carrier]
    (hΘ : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩) {g} {L}
    (hL : IsPropagatorKernel (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
      X.manifold.orientation B L) :
    ∃! J, IsSelfLoopContraction (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ B L J := by
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ :=
    AxelrodSinger.exists_isPolarKernel_eq ⟨⟨hL.1.1.eq⟩, hL.1.2⟩ X hΘ hL
  obtain ⟨J, hJ, -⟩ := FurtherNotions.SelfLoops.exists_isSelfLoopContraction
    (AxelrodSinger.hasSmoothPartOnDiagonal_of_isPolarKernel hp heq)
  exact ⟨J, hJ, fun J' hJ' => FurtherNotions.SelfLoops.isSelfLoopContraction_unique hJ' hJ⟩

end SelfLoops

/-- Value: over the quotient by the group of the eight quaternions an edge from a vertex to itself
carries zero. -/
theorem isSelfLoopContraction_quaternion_iff {g L}
    (hL : IsPropagatorKernel quaternionConnection g
      (Berger.quotientManifold (Berger.dihedral 1)).orientation Berger.bilin L) {J} :
    IsSelfLoopContraction quaternionConnection Berger.bilin L J ↔ J = 0 := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    obtain ⟨β, -, hβ⟩ := (hasSmoothPartOnDiagonal_quaternion_iff hL).1 hρ
    refine funext fun p => ContinuousAlternatingMap.ext fun v =>
      ContinuousAlternatingMap.ext fun w => ?_
    rw [show w = ![w 0, w 1] from funext fun i => by fin_cases i <;> rfl, h, hβ, hβ,
      Berger.bilin_props.1.eq]
    exact sub_self _
  · rintro rfl
    exact ⟨0, (hasSmoothPartOnDiagonal_quaternion_iff hL).2 ⟨fun _ => 0, fun x₀ =>
      (contDiffOn_const (c := (0 : R3 [⋀^Fin 2]→L[ℝ] ℝ))).congr fun _ _ => rfl,
        fun _ _ _ _ => (zero_mul _).symm⟩, fun _ _ _ _ => (sub_self _).symm⟩

/-- Example: over the quotient by some larger group there is an acyclic flat connection for which an
edge from a vertex to itself carries a form that is not zero. -/
theorem exists_isSelfLoopContraction_ne_zero :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1)) (L J : _),
      IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ ∧
      IsSelfLoopContraction (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩
        Berger.bilin L J ∧ J ≠ 0 := by
  obtain ⟨X, g, hX, hΘ, ⟨L, hL⟩, h⟩ := Berger.exists_diagonalPart_ne_zero
  obtain ⟨J, hJ, -⟩ := existsUnique_isSelfLoopContraction X hΘ hL
  refine ⟨X, L, J, hΘ, hJ, fun h0 => ?_⟩
  obtain ⟨ρ, hρ, h1⟩ := hJ
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ :=
    AxelrodSinger.exists_isPolarKernel_eq Berger.bilin_props X hΘ hL
  refine h L L₀ τ hτ ρ₀ hL hp heq (funext fun p => ContinuousAlternatingMap.ext fun v =>
    ContinuousLinearMap.ext fun ξ => ContinuousLinearMap.ext fun ζ => ?_)
  rw [← AxelrodSinger.antisymm_of_hasSmoothPartOnDiagonal hp hL.1.1.eq heq hρ p v ξ ζ, ← h1, h0]
  exact zero_div 2

/-- Non-example: the zero form is not the propagator of a metric, and nothing is its self-loop
contraction. -/
theorem not_isSelfLoopContraction_zero {J} :
    ¬ IsSelfLoopContraction quaternionConnection Berger.bilin 0 J :=
  fun ⟨_, h, _⟩ => not_hasSmoothPartOnDiagonal_zero h

end StatementNotions.SmoothPartOnDiagonalSanity

end
