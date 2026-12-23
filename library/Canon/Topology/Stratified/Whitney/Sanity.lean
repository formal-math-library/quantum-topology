import Canon.Topology.Stratified.Whitney
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section

namespace WhitneySanity

open Set Filter Topology
open scoped Manifold ContDiff

/-- The one-stratum stratification of a nonempty space. -/
def trivialStratification (X : Type*) [TopologicalSpace X] (x : X) : Stratification X Unit where
  strat _ := ()
  surjective_strat _ := ⟨x, rfl⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed a := by
    rw [show (fun _ : X => ()) ⁻¹' {a} = univ from eq_univ_of_forall fun _ => rfl]
    exact isClosed_univ.isLocallyClosed
  frontier_axiom a := ⟨univ, by
    rw [show (fun _ : X => ()) ⁻¹' {a} = univ from eq_univ_of_forall fun _ => rfl, closure_univ,
      preimage_univ]⟩

theorem trivialStratification_preimage {X : Type*} [TopologicalSpace X] (x : X) (a : Unit) :
    (trivialStratification X x).strat ⁻¹' {a} = univ := eq_univ_of_forall fun _ => rfl

/-- A compact space has only finitely many strata. -/
theorem finite_of_compactSpace {X ι : Type*} [TopologicalSpace X] [CompactSpace X]
    (S : Stratification X ι) : Finite ι :=
  Set.finite_univ_iff.1 (S.locallyFinite.finite_nonempty_of_compact.subset fun α _ =>
    (S.surjective_strat α).imp fun _ => id)

/-- The stratification of the empty space with no strata. -/
def emptyStratification : Stratification Empty Empty where
  strat := id
  surjective_strat := Function.surjective_id
  locallyFinite x := x.elim
  isLocallyClosed a := a.elim
  frontier_axiom a := a.elim

instance : Unique (ThomMather.OpenCone Empty) where
  default := ThomMather.OpenCone.apex
  uniq q := Quotient.inductionOn (s := Setoid.ker (ThomMather.OpenCone.collapse Empty)) q
    fun a => match a with
      | .inl () => rfl
      | .inr (e, _) => e.elim

/-- Tangent cones of a set lying, near `x`, in a level set of `φ` lie in `ker φ`. -/
theorem tangentConeAt_subset_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {x : E} (φ : E →L[ℝ] ℝ) (hs : ∀ᶠ z in 𝓝 x, z ∈ s → φ z = φ x) :
    tangentConeAt ℝ s x ⊆ {v | φ v = 0} := by
  intro v hv
  obtain ⟨α, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have hxd : Tendsto (fun n => x + d n) l (𝓝 x) := by simpa using tendsto_const_nhds.add hd
  have h0 : ∀ᶠ n in l, φ (c n • d n) = 0 := by
    filter_upwards [hxd.eventually hs, hds] with n h1 h2
    have h3 := h1 h2
    rw [map_add] at h3
    rw [map_smul, show φ (d n) = 0 by linarith, smul_zero]
  exact tendsto_nhds_unique ((φ.continuous.tendsto v).comp hcd)
    (tendsto_const_nhds.congr' (h0.mono fun n h => h.symm))

/-- Gap `0` to a closed subspace forces inclusion (the gap is a metric on closed planes). Catches
a gap that does not see the planes, e.g. the Hausdorff distance of the whole subspaces (always
`0`, unbounded sets) in place of that of their unit balls.
Catalogue: rt-def-whitney-condition. -/
theorem le_of_gap_eq_zero_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V W : Submodule ℝ E} (hW : IsClosed (W : Set E)) (h : V.gap W = 0) : V ≤ W := by
  intro v hv
  have hne : ∀ U : Submodule ℝ E, ((U : Set E) ∩ Metric.closedBall 0 1).Nonempty :=
    fun U => ⟨0, U.zero_mem, Metric.mem_closedBall_self zero_le_one⟩
  have hb : ∀ U : Submodule ℝ E, Bornology.IsBounded ((U : Set E) ∩ Metric.closedBall 0 1) :=
    fun U => Metric.isBounded_closedBall.subset inter_subset_right
  have hc0 : 0 < (‖v‖ + 1)⁻¹ := inv_pos.2 (by positivity)
  have hu : (‖v‖ + 1)⁻¹ • v ∈ (V : Set E) ∩ Metric.closedBall 0 1 := by
    refine ⟨V.smul_mem _ hv, ?_⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le,
      inv_mul_le_iff₀ (by positivity)]
    linarith
  have hinf : Metric.infDist ((‖v‖ + 1)⁻¹ • v) ((W : Set E) ∩ Metric.closedBall 0 1) = 0 :=
    le_antisymm ((Metric.infDist_le_hausdorffDist_of_mem hu
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hne V) (hne W) (hb V) (hb W))).trans_eq
        h) Metric.infDist_nonneg
  have hcl : IsClosed ((W : Set E) ∩ Metric.closedBall 0 1) :=
    hW.inter Metric.isClosed_closedBall
  rw [← Metric.mem_closure_iff_infDist_zero (hne W), hcl.closure_eq] at hinf
  have := W.smul_mem (‖v‖ + 1) hinf.1
  rwa [smul_smul, mul_inv_cancel₀ (by positivity : (‖v‖ + 1 : ℝ) ≠ 0), one_smul] at this

/-- Gap `0` between finite-dimensional subspaces forces inclusion. -/
theorem le_of_gap_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V W : Submodule ℝ E} (h : V.gap W = 0) : V ≤ W :=
  le_of_gap_eq_zero_of_isClosed W.closed_of_finiteDimensional h

theorem le_of_tendsto_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V W : Submodule ℝ E}
    (h : Tendsto (fun _ : ℕ => V.gap W) atTop (𝓝 0)) : V ≤ W :=
  le_of_gap_eq_zero (tendsto_nhds_unique tendsto_const_nhds h)

theorem ge_of_tendsto_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V W : Submodule ℝ E}
    (h : Tendsto (fun _ : ℕ => V.gap W) atTop (𝓝 0)) : W ≤ V :=
  le_of_gap_eq_zero (by
    rw [Submodule.gap, Metric.hausdorffDist_comm]; exact tendsto_nhds_unique tendsto_const_nhds h)

/-- The whole space is a codimension-`0` submanifold at each point (degenerate case). Catches
codimension read as dimension, `rank F` in place of `rank E/F`.
Catalogue: rt-def-stratification. -/
theorem isSubmanifoldAt_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : WithTop ℕ∞) (y : E) : IsSubmanifoldAt ℝ E n 0 (univ : Set E) y := by
  refine ⟨chartAt E y, IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y, ⊤, ?_, ?_⟩
  · have : Subsingleton (E ⧸ (⊤ : Submodule ℝ E)) := Submodule.Quotient.subsingleton_iff.2 rfl
    simp
  · simp [chartAt_self_eq]

theorem tangentPlaneIn_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : E) :
    tangentPlaneIn ℝ (chartAt E y) (univ : Set E) y = ⊤ := by
  simp [tangentPlaneIn, chartAt_self_eq, tangentConeAt_univ, Submodule.span_univ]

/-- Strata are nonempty, so the empty space has no strata. Catches a stratification whose index
map is not required surjective (empty strata allowed).
Catalogue: rt-def-stratification. -/
theorem Stratification.isEmpty_index {X ι : Type*} [TopologicalSpace X] [IsEmpty X]
    (S : Stratification X ι) : IsEmpty ι :=
  ⟨fun α => by obtain ⟨x, -⟩ := S.surjective_strat α; exact isEmptyElim x⟩

/-- `ℝ = (-∞,0) ⊔ {0} ⊔ (0,∞)`, strata indexed by the sign: the standard stratification of the
line at a point. Catches an over-strong frontier condition or closedness of strata (the open strata
are not closed).
Catalogue: rt-def-stratification. -/
def signStratification : Stratification ℝ SignType where
  strat := SignType.sign
  surjective_strat := by
    rintro (_ | _ | _)
    exacts [⟨0, sign_eq_zero_iff.2 rfl⟩, ⟨-1, sign_eq_neg_one_iff.2 (by norm_num)⟩,
      ⟨1, sign_eq_one_iff.2 one_pos⟩]
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed := by
    rintro (_ | _ | _)
    · have : (SignType.sign : ℝ → SignType) ⁻¹' {0} = {0} := by ext; simp
      exact this ▸ isClosed_singleton.isLocallyClosed
    · have : (SignType.sign : ℝ → SignType) ⁻¹' {-1} = Iio 0 := by
        ext; simp [sign_eq_neg_one_iff]
      exact this ▸ isOpen_Iio.isLocallyClosed
    · have : (SignType.sign : ℝ → SignType) ⁻¹' {1} = Ioi 0 := by ext; simp [sign_eq_one_iff]
      exact this ▸ isOpen_Ioi.isLocallyClosed
  frontier_axiom := by
    rintro (_ | _ | _)
    · refine ⟨{0}, ?_⟩
      have : (SignType.sign : ℝ → SignType) ⁻¹' {0} = {0} := by ext; simp
      rw [show (SignType.zero : SignType) = 0 from rfl, this, closure_singleton]
    · refine ⟨{-1, 0}, ?_⟩
      have : (SignType.sign : ℝ → SignType) ⁻¹' {-1} = Iio 0 := by
        ext; simp [sign_eq_neg_one_iff]
      rw [show (SignType.neg : SignType) = -1 from rfl, this, closure_Iio]
      ext x; simp [le_iff_lt_or_eq, sign_eq_neg_one_iff]
    · refine ⟨{0, 1}, ?_⟩
      have : (SignType.sign : ℝ → SignType) ⁻¹' {1} = Ioi 0 := by ext; simp [sign_eq_one_iff]
      rw [show (SignType.pos : SignType) = 1 from rfl, this, closure_Ioi]
      ext x; simp [le_iff_lt_or_eq, sign_eq_one_iff, eq_comm (a := (0 : ℝ)), or_comm]

/-- `ℝ = (-∞,0) ⊔ [0,∞)` violates the frontier condition: `cl (-∞,0)` meets `[0,∞)` in `0` only.
Catches a frontier condition weakened to `cl S_α ⊆` a union of strata, which is vacuous.
Catalogue: rt-def-stratification. -/
theorem not_stratification_Iio_Ici :
    ¬ ∃ S : Stratification ℝ Bool, S.strat = fun x => decide (0 ≤ x) := by
  rintro ⟨S, hS⟩
  obtain ⟨T, hT⟩ := S.frontier_axiom false
  have h : S.strat ⁻¹' {false} = Iio 0 := by rw [hS]; ext x; simp
  rw [h, closure_Iio, hS] at hT
  have h0 : (0 : ℝ) ∈ Iic (0 : ℝ) := le_refl (0 : ℝ)
  have h1 : (1 : ℝ) ∉ Iic (0 : ℝ) := by norm_num
  rw [hT] at h0 h1
  simp at h0 h1
  exact h1 h0

/-- `ℝⁿ` with one stratum is a Goresky–MacPherson stratification of dimension `n` (empty links).
Catches top strata of dimension `< n`, a wrong codimension-`1` exclusion, and local cone
charts that demand a nonempty link.
Catalogue: rt-def-stratification. -/
theorem nonempty_pseudomanifoldStratification_euclidean (n : ℕ) :
    Nonempty (PseudomanifoldStratification (EuclideanSpace ℝ (Fin n)) Unit n) :=
  ⟨{ trivialStratification _ 0 with
    dim := fun _ => n
    dim_le := fun _ => le_rfl
    isClosed_skeleton := fun _ => (isClosed_discrete _).preimage continuous_const
    dense_top := dense_univ.mono fun _ _ => rfl
    dim_add_one_ne := fun _ => Nat.succ_ne_self n
    locallyConical := fun _ => ⟨univ, isOpen_univ, mem_univ _, Empty, inferInstance,
      inferInstance, Empty, emptyStratification,
      (Homeomorph.Set.univ _).trans (Homeomorph.prodUnique _ _).symm,
      fun _ => ⟨fun _ => Subsingleton.elim _ _, fun _ => rfl⟩, fun _ => (),
      by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) _; rfl, fun _ => rfl⟩ }⟩

/-- The plane `ℝ²`, a topological `2`-manifold, with its one-stratum Goresky–MacPherson
stratification of dimension `2`. This is the degenerate case: the link at every point is empty.
The non-degenerate model is `puncturedPlaneStratification`. -/
theorem planePseudomanifold :
    Nonempty (PseudomanifoldStratification (EuclideanSpace ℝ (Fin 2)) Unit 2) :=
  nonempty_pseudomanifoldStratification_euclidean 2

/-- A Goresky–MacPherson stratification of a nonempty space has an `n`-dimensional stratum.
Catches a missing density of the top strata.
Catalogue: rt-def-stratification. -/
theorem PseudomanifoldStratification.exists_dim_eq {X ι : Type*} [TopologicalSpace X]
    [Nonempty X] {n : ℕ} (S : PseudomanifoldStratification X ι n) : ∃ α, S.dim α = n :=
  let ⟨x, hx⟩ := S.dense_top.nonempty
  ⟨S.strat x, hx⟩

/-- The empty space is a pseudomanifold of every dimension, with no strata (degenerate case).
Catches a carrier demanding a point or a stratum.
Catalogue: rt-def-stratification. -/
theorem nonempty_pseudomanifoldStratification_empty (n : ℕ) :
    Nonempty (PseudomanifoldStratification Empty Empty n) :=
  ⟨{ emptyStratification with
    dim := fun a => a.elim
    dim_le := fun a => a.elim
    isClosed_skeleton := fun _ => isClosed_discrete _
    dense_top := fun x => x.elim
    dim_add_one_ne := fun a => a.elim
    locallyConical := fun x => x.elim }⟩

/-- The line with two origins: `ℝ` (as `inl`) with a second origin `inr ()`. -/
def LineTwoOrigins : Type := ℝ ⊕ Unit

/-- The first chart of the line with two origins: the real line. -/
def twoOriginsChart₁ : ℝ → LineTwoOrigins := Sum.inl

/-- The second chart of the line with two origins: the real line through the second origin. -/
def twoOriginsChart₂ (x : ℝ) : LineTwoOrigins := if x = 0 then Sum.inr () else Sum.inl x

instance : TopologicalSpace LineTwoOrigins :=
  .coinduced twoOriginsChart₁ inferInstance ⊔ .coinduced twoOriginsChart₂ inferInstance

theorem continuous_twoOriginsChart₁ : Continuous twoOriginsChart₁ :=
  continuous_iff_coinduced_le.2 le_sup_left

theorem continuous_twoOriginsChart₂ : Continuous twoOriginsChart₂ :=
  continuous_iff_coinduced_le.2 le_sup_right

/-- The line with two origins is not Hausdorff: the two origins have no disjoint
neighbourhoods. -/
theorem not_t2Space_lineTwoOrigins : ¬ T2Space LineTwoOrigins := by
  intro h
  have hne : twoOriginsChart₁ 0 ≠ twoOriginsChart₂ 0 := by
    show (Sum.inl 0 : ℝ ⊕ Unit) ≠ if (0 : ℝ) = 0 then Sum.inr () else Sum.inl 0
    rw [if_pos rfl]
    exact Sum.inl_ne_inr
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  have h1 : twoOriginsChart₁ ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    (hU.preimage continuous_twoOriginsChart₁).mem_nhds hxU
  have h2 : twoOriginsChart₂ ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    (hV.preimage continuous_twoOriginsChart₂).mem_nhds hyV
  have h3 : {x : ℝ | x ≠ 0} ∈ 𝓝[≠] (0 : ℝ) := self_mem_nhdsWithin
  have h4 : twoOriginsChart₁ ⁻¹' U ∩ twoOriginsChart₂ ⁻¹' V ∩ {x : ℝ | x ≠ 0} ∈ 𝓝[≠] (0 : ℝ) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem h1 h2)) h3
  obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := Filter.nonempty_of_mem h4
  have : twoOriginsChart₁ x = twoOriginsChart₂ x := by
    show (Sum.inl x : ℝ ⊕ Unit) = if x = 0 then Sum.inr () else Sum.inl x
    rw [if_neg (show x ≠ 0 from hx0)]
  exact hUV.ne_of_mem hx1 (this ▸ hx2) rfl

/-- The line with two origins, a non-Hausdorff `1`-manifold, carries no Goresky–MacPherson
stratification (of any dimension, indexed by any type): pseudomanifolds are Hausdorff. Catches
the missing Hausdorff condition.
Catalogue: rt-def-stratification. -/
theorem isEmpty_pseudomanifoldStratification_lineTwoOrigins (ι : Type*) (n : ℕ) :
    IsEmpty (PseudomanifoldStratification LineTwoOrigins ι n) :=
  ⟨fun S => not_t2Space_lineTwoOrigins S.t2Space⟩

/-- The plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The circle `S¹ ⊆ ℝ²`, the link of the origin. -/
abbrev Circle1 : Type := Metric.sphere (0 : Plane) 1

/-- A point of `S¹`. -/
def circlePt : Circle1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The map `(v, t) ↦ t • v` from `pt ⊔ S¹ × [0, 1)` to the open unit disc. -/
def polarAux : Unit ⊕ Circle1 × Ico (0 : ℝ) 1 → Metric.ball (0 : Plane) 1 :=
  Sum.elim (fun _ => ⟨0, Metric.mem_ball_self one_pos⟩) fun a => ⟨(a.2 : ℝ) • (a.1 : Plane), by
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere a.1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg a.2.2.1]
    exact a.2.2.2⟩

/-- Polar coordinates of a point of the disc, `none` at the origin. -/
def polarCoord (y : Metric.ball (0 : Plane) 1) : Option (Circle1 × Ico (0 : ℝ) 1) :=
  if h : (y : Plane) = 0 then none else
    some (⟨‖(y : Plane)‖⁻¹ • (y : Plane), by simp [norm_smul, h]⟩,
      ⟨‖(y : Plane)‖, norm_nonneg _, mem_ball_zero_iff.1 y.2⟩)

/-- The relation of the open cone is the fibre relation of the polar map. -/
theorem collapse_eq_polarCoord (a : Unit ⊕ Circle1 × Ico (0 : ℝ) 1) :
    ThomMather.OpenCone.collapse Circle1 a = polarCoord (polarAux a) := by
  rcases a with _ | ⟨v, t, ht0, ht1⟩
  · simp [ThomMather.OpenCone.collapse, polarCoord, polarAux]
  · have hv : ‖(v : Plane)‖ = 1 := norm_eq_of_mem_sphere v
    have hval : ((polarAux (Sum.inr (v, ⟨t, ht0, ht1⟩)) : Plane)) = t • (v : Plane) := rfl
    by_cases ht : t = 0
    · have h0 : ((polarAux (Sum.inr (v, ⟨t, ht0, ht1⟩)) : Plane)) = 0 := by
        rw [hval, ht, zero_smul]
      rw [polarCoord, dif_pos h0]
      simp [ThomMather.OpenCone.collapse, ht]
    · have hv0 : (v : Plane) ≠ 0 := fun h => by simp [h] at hv
      have htv : ((polarAux (Sum.inr (v, ⟨t, ht0, ht1⟩)) : Plane)) ≠ 0 := by
        rw [hval]; exact smul_ne_zero ht hv0
      have hn : ‖((polarAux (Sum.inr (v, ⟨t, ht0, ht1⟩)) : Plane))‖ = t := by
        rw [hval, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
      rw [polarCoord, dif_neg htv]
      simp only [ThomMather.OpenCone.collapse, Sum.elim_inr, ht, if_false, Option.some.injEq]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext hn.symm)
      change (v : Plane) = ‖((polarAux (Sum.inr (v, ⟨t, ht0, ht1⟩)) : Plane))‖⁻¹ •
        ((polarAux (Sum.inr (v, ⟨t, ht0, ht1⟩)) : Plane))
      rw [hn, hval, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- The inverse of the polar coordinates: `none ↦ 0`, `(v, t) ↦ t • v`. -/
def polarInv : Option (Circle1 × Ico (0 : ℝ) 1) → Metric.ball (0 : Plane) 1 :=
  fun o => o.elim ⟨0, Metric.mem_ball_self one_pos⟩ fun a => polarAux (Sum.inr a)

theorem polarInv_collapse (a : Unit ⊕ Circle1 × Ico (0 : ℝ) 1) :
    polarInv (ThomMather.OpenCone.collapse Circle1 a) = polarAux a := by
  rcases a with _ | ⟨v, t, ht0, ht1⟩
  · rfl
  · by_cases ht : t = 0
    · subst ht
      simp only [ThomMather.OpenCone.collapse, Sum.elim_inr, if_true]
      exact Subtype.ext (by simp [polarAux, polarInv])
    · simp only [ThomMather.OpenCone.collapse, Sum.elim_inr, ht, if_false]
      rfl

/-- The map `c°(S¹) → B(0, 1)` induced by `polarAux`. -/
def coneToDisc : ThomMather.OpenCone Circle1 → Metric.ball (0 : Plane) 1 :=
  Quotient.lift polarAux fun a b h => by
    rw [← polarInv_collapse a, ← polarInv_collapse b]
    exact congrArg polarInv h

theorem coneToDisc_injective : Function.Injective coneToDisc := by
  intro x y h
  induction x using Quotient.inductionOn with | h a => ?_
  induction y using Quotient.inductionOn with | h b => ?_
  refine Quotient.sound ?_
  change ThomMather.OpenCone.collapse Circle1 a = ThomMather.OpenCone.collapse Circle1 b
  rw [collapse_eq_polarCoord, collapse_eq_polarCoord]
  exact congrArg polarCoord h

theorem coneToDisc_surjective : Function.Surjective coneToDisc := by
  rintro ⟨y, hy⟩
  by_cases h0 : y = 0
  · exact ⟨ThomMather.OpenCone.apex, Subtype.ext h0.symm⟩
  · refine ⟨Quotient.mk _ (Sum.inr (⟨‖y‖⁻¹ • y, by simp [norm_smul, h0]⟩,
      ⟨‖y‖, norm_nonneg _, mem_ball_zero_iff.1 hy⟩)), Subtype.ext ?_⟩
    change ‖y‖ • ‖y‖⁻¹ • y = y
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]

theorem continuous_polarAux : Continuous polarAux :=
  continuous_const.sumElim (((continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _)

theorem isClosedMap_polarAux : IsClosedMap polarAux := by
  refine IsClosedMap.sumElim (fun C _ => (Set.subsingleton_of_subsingleton.image _).isClosed) ?_
  refine (isProperMap_iff_isCompact_preimage.2
    ⟨continuous_polarAux.comp continuous_inr, fun K hK => ?_⟩).isClosedMap
  have hK' : IsCompact ((↑) '' K : Set Plane) := hK.image continuous_subtype_val
  obtain ⟨ρ, hρ, hKρ⟩ := exists_lt_subset_ball hK'.isClosed (by rintro _ ⟨y, _, rfl⟩; exact y.2)
  have hc : IsCompact (Subtype.val ⁻¹' Iic ρ : Set (Ico (0 : ℝ) 1)) := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (0 : ℝ)) (b := ρ) using 1
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2.1, hy⟩
    · rintro ⟨h0, hr⟩
      exact ⟨⟨r, h0, by linarith⟩, hr, rfl⟩
  refine (isCompact_univ.prod hc).of_isClosed_subset
    (hK.isClosed.preimage (continuous_polarAux.comp continuous_inr)) ?_
  rintro ⟨v, r⟩ hr
  refine ⟨trivial, ?_⟩
  have h := hKρ ⟨_, hr, rfl⟩
  rw [mem_ball_zero_iff] at h
  change ‖(r : ℝ) • (v : Plane)‖ < ρ at h
  rw [norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_eq_abs, abs_of_nonneg r.2.1] at h
  exact (show (r : ℝ) ≤ ρ from h.le)

theorem isClosedMap_coneToDisc : IsClosedMap coneToDisc := by
  intro C hC
  have hC' : coneToDisc '' C = polarAux '' (Quotient.mk _ ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Quotient.inductionOn with | h a => exact ⟨a, hx, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, rfl⟩
  rw [hC']
  exact isClosedMap_polarAux _ (hC.preimage continuous_quotient_mk')

/-- The open cone on `S¹` is the open unit disc of `ℝ²`. -/
def coneHomeoDisc : ThomMather.OpenCone Circle1 ≃ₜ Metric.ball (0 : Plane) 1 :=
  (Equiv.ofBijective _ ⟨coneToDisc_injective, coneToDisc_surjective⟩
    ).toHomeomorphOfContinuousClosed
      (continuous_polarAux.quotient_lift _) isClosedMap_coneToDisc

theorem coneHomeoDisc_apex :
    coneHomeoDisc ThomMather.OpenCone.apex = ⟨0, Metric.mem_ball_self one_pos⟩ :=
  rfl

theorem circle_ne_zero (v : Circle1) : (v : Plane) ≠ 0 := fun h => by
  have := norm_eq_of_mem_sphere v
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- `ℝ^a ≃ₜ ℝ^b` for `a = b`. -/
def euclideanCongr {a b : ℕ} (h : a = b) : EuclideanSpace ℝ (Fin a) ≃ₜ EuclideanSpace ℝ (Fin b) :=
  h ▸ Homeomorph.refl _

/-- The strata of `ℝ² = {0} ⊔ (ℝ² ∖ {0})`: `false` at the origin, `true` off it. -/
def punctureStrat (x : Plane) : Bool := decide (x ≠ 0)

theorem punctureStrat_eq_false {x : Plane} : punctureStrat x = false ↔ x = 0 := by
  simp [punctureStrat]

theorem punctureStrat_eq_true {x : Plane} : punctureStrat x = true ↔ x ≠ 0 := by
  simp [punctureStrat]

theorem punctureStrat_preimage_false : punctureStrat ⁻¹' {false} = {0} := by
  ext x; simp [punctureStrat_eq_false]

theorem punctureStrat_preimage_true : punctureStrat ⁻¹' {true} = {0}ᶜ := by
  ext x; simp [punctureStrat_eq_true]

/-- `ℝ² = {0} ⊔ (ℝ² ∖ {0})` as a stratification. -/
def punctureStratification : Stratification Plane Bool where
  strat := punctureStrat
  surjective_strat := by
    rintro (_ | _)
    · exact ⟨0, punctureStrat_eq_false.2 rfl⟩
    · exact ⟨(circlePt : Plane), punctureStrat_eq_true.2 (circle_ne_zero circlePt)⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed := by
    rintro (_ | _)
    · rw [punctureStrat_preimage_false]; exact isClosed_singleton.isLocallyClosed
    · rw [punctureStrat_preimage_true]; exact isOpen_compl_singleton.isLocallyClosed
  frontier_axiom := by
    rintro (_ | _)
    · exact ⟨{false}, by rw [punctureStrat_preimage_false, closure_singleton]⟩
    · exact ⟨univ, by rw [punctureStrat_preimage_true, closure_compl_singleton, preimage_univ]⟩

/-- The dimensions of the strata: `0` at the origin, `2` off it. -/
def punctureDim (b : Bool) : ℕ := if b then 2 else 0

/-- Off the origin, the stratum of `c°(S¹)` read through the disc is the stratum of `ℝ²`. -/
theorem punctureStrat_coneToDisc (c : ThomMather.OpenCone Circle1) :
    punctureStrat (coneToDisc c) =
      (ThomMather.OpenCone.strat (trivialStratification Circle1 circlePt).strat c).isSome := by
  induction c using Quotient.inductionOn with | h a => ?_
  rcases a with _ | ⟨v, t, ht0, ht1⟩
  · exact punctureStrat_eq_false.2 rfl
  · have hv0 : (v : Plane) ≠ 0 := circle_ne_zero v
    change punctureStrat (t • (v : Plane)) = ((if t = 0 then none else some (v, _)).map _).isSome
    by_cases ht : t = 0
    · simp [ht, punctureStrat]
    · simp [ht, punctureStrat, hv0]

/-- The cone chart of `ℝ² = {0} ⊔ (ℝ² ∖ {0})` at the origin: the disc is `ℝ⁰ × c°(S¹)`. -/
theorem punctured_locallyConical_zero :
    ∃ (U : Set Plane) (_ : IsOpen U) (_ : (0 : Plane) ∈ U) (L : Type) (_ : TopologicalSpace L)
      (_ : CompactSpace L) (κ : Type) (SL : Stratification L κ)
      (e : U ≃ₜ EuclideanSpace ℝ (Fin (punctureDim (punctureStrat 0))) × ThomMather.OpenCone L),
      (∀ w : U, punctureStrat w = punctureStrat 0 ↔ (e w).2 = ThomMather.OpenCone.apex) ∧
        ∃ σ : Option κ → Bool, Function.Injective σ ∧
          ∀ w : U, punctureStrat w = σ (ThomMather.OpenCone.strat SL.strat (e w).2) := by
  have hd : punctureDim (punctureStrat 0) = 0 := by simp [punctureDim, punctureStrat]
  refine ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos, Circle1,
    inferInstance, inferInstance, Unit, trivialStratification Circle1 circlePt, ?_⟩
  refine ⟨coneHomeoDisc.symm.trans
    ((Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) _).symm.trans
      ((euclideanCongr hd.symm).prodCongr (Homeomorph.refl _))), fun w => ?_,
    Option.isSome, ?_, fun w => ?_⟩
  · change punctureStrat w = punctureStrat 0 ↔ coneHomeoDisc.symm w = _
    rw [Homeomorph.symm_apply_eq, coneHomeoDisc_apex, punctureStrat_eq_false.2 rfl,
      punctureStrat_eq_false, Subtype.ext_iff]
  · rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) h <;> first | rfl | exact absurd h (by decide)
  · conv_lhs => rw [← coneHomeoDisc.apply_symm_apply w]
    exact punctureStrat_coneToDisc _

/-- The cone chart of `ℝ² = {0} ⊔ (ℝ² ∖ {0})` off the origin: a ball is `ℝ² × c°(∅)`. -/
theorem punctured_locallyConical_ne {x : Plane} (hx : x ≠ 0) :
    ∃ (U : Set Plane) (_ : IsOpen U) (_ : x ∈ U) (L : Type) (_ : TopologicalSpace L)
      (_ : CompactSpace L) (κ : Type) (SL : Stratification L κ)
      (e : U ≃ₜ EuclideanSpace ℝ (Fin (punctureDim (punctureStrat x))) × ThomMather.OpenCone L),
      (∀ w : U, punctureStrat w = punctureStrat x ↔ (e w).2 = ThomMather.OpenCone.apex) ∧
        ∃ σ : Option κ → Bool, Function.Injective σ ∧
          ∀ w : U, punctureStrat w = σ (ThomMather.OpenCone.strat SL.strat (e w).2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hd : punctureDim (punctureStrat x) = 2 := by simp [punctureDim, punctureStrat, hx]
  have hU : ∀ w ∈ Metric.ball x ‖x‖, w ≠ 0 := fun w hw h => by subst h; simp at hw
  refine ⟨Metric.ball x ‖x‖, Metric.isOpen_ball, Metric.mem_ball_self hr, Empty,
    inferInstance, inferInstance, Empty, emptyStratification, ?_⟩
  let B : Metric.ball x ‖x‖ ≃ₜ Plane :=
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target x hr)).symm.trans
      (OpenPartialHomeomorph.univBall x ‖x‖).toHomeomorphSourceTarget.symm).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source x ‖x‖)).trans
        (Homeomorph.Set.univ Plane))
  refine ⟨(B.trans (euclideanCongr hd.symm)).trans (Homeomorph.prodUnique _ _).symm,
    fun w => ?_, fun _ => true, fun _ _ _ => Subsingleton.elim _ _, fun w => ?_⟩
  · exact iff_of_true ((punctureStrat_eq_true.2 (hU w w.2)).trans
      (punctureStrat_eq_true.2 hx).symm) (Subsingleton.elim _ _)
  · exact punctureStrat_eq_true.2 (hU w w.2)

/-- `ℝ² = {0} ⊔ (ℝ² ∖ {0})` as a Goresky–MacPherson stratification of dimension `2`: the origin
is a singular stratum of dimension `0` with link the circle `S¹` (its disc neighbourhood is the
open cone on `S¹`), and off the origin the link is empty. Catches a cone chart with the wrong
apex convention or a stratum-matching that is not along the cone.
Catalogue: rt-def-stratification. -/
def puncturedPlaneStratification : PseudomanifoldStratification Plane Bool 2 :=
  { punctureStratification with
    dim := punctureDim
    dim_le := by rintro (_ | _) <;> simp [punctureDim]
    isClosed_skeleton := fun k => by
      by_cases hk : 2 ≤ k
      · convert isClosed_univ
        ext x
        change punctureDim (punctureStrat x) ≤ k ↔ x ∈ univ
        (cases punctureStrat x <;> simp [punctureDim]); omega
      · convert (isClosed_singleton : IsClosed ({0} : Set Plane))
        ext x
        change punctureDim (punctureStrat x) ≤ k ↔ x = 0
        rw [← punctureStrat_eq_false]
        (cases punctureStrat x <;> simp [punctureDim]); omega
    dense_top := by
      convert dense_compl_singleton (0 : Plane)
      ext x
      change punctureDim (punctureStrat x) = 2 ↔ x ≠ 0
      rw [← punctureStrat_eq_true]
      cases punctureStrat x <;> simp [punctureDim]
    dim_add_one_ne := by rintro (_ | _) <;> simp [punctureDim]
    locallyConical := fun x => by
      by_cases hx : x = 0
      · subst hx; exact punctured_locallyConical_zero
      · exact punctured_locallyConical_ne hx }

/-- The half-axis `(0,∞) × {0}`. -/
def halfAxis : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ {(0 : ℝ)}

/-- The vertical lines `x = 1/k`, `k ∈ ℤ ∖ {0}`. -/
def lines : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ ∃ k : ℤ, p.1⁻¹ = k}

/-- The `y`-axis. -/
def yAxis : Set (ℝ × ℝ) := {p | p.1 = 0}

theorem tangentPlaneIn_halfAxis {b : ℝ × ℝ} (hb : b ∈ halfAxis) :
    tangentPlaneIn ℝ (chartAt (ℝ × ℝ) (0 : ℝ × ℝ)) halfAxis b =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
  simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) ?_
  · have h := tangentConeAt_subset_ker (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Eventually.of_forall fun z (hz : z ∈ halfAxis) => hz.2.trans hb.2.symm) hv
    exact Submodule.mem_span_singleton.2 ⟨v.1, Prod.ext (by simp) (by simpa using h.symm)⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ?_
    have hconv : Convex ℝ halfAxis := (convex_Ioi 0).prod (convex_singleton 0)
    have hmem : b + ((1 : ℝ), (0 : ℝ)) ∈ halfAxis :=
      ⟨by simpa using add_pos hb.1 one_pos, by simpa using hb.2⟩
    simpa using mem_tangentConeAt_of_segment_subset (hconv.segment_subset hb hmem)

/-- `((0,∞) × {0}, {0}, 0)` satisfies Whitney's condition: secants and tangents are horizontal.
Catches a condition comparing the secant with the wrong plane (e.g. the tangent plane of `X`,
condition (a)).
Catalogue: rt-def-whitney-condition. -/
theorem whitneyConditionAt_halfAxis :
    WhitneyConditionAt ℝ (ℝ × ℝ) halfAxis {0} (0 : ℝ × ℝ) := by
  intro a b ℓ τ _ ha hb _ _ hℓ hτ
  have hA : ∀ i, Submodule.span ℝ {chartAt (ℝ × ℝ) (0 : ℝ × ℝ) (b i) -
      chartAt (ℝ × ℝ) (0 : ℝ × ℝ) (a i)} = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
    intro i
    obtain ⟨hb1, hb2⟩ := (hb i).1
    have hbi : b i = (b i).1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simpa using hb2)
    have ha0 : a i = 0 := (ha i).1
    simp only [chartAt_self_eq, mfld_simps, ha0, sub_zero]
    rw [hbi, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (mem_Ioi.1 hb1).ne')]
  have hT : ∀ i, tangentPlaneIn ℝ (chartAt (ℝ × ℝ) (0 : ℝ × ℝ)) halfAxis (b i) =
      Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := fun i => tangentPlaneIn_halfAxis (hb i).1
  simp only [hA] at hℓ
  simp only [hT] at hτ
  exact (ge_of_tendsto_gap hℓ).trans (le_of_tendsto_gap hτ)

/-- The tangent plane of the vertical lines `x = 1/k` at `(1/(i+1), 0)` is the vertical line.
Catches a tangent plane taken at the wrong basepoint (the origin of the chart) or spanned by
the set itself rather than by its tangent cone.
Catalogue: rt-def-whitney-condition. -/
theorem tangentPlaneIn_lines (i : ℕ) :
    tangentPlaneIn ℝ (chartAt (ℝ × ℝ) (0 : ℝ × ℝ)) lines (1 / ((i : ℝ) + 1), 0) =
      Submodule.span ℝ {((0 : ℝ), (1 : ℝ))} := by
  set b : ℝ × ℝ := (1 / ((i : ℝ) + 1), 0) with hbdef
  have hb0 : b.1 ≠ 0 := by simp [b]; positivity
  have hline : ∀ z : ℝ × ℝ, z.1 = b.1 → z ∈ lines := fun z hz => by
    refine ⟨hz ▸ hb0, (i : ℤ) + 1, ?_⟩; rw [hz]; simp [b]
  simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
  refine le_antisymm (Submodule.span_le.2 fun v hv => ?_) ?_
  · have hc : ContinuousAt (fun z : ℝ × ℝ => z.1⁻¹) b := continuous_fst.continuousAt.inv₀ hb0
    have hs : ∀ᶠ z in 𝓝 b, z ∈ lines → (ContinuousLinearMap.fst ℝ ℝ ℝ) z =
        (ContinuousLinearMap.fst ℝ ℝ ℝ) b := by
      filter_upwards [Metric.tendsto_nhds.1 hc 1 one_pos] with z hz hzY
      obtain ⟨-, k, hk⟩ := hzY
      have hz' : |(k : ℝ) - ((i : ℤ) + 1 : ℤ)| < 1 := by
        rw [← hk]; simpa [b, Real.dist_eq] using hz
      have hz'' : |k - ((i : ℤ) + 1)| < 1 := by exact_mod_cast hz'
      rw [Int.abs_lt_one_iff, sub_eq_zero] at hz''
      rw [hz''] at hk
      simp only [ContinuousLinearMap.coe_fst', b, one_div]
      rw [← inv_inv z.1, hk]; push_cast; ring
    have h := tangentConeAt_subset_ker _ hs hv
    exact Submodule.mem_span_singleton.2 ⟨v.2, Prod.ext (by simpa using h.symm) (by simp)⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.subset_span ?_
    have hconv := (convex_singleton b.1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)
    have hseg := hconv.segment_subset (x := b) (y := b + ((0 : ℝ), (1 : ℝ))) (by simp)
      (by simp)
    simpa using mem_tangentConeAt_of_segment_subset
      (hseg.trans fun z hz => hline z (by simpa using hz))

/-- The vertical lines `x = 1/k` against the `y`-axis fail Whitney's condition at `0`: secants
from `0` to `(1/(i+1), 0)` are horizontal, tangents are vertical. Condition (a) holds there, so
this catches condition (a) in place of condition (b).
Catalogue: rt-def-whitney-condition. -/
theorem not_whitneyConditionAt_lines :
    ¬ WhitneyConditionAt ℝ (ℝ × ℝ) lines yAxis (0 : ℝ × ℝ) := by
  intro h
  have hb : ∀ i : ℕ, ((1 / ((i : ℝ) + 1), (0 : ℝ)) : ℝ × ℝ) ∈ lines := fun i =>
    ⟨by simp; positivity, (i : ℤ) + 1, by simp⟩
  have key := h (fun _ => 0) (fun i => (1 / ((i : ℝ) + 1), 0))
    (Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}) (Submodule.span ℝ {((0 : ℝ), (1 : ℝ))})
    (Submodule.closed_of_finiteDimensional _)
    (fun _ => ⟨rfl, by rw [chartAt_self_eq]; exact mem_univ _⟩)
    (fun i => ⟨hb i, by rw [chartAt_self_eq]; exact mem_univ _⟩) tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds) ?_ ?_
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (key (Submodule.mem_span_singleton_self _))
    have := congrArg Prod.fst hc
    simp at this
  · have hA : ∀ i : ℕ, Submodule.span ℝ {chartAt (ℝ × ℝ) (0 : ℝ × ℝ) (1 / ((i : ℝ) + 1), 0) -
        chartAt (ℝ × ℝ) (0 : ℝ × ℝ) 0} = Submodule.span ℝ {((1 : ℝ), (0 : ℝ))} := by
      intro i
      have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      simp only [chartAt_self_eq, mfld_simps, sub_zero]
      rw [show ((1 / ((i : ℝ) + 1), (0 : ℝ)) : ℝ × ℝ) = (1 / ((i : ℝ) + 1)) • ((1 : ℝ), (0 : ℝ))
        by ext <;> simp, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hpos.ne')]
    simp only [hA, Submodule.gap, Metric.hausdorffDist_self_zero]
    exact tendsto_const_nhds
  · simp only [tangentPlaneIn_lines, Submodule.gap, Metric.hausdorffDist_self_zero]
    exact tendsto_const_nhds

/-- In any real normed space `E`, an open `Y` satisfies Whitney's condition over any `X` at any
point: its tangent planes are all of `E`, and the only closed subspace at gap `0` from `E` is `E`.
Catches limit planes `τ` not required closed (a dense proper subspace of an infinite-dimensional
`E` would refute this).
Catalogue: rt-def-whitney-condition. -/
theorem whitneyConditionAt_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : Set E} (hY : IsOpen Y) (X : Set E) (x : E) : WhitneyConditionAt ℝ E Y X x := by
  intro a b ℓ τ hτc _ hb _ _ _ hτ
  have hT : ∀ i, tangentPlaneIn ℝ (chartAt E x) Y (b i) = ⊤ := fun i => by
    simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
    rw [tangentConeAt_of_mem_nhds (hY.mem_nhds (hb i).1), Submodule.span_univ]
  simp only [hT] at hτ
  exact le_top.trans
    (le_of_gap_eq_zero_of_isClosed hτc (tendsto_nhds_unique tendsto_const_nhds hτ))

/-- A normed space with one stratum is a `C^n` Whitney stratification. -/
def trivialWhitney (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (hn : 1 ≤ n) : CpWhitneyStratification ℝ E n E Unit :=
  { trivialStratification E 0 with
    isSubmanifold := fun a y _ => ⟨0, by
      rw [trivialStratification_preimage]; exact isSubmanifoldAt_univ n y⟩
    one_le := hn
    whitney := fun a b hab => (hab (Subsingleton.elim a b)).elim }

/-- `ℝ²` with one stratum is a `C^n` Whitney stratification, `1 ≤ n`. Catches a Whitney condition
imposed on the pair `(S_α, S_α)` through the wrong chart or a carrier that cannot be inhabited.
Catalogue: rt-def-whitney-stratification. -/
theorem nonempty_whitneyStratification_trivial {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    Nonempty (CpWhitneyStratification ℝ (ℝ × ℝ) n (ℝ × ℝ) Unit) :=
  ⟨trivialWhitney _ hn⟩

/-- There is no `C^0` Whitney stratification: Whitney's condition needs `C¹` strata. Catches the
missing bound `1 ≤ n`.
Catalogue: rt-def-whitney-stratification. -/
theorem isEmpty_whitneyStratification_zero {E M ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] :
    IsEmpty (CpWhitneyStratification ℝ E 0 M ι) :=
  ⟨fun W => absurd W.one_le (by simp)⟩

open Classical in
/-- `ℝ²` stratified by the `y`-axis, the lines `x = 1/k`, and the rest. -/
def linesStrat (z : ℝ × ℝ) : Fin 3 := if z.1 = 0 then 0 else if z ∈ lines then 1 else 2

theorem linesStrat_preimage_zero : linesStrat ⁻¹' {0} = yAxis := by
  ext z; simp only [mem_preimage, mem_singleton_iff, linesStrat]
  by_cases h0 : z.1 = 0
  · rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
  · by_cases hY : z ∈ lines
    · rw [if_neg h0, if_pos hY]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h0⟩
    · rw [if_neg h0, if_neg hY]; exact ⟨fun h => absurd h (by decide), fun h => absurd h h0⟩

theorem linesStrat_preimage_one : linesStrat ⁻¹' {1} = lines := by
  ext z; simp only [mem_preimage, mem_singleton_iff, linesStrat]
  by_cases h0 : z.1 = 0
  · rw [if_pos h0]; exact ⟨fun h => absurd h (by decide), fun h => absurd h0 h.1⟩
  · by_cases hY : z ∈ lines
    · rw [if_neg h0, if_pos hY]; exact ⟨fun _ => hY, fun _ => rfl⟩
    · rw [if_neg h0, if_neg hY]; exact ⟨fun h => absurd h (by decide), fun h => absurd h hY⟩

/-- No Whitney stratification of `ℝ²` has the lines configuration as strata. Catches the Whitney
condition dropped from the pairs of strata and the condition quantified over the wrong
stratum (`x ∈ Y` in place of `x ∈ X`).
Catalogue: rt-def-whitney-stratification. -/
theorem not_whitneyStratification_lines (n : WithTop ℕ∞) :
    ¬ ∃ W : CpWhitneyStratification ℝ (ℝ × ℝ) n (ℝ × ℝ) (Fin 3), W.strat = linesStrat := by
  rintro ⟨W, hW⟩
  have h := W.whitney 1 0 (by decide) 0 (by rw [hW, linesStrat_preimage_zero]; exact rfl)
  rw [hW, linesStrat_preimage_zero, linesStrat_preimage_one] at h
  exact not_whitneyConditionAt_lines h

/-- The identity of `ℝ` is `C^n` Whitney stratified by one stratum on each side, `1 ≤ n`. Catches
a submersion condition asking the derivative to map the target plane into the source plane.
Catalogue: rt-def-whitney-stratification-map. -/
theorem nonempty_whitneyStratificationOfMap_id {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    Nonempty (WhitneyStratificationOfMap ℝ ℝ ℝ n (id : ℝ → ℝ) Unit Unit) := by
  have h1 : ∀ a : Unit, (trivialWhitney ℝ hn).strat ⁻¹' {a} = univ :=
    fun _ => eq_univ_of_forall fun _ => rfl
  refine ⟨⟨trivialWhitney ℝ hn, trivialWhitney ℝ hn, fun _ => ⟨(), ?_, ?_⟩⟩⟩
  · simp only [h1, image_id]
  · simp only [h1]
    refine ⟨hn, mapsTo_univ _ _, continuous_id.continuousOn, fun y _ => ?_⟩
    have hg : (chartAt ℝ (id y) ∘ id ∘ (chartAt ℝ y).symm) = id := by
      simp only [chartAt_self_eq, mfld_simps]
    have hs : (chartAt ℝ y) '' ((chartAt ℝ y).source ∩ univ ∩ id ⁻¹' (chartAt ℝ (id y)).source)
        = univ := by simp [chartAt_self_eq]
    rw [hg, hs, fderivWithin_univ, fderiv_id]
    refine ⟨contDiffOn_id, fun v _ => ⟨v, by simp [chartAt_self_eq, tangentConeAt_univ], rfl⟩⟩

/-- `exp : ℝ → ℝ` has no Whitney stratification with one stratum on each side: its image `(0,∞)`
is not a stratum. Catches strata mapped into rather than onto a stratum.
Catalogue: rt-def-whitney-stratification-map. -/
theorem isEmpty_whitneyStratificationOfMap_exp (n : WithTop ℕ∞) :
    IsEmpty (WhitneyStratificationOfMap ℝ ℝ ℝ n Real.exp Unit Unit) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨β, h, -⟩ := W.image_stratum ()
  have h1 : W.source.strat ⁻¹' {()} = univ := eq_univ_of_forall fun _ => rfl
  have h2 : W.target.strat ⁻¹' {β} = univ := eq_univ_of_forall fun _ => rfl
  rw [h1, h2, image_univ, Real.range_exp] at h
  have : (-1 : ℝ) ∈ Ioi (0 : ℝ) := h ▸ mem_univ _
  norm_num at this

open Classical in
/-- The jump map `ℝ → ℝ ⊕ ℝ`: `inl x` for `x ≤ 0`, `inr x` for `x > 0`. -/
def jump (x : ℝ) : ℝ ⊕ ℝ := if x ≤ 0 then .inl x else .inr x

theorem not_continuous_jump : ¬ Continuous jump := by
  intro h
  have ho : IsOpen (jump ⁻¹' range Sum.inl) := IsOpenEmbedding.inl.isOpen_range.preimage h
  have he : jump ⁻¹' range Sum.inl = Iic 0 := by
    ext x; by_cases hx : x ≤ 0 <;> simp [jump, hx]
  rw [he] at ho
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 0 (mem_Iic.2 le_rfl)
  have : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have := hb this
  simp only [mem_Iic] at this
  linarith

/-- The jump map is not a `C^∞` submersion `ℝ → ℝ ⊕ ℝ`, although its local form in the charts at
`y` and `jump y` is the identity on `(-∞,0]` or `(0,∞)`: it is not continuous. Catches the
missing continuity conjunct.
Catalogue: rt-def-whitney-stratification-map. -/
theorem not_isSubmersionOn_jump : ¬ IsSubmersionOn ℝ ℝ ℝ ⊤ jump univ univ :=
  fun h => not_continuous_jump (continuousOn_univ.1 h.2.2.1)

/-- The `x`-axis `{y = 0}` of `ℝ²`. -/
def xAxis : Set (ℝ × ℝ) := {p | p.2 = 0}

/-- The `x`-axis is a codimension-`1` submanifold of `ℝ²` at each of its points.
Catches a flattening subspace not required to be a subspace of the right codimension.
Catalogue: rt-def-stratification. -/
theorem isSubmanifoldAt_xAxis (n : WithTop ℕ∞) {y : ℝ × ℝ} :
    IsSubmanifoldAt ℝ (ℝ × ℝ) n 1 xAxis y := by
  refine ⟨chartAt (ℝ × ℝ) y, IsManifold.chart_mem_maximalAtlas y, mem_chart_source _ y,
    LinearMap.ker (LinearMap.snd ℝ ℝ ℝ), ?_, ?_⟩
  · rw [((LinearMap.snd ℝ ℝ ℝ).quotKerEquivOfSurjective LinearMap.snd_surjective).rank_eq,
      Module.rank_self]
    rfl
  · ext z; simp [chartAt_self_eq, xAxis]

/-- The tangent plane of the `x`-axis at any point lies in the horizontal line `ker snd`. -/
theorem tangentPlaneIn_xAxis_le (x y : ℝ × ℝ) (hy : y ∈ xAxis) :
    tangentPlaneIn ℝ (chartAt (ℝ × ℝ) x) xAxis y ≤ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
  simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
  refine Submodule.span_le.2 fun v hv => ?_
  exact tangentConeAt_subset_ker (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (Eventually.of_forall fun z (hz : z ∈ xAxis) => hz.trans hy.symm) hv

/-- The `x`-axis is not transverse to itself: at `0` both tangent planes are horizontal. Catches
a vacuous transversality and transversality read as `T N ⊓ T S = 0`.
Catalogue: rt-def-normally-nonsingular-inclusion. -/
theorem not_isTransverseTo_xAxis : ¬ IsTransverseTo ℝ (ℝ × ℝ) xAxis xAxis := by
  intro h
  have h0 : (0 : ℝ × ℝ) ∈ xAxis := rfl
  have htop := h 0 ⟨h0, h0⟩
  rw [sup_idem] at htop
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) :=
    tangentPlaneIn_xAxis_le 0 0 h0 (htop ▸ Submodule.mem_top)
  simp at hmem

theorem sign_preimage_zero : (SignType.sign : ℝ → SignType) ⁻¹' {0} = {0} := by ext; simp

theorem sign_preimage_neg : (SignType.sign : ℝ → SignType) ⁻¹' {-1} = Iio 0 := by
  ext; simp [sign_eq_neg_one_iff]

theorem sign_preimage_pos : (SignType.sign : ℝ → SignType) ⁻¹' {1} = Ioi 0 := by
  ext; simp [sign_eq_one_iff]

/-- Each sign stratum is `{0}` or an open set missing `0`. -/
theorem sign_preimage_cases (α : SignType) :
    (α = 0 ∧ (SignType.sign : ℝ → SignType) ⁻¹' {α} = {0}) ∨
      (α ≠ 0 ∧ IsOpen ((SignType.sign : ℝ → SignType) ⁻¹' {α}) ∧
        (0 : ℝ) ∉ (SignType.sign : ℝ → SignType) ⁻¹' {α}) := by
  rcases α with _ | _ | _
  · exact Or.inl ⟨rfl, sign_preimage_zero⟩
  · refine Or.inr ⟨by decide, ?_, by simp⟩
    rw [show (SignType.neg : SignType) = -1 from rfl, sign_preimage_neg]; exact isOpen_Iio
  · refine Or.inr ⟨by decide, ?_, by simp⟩
    rw [show (SignType.pos : SignType) = 1 from rfl, sign_preimage_pos]; exact isOpen_Ioi

/-- An open subset of `ℝ` is a codimension-`0` submanifold at each of its points. -/
theorem isSubmanifoldAt_of_isOpen (n : WithTop ℕ∞) {S : Set ℝ} (hS : IsOpen S) {y : ℝ}
    (hy : y ∈ S) : IsSubmanifoldAt ℝ ℝ n 0 S y := by
  refine ⟨(chartAt ℝ y).restr S, restr_mem_maximalAtlas _
    (IsManifold.chart_mem_maximalAtlas y) hS, ?_, ⊤, ?_, ?_⟩
  · simp [chartAt_self_eq, hS.interior_eq, hy]
  · have : Subsingleton (ℝ ⧸ (⊤ : Submodule ℝ ℝ)) := Submodule.Quotient.subsingleton_iff.2 rfl
    simp
  · ext z; simp [chartAt_self_eq, hS.interior_eq]

/-- `{0}` is a codimension-`1` submanifold of `ℝ`. Catches codimension read as dimension.
Catalogue: rt-def-stratification. -/
theorem isSubmanifoldAt_zero (n : WithTop ℕ∞) :
    IsSubmanifoldAt ℝ ℝ n 1 ({0} : Set ℝ) 0 := by
  refine ⟨chartAt ℝ (0 : ℝ), IsManifold.chart_mem_maximalAtlas 0, mem_chart_source ℝ 0, ⊥, ?_,
    ?_⟩
  · rw [(Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ ℝ) rfl).rank_eq, Module.rank_self]; rfl
  · ext z; simp [chartAt_self_eq]

/-- A point of `ℝ` is a `C^∞` submanifold (of codimension `1`). Catches submanifolds of fixed
codimension `0`, i.e. open subsets only.
Catalogue: rt-def-stratification. -/
theorem isSubmanifold_singleton_zero : IsSubmanifold ℝ ℝ ∞ ({0} : Set ℝ) :=
  fun y hy => ⟨1, by rw [mem_singleton_iff.1 hy]; exact isSubmanifoldAt_zero ∞⟩

/-- The tangent plane of an open subset of `ℝ`, read in a chart of `ℝ`, is `ℝ`. -/
theorem tangentPlaneIn_of_isOpen {S : Set ℝ} (hS : IsOpen S) (x : ℝ) {y : ℝ} (hy : y ∈ S) :
    tangentPlaneIn ℝ (chartAt ℝ x) S y = ⊤ := by
  simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
  rw [tangentConeAt_of_mem_nhds (hS.mem_nhds hy), Submodule.span_univ]

/-- The tangent plane of `{0}` at `0` is `0`. -/
theorem tangentPlaneIn_zero (x : ℝ) : tangentPlaneIn ℝ (chartAt ℝ x) ({0} : Set ℝ) 0 = ⊥ := by
  simp only [tangentPlaneIn, chartAt_self_eq, mfld_simps, image_id']
  refine (Submodule.span_le.2 fun v hv => ?_).antisymm bot_le
  have h := tangentConeAt_subset_ker (ContinuousLinearMap.id ℝ ℝ)
    (Eventually.of_forall fun z (hz : z ∈ ({0} : Set ℝ)) => by simpa using hz) hv
  simpa using h

/-- `ℝ = (-∞,0) ⊔ {0} ⊔ (0,∞)` as a `C^n` stratification. -/
def signCpStratification (n : WithTop ℕ∞) : CpStratification ℝ ℝ n ℝ SignType :=
  { signStratification with
    isSubmanifold := fun α y hy => by
      rcases sign_preimage_cases α with ⟨-, h⟩ | ⟨-, hO, -⟩
      · change y ∈ (SignType.sign : ℝ → SignType) ⁻¹' {α} at hy
        show ∃ d, IsSubmanifoldAt ℝ ℝ n d ((SignType.sign : ℝ → SignType) ⁻¹' {α}) y
        rw [h] at hy ⊢
        rw [mem_singleton_iff.1 hy]
        exact ⟨1, isSubmanifoldAt_zero n⟩
      · exact ⟨0, isSubmanifoldAt_of_isOpen n hO hy⟩ }

/-- The sign stratification `(-∞,0) ⊔ {0} ⊔ (0,∞)` of `ℝ` as a `C^∞` stratification: a point
stratum of codimension `1` next to open strata.
Catalogue: rt-def-stratification. -/
def signCpStratificationSmooth : CpStratification ℝ ℝ ∞ ℝ SignType :=
  signCpStratification ∞

/-- The corner `{y = |x|}` of `ℝ²`. -/
def corner : Set (ℝ × ℝ) := {p | p.2 = |p.1|}

/-- The corner contains the rays through `(1, 1)` and `(-1, 1)`. -/
theorem mem_tangentConeAt_corner (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((s, 1) : ℝ × ℝ) ∈ tangentConeAt ℝ corner 0 := by
  have : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have h := mem_tangentConeAt_of_segment_subset (s := corner) (x := (0 : ℝ × ℝ))
    (y := (s, 1)) fun p hp => by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
      simp [corner, abs_mul, abs_of_nonneg hb, this]
  simpa using h

/-- A chart `e` of the `C^n` maximal atlas of `ℝ²`, `1 ≤ n`, is differentiable at a point `x`
of its source, with a derivative having a right inverse (the derivative of `e.symm`). -/
theorem chart_hasFDerivAt_comp {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) n (ℝ × ℝ)) {x : ℝ × ℝ} (hx : x ∈ e.source) :
    HasFDerivAt e (fderiv ℝ e x) x ∧ (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hdiff : ∀ {g : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} {x}, IsOpen s → x ∈ s →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n g s → HasFDerivAt g (fderiv ℝ g x) x :=
    fun hs hx hg => (((contMDiffOn_iff_contDiffOn.1 hg).contDiffAt (hs.mem_nhds hx)
      ).differentiableAt (zero_lt_one.trans_le hn).ne').hasFDerivAt
  have hD := hdiff e.open_source hx (contMDiffOn_of_mem_maximalAtlas he)
  have hD' := hdiff e.open_target (e.map_source hx) (contMDiffOn_symm_of_mem_maximalAtlas he)
  refine ⟨hD, ?_⟩
  have h1 : HasFDerivAt (e ∘ e.symm) ((fderiv ℝ e x).comp (fderiv ℝ e.symm (e x))) (e x) := by
    have hD2 : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by rw [e.left_inv hx]; exact hD
    exact hD2.comp (e x) hD'
  exact h1.unique ((hasFDerivAt_id (e x)).congr_of_eventuallyEq
    (Filter.mem_of_superset (e.open_target.mem_nhds (e.map_source hx))
      fun z hz => e.right_inv hz))

/-- No chart flattens the corner onto an open set (`F = ⊤`): the corner misses `(0, -ε/2)`. -/
theorem corner_image_ne_target (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (h0 : (0 : ℝ × ℝ) ∈ e.source) : e '' (e.source ∩ corner) ≠ e.target := by
  intro himg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_source 0 h0
  have hp : ((0 : ℝ), -(ε / 2)) ∈ e.source := hball (by
    simp only [Metric.mem_ball, dist_zero_right, Prod.norm_mk, norm_zero, norm_neg,
      Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    rw [max_eq_right (half_pos hε).le]; exact half_lt_self hε)
  have : e ((0 : ℝ), -(ε / 2)) ∈ e '' (e.source ∩ corner) := by
    rw [himg]; exact e.map_source hp
  obtain ⟨q, hq, hqe⟩ := this
  have := e.injOn hq.1 hp hqe
  have h2 := hq.2
  rw [this] at h2
  simp [corner] at h2
  linarith

/-- The corner `{y = |x|}` is not a `C^n` submanifold of `ℝ²` at `0` for `1 ≤ n`: a `C¹` chart
flattening it would carry its tangent cone, which spans `ℝ²`, into a proper subspace. -/
theorem not_isSubmanifoldAt_corner {n : WithTop ℕ∞} (hn : 1 ≤ n) (d : ℕ) :
    ¬ IsSubmanifoldAt ℝ (ℝ × ℝ) n d corner 0 := by
  rintro ⟨e, he, h0, F, -, himg⟩
  have h0C : (0 : ℝ × ℝ) ∈ e.source ∩ corner := ⟨h0, by simp [corner]⟩
  by_cases hF : F = ⊤
  · exact corner_image_ne_target e h0 (by rw [himg, hF, Submodule.top_coe, inter_univ])
  obtain ⟨φ₀, hφ₀, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hF)
    inferInstance
  let φ : (ℝ × ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap φ₀
  have hφF : ∀ z ∈ F, φ z = 0 := fun z hz => by
    have : φ₀ z ∈ F.map φ₀ := ⟨z, hz, rfl⟩
    rw [hmap] at this; exact this
  obtain ⟨hD, hDD'⟩ := chart_hasFDerivAt_comp hn he h0
  set D := fderiv ℝ e 0
  have hker : ∀ s : ℝ, (s = 1 ∨ s = -1) → φ (D (s, 1)) = 0 := fun s hs => by
    have hv : ((s, 1) : ℝ × ℝ) ∈ tangentConeAt ℝ (e.source ∩ corner) 0 := by
      rw [inter_comm, tangentConeAt_inter_nhds (e.open_source.mem_nhds h0)]
      exact mem_tangentConeAt_corner s hs
    have h2 := hD.hasFDerivWithinAt.mapsTo_tangent_cone hv
    rw [himg] at h2
    refine tangentConeAt_subset_ker φ (Eventually.of_forall fun z hz => ?_) h2
    rw [hφF z hz.2, hφF _ (himg ▸ mem_image_of_mem e h0C).2]
  have hφD : φ.comp D = 0 := by
    have hb : ∀ v : ℝ × ℝ, v = ((v.1 + v.2) / 2) • ((1 : ℝ), (1 : ℝ)) +
        ((v.2 - v.1) / 2) • ((-1 : ℝ), (1 : ℝ)) := fun v => by
      ext <;> simp <;> ring
    refine ContinuousLinearMap.ext fun v => ?_
    rw [hb v]
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, hker 1 (Or.inl rfl),
      hker (-1) (Or.inr rfl), smul_zero, add_zero, zero_apply]
  refine hφ₀ (LinearMap.ext fun v => ?_)
  have := congrArg (fun L => L v) (congrArg (fun L => φ.comp L) hDD')
  simp only [← ContinuousLinearMap.comp_assoc, hφD, ContinuousLinearMap.zero_comp] at this
  simpa [φ] using this.symm

/-- The corner `{y = |x|}` is not a stratum of any `C^n` stratification of `ℝ²`, `1 ≤ n`. Catches
strata required only to be topological submanifolds (the corner is one).
Catalogue: rt-def-stratification. -/
theorem corner_ne_stratum {n : WithTop ℕ∞} (hn : 1 ≤ n) {ι : Type*}
    (S : CpStratification ℝ (ℝ × ℝ) n (ℝ × ℝ) ι) (α : ι) : S.strat ⁻¹' {α} ≠ corner := by
  intro h
  obtain ⟨d, hd⟩ := S.isSubmanifold α 0 (h ▸ (show (0 : ℝ × ℝ) ∈ corner by simp [corner]))
  exact not_isSubmanifoldAt_corner hn d (h ▸ hd)

/-- `ℝ = (-∞,0) ⊔ {0} ⊔ (0,∞)` as a `C^n` Whitney stratification: tangents to the open strata
are all of `ℝ`, and the point stratum is never approached from itself at another point. -/
def signWhitneyStratification {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    CpWhitneyStratification ℝ ℝ n ℝ SignType :=
  { signCpStratification n with
    one_le := hn
    whitney := fun α β hαβ x hx a b ℓ τ _ _ hb _ hbx _ hτ => by
      change SignType.sign x = β at hx
      rcases sign_preimage_cases α with ⟨hα, h⟩ | ⟨-, hO, -⟩
      · have hb0 : ∀ i, b i = 0 := fun i => by
          have := (hb i).1
          change b i ∈ (SignType.sign : ℝ → SignType) ⁻¹' {α} at this
          rwa [h] at this
        have hx0 : x = 0 :=
          tendsto_nhds_unique hbx (tendsto_const_nhds.congr fun i => (hb0 i).symm)
        exact (hαβ (hα.trans (by rw [← hx, hx0, sign_zero]))).elim
      · have hT : ∀ i, tangentPlaneIn ℝ (chartAt ℝ x)
            ((signCpStratification n).strat ⁻¹' {α}) (b i) = ⊤ :=
          fun i => tangentPlaneIn_of_isOpen hO x (hb i).1
        simp only [hT] at hτ
        exact le_top.trans (le_of_tendsto_gap hτ) }

/-- The sign stratification `(-∞,0) ⊔ {0} ⊔ (0,∞)` of `ℝ` as a `C^∞` Whitney stratification.
Catalogue: rt-def-whitney-stratification. -/
def signWhitneySmooth : CpWhitneyStratification ℝ ℝ ∞ ℝ SignType :=
  signWhitneyStratification (by simp)

/-- The fold `x ↦ x²`. -/
def fold (x : ℝ) : ℝ := x ^ 2

theorem fold_image_zero : fold '' {0} = {0} := by simp [fold]

theorem fold_image_of_open {S : Set ℝ} (hS : S = Iio 0 ∨ S = Ioi 0) : fold '' S = Ioi 0 := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : y ≠ 0 := by rcases hS with rfl | rfl <;> simp only [mem_Iio, mem_Ioi] at hy <;> linarith
    exact pow_pos_of_ne_zero this
  · intro hz
    have hs : 0 < Real.sqrt z := Real.sqrt_pos.2 hz
    rcases hS with rfl | rfl
    · exact ⟨-Real.sqrt z, by simpa using hs, by simp [fold, Real.sq_sqrt hz.le]⟩
    · exact ⟨Real.sqrt z, hs, by simp [fold, Real.sq_sqrt hz.le]⟩
  where pow_pos_of_ne_zero {y : ℝ} (hy : y ≠ 0) : 0 < fold y := by simp [fold, hy, sq_pos_iff]

theorem hasDerivAt_fold (y : ℝ) : HasDerivAt fold (2 * y) y := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) ((2 : ℕ) * y ^ (2 - 1)) y := hasDerivAt_pow 2 y
  exact h.congr_deriv (by norm_num)

/-- Away from `0` the fold is a `C^n` submersion of any open `S ∌ 0` onto `(0,∞)`, `1 ≤ n`. -/
theorem isSubmersionOn_fold {n : WithTop ℕ∞} (hn : 1 ≤ n) {S : Set ℝ} (hS : IsOpen S)
    (h0 : (0 : ℝ) ∉ S) : IsSubmersionOn ℝ ℝ ℝ n fold S (Ioi 0) := by
  refine ⟨hn, fun y hy => ?_, (continuous_pow 2).continuousOn, fun y hy => ?_⟩
  · have : y ≠ 0 := fun h => h0 (h ▸ hy)
    simpa [fold, sq_pos_iff] using this
  · have hs : (chartAt ℝ y) '' ((chartAt ℝ y).source ∩ S ∩ fold ⁻¹' (chartAt ℝ (fold y)).source)
        = S := by simp [chartAt_self_eq]
    have hg : (chartAt ℝ (fold y) ∘ fold ∘ (chartAt ℝ y).symm) = fold := by
      simp only [chartAt_self_eq, mfld_simps]
    rw [hs, hg]
    refine ⟨(contDiff_id.pow 2).contDiffOn, fun v _ => ?_⟩
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    rw [show (chartAt ℝ y) y = y by simp [chartAt_self_eq],
      tangentConeAt_of_mem_nhds (hS.mem_nhds hy), Submodule.span_univ,
      fderivWithin_of_isOpen hS hy, (hasDerivAt_fold y).hasFDerivAt.fderiv]
    refine ⟨v / (2 * y), Submodule.mem_top, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul]
    field_simp

/-- At `0` the fold maps `{0}` to `{0}`, a `C^n` submersion between points, `1 ≤ n`. -/
theorem isSubmersionOn_fold_zero {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    IsSubmersionOn ℝ ℝ ℝ n fold {0} {0} := by
  refine ⟨hn, fun y hy => by simp [mem_singleton_iff.1 hy, fold], continuousOn_singleton _ _,
    fun y hy => ⟨?_, ?_⟩⟩
  · exact ((contDiff_id.pow 2).comp contDiff_id).contDiffOn.congr fun z _ => by
      simp [chartAt_self_eq, fold]
  · rw [mem_singleton_iff.1 hy, show fold 0 = 0 by simp [fold], tangentPlaneIn_zero]
    exact bot_le

/-- The fold `x ↦ x²` is `C^n` Whitney stratified by the sign stratification on both sides,
`1 ≤ n`. -/
def foldWhitneyStratification {n : WithTop ℕ∞} (hn : 1 ≤ n) :
    WhitneyStratificationOfMap ℝ ℝ ℝ n fold SignType SignType where
  source := signWhitneyStratification hn
  target := signWhitneyStratification hn
  image_stratum α := by
    change ∃ β, fold '' ((SignType.sign : ℝ → SignType) ⁻¹' {α}) =
      (SignType.sign : ℝ → SignType) ⁻¹' {β} ∧ IsSubmersionOn ℝ ℝ ℝ n fold
        ((SignType.sign : ℝ → SignType) ⁻¹' {α}) ((SignType.sign : ℝ → SignType) ⁻¹' {β})
    rcases α with _ | _ | _
    · refine ⟨0, ?_⟩
      rw [show (SignType.zero : SignType) = 0 from rfl, sign_preimage_zero, fold_image_zero]
      exact ⟨rfl, isSubmersionOn_fold_zero hn⟩
    · refine ⟨1, ?_⟩
      rw [show (SignType.neg : SignType) = -1 from rfl, sign_preimage_neg, sign_preimage_pos,
        fold_image_of_open (Or.inl rfl)]
      exact ⟨rfl, isSubmersionOn_fold hn isOpen_Iio (by simp)⟩
    · refine ⟨1, ?_⟩
      rw [show (SignType.pos : SignType) = 1 from rfl, sign_preimage_pos,
        fold_image_of_open (Or.inr rfl)]
      exact ⟨rfl, isSubmersionOn_fold hn isOpen_Ioi (by simp)⟩

/-- The fold `x ↦ x²` on `ℝ`, `C^∞` Whitney stratified by `(-∞,0) ⊔ {0} ⊔ (0,∞)` on both sides;
the point stratum maps onto a point stratum, the two open half-lines onto `(0,∞)`.
Catalogue: rt-def-whitney-stratification-map. -/
def foldWhitneySmooth :
    WhitneyStratificationOfMap ℝ ℝ ℝ ∞ fold SignType SignType :=
  foldWhitneyStratification (by simp)

end WhitneySanity

end
