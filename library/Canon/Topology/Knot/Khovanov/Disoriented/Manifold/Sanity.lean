import Canon.Topology.Knot.Khovanov.Disoriented.Manifold
import Canon.Geometry.Manifold.Bordism.Cobordism
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Canon.Models.MobiusBandSeam
import Canon.Models.ClosedMobiusBand
import Canon.Models.QuadrantSeams

open Set Topology Module Manifold Filter
open scoped Manifold ContDiff

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "H2" => EuclideanHalfSpace 2
local notation "𝓗" => modelWithCornersEuclideanHalfSpace 2
local notation "Q2" => EuclideanQuadrant 2
local notation "𝓠" => modelWithCornersEuclideanQuadrant 2
local notation "∂H2" =>
  ModelWithCorners.boundary (I := modelWithCornersEuclideanHalfSpace 2) H2
local notation "∂Q2" =>
  ModelWithCorners.boundary (I := modelWithCornersEuclideanQuadrant 2) Q2

namespace Khovanov.DisorientedManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem ext {d₁ d₂ : DisorientedManifold I M} (h : d₁.seam = d₂.seam)
    (ho : ∀ x h₁ h₂, d₁.orient x h₁ = d₂.orient x h₂)
    (hf : ∀ x h₁ h₂, d₁.fringe x h₁ = d₂.fringe x h₂) : d₁ = d₂ := by
  obtain ⟨s₁, o₁, f₁, _, _⟩ := d₁
  obtain ⟨s₂, o₂, f₂, _, _⟩ := d₂
  dsimp only at h ho hf
  subst h
  obtain rfl : o₁ = o₂ := funext fun x => funext fun h => ho x h h
  obtain rfl : f₁ = f₂ := funext fun x => funext fun h => hf x h h
  rfl

def ofTangentOrientation (o : TangentOrientation I M (finrank ℝ E)) :
    DisorientedManifold I M where
  seam := ∅
  orient x _ := o.toFun x
  fringe x h := absurd h (notMem_empty x)
  exists_frame x₀ _ := by
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame x₀
    exact ⟨U, hU, fun x _ => notMem_empty x, v, hv, s, h⟩
  exists_defining_function x₀ hx := absurd hx (notMem_empty x₀)

theorem seam_ofTangentOrientation (o : TangentOrientation I M (finrank ℝ E)) :
    (ofTangentOrientation o).seam = ∅ := rfl

def lineStdBasis : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)

theorem lineStdBasis_apply (i : Fin (finrank ℝ ℝ)) : lineStdBasis i = 1 := by
  simp [lineStdBasis]

theorem orientation_eq_singleton_iff {n : ℕ} (h : n = 1) (b : Basis (Fin n) ℝ ℝ) (i : Fin n) :
    b.orientation = ((Basis.singleton (Fin 1) ℝ).reindex (finCongr h.symm)).orientation ↔
      0 < b i := by
  subst h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_unique]
  simp [Basis.toMatrix_apply, Basis.singleton_repr]

theorem orientation_eq_lineStd_iff (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ) (i : Fin (finrank ℝ ℝ)) :
    b.orientation = lineStdBasis.orientation ↔ 0 < b i :=
  orientation_eq_singleton_iff (finrank_self ℝ) b i

def lineFrame : Fin (finrank ℝ ℝ) → ℝ → TangentBundle 𝓘(ℝ, ℝ) ℝ := fun _ x => ⟨x, (1 : ℝ)⟩

theorem continuous_lineFrame (i : Fin (finrank ℝ ℝ)) : Continuous (lineFrame i) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))

theorem mfderiv_mul_left_apply (σ x v : ℝ) :
    @Eq ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => σ * y) x v) (σ * v) := by
  rw [mfderiv_eq_fderiv, ((hasDerivAt_id' x).const_mul σ).hasFDerivAt.fderiv]
  simp only [mul_one]
  exact mul_comm v σ

theorem line_frame_iff (x x₀ : ℝ) (hx : 0 < x * x₀) :
    lineStdBasis.orientation =
        (if 0 < x then lineStdBasis.orientation else -lineStdBasis.orientation) ↔
      decide (0 < x₀) = true := by
  split_ifs with h
  · simp only [true_iff, decide_eq_true_eq]; nlinarith
  · rw [iff_false_intro (Module.Ray.ne_neg_self _)]
    simp only [false_iff, decide_eq_true_eq, not_lt]; nlinarith [not_lt.1 h]

theorem line_reversal_iff (σ x : ℝ) (hσ : σ ≠ 0) (hx : x ≠ 0) :
    lineStdBasis.orientation =
        (if 0 < x then lineStdBasis.orientation else -lineStdBasis.orientation) ↔
      (0 < σ * x ↔ decide (0 < σ) = true) := by
  simp only [decide_eq_true_eq]
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.2 h.le), iff_false_intro (Module.Ray.ne_neg_self _), false_iff]
    intro hiff
    rcases lt_or_gt_of_ne hσ with hs | hs
    · have := hiff.1 (by nlinarith); linarith
    · have := hiff.2 hs; nlinarith
  · rw [if_pos h]; simp only [true_iff]; constructor <;> intro <;> nlinarith

def lineTerm (σ : ℝ) (hσ : σ ≠ 0) : DisorientedManifold 𝓘(ℝ, ℝ) ℝ where
  seam := {0}
  orient x _ := if 0 < x then lineStdBasis.orientation else -lineStdBasis.orientation
  fringe _ _ := {v : ℝ | 0 < σ * v}
  exists_frame x₀ hx₀ := by
    have hx₀' : x₀ ≠ 0 := hx₀
    refine ⟨{x | 0 < x * x₀}, (isOpen_lt continuous_const
      (continuous_id.mul continuous_const)).mem_nhds (mul_self_pos.2 hx₀'), fun x hx h0 => ?_,
      lineFrame, fun i => (continuous_lineFrame i).continuousOn, decide (0 < x₀),
      fun x hx => ⟨lineStdBasis, fun i => ⟨rfl, lineStdBasis_apply i⟩, ?_⟩⟩
    · have h0' : x = 0 := h0
      simp [h0'] at hx
    · exact line_frame_iff x x₀ hx
  exists_defining_function x₀ _ := by
    refine ⟨univ, univ_mem, fun y => σ * y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
    · intro x _; simp [hσ]
    · intro x _ _ h
      have h1 := mfderiv_mul_left_apply σ x 1
      rw [h] at h1
      change (0 : ℝ) = σ * 1 at h1
      exact hσ (by linarith)
    · intro x _ _
      exact Set.ext fun v =>
        (Eq.to_iff (congrArg (fun r : ℝ => 0 < r) (mfderiv_mul_left_apply σ x v))).symm
    · refine ⟨lineFrame, fun i => (continuous_lineFrame i).continuousOn, decide (0 < σ),
        fun x _ => ⟨lineStdBasis, fun i => ⟨rfl, lineStdBasis_apply i⟩, fun hx => ?_⟩⟩
      exact line_reversal_iff σ x hσ hx
    · intro x _ hx
      have hx' : x = 0 := hx
      subst hx'
      refine ⟨Metric.mem_closure_iff.2 fun ε hε => ?_, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
      · rcases lt_or_gt_of_ne hσ with hs | hs
        · refine ⟨-(ε / 2), ⟨trivial, by nlinarith⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · refine ⟨ε / 2, ⟨trivial, by nlinarith⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · rcases lt_or_gt_of_ne hσ with hs | hs
        · refine ⟨ε / 2, ⟨trivial, by nlinarith⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · refine ⟨-(ε / 2), ⟨trivial, by nlinarith⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith

def lineStandard : DisorientedManifold 𝓘(ℝ, ℝ) ℝ :=
  lineTerm 1 one_ne_zero

theorem line_both_fringes :
    (lineTerm 1 one_ne_zero).seam = {0} ∧ (lineTerm (-1) (by norm_num)).seam = {0} ∧
    (∀ x h₁ h₂, (lineTerm 1 one_ne_zero).orient x h₁ = (lineTerm (-1) (by norm_num)).orient x h₂) ∧
    (∀ x h, (lineTerm 1 one_ne_zero).fringe x h = {v : ℝ | 0 < v}) ∧
    (∀ x h, (lineTerm (-1) (by norm_num)).fringe x h = {v : ℝ | v < 0}) ∧
    lineTerm 1 one_ne_zero ≠ lineTerm (-1) (by norm_num) := by
  refine ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => ?_, fun _ _ => ?_, fun h => ?_⟩
  · exact Set.ext fun v : ℝ => show (0 : ℝ) < 1 * v ↔ 0 < v by rw [one_mul]
  · exact Set.ext fun v : ℝ => show (0 : ℝ) < -1 * v ↔ v < 0 by
      constructor <;> intro <;> linarith
  · have key : ∀ h0 : (0 : ℝ) ∈ (lineTerm 1 one_ne_zero).seam,
        (1 : ℝ) ∈ (lineTerm 1 one_ne_zero).fringe 0 h0 := fun _ => show (0 : ℝ) < 1 * 1 by norm_num
    rw [h] at key
    exact absurd (show (0 : ℝ) < -1 * 1 from key rfl) (by norm_num)

theorem lineTerm_one_eq_two : lineTerm 1 one_ne_zero = lineTerm 2 two_ne_zero :=
  ext rfl (fun _ _ _ => rfl) fun _ _ _ => Set.ext fun v : ℝ =>
    show (0 : ℝ) < 1 * v ↔ 0 < 2 * v from ⟨fun _ => by linarith, fun _ => by linarith⟩

theorem pos_iff_pos_of_ball {g : ℝ → ℝ} {U : Set ℝ} {ε : ℝ} (hb : Metric.ball 0 ε ⊆ U)
    (hg : ContinuousOn g U) (hne : ∀ x ∈ U, g x ≠ 0) {p q : ℝ} (hp : p ∈ Metric.ball 0 ε)
    (hq : q ∈ Metric.ball 0 ε) : (0 < g p ↔ 0 < g q) := by
  have hsub : uIcc p q ⊆ U :=
    ((convex_iff_ordConnected.1 (convex_ball (0 : ℝ) ε)).uIcc_subset hp hq).trans hb
  by_contra hcon
  have h0 : (0 : ℝ) ∈ uIcc (g p) (g q) := by
    rw [mem_uIcc]
    rcases lt_or_gt_of_ne (hne p (hb hp)) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne q (hb hq)) with h2 | h2
    · exact absurd (iff_of_false (by linarith) (by linarith)) hcon
    · exact Or.inl ⟨h1.le, h2.le⟩
    · exact Or.inr ⟨h2.le, h1.le⟩
    · exact absurd (iff_of_true h1 h2) hcon
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hg.mono hsub) h0
  exact hne c (hsub hc) hc0

theorem not_exists_line_same_orientation :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, ℝ) ℝ,
      d.seam = {0} ∧ ∀ x hx, d.orient x hx = lineStdBasis.orientation := by
  rintro ⟨d, hs, ho⟩
  have h0 : (0 : ℝ) ∈ d.seam := by rw [hs]; rfl
  obtain ⟨U, hU, φ, -, hz, -, -, ⟨v, hv, s, hb⟩, h7⟩ := d.exists_defining_function 0 h0
  obtain ⟨hpos, hneg⟩ := h7 0 (mem_of_mem_nhds hU) h0
  set i₀ : Fin (finrank ℝ ℝ) := finCongr (finrank_self ℝ).symm 0
  set g : ℝ → ℝ := fun x => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) (v i₀ x)).2
  have hg : ContinuousOn g U :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn (hv i₀))
  have hkey : ∀ x ∈ U, g x ≠ 0 ∧ ∀ hx : x ∉ d.seam, ((0 < g x) ↔ (0 < φ x ↔ s = true)) := by
    intro x hx
    obtain ⟨b, hbv, hbo⟩ := hb x hx
    let b' : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ := b
    have hbg : b' i₀ = g x := (hbv i₀).2
    refine ⟨hbg ▸ b'.ne_zero i₀, fun hxs => ?_⟩
    have h1 : b'.orientation = lineStdBasis.orientation ↔ (0 < φ x ↔ s = true) := by
      have h2 := hbo hxs
      rw [ho x hxs] at h2
      exact h2
    have h3 := orientation_eq_lineStd_iff b' i₀
    rw [hbg] at h3
    exact h3.symm.trans h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨p, ⟨hpU, hp⟩, hpd⟩ := Metric.mem_closure_iff.1 hpos ε hε
  obtain ⟨q, ⟨hqU, hq⟩, hqd⟩ := Metric.mem_closure_iff.1 hneg ε hε
  have hps : p ∉ d.seam := fun h => hp.ne' ((hz p hpU).2 h)
  have hqs : q ∉ d.seam := fun h => hq.ne ((hz q hqU).2 h)
  have hpq := pos_iff_pos_of_ball hball hg (fun x hx => (hkey x hx).1)
    (by rw [Metric.mem_ball, dist_comm]; exact hpd) (by rw [Metric.mem_ball, dist_comm]; exact hqd)
  rw [(hkey p hpU).2 hps, (hkey q hqU).2 hqs] at hpq
  have hφq : ¬ 0 < φ q := not_lt.2 hq.le
  cases s <;> simp [hp, hφq] at hpq

def planeStdBasis : Basis (Fin (finrank ℝ E2)) ℝ E2 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

def planeFrame : Fin (finrank ℝ E2) → E2 → TangentBundle 𝓘(ℝ, E2) E2 :=
  fun i x => ⟨x, planeStdBasis i⟩

theorem continuous_planeFrame (i : Fin (finrank ℝ E2)) : Continuous (planeFrame i) :=
  (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E2)).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := planeStdBasis i)))

def planeProj : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 1

theorem planeProj_apply (x : E2) : planeProj x = x 1 := rfl

theorem mfderiv_planeProj_apply (x v : E2) :
    @Eq ℝ (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) planeProj x v) (v 1) := by
  rw [mfderiv_eq_fderiv, planeProj.fderiv]
  exact planeProj_apply v

def planeOrientation (s : Bool) : Orientation ℝ E2 (Fin (finrank ℝ E2)) :=
  if s then planeStdBasis.orientation else -planeStdBasis.orientation

theorem planeStd_eq_iff (s : Bool) (x : E2) (hx : x 1 ≠ 0) :
    planeStdBasis.orientation =
        (if 0 < x 1 then planeOrientation s else -planeOrientation s) ↔ (0 < x 1 ↔ s = true) := by
  have hne := Module.Ray.ne_neg_self planeStdBasis.orientation
  rcases lt_or_gt_of_ne hx with h | h <;> cases s <;>
    simp [planeOrientation, h, not_lt.2 h.le, hne]
  exact (neg_neg planeStdBasis.orientation).symm

def planeTerm (s : Bool) : DisorientedManifold 𝓘(ℝ, E2) E2 where
  seam := {x | x 1 = 0}
  orient x _ := if 0 < x 1 then planeOrientation s else -planeOrientation s
  fringe _ _ := {v : E2 | 0 < v 1}
  exists_frame x₀ hx₀ := by
    have hx₀' : x₀ 1 ≠ 0 := hx₀
    refine ⟨{x | 0 < planeProj x * x₀ 1}, (isOpen_lt continuous_const
      (planeProj.continuous.mul continuous_const)).mem_nhds (mul_self_pos.2 hx₀'),
      fun x hx h0 => ?_, planeFrame, fun i => (continuous_planeFrame i).continuousOn,
      if 0 < x₀ 1 then s else !s, fun x hx => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, ?_⟩⟩
    · have h0' : x 1 = 0 := h0
      have hx' : 0 < planeProj x * x₀ 1 := hx
      rw [planeProj_apply, h0', zero_mul] at hx'
      exact lt_irrefl _ hx'
    · have hx' : 0 < x 1 * x₀ 1 := hx
      have hx1 : x 1 ≠ 0 := fun h => by rw [h, zero_mul] at hx'; exact lt_irrefl _ hx'
      refine (planeStd_eq_iff s x hx1).trans ?_
      have : (0 < x 1 ↔ 0 < x₀ 1) := by
        constructor <;> intro h <;> by_contra h' <;> nlinarith [not_lt.1 h']
      rw [this]; by_cases h : 0 < x₀ 1 <;> cases s <;> simp [h]
  exists_defining_function x₀ _ := by
    refine ⟨univ, univ_mem, planeProj, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact planeProj.contDiff.contMDiff.contMDiffOn
    · intro x _; exact Iff.rfl
    · intro x _ _ h
      have h1 := mfderiv_planeProj_apply x (EuclideanSpace.single 1 1)
      rw [h] at h1
      change (0 : ℝ) = (EuclideanSpace.single 1 1 : E2) 1 at h1
      simp at h1
    · intro x _ _
      exact Set.ext fun v =>
        (Eq.to_iff (congrArg (fun r : ℝ => 0 < r) (mfderiv_planeProj_apply x v))).symm
    · refine ⟨planeFrame, fun i => (continuous_planeFrame i).continuousOn, s,
        fun x _ => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, fun hx => ?_⟩⟩
      exact planeStd_eq_iff s x hx
    · intro x _ hx
      have hx' : x 1 = 0 := hx
      have hcl : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
      constructor
      · have := map_mem_closure (f := fun t : ℝ => x + t • EuclideanSpace.single 1 1)
          (t := {y | y ∈ univ ∧ 0 < planeProj y})
          (continuous_const.add (continuous_id.smul continuous_const)) hcl
          (fun t (ht : 0 < t) => ⟨trivial, by simp [planeProj_apply, hx', ht]⟩)
        simpa using this
      · have := map_mem_closure (f := fun t : ℝ => x - t • EuclideanSpace.single 1 1)
          (t := {y | y ∈ univ ∧ planeProj y < 0})
          (continuous_const.sub (continuous_id.smul continuous_const)) hcl
          (fun t (ht : 0 < t) => ⟨trivial, by simp [planeProj_apply, hx', ht]⟩)
        simpa using this

theorem plane_terms (s : Bool) :
    (planeTerm s).seam = {x | x 1 = 0} ∧
    (∀ x hx, (planeTerm s).orient x hx = if 0 < x 1 then planeOrientation s
      else -planeOrientation s) ∧
    ∀ x hx, (planeTerm s).fringe x hx = {v : E2 | 0 < v 1} :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem not_exists_plane_flipped_fringe :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, E2) E2, d.seam = {x | x 1 = 0} ∧
      ∀ x hx, d.fringe x hx =
        if x 0 < 0 then ({v : E2 | 0 < v 1} : Set E2) else ({v : E2 | v 1 < 0} : Set E2) := by
  rintro ⟨d, hs, hf⟩
  have h0 : (0 : E2) ∈ d.seam := by rw [hs]; simp
  obtain ⟨U, hU, φ, hφ, -, h3, h4, -⟩ := d.exists_defining_function 0 h0
  have hU0 : (0 : E2) ∈ U := mem_of_mem_nhds hU
  set e₀ : E2 := EuclideanSpace.single 0 1 with he₀
  set e₁ : E2 := EuclideanSpace.single 1 1 with he₁
  have hfr : ∀ y ∈ U, y 1 = 0 → ∀ v : E2,
      (v ∈ (if y 0 < 0 then ({v : E2 | 0 < v 1} : Set E2) else ({v : E2 | v 1 < 0} : Set E2))
        ↔ 0 < fderiv ℝ φ y v) := by
    intro y hyU hy v
    have hys : y ∈ d.seam := by rw [hs]; exact hy
    have := h4 y hyU hys
    rw [hf y hys] at this
    rw [this]
    exact Eq.to_iff (congrArg (fun L : E2 →L[ℝ] ℝ => (0 : ℝ) < L v)
      (mfderiv_eq_fderiv (f := φ) (x := y)))
  have hcd : ContDiffAt ℝ ∞ φ 0 := (contMDiffOn_iff_contDiffOn.1 hφ).contDiffAt hU
  have hLc : ContinuousAt (fderiv ℝ φ) 0 :=
    (hcd.fderiv_right (m := 0) (by rw [zero_add]; exact ENat.LEInfty.out)).continuousAt
  have hγ : Continuous fun t : ℝ => t • e₀ := continuous_id.smul continuous_const
  have hγ0 : (fun t : ℝ => t • e₀) 0 = 0 := zero_smul ℝ e₀
  have hg : ContinuousAt (fun t : ℝ => fderiv ℝ φ (t • e₀) e₁) 0 :=
    (hLc.comp_of_eq hγ.continuousAt hγ0).clm_apply continuousAt_const
  have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), 0 ≤ fderiv ℝ φ (t • e₀) e₁ := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), t • e₀ ∈ U :=
      hγ.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hU)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht htneg
    have hy1 : (t • e₀) 1 = 0 := by simp [he₀]
    have hy0 : (t • e₀) 0 < 0 := by simpa [he₀] using htneg
    refine ((hfr _ ht hy1 e₁).1 ?_).le
    rw [if_pos hy0]; simp [he₁]
  have hge : 0 ≤ fderiv ℝ φ 0 e₁ := by
    have := ge_of_tendsto (hg.tendsto.mono_left nhdsWithin_le_nhds) hev
    simpa using this
  have hB : ∀ v : E2, ¬ v 1 < 0 → ¬ 0 < fderiv ℝ φ 0 v := fun v hv h => by
    have := (hfr 0 hU0 (by simp) v).2 h
    rw [if_neg (show ¬ (0 : E2) 0 < 0 by simp)] at this
    exact hv this
  have h1 : fderiv ℝ φ 0 e₁ ≤ 0 := not_lt.1 (hB e₁ (by simp [he₁]))
  have h2 : fderiv ℝ φ 0 e₀ ≤ 0 := not_lt.1 (hB e₀ (by simp [he₀]))
  have h2' : fderiv ℝ φ 0 (-e₀) ≤ 0 :=
    not_lt.1 (hB (-e₀) (by simp [he₀]))
  rw [map_neg] at h2'
  have hz : fderiv ℝ φ 0 = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • e₀ + v 1 • e₁ := by
      refine (WithLp.ext_iff _).2 (funext fun i => ?_)
      fin_cases i <;> simp [he₀, he₁]
    rw [hv, map_add, map_smul, map_smul, le_antisymm h2 (by linarith), le_antisymm h1 hge]
    simp
  exact h3 0 hU0 h0 ((mfderiv_eq_fderiv (f := φ) (x := (0 : E2))).trans hz)

theorem hasMFDerivAt_comp_model {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace W] (I : ModelWithCorners ℝ V W) {g : V → ℝ} {g' : V →L[ℝ] ℝ} (x : W)
    (hg : HasFDerivAt g g' (I x)) : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun p => g (I p)) x g' := by
  have := (hasMFDerivAt_iff_hasFDerivAt.2 hg).comp x (I.hasMFDerivAt (x := x))
  exact this

def planeProj₀ : E2 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 => ℝ) 0

theorem mem_boundary_halfSpace_iff (x : H2) : x ∈ ∂H2 ↔ x.val 0 = 0 := by
  show (modelWithCornersEuclideanHalfSpace 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply]
  change x.val ∈ frontier (range (Subtype.val : H2 → E2)) ↔ _
  rw [range_euclideanHalfSpace, frontier_halfSpace]
  exact eq_comm

theorem mem_boundary_quadrant_iff (x : Q2) : x ∈ ∂Q2 ↔ ∃ i, x.val i = 0 := by
  show (modelWithCornersEuclideanQuadrant 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply]
  change x.val ∈ frontier (range (Subtype.val : Q2 → E2)) ↔ _
  rw [range_euclideanQuadrant, frontier, interior_euclideanQuadrant, Set.mem_sdiff]
  simp only [mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨-, i, hi⟩; exact ⟨i, le_antisymm hi (x.2 i)⟩
  · rintro ⟨i, hi⟩; exact ⟨subset_closure x.2, i, hi.le⟩

def halfPlaneShift (x : H2) (t : ℝ) : H2 :=
  ⟨x.val + t • EuclideanSpace.single 1 1, by
    show 0 ≤ (x.val + t • EuclideanSpace.single 1 (1 : ℝ) : E2) 0
    simpa using x.2⟩

theorem continuous_halfPlaneShift (x : H2) : Continuous (halfPlaneShift x) :=
  (continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _

theorem halfPlaneShift_zero (x : H2) : halfPlaneShift x 0 = x :=
  Subtype.ext (by simp [halfPlaneShift])

def halfPlaneFrame : Fin (finrank ℝ E2) → H2 → TangentBundle 𝓗 H2 :=
  fun i x => ⟨x, planeStdBasis i⟩

theorem continuous_halfPlaneFrame (i : Fin (finrank ℝ E2)) : Continuous (halfPlaneFrame i) :=
  (tangentBundleModelSpaceHomeomorph 𝓗).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := planeStdBasis i)))

theorem hasMFDerivAt_halfPlane_proj (x : H2) :
    HasMFDerivAt 𝓗 𝓘(ℝ, ℝ) (fun p => planeProj (𝓗 p)) x planeProj :=
  hasMFDerivAt_comp_model 𝓗 x planeProj.hasFDerivAt

def halfPlaneTerm : DisorientedManifold 𝓗 H2 where
  seam := {x | x.val 1 = 0}
  orient x _ := if 0 < x.val 1 then planeOrientation true else -planeOrientation true
  fringe _ _ := {v : E2 | 0 < v 1}
  exists_frame x₀ hx₀ := by
    have hx₀' : x₀.val 1 ≠ 0 := hx₀
    refine ⟨{x | 0 < planeProj x.val * x₀.val 1}, (isOpen_lt continuous_const
      ((planeProj.continuous.comp continuous_subtype_val).mul continuous_const)).mem_nhds
      (mul_self_pos.2 hx₀'), fun x hx h0 => ?_, halfPlaneFrame,
      fun i => (continuous_halfPlaneFrame i).continuousOn, decide (0 < x₀.val 1),
      fun x hx => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, ?_⟩⟩
    · have h0' : x.val 1 = 0 := h0
      have hx' : 0 < planeProj x.val * x₀.val 1 := hx
      rw [planeProj_apply, h0', zero_mul] at hx'
      exact lt_irrefl _ hx'
    · have hx' : 0 < x.val 1 * x₀.val 1 := hx
      have hx1 : x.val 1 ≠ 0 := fun h => by rw [h, zero_mul] at hx'; exact lt_irrefl _ hx'
      refine (planeStd_eq_iff true x.val hx1).trans ?_
      have : (0 < x.val 1 ↔ 0 < x₀.val 1) := by
        constructor <;> intro h <;> by_contra h' <;> nlinarith [not_lt.1 h']
      rw [this]; by_cases h : 0 < x₀.val 1 <;> simp [h]
  exists_defining_function x₀ _ := by
    refine ⟨univ, univ_mem, fun p => planeProj (𝓗 p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (planeProj.contDiff.comp_contMDiff
        (modelWithCornersEuclideanHalfSpace 2).contMDiff).contMDiffOn
    · intro x _; exact Iff.rfl
    · intro x _ _ h
      have h1 : mfderiv 𝓗 𝓘(ℝ, ℝ) (fun p => planeProj (𝓗 p)) x (EuclideanSpace.single 1 1) =
          (EuclideanSpace.single 1 (1 : ℝ) : E2) 1 := by
        rw [(hasMFDerivAt_halfPlane_proj x).mfderiv]; rfl
      rw [h] at h1
      change (0 : ℝ) = _ at h1
      simp at h1
    · intro x _ _
      rw [(hasMFDerivAt_halfPlane_proj x).mfderiv]; rfl
    · refine ⟨halfPlaneFrame, fun i => (continuous_halfPlaneFrame i).continuousOn, true,
        fun x _ => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, fun hx => ?_⟩⟩
      exact planeStd_eq_iff true x.val hx
    · intro x _ hx
      have hx' : x.val 1 = 0 := hx
      have hcl : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
      constructor
      · have := map_mem_closure (f := halfPlaneShift x)
          (t := {y | y ∈ univ ∧ 0 < planeProj (𝓗 y)}) (continuous_halfPlaneShift x) hcl
          (fun t (ht : 0 < t) => ⟨trivial, by simp [halfPlaneShift, planeProj_apply, hx', ht]⟩)
        rwa [halfPlaneShift_zero] at this
      · have := map_mem_closure (f := fun t => halfPlaneShift x (-t))
          (t := {y | y ∈ univ ∧ planeProj (𝓗 y) < 0})
          ((continuous_halfPlaneShift x).comp continuous_neg) hcl
          (fun t (ht : 0 < t) => ⟨trivial, by simp [halfPlaneShift, planeProj_apply, hx', ht]⟩)
        rwa [neg_zero, halfPlaneShift_zero] at this

theorem exists_halfPlane_seam_meeting_boundary :
    ∃ d : DisorientedManifold (modelWithCornersEuclideanHalfSpace 2) (EuclideanHalfSpace 2),
      d.seam = {x | x.val 1 = 0} ∧ (0 : EuclideanHalfSpace 2) ∈
        d.seam ∩ (modelWithCornersEuclideanHalfSpace 2).boundary (EuclideanHalfSpace 2) :=
  ⟨halfPlaneTerm, rfl, show (0 : E2) 1 = 0 by simp,
    (mem_boundary_halfSpace_iff 0).2 (show (0 : E2) 0 = 0 by simp)⟩

theorem not_exists_line_constant_orientation :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, ℝ) ℝ, d.seam = {0} ∧
      ∃ o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ)), ∀ x hx, d.orient x hx = o := by
  rintro ⟨d, hs, o, ho⟩
  have h0 : (0 : ℝ) ∈ d.seam := by rw [hs]; rfl
  obtain ⟨U, hU, φ, -, hz, -, -, ⟨v, hv, s, hb⟩, h7⟩ := d.exists_defining_function 0 h0
  obtain ⟨hpos, hneg⟩ := h7 0 (mem_of_mem_nhds hU) h0
  set i₀ : Fin (finrank ℝ ℝ) := finCongr (finrank_self ℝ).symm 0
  have hcard : Fintype.card (Fin (finrank ℝ ℝ)) = finrank ℝ ℝ := Fintype.card_fin _
  obtain ⟨t, ht⟩ : ∃ t : Bool, ∀ b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ,
      (b.orientation = o ↔ (0 < b i₀ ↔ t = true)) := by
    have hneg_iff : ∀ b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ,
        (b.orientation = -lineStdBasis.orientation ↔ ¬ 0 < b i₀) := fun b => by
      rw [← orientation_eq_lineStd_iff b i₀]
      constructor
      · intro h h'; exact Module.Ray.ne_neg_self _ (h'.symm.trans h)
      · intro h
        exact (b.orientation.eq_or_eq_neg lineStdBasis.orientation hcard).resolve_left h
    rcases o.eq_or_eq_neg lineStdBasis.orientation hcard with h | h
    · exact ⟨true, fun b => by rw [h, orientation_eq_lineStd_iff b i₀]; simp⟩
    · exact ⟨false, fun b => by rw [h, hneg_iff b]; simp⟩
  set g : ℝ → ℝ := fun x => ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) (v i₀ x)).2
  have hg : ContinuousOn g U :=
    continuous_snd.comp_continuousOn
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp_continuousOn (hv i₀))
  have hkey : ∀ x ∈ U, g x ≠ 0 ∧
      ∀ hx : x ∉ d.seam, ((0 < g x ↔ t = true) ↔ (0 < φ x ↔ s = true)) := by
    intro x hx
    obtain ⟨b, hbv, hbo⟩ := hb x hx
    let b' : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ := b
    have hbg : b' i₀ = g x := (hbv i₀).2
    refine ⟨hbg ▸ b'.ne_zero i₀, fun hxs => ?_⟩
    have h1 : b'.orientation = o ↔ (0 < φ x ↔ s = true) := by
      have h2 := hbo hxs
      rw [ho x hxs] at h2
      exact h2
    rw [← hbg]
    exact (ht b').symm.trans h1
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨p, ⟨hpU, hp⟩, hpd⟩ := Metric.mem_closure_iff.1 hpos ε hε
  obtain ⟨q, ⟨hqU, hq⟩, hqd⟩ := Metric.mem_closure_iff.1 hneg ε hε
  have hps : p ∉ d.seam := fun h => hp.ne' ((hz p hpU).2 h)
  have hqs : q ∉ d.seam := fun h => hq.ne ((hz q hqU).2 h)
  have hpq := pos_iff_pos_of_ball hball hg (fun x hx => (hkey x hx).1)
    (by rw [Metric.mem_ball, dist_comm]; exact hpd) (by rw [Metric.mem_ball, dist_comm]; exact hqd)
  have e1 := (hkey p hpU).2 hps
  have e2 := (hkey q hqU).2 hqs
  have hφq : ¬ 0 < φ q := not_lt.2 hq.le
  simp only [hp, hφq, true_iff, false_iff] at e1 e2
  rw [hpq] at e1
  exact absurd (e1.symm.trans e2) iff_not_self

theorem line_fringe_nonempty (d : DisorientedManifold 𝓘(ℝ, ℝ) ℝ) (x : ℝ) (hx : x ∈ d.seam) :
    (d.fringe x hx).Nonempty := by
  obtain ⟨U, hU, φ, -, -, h3, h4, -⟩ := d.exists_defining_function x hx
  rw [h4 x (mem_of_mem_nhds hU) hx]
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (h3 x (mem_of_mem_nhds hU) hx)
  have hv' : @Ne ℝ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x v) 0 := hv
  rcases lt_or_gt_of_ne hv' with h | h
  · refine ⟨-v, ?_⟩
    show @LT.lt ℝ _ 0 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x (-v))
    rw [map_neg]
    exact neg_pos.2 h
  · exact ⟨v, h⟩

theorem line_zero_notMem_fringe (d : DisorientedManifold 𝓘(ℝ, ℝ) ℝ) (x : ℝ) (hx : x ∈ d.seam) :
    (0 : ℝ) ∉ d.fringe x hx := by
  obtain ⟨U, hU, φ, -, -, -, h4, -⟩ := d.exists_defining_function x hx
  rw [h4 x (mem_of_mem_nhds hU) hx]
  intro h
  have h' : @LT.lt ℝ _ 0 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ x 0) := h
  rw [map_zero] at h'
  exact lt_irrefl _ h'

theorem exists_line_empty_seam (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    ∃ d : DisorientedManifold 𝓘(ℝ, ℝ) ℝ, d.seam = ∅ ∧ ∀ x hx, d.orient x hx = o := by
  refine ⟨{ seam := ∅
            orient := fun _ _ => o
            fringe := fun x h => absurd h (notMem_empty x)
            exists_frame := fun x₀ _ => by
              classical
              exact ⟨univ, univ_mem, fun x _ => notMem_empty x, lineFrame,
                fun i => (continuous_lineFrame i).continuousOn,
                decide (lineStdBasis.orientation = o),
                fun x _ => ⟨lineStdBasis, fun i => ⟨rfl, lineStdBasis_apply i⟩,
                  by simp only [decide_eq_true_eq]; exact Iff.rfl⟩⟩
            exists_defining_function := fun x₀ hx => absurd hx (notMem_empty x₀) },
    rfl, fun _ _ => rfl⟩

section QuadrantSeams

theorem single_one_apply (i j : Fin 2) :
    (EuclideanSpace.single i (1 : ℝ) : E2) j = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i 1 j

theorem not_exists_plane_point_seam :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      d.seam = {0} := by
  rintro ⟨d, hs⟩
  have h0 : (0 : E2) ∈ d.seam := by rw [hs]; rfl
  obtain ⟨U, hU, φ, hφ, hz, h3, -⟩ := d.exists_defining_function 0 h0
  have hU0 : (0 : E2) ∈ U := mem_of_mem_nhds hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set S : Set E2 := Metric.ball 0 ε \ {0} with hS
  have hc : ContinuousOn φ S := hφ.continuousOn.mono (sdiff_subset.trans hball)
  have hne : ∀ y ∈ S, φ y ≠ 0 := fun y hy h => by
    have hys := (hz y (hball hy.1)).1 h
    rw [hs] at hys
    exact hy.2 hys
  have hconn := Canon.Models.QuadrantSeams.isPreconnected_plane_ball_diff_zero hε
  have key : ∀ a ∈ S, ∀ b ∈ S, φ a < 0 → 0 < φ b → False := by
    intro a ha b hb hna hpb
    obtain ⟨c, hcS, hc0⟩ := hconn.intermediate_value ha hb hc ⟨hna.le, hpb.le⟩
    exact hne c hcS hc0
  have hsign : ∀ a ∈ S, ∀ b ∈ S, (0 < φ a ↔ 0 < φ b) := by
    intro a ha b hb
    rcases lt_or_gt_of_ne (hne a ha) with h1 | h1 <;>
      rcases lt_or_gt_of_ne (hne b hb) with h2 | h2
    · exact iff_of_false (not_lt.2 h1.le) (not_lt.2 h2.le)
    · exact (key a ha b hb h1 h2).elim
    · exact (key b hb a ha h2 h1).elim
    · exact iff_of_true h1 h2
  set p : E2 := (ε / 2) • EuclideanSpace.single 0 1 with hp
  have hpS : p ∈ S := by
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
    · rw [hp, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · have h' : p 0 = (0 : E2) 0 := congrArg (fun y : E2 => y 0) h
      rw [hp] at h'
      have : ε / 2 = 0 := by
        simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one,
          PiLp.zero_apply] at h'
        exact h'
      linarith
  have hφ0 : φ 0 = 0 := (hz 0 hU0).2 h0
  have hfd : fderiv ℝ φ 0 = 0 := by
    by_cases hpos : 0 < φ p
    · refine IsLocalMin.fderiv_eq_zero ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E2) hε] with y hy
      rw [hφ0]
      by_cases hy0 : y = 0
      · rw [hy0, hφ0]
      · exact ((hsign y ⟨hy, hy0⟩ p hpS).2 hpos).le
    · refine IsLocalMax.fderiv_eq_zero ?_
      filter_upwards [Metric.ball_mem_nhds (0 : E2) hε] with y hy
      rw [hφ0]
      by_cases hy0 : y = 0
      · rw [hy0, hφ0]
      · exact not_lt.1 fun h => hpos ((hsign y ⟨hy, hy0⟩ p hpS).1 h)
  exact h3 0 hU0 h0 ((mfderiv_eq_fderiv (f := φ) (x := (0 : E2))).trans hfd)

def quadrantShift₀ (x : Q2) (t : ℝ) (ht : 0 ≤ x.val 0 + t) : Q2 :=
  ⟨x.val + t • EuclideanSpace.single 0 1, fun j => by
    by_cases h : j = 0
    · subst h
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
        smul_eq_mul, mul_one]
      exact ht
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_neg h,
        smul_eq_mul, mul_zero, add_zero]
      exact x.2 j⟩

def quadrantFrame : Fin (finrank ℝ E2) → Q2 → TangentBundle 𝓠 Q2 :=
  fun i x => ⟨x, planeStdBasis i⟩

theorem continuous_quadrantFrame (i : Fin (finrank ℝ E2)) : Continuous (quadrantFrame i) :=
  (tangentBundleModelSpaceHomeomorph 𝓠).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := planeStdBasis i)))

theorem hasMFDerivAt_quadrant_proj₀_sub_one (x : Q2) :
    HasMFDerivAt 𝓠 𝓘(ℝ, ℝ) (fun p => planeProj₀ (𝓠 p) - 1) x planeProj₀ :=
  hasMFDerivAt_comp_model 𝓠 x (planeProj₀.hasFDerivAt.sub_const 1)

theorem quadrant_reversal_iff (x : E2) (hx : x 0 ≠ 1) :
    planeStdBasis.orientation =
        (if 1 < x 0 then planeStdBasis.orientation else -planeStdBasis.orientation) ↔
      (0 < x 0 - 1 ↔ true = true) := by
  have hne := Module.Ray.ne_neg_self planeStdBasis.orientation
  rcases lt_or_gt_of_ne hx with h | h
  · rw [if_neg (not_lt.2 h.le)]
    exact iff_of_false hne fun h' => absurd (sub_pos.1 (h'.2 rfl)) (not_lt.2 h.le)
  · rw [if_pos h]
    exact iff_of_true rfl (iff_of_true (sub_pos.2 h) rfl)

theorem quadrant_frame_iff (x x₀ : E2) (hx : 0 < (x 0 - 1) * (x₀ 0 - 1)) :
    planeStdBasis.orientation =
        (if 1 < x 0 then planeStdBasis.orientation else -planeStdBasis.orientation) ↔
      decide (1 < x₀ 0) = true := by
  have hne := Module.Ray.ne_neg_self planeStdBasis.orientation
  have hiff : (1 < x 0 ↔ 1 < x₀ 0) := by
    constructor <;> intro h <;> by_contra h' <;> nlinarith [not_lt.1 h']
  by_cases h : 1 < x 0
  · rw [if_pos h]
    exact iff_of_true rfl (decide_eq_true (hiff.1 h))
  · rw [if_neg h]
    exact iff_of_false hne fun h' => h (hiff.2 (of_decide_eq_true h'))

def quadrantTerm :
    DisorientedManifold (modelWithCornersEuclideanQuadrant 2) (EuclideanQuadrant 2) where
  seam := {x | x.val 0 = 1}
  orient x _ := if 1 < x.val 0 then planeStdBasis.orientation else -planeStdBasis.orientation
  fringe _ _ := {v : E2 | 0 < v 0}
  exists_frame x₀ hx₀ := by
    have hx₀' : x₀.val 0 - 1 ≠ 0 := sub_ne_zero.2 hx₀
    refine ⟨{x | 0 < (planeProj₀ x.val - 1) * (x₀.val 0 - 1)}, (isOpen_lt continuous_const
      (((planeProj₀.continuous.comp continuous_subtype_val).sub continuous_const).mul
        continuous_const)).mem_nhds (mul_self_pos.2 hx₀'), fun x hx h0 => ?_, quadrantFrame,
      fun i => (continuous_quadrantFrame i).continuousOn, decide (1 < x₀.val 0),
      fun x hx => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, ?_⟩⟩
    · have h0' : x.val 0 = 1 := h0
      have hx' : 0 < (x.val 0 - 1) * (x₀.val 0 - 1) := hx
      rw [h0', sub_self, zero_mul] at hx'
      exact lt_irrefl _ hx'
    · have hx' : 0 < (x.val 0 - 1) * (x₀.val 0 - 1) := hx
      exact quadrant_frame_iff x.val x₀.val hx'
  exists_defining_function x₀ _ := by
    refine ⟨univ, univ_mem, fun p => planeProj₀ (𝓠 p) - 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((planeProj₀.contDiff.sub contDiff_const).comp_contMDiff
        (modelWithCornersEuclideanQuadrant 2).contMDiff).contMDiffOn
    · intro x _; exact sub_eq_zero
    · intro x _ _ h
      have h1 : mfderiv 𝓠 𝓘(ℝ, ℝ) (fun p => planeProj₀ (𝓠 p) - 1) x
          (EuclideanSpace.single 0 1) = (EuclideanSpace.single 0 (1 : ℝ) : E2) 0 := by
        rw [(hasMFDerivAt_quadrant_proj₀_sub_one x).mfderiv]; rfl
      rw [h] at h1
      change (0 : ℝ) = _ at h1
      rw [single_one_apply, if_pos rfl] at h1
      exact zero_ne_one h1
    · intro x _ _
      rw [(hasMFDerivAt_quadrant_proj₀_sub_one x).mfderiv]; rfl
    · refine ⟨quadrantFrame, fun i => (continuous_quadrantFrame i).continuousOn, true,
        fun x _ => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, fun hx => ?_⟩⟩
      exact quadrant_reversal_iff x.val hx
    · intro x _ hx
      have hx' : x.val 0 = 1 := hx
      have hcl : (0 : ℝ) ∈ closure (Ioo 0 1) := by
        rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
      have hf : Continuous fun t : ℝ => x.val + t • EuclideanSpace.single 0 (1 : ℝ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hf0 : x.val + (0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) = x.val := by
        rw [zero_smul, add_zero]
      have hg : Continuous fun t : ℝ => x.val + (-t) • EuclideanSpace.single 0 (1 : ℝ) :=
        continuous_const.add (continuous_neg.smul continuous_const)
      have hg0 : x.val + (-(0 : ℝ)) • EuclideanSpace.single 0 (1 : ℝ) = x.val := by
        rw [neg_zero, zero_smul, add_zero]
      have hc : ∀ t : ℝ, (x.val + t • EuclideanSpace.single 0 (1 : ℝ) : E2) 0 - 1 = t :=
        fun t => by
          rw [PiLp.add_apply, PiLp.smul_apply, single_one_apply, if_pos rfl, smul_eq_mul,
            mul_one, hx']
          ring
      constructor
      · rw [closure_subtype]
        have := map_mem_closure
          (t := Subtype.val '' {y : Q2 | y ∈ univ ∧ 0 < planeProj₀ (𝓠 y) - 1}) hf hcl
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) =>
            ⟨quadrantShift₀ x t (by rw [hx']; linarith [ht.1]), ⟨trivial,
              show 0 < planeProj₀ (x.val + t • EuclideanSpace.single 0 (1 : ℝ)) - 1 by
                rw [show planeProj₀ (x.val + t • EuclideanSpace.single 0 (1 : ℝ)) =
                  (x.val + t • EuclideanSpace.single 0 (1 : ℝ) : E2) 0 from rfl, hc]
                exact ht.1⟩, rfl⟩
        rwa [hf0] at this
      · rw [closure_subtype]
        have := map_mem_closure
          (t := Subtype.val '' {y : Q2 | y ∈ univ ∧ planeProj₀ (𝓠 y) - 1 < 0}) hg hcl
          fun t (ht : t ∈ Ioo (0 : ℝ) 1) =>
            ⟨quadrantShift₀ x (-t) (by rw [hx']; linarith [ht.2]), ⟨trivial,
              show planeProj₀ (x.val + (-t) • EuclideanSpace.single 0 (1 : ℝ)) - 1 < 0 by
                rw [show planeProj₀ (x.val + (-t) • EuclideanSpace.single 0 (1 : ℝ)) =
                  (x.val + (-t) • EuclideanSpace.single 0 (1 : ℝ) : E2) 0 from rfl, hc]
                linarith [ht.1]⟩, rfl⟩
        rwa [hg0] at this

theorem exists_quadrant_seam_meeting_face :
    ∃ d : DisorientedManifold (modelWithCornersEuclideanQuadrant 2) (EuclideanQuadrant 2),
      d.seam = {x | x.val 0 = 1} ∧
      (∀ x hx, d.orient x hx = if 1 < x.val 0 then
          ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation
        else -((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation) ∧
      (∀ x hx, d.fringe x hx = {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0}) ∧
      (⟨EuclideanSpace.single 0 1, fun i => by
          rw [PiLp.single_apply]; split_ifs <;> norm_num⟩ : EuclideanQuadrant 2) ∈
        d.seam ∩ (modelWithCornersEuclideanQuadrant 2).boundary (EuclideanQuadrant 2) := by
  refine ⟨quadrantTerm, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · show (EuclideanSpace.single 0 (1 : ℝ) : E2) 0 = 1
    rw [single_one_apply, if_pos rfl]
  · refine (mem_boundary_quadrant_iff _).2 ⟨1, ?_⟩
    show (EuclideanSpace.single 0 (1 : ℝ) : E2) 1 = 0
    rw [single_one_apply, if_neg (by decide)]

end QuadrantSeams

end Khovanov.DisorientedManifold

namespace Canon.Models.MobiusBand

attribute [local instance 1001] NormedField.toNormedSpace

def AgreesStd (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band) (hd : ∀ x, x ∉ d.seam)
    (x : Band) (r : ℝ) : Prop :=
  ∀ k : ℤ, (Quotient.out x).1 = r + k → d.orient x (hd x) = if Even k then stdO else -stdO

theorem agreesStd_iff (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band)
    (hd : ∀ x, x ∉ d.seam) (x : Band) (r : ℝ) (k : ℤ) (hk : (Quotient.out x).1 = r + k) :
    AgreesStd d hd x r ↔ d.orient x (hd x) = if Even k then stdO else -stdO := by
  refine ⟨fun h => h k hk, fun h j hj => ?_⟩
  have hjk : j = k := by
    have h' : (j : ℝ) = k := add_left_cancel (hj.symm.trans hk)
    exact_mod_cast h'
  rw [hjk]; exact h

theorem agreesStd_deck_one (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band)
    (hd : ∀ x, x ∉ d.seam) (p : ℝ × ℝ) :
    AgreesStd d hd (mk (deck 1 p)) (deck 1 p).1 ↔ ¬ AgreesStd d hd (mk p) p.1 := by
  rw [← show mk p = mk (deck 1 p) from mk_eq_mk.2 ⟨1, rfl⟩]
  obtain ⟨k, hk⟩ := exists_index p
  have hk' : (Quotient.out (mk p)).1 = (deck 1 p).1 + ((k - 1 : ℤ) : ℝ) := by
    rw [hk]; simp only [deck]; push_cast; ring
  rw [agreesStd_iff d hd _ _ k hk, agreesStd_iff d hd _ _ (k - 1) hk']
  by_cases h : Even k
  · rw [if_pos h, if_neg fun h' => Int.even_sub_one.1 h' h]; exact orientation_eq_neg_iff _ _
  · rw [if_neg h, if_pos (Int.even_sub_one.2 h)]; exact orientation_eq_iff_not_neg _ _

theorem eventually_agreesStd (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band)
    (hd : ∀ x, x ∉ d.seam) (p₀ : ℝ × ℝ) :
    ∀ᶠ p in 𝓝 p₀, AgreesStd d hd (mk p) p.1 = AgreesStd d hd (mk p₀) p₀.1 := by
  have hp₀ : p₀ ∈ strip p₀.1 := ⟨⟨by linarith, by linarith⟩, trivial⟩
  have hx₀ : mk p₀ ∈ (chart p₀.1).source := ⟨p₀, hp₀, rfl⟩
  obtain ⟨U, hU, hU', v, hv, s, hb⟩ := d.exists_frame (mk p₀) (hd _)
  obtain ⟨W, hW, hWU, hWc, t, ht⟩ := frame_sign_const p₀.1 hx₀ hU v hv
    fun x hx => by obtain ⟨b, hb', -⟩ := hb x hx; exact ⟨b, hb'⟩
  have key : ∀ p ∈ strip p₀.1, mk p ∈ W → (AgreesStd d hd (mk p) p.1 ↔ (s = true ↔ t)) := by
    intro p hp hpW
    obtain ⟨b, hb1, hbo⟩ := hb (mk p) (hWU hpW)
    obtain ⟨k, hk, f, hf, hfo⟩ := frame_basis p₀.1 (hWc hpW)
    rw [chart_mk p₀.1 hp] at hk
    rw [agreesStd_iff d hd _ _ k hk, ← hfo, ← ht (mk p) hpW b f (fun i => (hb1 i).2)
      (fun i => (hf i).2), ← hbo]
    exact orientation_eq_iff_iff _ _ _
  filter_upwards [(isOpen_strip p₀.1).mem_nhds hp₀,
    continuous_mk.continuousAt.preimage_mem_nhds hW] with p hp hpW
  exact propext ((key p hp hpW).trans (key p₀ hp₀ (mem_of_mem_nhds hW)).symm)

end Canon.Models.MobiusBand

namespace Khovanov.DisorientedManifold

def mobiusBand : DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Canon.Models.MobiusBand.Band where
  seam := Canon.Models.MobiusBand.seam
  orient x _ := Canon.Models.MobiusBand.orientOff x
  fringe x _ := Canon.Models.MobiusBand.fringeAt x
  exists_frame := Canon.Models.MobiusBand.exists_frame
  exists_defining_function x₀ hx₀ := by
    obtain ⟨U, hU, φ, h1, h2, h3, h4, h5, -, h7⟩ :=
      Canon.Models.MobiusBand.exists_defining_function x₀ hx₀
    exact ⟨U, hU, φ, h1, h2, h3, h4, h5, h7⟩

theorem mobiusBand_seam_reverses :
    mobiusBand.seam.Nonempty ∧ mobiusBand.seam ≠ univ ∧
    (∀ i, ContinuousOn (Canon.Models.MobiusBand.frame 0 (Canon.Models.MobiusBand.stdB i))
      (Canon.Models.MobiusBand.chart 0).source) ∧
    (∃ x ∈ (Canon.Models.MobiusBand.chart 0).source,
      x ∉ mobiusBand.seam ∧ 0 < (Canon.Models.MobiusBand.chart 0 x).1) ∧
    (∃ x ∈ (Canon.Models.MobiusBand.chart 0).source,
      x ∉ mobiusBand.seam ∧ (Canon.Models.MobiusBand.chart 0 x).1 < 0) ∧
    ∀ x ∈ (Canon.Models.MobiusBand.chart 0).source, ∀ hx : x ∉ mobiusBand.seam,
      ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
        (∀ i, b i = (Canon.Models.MobiusBand.frame 0 (Canon.Models.MobiusBand.stdB i) x).2) ∧
        (b.orientation = mobiusBand.orient x hx ↔ 0 < (Canon.Models.MobiusBand.chart 0 x).1) := by
  have hq : |(1 / 4 : ℝ)| < 1 / 2 := by rw [abs_of_pos (by norm_num)]; norm_num
  have hq' : |(-1 / 4 : ℝ)| < 1 / 2 := by rw [abs_of_neg (by norm_num)]; norm_num
  obtain ⟨hp₁, hp₂⟩ := Canon.Models.MobiusBand.mk_mem_chart_zero 0 hq
  obtain ⟨hm₁, hm₂⟩ := Canon.Models.MobiusBand.mk_mem_chart_zero 0 hq'
  have hps := Canon.Models.MobiusBand.mk_notMem_seam 0 hq (by norm_num)
  have hms := Canon.Models.MobiusBand.mk_notMem_seam 0 hq' (by norm_num)
  refine ⟨⟨_, Canon.Models.MobiusBand.mk_zero_mem_seam 0⟩,
    fun h => hps (show _ ∈ mobiusBand.seam by rw [h]; exact mem_univ _),
    fun i => Canon.Models.MobiusBand.continuousOn_frame 0 _,
    ⟨_, hp₁, hps, by rw [hp₂]; norm_num⟩, ⟨_, hm₁, hms, by rw [hm₂]; norm_num⟩,
    fun x hx hxs => ?_⟩
  obtain ⟨b, hb, hbo⟩ := Canon.Models.MobiusBand.frame_zero_orientation_iff hx hxs
  exact ⟨b, fun i => (hb i).2, hbo⟩

theorem not_exists_mobiusBand_unflipped :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Canon.Models.MobiusBand.Band,
      d.seam = Canon.Models.MobiusBand.seam ∧
      ∀ x ∈ (Canon.Models.MobiusBand.chart 0).source, ∀ hx : x ∉ d.seam,
        ∃ b : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ) x),
          (∀ i, b i = (Canon.Models.MobiusBand.frame 0 (Canon.Models.MobiusBand.stdB i) x).2) ∧
          b.orientation = d.orient x hx := by
  rintro ⟨d, hs, ho⟩
  have h00 : |(0 : ℝ)| < 1 / 2 := by rw [abs_zero]; norm_num
  obtain ⟨hx₀, -⟩ := Canon.Models.MobiusBand.mk_mem_chart_zero 0 h00
  have h0 : Canon.Models.MobiusBand.mk (0, 0) ∈ d.seam := by
    rw [hs]; exact Canon.Models.MobiusBand.mk_zero_mem_seam 0
  obtain ⟨U, hU, φ, -, hz, -, -, ⟨v, hv, s, hb⟩, h7⟩ := d.exists_defining_function _ h0
  obtain ⟨W, hW, hWU, hWc, t, ht⟩ := Canon.Models.MobiusBand.frame_zero_sign_const hx₀ hU v hv
    fun x hx => by obtain ⟨b, hb', -⟩ := hb x hx; exact ⟨b, hb'⟩
  have side : ∀ x ∈ W, ∀ hxs : x ∉ d.seam, ((0 < φ x ↔ s = true) ↔ t) := by
    intro x hxW hxs
    obtain ⟨b, hbv, hbo⟩ := hb x (hWU hxW)
    obtain ⟨f, hf, hfo⟩ := ho x (hWc hxW) hxs
    rw [← ht x hxW b f (fun i => (hbv i).2) hf, hfo]
    exact (eq_comm.trans (hbo hxs)).symm
  obtain ⟨hpos, hneg⟩ := h7 _ (mem_of_mem_nhds hU) h0
  obtain ⟨p, hpW, hpU, hp⟩ := mem_closure_iff_nhds.1 hpos W hW
  obtain ⟨q, hqW, hqU, hq⟩ := mem_closure_iff_nhds.1 hneg W hW
  have e1 := side p hpW fun h => hp.ne' ((hz p hpU).2 h)
  have e2 := side q hqW fun h => hq.ne ((hz q hqU).2 h)
  have hφq : ¬ 0 < φ q := not_lt.2 hq.le
  simp only [hp, true_iff] at e1
  simp only [hφq, false_iff] at e2
  exact absurd (e1.trans e2.symm) (iff_not_self)

theorem not_exists_mobiusBand_seam_empty :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Canon.Models.MobiusBand.Band, d.seam = ∅ := by
  rintro ⟨d, hd⟩
  have hns : ∀ x, x ∉ d.seam := fun x => by rw [hd]; exact notMem_empty x
  set A : Set (ℝ × ℝ) :=
    {p | Canon.Models.MobiusBand.AgreesStd d hns (Canon.Models.MobiusBand.mk p) p.1} with hA
  have hev : ∀ p₀, ∀ᶠ p in 𝓝 p₀, (p ∈ A ↔ p₀ ∈ A) := fun p₀ =>
    (Canon.Models.MobiusBand.eventually_agreesStd d hns p₀).mono fun _ h => Iff.of_eq h
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun p₀ h => (hev p₀).mono fun _ hp => hp.2 h
  have hAc : IsClosed A := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p₀ h =>
    (hev p₀).mono fun _ hp h' => h (hp.1 h'))
  have h2 : Canon.Models.MobiusBand.deck 1 (0, 0) ∈ A ↔ (0, 0) ∉ A :=
    Canon.Models.MobiusBand.agreesStd_deck_one d hns (0, 0)
  rcases isClopen_iff.1 ⟨hAc, hAo⟩ with h | h
  · rw [h] at h2; exact notMem_empty _ (h2.2 (notMem_empty _))
  · rw [h] at h2; exact h2.1 (mem_univ _) (mem_univ _)

theorem exists_plane_empty_seam :
    ∃ d : DisorientedManifold 𝓘(ℝ, E2) E2, d.seam = ∅ ∧
      ∀ x hx, d.orient x hx = planeStdBasis.orientation :=
  ⟨{ seam := ∅
     orient := fun _ _ => planeStdBasis.orientation
     fringe := fun x h => absurd h (notMem_empty x)
     exists_frame := fun _ _ => ⟨univ, univ_mem, fun x _ => notMem_empty x, planeFrame,
       fun i => (continuous_planeFrame i).continuousOn, true,
       fun _ _ => ⟨planeStdBasis, fun _ => ⟨rfl, rfl⟩, iff_of_true rfl rfl⟩⟩
     exists_defining_function := fun x₀ hx => absurd hx (notMem_empty x₀) }, rfl, fun _ _ => rfl⟩

def closedMobiusBand : DisorientedManifold (modelWithCornersEuclideanHalfSpace 2)
    Canon.Models.ClosedMobiusBand.ClosedBand where
  seam := Canon.Models.ClosedMobiusBand.cseam
  orient x _ := Canon.Models.ClosedMobiusBand.orientC x
  fringe x _ := Canon.Models.ClosedMobiusBand.cfringe x
  exists_frame := Canon.Models.ClosedMobiusBand.exists_frame
  exists_defining_function x₀ hx₀ := by
    obtain ⟨U, hU, φ, h1, h2, h3, h4, h5, -, h7⟩ :=
      Canon.Models.ClosedMobiusBand.exists_defining_function x₀ hx₀
    exact ⟨U, hU, φ, h1, h2, h3, h4, h5, h7⟩

theorem closedMobiusBand_boundary_nonempty :
    ((modelWithCornersEuclideanHalfSpace 2).boundary
      Canon.Models.ClosedMobiusBand.ClosedBand).Nonempty :=
  ⟨_, (Canon.Models.ClosedMobiusBand.ends_mem 1 (by norm_num)).2⟩

theorem closedMobiusBand_seam_inter_boundary :
    closedMobiusBand.seam ∩ (modelWithCornersEuclideanHalfSpace 2).boundary
        Canon.Models.ClosedMobiusBand.ClosedBand =
      {Canon.Models.ClosedMobiusBand.cmk (0, -1), Canon.Models.ClosedMobiusBand.cmk (0, 1)} ∧
    Canon.Models.ClosedMobiusBand.cmk (0, -1) ≠ Canon.Models.ClosedMobiusBand.cmk (0, 1) :=
  ⟨Canon.Models.ClosedMobiusBand.cseam_inter_boundary,
    Canon.Models.ClosedMobiusBand.cmk_ends_ne⟩

theorem not_exists_closedMobiusBand_seam_empty :
    ¬ ∃ d : DisorientedManifold (modelWithCornersEuclideanHalfSpace 2)
      Canon.Models.ClosedMobiusBand.ClosedBand, d.seam = ∅ := by
  rintro ⟨d, hd⟩
  have hns : ∀ x, x ∉ d.seam := fun x => by rw [hd]; exact notMem_empty x
  refine Canon.Models.ClosedMobiusBand.not_exists_continuous_orientation
    (fun x => d.orient x (hns x)) fun x₀ => ?_
  obtain ⟨U, hU, hU', v, hv, s, hb⟩ := d.exists_frame x₀ (hns x₀)
  exact ⟨U, hU, v, hv, s, hb⟩

end Khovanov.DisorientedManifold

namespace Canon.Models.MobiusBand

def CoreFringe (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band) (p : ℝ × ℝ) : Prop :=
  ∃ h : mk p ∈ d.seam, (nrm p : TangentSpace 𝓘(ℝ, ℝ × ℝ) (mk p)) ∈ d.fringe (mk p) h

theorem coreFringe_iff (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band) (hd : d.seam = core)
    {U : Set Band} {φ : Band → ℝ} (h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ φ U)
    (h2 : ∀ x ∈ U, φ x = 0 ↔ x ∈ d.seam)
    (h3 : ∀ x ∈ U, x ∈ d.seam → mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (h4 : ∀ x ∈ U, ∀ hx : x ∈ d.seam,
      d.fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) φ x v)})
    {p : ℝ × ℝ} (hpU : U ∈ 𝓝 (mk p)) (hp : p.2 = 0) :
    (CoreFringe d p ↔ 0 < nder φ p) ∧ nder φ p ≠ 0 := by
  have hx : mk p ∈ d.seam := by rw [hd]; exact (mk_mem_core_iff p).2 hp
  have hxU : mk p ∈ U := mem_of_mem_nhds hpU
  have hmd := (h1.contMDiffAt hpU).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  refine ⟨⟨fun ⟨h, hm⟩ => ?_, fun h => ⟨hx, ?_⟩⟩, ?_⟩
  · rw [h4 _ hxU h] at hm
    rw [nder_eq hmd]
    exact hm
  · rw [h4 _ hxU hx]
    rw [nder_eq hmd] at h
    exact h
  · refine nder_ne_zero hmd (h3 _ hxU hx) ?_
    have hc : Continuous fun t : ℝ => mk (t, p.2) := continuous_mk.comp (by fun_prop)
    filter_upwards [hc.continuousAt.preimage_mem_nhds hpU] with t ht
    exact (h2 _ ht).2 (by rw [hd]; exact (mk_mem_core_iff (t, p.2)).2 hp)

theorem eventually_coreFringe (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band)
    (hd : d.seam = core) (p₀ : ℝ × ℝ) (hp₀ : p₀.2 = 0) :
    ∀ᶠ p in 𝓝 p₀, p.2 = 0 → (CoreFringe d p ↔ CoreFringe d p₀) := by
  have hx₀ : mk p₀ ∈ d.seam := by rw [hd]; exact (mk_mem_core_iff p₀).2 hp₀
  obtain ⟨U, hU, φ, h1, h2, h3, h4, -, -⟩ := d.exists_defining_function _ hx₀
  have hg : ContinuousAt (nder φ) p₀ := continuousAt_nder (h1.contMDiffAt hU)
  obtain ⟨e₀, hne⟩ := coreFringe_iff d hd h1 h2 h3 h4 hU hp₀
  have hs : ∀ᶠ p in 𝓝 p₀, (0 < nder φ p ↔ 0 < nder φ p₀) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hg.eventually (Iio_mem_nhds h)).mono fun p hp => iff_of_false (lt_asymm hp)
        (lt_asymm h)
    · exact (hg.eventually (Ioi_mem_nhds h)).mono fun p hp => iff_of_true hp h
  have hU' : ∀ᶠ p in 𝓝 p₀, U ∈ 𝓝 (mk p) :=
    continuous_mk.continuousAt.eventually (eventually_eventually_nhds.2 hU)
  filter_upwards [hs, hU'] with p hps hpU hp
  exact ((coreFringe_iff d hd h1 h2 h3 h4 hpU hp).1.trans hps).trans e₀.symm

theorem coreFringe_deck_one (d : Khovanov.DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Band)
    (hd : d.seam = core) (p : ℝ × ℝ) (hp : p.2 = 0) :
    CoreFringe d (deck 1 p) ↔ ¬ CoreFringe d p := by
  have he : mk (deck 1 p) = mk p := (mk_eq_mk.2 ⟨1, rfl⟩).symm
  have hx : mk p ∈ d.seam := by rw [hd]; exact (mk_mem_core_iff p).2 hp
  obtain ⟨U, hU, φ, h1, h2, h3, h4, -, -⟩ := d.exists_defining_function _ hx
  have hU1 : U ∈ 𝓝 (mk (deck 1 p)) := by rw [he]; exact hU
  have hp1 : (deck 1 p).2 = 0 := by simp only [deck, hp, mul_zero]
  obtain ⟨e₀, hne⟩ := coreFringe_iff d hd h1 h2 h3 h4 hU hp
  obtain ⟨e₁, -⟩ := coreFringe_iff d hd h1 h2 h3 h4 hU1 hp1
  have hflip := nder_deck_one
    ((h1.contMDiffAt hU).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  rw [e₁, e₀, hflip, neg_pos]
  exact ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h) hne⟩

def unitStrip : TopologicalSpace.Opens E2 :=
  ⟨{x | |x 1| < 1}, isOpen_lt (continuous_abs.comp
    Khovanov.DisorientedManifold.planeProj.continuous) continuous_const⟩

def e0 : E2 := PiLp.single 2 0 1

def e1 : E2 := PiLp.single 2 1 1

theorem e0_zero : e0 0 = 1 := by rw [e0, PiLp.single_apply, if_pos rfl]

theorem e0_one : e0 1 = 0 := by rw [e0, PiLp.single_apply, if_neg (by decide)]

theorem e1_zero : e1 0 = 0 := by rw [e1, PiLp.single_apply, if_neg (by decide)]

def tauE (x : E2) : E2 := WithLp.toLp 2 ![x 0 + 1, -x 1]

def tau (x : unitStrip) : unitStrip :=
  ⟨tauE x, show |-(x : E2) 1| < 1 by rw [abs_neg]; exact x.2⟩

def flipE (v : E2) : E2 := WithLp.toLp 2 ![v 0, -v 1]

theorem flipE_e1 : flipE e1 = -e1 := PiLp.ext fun i => by
  fin_cases i
  · show e1 0 = -e1 0
    rw [e1_zero, neg_zero]
  · rfl

def stripPt (t : ℝ) : unitStrip :=
  ⟨t • e0, show |t • e0 1| < 1 by rw [e0_one, smul_zero, abs_zero]; exact one_pos⟩

theorem tau_stripPt (t : ℝ) : tau (stripPt t) = stripPt (t + 1) :=
  Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · show t • e0 0 + 1 = (t + 1) • e0 0
      rw [e0_zero, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    · show -(t • e0 1) = (t + 1) • e0 1
      rw [e0_one, smul_zero, smul_zero, neg_zero])

def ext0 (φ : unitStrip → ℝ) (y : E2) : ℝ := by
  classical
  exact if h : y ∈ unitStrip then φ ⟨y, h⟩ else 0

def sder (φ : unitStrip → ℝ) (x : unitStrip) : E2 →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ x

theorem eventually_chart_symm (φ : unitStrip → ℝ) (x : unitStrip) :
    (fun y => φ ((chartAt E2 x).symm y)) =ᶠ[𝓝 (x : E2)] ext0 φ := by
  filter_upwards [TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq unitStrip (x := x),
    unitStrip.isOpen.mem_nhds x.2] with y hy hyU
  have h : (chartAt E2 x).symm y = ⟨y, hyU⟩ := Subtype.ext hy.symm
  rw [h, ext0, dif_pos (show y ∈ unitStrip from hyU)]

theorem hasFDerivAt_ext0 {φ : unitStrip → ℝ} {x : unitStrip}
    (hφ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) φ x) : HasFDerivAt (ext0 φ) (sder φ x) (x : E2) := by
  obtain ⟨-, hd⟩ := hφ.hasMFDerivAt
  change HasFDerivWithinAt (fun y => φ ((chartAt E2 x).symm y)) _ (range (𝓡 2)) (x : E2) at hd
  rw [modelWithCornersSelf_coe, range_id] at hd
  have hd' : HasFDerivAt (fun y => φ ((chartAt E2 x).symm y)) (sder φ x) (x : E2) :=
    hasFDerivWithinAt_univ.1 hd
  exact hd'.congr_of_eventuallyEq (eventually_chart_symm φ x).symm

theorem contDiffAt_ext0 {φ : unitStrip → ℝ} {x : unitStrip}
    (hφ : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ x) : ContDiffAt ℝ ∞ (ext0 φ) (x : E2) := by
  obtain ⟨-, hd⟩ := contMDiffAt_iff.1 hφ
  change ContDiffWithinAt ℝ ∞ (fun y => φ ((chartAt E2 x).symm y)) (range (𝓡 2)) (x : E2) at hd
  rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at hd
  exact hd.congr_of_eventuallyEq (eventually_chart_symm φ x).symm

theorem eventually_mem_of_mem_nhds {x : unitStrip} {U : Set unitStrip} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (x : E2), ∃ h : y ∈ unitStrip, (⟨y, h⟩ : unitStrip) ∈ U := by
  have hm : Subtype.val '' U ∈ 𝓝 (x : E2) := by
    rw [← unitStrip.isOpenEmbedding'.map_nhds_eq x]
    exact image_mem_map hU
  filter_upwards [hm] with y ⟨z, hz, hzy⟩
  subst hzy
  exact ⟨z.2, hz⟩

theorem normal_ne_zero_E2 {f : E2 → ℝ} {L : E2 →L[ℝ] ℝ} {y : E2} (hf : HasFDerivAt f L y)
    (hy : y 1 = 0) (hz : ∀ᶠ z in 𝓝 y, z 1 = 0 → f z = 0) (hL : L ≠ 0) : L e1 ≠ 0 := by
  have hc : HasDerivAt (fun s : ℝ => y + s • e0) ((1 : ℝ) • e0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const e0).const_add y
  have hf' : HasFDerivAt f L (y + (0 : ℝ) • e0) := by rwa [zero_smul, add_zero]
  have h1 : HasDerivAt (fun s : ℝ => f (y + s • e0)) (L ((1 : ℝ) • e0)) 0 :=
    hf'.comp_hasDerivAt 0 hc
  have hct : Tendsto (fun s : ℝ => y + s • e0) (𝓝 0) (𝓝 y) := by
    have h := (continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ)
      (f := fun s : ℝ => y + s • e0)
    rwa [zero_smul, add_zero] at h
  have h0 : HasDerivAt (fun s : ℝ => f (y + s • e0)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ((hct.eventually hz).mono
      fun s hs => hs (show y 1 + s • e0 1 = 0 by rw [hy, e0_one, smul_zero, add_zero]))
  have e : L e0 = 0 := by rw [← one_smul ℝ e0]; exact h1.unique h0
  intro h
  refine hL (ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun i => ?_))
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  fin_cases i
  · exact e
  · exact h

def StripFringe (d : Khovanov.DisorientedManifold (𝓡 2) unitStrip) (v : E2) (x : unitStrip) :
    Prop :=
  ∃ h : x ∈ d.seam, (v : TangentSpace (𝓡 2) x) ∈ d.fringe x h

theorem stripFringe_iff (d : Khovanov.DisorientedManifold (𝓡 2) unitStrip)
    (hd : d.seam = {x : unitStrip | (x : E2) 1 = 0}) {U : Set unitStrip} {φ : unitStrip → ℝ}
    (h1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ U)
    (h2 : ∀ x ∈ U, φ x = 0 ↔ x ∈ d.seam)
    (h3 : ∀ x ∈ U, x ∈ d.seam → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ x ≠ 0)
    (h4 : ∀ x ∈ U, ∀ hx : x ∈ d.seam,
      d.fringe x hx = {v | @LT.lt ℝ _ 0 (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) φ x v)})
    {x : unitStrip} (hxU : U ∈ 𝓝 x) (hx : (x : E2) 1 = 0) :
    (∀ v, StripFringe d v x ↔ 0 < sder φ x v) ∧ sder φ x e1 ≠ 0 ∧
      fderiv ℝ (ext0 φ) (x : E2) = sder φ x := by
  have hxs : x ∈ d.seam := by rw [hd]; exact hx
  have hxU' : x ∈ U := mem_of_mem_nhds hxU
  have hF := hasFDerivAt_ext0
    ((h1.contMDiffAt hxU).mdifferentiableAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  refine ⟨fun v => ⟨fun ⟨h, hm⟩ => ?_, fun h => ⟨hxs, ?_⟩⟩, ?_, hF.fderiv⟩
  · rw [h4 _ hxU' h] at hm
    exact hm
  · rw [h4 _ hxU' hxs]
    exact h
  · refine normal_ne_zero_E2 hF hx ?_ (h3 _ hxU' hxs)
    filter_upwards [eventually_mem_of_mem_nhds hxU] with y ⟨hy, hyU⟩ hy1
    rw [ext0, dif_pos hy]
    exact (h2 _ hyU).2 (by rw [hd]; exact hy1)

theorem eventually_stripFringe (d : Khovanov.DisorientedManifold (𝓡 2) unitStrip)
    (hd : d.seam = {x : unitStrip | (x : E2) 1 = 0}) (x₀ : unitStrip) (hx₀ : (x₀ : E2) 1 = 0) :
    ∀ᶠ y in 𝓝 (x₀ : E2), ∀ hy : y ∈ unitStrip, y 1 = 0 →
      (StripFringe d e1 ⟨y, hy⟩ ↔ StripFringe d e1 x₀) := by
  have hxs : x₀ ∈ d.seam := by rw [hd]; exact hx₀
  obtain ⟨U, hU, φ, h1, h2, h3, h4, -, -⟩ := d.exists_defining_function _ hxs
  have hg : ContinuousAt (fun y => fderiv ℝ (ext0 φ) y e1) (x₀ : E2) :=
    ((contDiffAt_ext0 (h1.contMDiffAt hU)).continuousAt_fderiv
      (WithTop.coe_ne_zero.2 ENat.top_ne_zero)).clm_apply continuousAt_const
  obtain ⟨e₀, hne, hD₀⟩ := stripFringe_iff d hd h1 h2 h3 h4 hU hx₀
  rw [← hD₀] at hne
  have hs : ∀ᶠ y in 𝓝 (x₀ : E2),
      (0 < fderiv ℝ (ext0 φ) y e1 ↔ 0 < fderiv ℝ (ext0 φ) (x₀ : E2) e1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hg.eventually (Iio_mem_nhds h)).mono fun y hy => iff_of_false (lt_asymm hy)
        (lt_asymm h)
    · exact (hg.eventually (Ioi_mem_nhds h)).mono fun y hy => iff_of_true hy h
  have hU' : ∀ᶠ y in 𝓝 (x₀ : E2), ∀ hy : y ∈ unitStrip, U ∈ 𝓝 (⟨y, hy⟩ : unitStrip) := by
    filter_upwards [eventually_mem_of_mem_nhds (eventually_mem_nhds_iff.2 hU)] with y ⟨hy, hyU⟩
    intro hy'
    exact hyU
  filter_upwards [hs, hU'] with y hys hyU hy hy1
  obtain ⟨e, -, hD⟩ := stripFringe_iff d hd h1 h2 h3 h4 (hyU hy) hy1
  rw [e, e₀, ← hD, ← hD₀]
  exact hys

theorem stripFringe_neg (d : Khovanov.DisorientedManifold (𝓡 2) unitStrip)
    (hd : d.seam = {x : unitStrip | (x : E2) 1 = 0}) (x : unitStrip) (hx : (x : E2) 1 = 0) :
    StripFringe d (-e1) x ↔ ¬ StripFringe d e1 x := by
  have hxs : x ∈ d.seam := by rw [hd]; exact hx
  obtain ⟨U, hU, φ, h1, h2, h3, h4, -, -⟩ := d.exists_defining_function _ hxs
  obtain ⟨e, hne, -⟩ := stripFringe_iff d hd h1 h2 h3 h4 hU hx
  rw [e, e, map_neg, neg_pos]
  exact ⟨fun h h' => lt_asymm h h', fun h => lt_of_le_of_ne (not_lt.1 h) hne⟩

end Canon.Models.MobiusBand

namespace Khovanov.DisorientedManifold

theorem not_exists_mobiusBand_core_seam :
    ¬ ∃ d : DisorientedManifold 𝓘(ℝ, ℝ × ℝ) Canon.Models.MobiusBand.Band,
      d.seam = Canon.Models.MobiusBand.core := by
  rintro ⟨d, hd⟩
  refine Canon.Models.MobiusBand.not_exists_locallyConstant_antiperiodic
    ⟨fun t => Canon.Models.MobiusBand.CoreFringe d (t, 0), fun t₀ => ?_, fun t => ?_⟩
  · have hc : Tendsto (fun t : ℝ => (t, (0 : ℝ))) (𝓝 t₀) (𝓝 (t₀, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto t₀
    exact (hc.eventually (Canon.Models.MobiusBand.eventually_coreFringe d hd (t₀, 0) rfl)).mono
      fun t ht => ht rfl
  · have h := Canon.Models.MobiusBand.coreFringe_deck_one d hd (t, 0) rfl
    rwa [show Canon.Models.MobiusBand.deck 1 (t, 0) = (t + 1, 0) by
      simp only [Canon.Models.MobiusBand.deck, Int.cast_one, mul_zero]] at h

theorem not_exists_strip_seam_deck_invariant_fringe :
    ¬ ∃ d : DisorientedManifold (𝓡 2) Canon.Models.MobiusBand.unitStrip,
      d.seam = {x : Canon.Models.MobiusBand.unitStrip | (x : E2) 1 = 0} ∧
      ∀ x (hx : x ∈ d.seam) (hτ : Canon.Models.MobiusBand.tau x ∈ d.seam) (v : E2),
        ((v : TangentSpace (𝓡 2) x) ∈ d.fringe x hx ↔
          (Canon.Models.MobiusBand.flipE v :
            TangentSpace (𝓡 2) (Canon.Models.MobiusBand.tau x)) ∈
            d.fringe (Canon.Models.MobiusBand.tau x) hτ) := by
  rintro ⟨d, hd, hτ⟩
  have hpt : ∀ t, ((Canon.Models.MobiusBand.stripPt t : Canon.Models.MobiusBand.unitStrip) :
      E2) 1 = 0 := fun t =>
    show t • Canon.Models.MobiusBand.e0 1 = 0 by rw [Canon.Models.MobiusBand.e0_one, smul_zero]
  refine Canon.Models.MobiusBand.not_exists_locallyConstant_antiperiodic
    ⟨fun t => Canon.Models.MobiusBand.StripFringe d Canon.Models.MobiusBand.e1
      (Canon.Models.MobiusBand.stripPt t), fun t₀ => ?_, fun t => ?_⟩
  · have hc : Tendsto (fun t : ℝ => t • Canon.Models.MobiusBand.e0) (𝓝 t₀)
        (𝓝 (t₀ • Canon.Models.MobiusBand.e0)) :=
      (continuous_id.smul continuous_const).tendsto t₀
    exact (hc.eventually (Canon.Models.MobiusBand.eventually_stripFringe d hd _ (hpt t₀))).mono
      fun t ht => ht (Canon.Models.MobiusBand.stripPt t).2 (hpt t)
  · have hx : Canon.Models.MobiusBand.stripPt t ∈ d.seam := by rw [hd]; exact hpt t
    have hτx : Canon.Models.MobiusBand.tau (Canon.Models.MobiusBand.stripPt t) ∈ d.seam := by
      rw [Canon.Models.MobiusBand.tau_stripPt, hd]; exact hpt (t + 1)
    have key : Canon.Models.MobiusBand.StripFringe d Canon.Models.MobiusBand.e1
          (Canon.Models.MobiusBand.stripPt t) ↔
        Canon.Models.MobiusBand.StripFringe d
          (Canon.Models.MobiusBand.flipE Canon.Models.MobiusBand.e1)
          (Canon.Models.MobiusBand.tau (Canon.Models.MobiusBand.stripPt t)) :=
      ⟨fun ⟨h, hm⟩ => ⟨hτx, (hτ _ h hτx _).1 hm⟩, fun ⟨h, hm⟩ => ⟨hx, (hτ _ hx h _).2 hm⟩⟩
    rw [Canon.Models.MobiusBand.flipE_e1, Canon.Models.MobiusBand.tau_stripPt,
      Canon.Models.MobiusBand.stripFringe_neg d hd _ (hpt (t + 1))] at key
    exact ⟨fun h h' => key.1 h' h, fun h => Classical.byContradiction fun h' => h (key.2 h')⟩

end Khovanov.DisorientedManifold

namespace Khovanov.DisorientedManifold

theorem exists_line_reversed_seam :
    ∃ d : DisorientedManifold 𝓘(ℝ, ℝ) ℝ, d.seam = {0} ∧ ∀ x hx, d.orient x hx =
      if 0 < x then
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
      else -((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation :=
  ⟨lineStandard, rfl, fun _ _ => rfl⟩

end Khovanov.DisorientedManifold

namespace Khovanov.DisorientedManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

theorem isClosed_seam (d : DisorientedManifold I M) : IsClosed d.seam := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨U, hU, hU', -⟩ := d.exists_frame x hx
  exact mem_of_superset hU hU'

theorem not_exists_halfPlane_boundary_seam :
    ¬ ∃ d : DisorientedManifold (modelWithCornersEuclideanHalfSpace 2) (EuclideanHalfSpace 2),
      d.seam = {x | x.val 0 = 0} := by
  rintro ⟨d, hs⟩
  have h0 : (0 : H2) ∈ d.seam := by rw [hs]; show (0 : E2) 0 = 0; simp
  obtain ⟨U, hU, φ, hφ, hz, -, -, -, h7⟩ := d.exists_defining_function 0 h0
  obtain ⟨hpos, hneg⟩ := h7 0 (mem_of_mem_nhds hU) h0
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hW : Subtype.val ⁻¹' Metric.ball (0 : H2).val ε ∈ 𝓝 (0 : H2) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  obtain ⟨p, hpb, hpU, hp⟩ := mem_closure_iff_nhds.1 hpos _ hW
  obtain ⟨q, hqb, hqU, hq⟩ := mem_closure_iff_nhds.1 hneg _ hW
  have hoff : ∀ y ∈ U, φ y ≠ 0 → 0 < y.val 0 := fun y hy hne =>
    lt_of_le_of_ne y.2 fun h => hne ((hz y hy).2 (by rw [hs]; exact h.symm))
  have hp0 := hoff p hpU hp.ne'
  have hq0 := hoff q hqU hq.ne
  set σ : ℝ → ℝ := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) with hσ
  have hσc : Continuous σ := continuous_subtype_val.comp continuous_projIcc
  have hσ0 : ∀ t, 0 ≤ σ t := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t).2.1
  have hσ1 : ∀ t, σ t ≤ 1 := fun t => (Set.projIcc (0 : ℝ) 1 zero_le_one t).2.2
  have hc0 : ∀ t, 0 < ((1 - σ t) • p.val + σ t • q.val : E2) 0 := fun t => by
    have e : ((1 - σ t) • p.val + σ t • q.val : E2) 0 = (1 - σ t) * p.val 0 + σ t * q.val 0 := by
      simp
    rw [e]
    rcases eq_or_lt_of_le (hσ0 t) with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h hq0, mul_nonneg (sub_nonneg.2 (hσ1 t)) hp0.le]
  set γ : ℝ → H2 := fun t => ⟨(1 - σ t) • p.val + σ t • q.val, (hc0 t).le⟩ with hγ
  have hγc : Continuous γ :=
    (((continuous_const.sub hσc).smul continuous_const).add
      (hσc.smul continuous_const)).subtype_mk _
  have hγU : ∀ t, γ t ∈ U := fun t => hVU (hball
    ((convex_ball (0 : H2).val ε) hpb hqb (sub_nonneg.2 (hσ1 t)) (hσ0 t) (by ring)))
  have hγ0 : γ 0 = p := Subtype.ext (by
    show (1 - σ 0) • p.val + σ 0 • q.val = p.val
    rw [show σ 0 = 0 by simp [hσ, Set.projIcc_left]]; simp)
  have hγ1 : γ 1 = q := Subtype.ext (by
    show (1 - σ 1) • p.val + σ 1 • q.val = q.val
    rw [show σ 1 = 1 by simp [hσ, Set.projIcc_right]]; simp)
  have hcont : ContinuousOn (fun t => φ (γ t)) (Icc (0 : ℝ) 1) :=
    (hφ.continuousOn.comp hγc.continuousOn fun t _ => hγU t)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Icc (φ (γ 1)) (φ (γ 0)) by rw [hγ0, hγ1]; exact ⟨hq.le, hp.le⟩)
  have hts : γ t ∈ d.seam := (hz _ (hγU t)).1 ht
  rw [hs] at hts
  exact (hc0 t).ne' hts

theorem exists_halfPlane_parabola_seam :
    ∃ d : DisorientedManifold (modelWithCornersEuclideanHalfSpace 2) (EuclideanHalfSpace 2),
      d.seam = {x | x.val 0 = x.val 1 ^ 2} ∧
      d.seam ∩ (modelWithCornersEuclideanHalfSpace 2).boundary (EuclideanHalfSpace 2) = {0} := by
  set e₀ : E2 := EuclideanSpace.single 0 1 with he₀
  set e₁ : E2 := EuclideanSpace.single 1 1 with he₁
  have hne := Module.Ray.ne_neg_self planeStdBasis.orientation
  have c0 : ∀ (y : E2) (a : ℝ), (y + a • e₀) 0 = y 0 + a := by
    intro y a; simp [he₀]
  have c1 : ∀ (y : E2) (a : ℝ), (y + a • e₀) 1 = y 1 := by
    intro y a; simp [he₀]
  have d0 : ∀ (y : E2) (a : ℝ), (y + a • e₁) 0 = y 0 := by
    intro y a; simp [he₁]
  have d1 : ∀ (y : E2) (a : ℝ), (y + a • e₁) 1 = y 1 + a := by
    intro y a; simp [he₁]
  set g : E2 → ℝ := fun y => planeProj₀ y - planeProj y * planeProj y with hg_def
  set D : E2 → (E2 →L[ℝ] ℝ) :=
    fun y => planeProj₀ - (planeProj y • planeProj + planeProj y • planeProj) with hD_def
  have hg : ∀ y, HasFDerivAt g (D y) y := fun y =>
    planeProj₀.hasFDerivAt.sub (planeProj.hasFDerivAt.mul planeProj.hasFDerivAt)
  have hgc : ContDiff ℝ ∞ g := planeProj₀.contDiff.sub (planeProj.contDiff.mul planeProj.contDiff)
  have hD0 : ∀ y, D y e₀ = 1 := fun y => by simp [hD_def, planeProj₀, planeProj, he₀]
  set φ : H2 → ℝ := fun p => g (𝓗 p) with hφ_def
  have hφv : ∀ p : H2, φ p = p.val 0 - p.val 1 * p.val 1 := fun p => rfl
  have hφc : Continuous φ := hgc.continuous.comp continuous_subtype_val
  have hzero : ∀ p : H2, φ p = 0 ↔ p.val 0 = p.val 1 ^ 2 := fun p => by
    rw [hφv, sub_eq_zero, sq]
  have hφd : ∀ x : H2, HasMFDerivAt 𝓗 𝓘(ℝ, ℝ) φ x (D (𝓗 x)) := fun x =>
    hasMFDerivAt_comp_model 𝓗 x (hg _)
  have hflip : ∀ a a₀ : ℝ, 0 < a * a₀ →
      (planeStdBasis.orientation =
          (if 0 < a then planeStdBasis.orientation else -planeStdBasis.orientation) ↔
        decide (0 < a₀) = true) := fun a a₀ ha => by
    split_ifs with h
    · simp only [true_iff, decide_eq_true_eq]; nlinarith
    · rw [iff_false_intro hne]
      simp only [false_iff, decide_eq_true_eq, not_lt]; nlinarith [not_lt.1 h]
  have hrev : ∀ a : ℝ, (planeStdBasis.orientation =
      (if 0 < a then planeStdBasis.orientation else -planeStdBasis.orientation) ↔
      (0 < a ↔ true = true)) := fun a => by
    split_ifs with h
    · simp [h]
    · simp [h, hne]
  refine ⟨{ seam := {x | x.val 0 = x.val 1 ^ 2}
            orient := fun x _ =>
              if 0 < φ x then planeStdBasis.orientation else -planeStdBasis.orientation
            fringe := fun x _ => {v | @LT.lt ℝ _ 0 (mfderiv 𝓗 𝓘(ℝ, ℝ) φ x v)}
            exists_frame := ?_
            exists_defining_function := ?_ }, rfl, ?_⟩
  · intro x₀ hx₀
    have hx₀' : φ x₀ ≠ 0 := fun h0 => hx₀ ((hzero x₀).1 h0)
    refine ⟨{x | 0 < φ x * φ x₀}, (isOpen_lt continuous_const
      (hφc.mul continuous_const)).mem_nhds (mul_self_pos.2 hx₀'), fun x hx h0 => ?_,
      halfPlaneFrame, fun i => (continuous_halfPlaneFrame i).continuousOn, decide (0 < φ x₀),
      fun x hx => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, hflip (φ x) (φ x₀) hx⟩⟩
    have hx' : 0 < φ x * φ x₀ := hx
    rw [(hzero x).2 h0, zero_mul] at hx'
    exact lt_irrefl _ hx'
  · intro x₀ _
    refine ⟨univ, univ_mem, φ,
      (hgc.comp_contMDiff (modelWithCornersEuclideanHalfSpace 2).contMDiff).contMDiffOn,
      fun x _ => hzero x, ?_, fun x _ _ => rfl,
      ⟨halfPlaneFrame, fun i => (continuous_halfPlaneFrame i).continuousOn, true,
        fun x _ => ⟨planeStdBasis, fun i => ⟨rfl, rfl⟩, fun _ => hrev (φ x)⟩⟩, ?_⟩
    · intro x _ _ h0
      have h1 := congrArg (fun L : E2 →L[ℝ] ℝ => L e₀) ((hφd x).mfderiv.symm.trans h0)
      have h2 : (1 : ℝ) = 0 := (hD0 _).symm.trans (h1.trans rfl)
      norm_num at h2
    · intro x _ hx
      have hx' : x.val 0 = x.val 1 ^ 2 := hx
      have hx0 : 0 ≤ x.val 0 := x.2
      have hcl : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact Set.mem_Ici.2 le_rfl
      obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℝ, 0 ≤ σ * x.val 1 ∧ σ * σ = 1 := by
        rcases le_total 0 (x.val 1) with h | h
        · exact ⟨1, by linarith, by norm_num⟩
        · exact ⟨-1, by linarith, by norm_num⟩
      constructor
      · let f : ℝ → H2 := fun t => ⟨x.val + t ^ 2 • e₀, by
          show 0 ≤ (x.val + t ^ 2 • e₀) 0
          rw [c0]; nlinarith [sq_nonneg t]⟩
        have hf : Continuous f :=
          (continuous_const.add ((continuous_pow 2).smul continuous_const)).subtype_mk _
        have hf0 : f 0 = x := Subtype.ext (by simp [f])
        have := map_mem_closure (f := f) (t := {y | y ∈ univ ∧ 0 < φ y}) hf hcl
          (fun t (ht : 0 < t) => ⟨trivial, by
            rw [hφv]
            show 0 < (x.val + t ^ 2 • e₀) 0 - (x.val + t ^ 2 • e₀) 1 * (x.val + t ^ 2 • e₀) 1
            rw [c0, c1, hx']
            nlinarith [mul_pos ht ht]⟩)
        rwa [hf0] at this
      · let f : ℝ → H2 := fun t => ⟨x.val + (σ * t) • e₁, by
          show 0 ≤ (x.val + (σ * t) • e₁) 0
          rw [d0]; exact hx0⟩
        have hf : Continuous f :=
          (continuous_const.add ((continuous_const.mul continuous_id).smul
            continuous_const)).subtype_mk _
        have hf0 : f 0 = x := Subtype.ext (by simp [f])
        have := map_mem_closure (f := f) (t := {y | y ∈ univ ∧ φ y < 0}) hf hcl
          (fun t (ht : 0 < t) => ⟨trivial, by
            rw [hφv]
            show (x.val + (σ * t) • e₁) 0 -
              (x.val + (σ * t) • e₁) 1 * (x.val + (σ * t) • e₁) 1 < 0
            rw [d0, d1, hx']
            have e : (x.val 1 + σ * t) * (x.val 1 + σ * t) =
                x.val 1 ^ 2 + 2 * t * (σ * x.val 1) + t * t * (σ * σ) := by ring
            rw [e, hσ2]
            nlinarith [mul_nonneg ht.le hσ1, mul_pos ht ht]⟩)
        rwa [hf0] at this
  · refine Set.ext fun x => ⟨fun ⟨hx, hb⟩ => ?_, fun hx => ?_⟩
    · have hx' : x.val 0 = x.val 1 ^ 2 := hx
      have h0 : x.val 0 = 0 := (mem_boundary_halfSpace_iff x).1 hb
      have h1 : x.val 1 = 0 := by
        rw [h0] at hx'
        exact pow_eq_zero_iff (two_ne_zero) |>.1 hx'.symm
      refine Subtype.ext ((WithLp.ext_iff _).2 (funext fun i => ?_))
      fin_cases i
      · exact h0
      · exact h1
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨show (0 : E2) 0 = (0 : E2) 1 ^ 2 by simp,
        (mem_boundary_halfSpace_iff 0).2 (show (0 : E2) 0 = 0 by simp)⟩

end Khovanov.DisorientedManifold
