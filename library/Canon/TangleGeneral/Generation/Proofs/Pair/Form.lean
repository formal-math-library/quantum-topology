import Canon.Lemmas.TangleGeneral.PairProfile
import Canon.TangleGeneral.Generation.Proofs.Classes.Marked
import Mathlib.Data.Matrix.Mul

/-!
# The form of a pair of horizontal points

A pair arc is a smooth family of curves over the extended simplex, on parameter intervals about
`0` which are bounded near each parameter, whose horizontal velocity has constant length along
each curve and is positive on one covector along it. A marked family of curves has this form in a
cell when its members are the curves in the boxes, they stay over the cell in the first
directions, the height is a pair profile in the gap of the last direction, and the marks are
positive on the velocities.

## Main definitions

* `TangleGeneral.Generation.PairArc`: the families of curves.
* `TangleGeneral.Generation.PairArc.IsFormOf`: a marked family has the form.
* `TangleGeneral.Generation.IsPairForm`: the marked families which have it.

## Main results

* `TangleGeneral.Generation.PairArc.strictMonoOn_covector`, `injOn_path`: the curves are embedded.
* `TangleGeneral.Generation.IsPairForm.spatial`: the form is kept by pulling back.
-/

open Set Filter HigherBord
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ}

/-- Families of curves in `k + 1` coordinates with constant horizontal speed along each curve and
horizontal velocities on one side of a hyperplane. -/
structure PairArc (k l : ℕ) where
  /-- The domain of the times and the parameters. -/
  domain : Set (ℝ × (Fin (l + 1) → ℝ))
  /-- The curves. -/
  path : ℝ × (Fin (l + 1) → ℝ) → Fin (k + 1) → ℝ
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- Time `0` is in the domain. -/
  zero_mem : ∀ s : ExtSimplex l, ((0, s.1) : ℝ × (Fin (l + 1) → ℝ)) ∈ domain
  /-- The times of one curve form an interval. -/
  ordConnected : ∀ s : ExtSimplex l, {v : ℝ | (v, s.1) ∈ domain}.OrdConnected
  /-- The times are bounded near each parameter. -/
  bounded : ∀ s₀ : ExtSimplex l, ∃ R, ∀ᶠ s in 𝓝 s₀, ∀ v, (v, s.1) ∈ domain → |v| ≤ R
  /-- The curves are smooth. -/
  smooth : ContDiffOn ℝ ∞ path domain
  /-- The horizontal speed is constant along a curve. -/
  speed : ∀ (s : ExtSimplex l) (v : ℝ), (v, s.1) ∈ domain →
    ∑ i : Fin k, deriv (fun u ↦ path (u, s.1) i.castSucc) v ^ 2 =
      ∑ i : Fin k, deriv (fun u ↦ path (u, s.1) i.castSucc) 0 ^ 2
  /-- Some covector is positive on all horizontal velocities of a curve. -/
  forward : ∀ s : ExtSimplex l, ∃ ξ : Fin k → ℝ, ∀ v, (v, s.1) ∈ domain →
    0 < ξ ⬝ᵥ fun i ↦ deriv (fun u ↦ path (u, s.1) i.castSucc) v

namespace PairArc

variable (A : PairArc k l)

/-- The times of one curve. -/
def times (s : ExtSimplex l) : Set ℝ :=
  {v | (v, s.1) ∈ A.domain}

/-- The times of one curve form an open set. -/
theorem isOpen_times (s : ExtSimplex l) : IsOpen (A.times s) :=
  A.isOpen_domain.preimage (Continuous.prodMk_left s.1)

/-- The curve at one parameter is smooth on its times. -/
theorem contDiffOn_slice (s : ExtSimplex l) :
    ContDiffOn ℝ ∞ (fun v ↦ A.path (v, s.1)) (A.times s) :=
  A.smooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ hv ↦ hv

/-- The height along one curve. -/
def height (s : ExtSimplex l) (v : ℝ) : ℝ :=
  A.path (v, s.1) (Fin.last k)

/-- The velocity along one curve. -/
def velocity (s : ExtSimplex l) (v : ℝ) : Fin (k + 1) → ℝ :=
  deriv (fun u ↦ A.path (u, s.1)) v

/-- The velocity in coordinates. -/
theorem hasDerivAt_path {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) (i : Fin (k + 1)) :
    HasDerivAt (fun u ↦ A.path (u, s.1) i) (A.velocity s v i) v :=
  hasDerivAt_pi.1 (((A.contDiffOn_slice s).differentiableOn (by simp) v hv).differentiableAt
    ((A.isOpen_times s).mem_nhds hv)).hasDerivAt i

/-- The positive covector increases along each curve. -/
theorem strictMonoOn_covector (s : ExtSimplex l) :
    ∃ ξ : Fin k → ℝ, StrictMonoOn (fun v ↦ ξ ⬝ᵥ fun i ↦ A.path (v, s.1) i.castSucc)
      (A.times s) := by
  obtain ⟨ξ, hξ⟩ := A.forward s
  have hd : ∀ v ∈ A.times s, HasDerivAt (fun v ↦ ξ ⬝ᵥ fun i ↦ A.path (v, s.1) i.castSucc)
      (ξ ⬝ᵥ fun i : Fin k ↦ A.velocity s v i.castSucc) v := fun v hv ↦
    HasDerivAt.fun_sum fun i _ ↦ (A.hasDerivAt_path hv i.castSucc).const_mul (ξ i)
  refine ⟨ξ, strictMonoOn_of_deriv_pos (A.ordConnected s).convex
    (fun v hv ↦ (hd v hv).continuousAt.continuousWithinAt) fun v hv ↦ ?_⟩
  have hv' : v ∈ A.times s := interior_subset hv
  rw [(hd v hv').deriv]
  refine (hξ v hv').trans_eq (congrArg (ξ ⬝ᵥ ·) (funext fun i ↦ ?_))
  exact (A.hasDerivAt_path hv' i.castSucc).deriv

/-- **The curves are embedded.** -/
theorem injOn_path (s : ExtSimplex l) : InjOn (fun v ↦ A.path (v, s.1)) (A.times s) := by
  obtain ⟨ξ, hξ⟩ := A.strictMonoOn_covector s
  exact fun u hu v hv e ↦ hξ.injOn hu hv
    (congrArg (fun p : Fin (k + 1) → ℝ ↦ ξ ⬝ᵥ fun i ↦ p i.castSucc) e)

/-- The curves do not stand still. -/
theorem velocity_ne_zero {s : ExtSimplex l} {v : ℝ} (hv : v ∈ A.times s) :
    A.velocity s v ≠ 0 := fun h ↦ by
  obtain ⟨ξ, hξ⟩ := A.forward s
  refine (hξ v hv).ne' ?_
  rw [show (fun i : Fin k ↦ deriv (fun u ↦ A.path (u, s.1) i.castSucc) v) = 0 from funext fun i ↦
    (A.hasDerivAt_path hv i.castSucc).deriv.trans (congrFun h _), dotProduct_zero]

/-- The pull back of a family of curves along a map of vertices. -/
def comap (f : Fin (m + 1) → Fin (l + 1)) : PairArc k m where
  domain := (fun q ↦ (q.1, ExtSimplex.pushforward f q.2)) ⁻¹' A.domain
  path q := A.path (q.1, ExtSimplex.pushforward f q.2)
  isOpen_domain := A.isOpen_domain.preimage
    (continuous_fst.prodMk ((ExtSimplex.pushforward f).continuous.comp continuous_snd))
  zero_mem s := A.zero_mem (ExtSimplex.map f s)
  ordConnected s := A.ordConnected (ExtSimplex.map f s)
  bounded s₀ := (A.bounded (ExtSimplex.map f s₀)).imp fun _ h ↦
    (ExtSimplex.continuous_map f).continuousAt.eventually h
  smooth := A.smooth.comp (contDiff_fst.prodMk
    ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)).contDiffOn fun _ hq ↦ hq
  speed s := A.speed (ExtSimplex.map f s)
  forward s := A.forward (ExtSimplex.map f s)

variable {kk : Fin (k + 1) → ℕ}

/-- The marked family has the members and the marks of the pair arc, in the cell. -/
structure IsFormOf (σ : MarkedSimplex kk l) (c : ∀ i, Fin (kk i)) : Prop where
  /-- The members are the curves in the boxes. -/
  carrier : ∀ x : Total 0 (k + 1) l, x ∈ σ.M ↔
    x.2 ∈ boxFamily σ.I ∧ ∃ v ∈ A.times x.2.2, A.path (v, x.2.2.1) = x.2.1
  /-- They stay over the cell in the first directions. -/
  cell : ∀ (s : ExtSimplex l), ∀ v ∈ A.times s, ∀ i : Fin k,
    A.path (v, s.1) i.castSucc ∈
      Ioo ((σ.I i.castSucc).b (c i.castSucc).castSucc s)
        ((σ.I i.castSucc).a (c i.castSucc).succ s)
  /-- The height is a pair profile in the gap of the last direction. -/
  profile : ∀ s : ExtSimplex l, IsPairProfile (A.times s) ((σ.I (Fin.last k)).a 0 s)
    ((σ.I (Fin.last k)).b (c (Fin.last k)).castSucc s)
    ((σ.I (Fin.last k)).a (c (Fin.last k)).succ s)
    ((σ.I (Fin.last k)).b (Fin.last (kk (Fin.last k))) s) (A.height s)
  /-- The marks are positive on the velocities. -/
  mark : ∀ (s : ExtSimplex l), ∀ v ∈ A.times s,
    ∀ h : ((0, A.path (v, s.1), s) : Total 0 (k + 1) l) ∈ σ.M,
      0 < σ.markAt h ⬝ᵥ A.velocity s v

/-- A form pulls back. -/
theorem IsFormOf.comap {A : PairArc k l} {σ : MarkedSimplex kk l} {c : ∀ i, Fin (kk i)}
    (hA : A.IsFormOf σ c) (f : Fin (m + 1) → Fin (l + 1)) :
    (A.comap f).IsFormOf (σ.spatial f) c where
  carrier x := hA.carrier (Total.map f x)
  cell s := hA.cell (ExtSimplex.map f s)
  profile s := hA.profile (ExtSimplex.map f s)
  mark s v hv hx := hA.mark (ExtSimplex.map f s) v hv hx

end PairArc

variable {kk : Fin (k + 1) → ℕ}

/-- **The form of a pair in a cell.** -/
def IsPairForm (σ : MarkedSimplex kk l) (c : ∀ i, Fin (kk i)) : Prop :=
  ∃ A : PairArc k l, A.IsFormOf σ c

/-- The form is kept by pulling back. -/
theorem IsPairForm.spatial {σ : MarkedSimplex kk l} {c : ∀ i, Fin (kk i)} (h : IsPairForm σ c)
    (f : Fin (m + 1) → Fin (l + 1)) : IsPairForm (σ.spatial f) c :=
  h.elim fun A hA ↦ ⟨A.comap f, hA.comap f⟩

end TangleGeneral.Generation
