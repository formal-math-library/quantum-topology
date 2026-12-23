/-
Tests for the space-time connection of a Ricci flow.
-/
import Canon.Lemmas.Links3.Riemannian.CosmologicalFlow
import Canon.Lemmas.Links3.Riemannian.RevolutionSurface
import Canon.Published3.Riemannian.ConnectionCurvature.Sanity
import Canon.Published3.Riemannian.ContravariantDerivative.Sanity
import Canon.Published3.Riemannian.CurvatureOperator.Sanity
import Canon.Published3.Riemannian.CurvatureReaction.Sanity
import Canon.Published3.Riemannian.Harnack.Sanity
import Canon.Published3.Riemannian.ScalarCurvature.Sanity
import Canon.Published3.Riemannian.SpaceTime
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for the space-time connection

* **The theorem of Chow and Chu**: for every solution of `∂_t g = -2 (Ric + μ g)` the space-time
  connection has all the properties of a space-time structure, and its curvature tensor consists of
  the curvature of `g` and of Hamilton's tensors `P` and `M`. For `μ = 1 / 2` it is the Harnack
  tensor, and every Ricci flow on positive times gives such a solution.
* Metrics with `Ric = -μ g`, such as hyperbolic space, are constant solutions.
* The values of the connection and of the inverse metric for the metric `dr² + r⁴ dμ² + dλ²`.
* Flat space-time, and flat space that shrinks. For each property of a space-time structure there is
  an example on flat space-time that lacks this property alone.
-/

namespace Published3.Riemannian.SpaceTimeSanity

open Filter Topology
open scoped ContDiff
open _root_.Riemannian (IsMetricOn E3 christoffel warpedMetric)
open _root_.Riemannian.Coord
open CosmologicalFlow (ricciUp gradScal)

variable {n : ℕ} {μ : ℝ} {g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {z : Space (n + 1)}
  {I : Set ℝ} {U : Set (Space n)}

/-! ### Functions on space-time -/

/-- The space part of a vector of space-time as a continuous linear map. -/
noncomputable def spacePartL : Space (n + 1) →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := spacePart
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The space part of the time direction is zero. -/
theorem spacePart_vec_zero : spacePart (vec (0 : Fin (n + 1))) = 0 := by
  ext i
  simp [spacePart, Fin.tail]

/-- The space part of a coordinate direction of space. -/
theorem spacePart_vec_succ (i : Fin n) : spacePart (vec i.succ) = vec i := by
  ext j
  simp [spacePart, Fin.tail, Pi.single_apply]

section Functions

variable {F : ℝ → Space n → ℝ} {f : Space (n + 1) → ℝ} (hI : IsOpen I) (hU : IsOpen U)
  (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U))
  (hf : ∀ w : Space (n + 1), w 0 ∈ I → spacePart w ∈ U → f w = F (w 0) (spacePart w))
  (ht : z 0 ∈ I) (hx : spacePart z ∈ U)

include hI hU hF ht hx

/-- A function that is smooth in the time and the position has a derivative. -/
theorem hasFDerivAt_family : HasFDerivAt (fun p : ℝ × Space n => F p.1 p.2)
    (fderiv ℝ (fun p : ℝ × Space n => F p.1 p.2) (z 0, spacePart z)) (z 0, spacePart z) :=
  ((hF.contDiffAt (x := (z 0, spacePart z)) ((hI.prod hU).mem_nhds ⟨ht, hx⟩)).differentiableAt
    (by simp)).hasFDerivAt

include hf

/-- The derivative of a function of the time and the position on space-time. -/
theorem hasFDerivAt_spaceTime : HasFDerivAt f
    ((fderiv ℝ (fun p : ℝ × Space n => F p.1 p.2) (z 0, spacePart z)).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).prod spacePartL)) z := by
  have hL := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).prod
    (spacePartL (n := n))).hasFDerivAt (x := z)
  refine (HasFDerivAt.comp z (hasFDerivAt_family hI hU hF ht hx) hL).congr_of_eventuallyEq ?_
  filter_upwards [hL.continuousAt.preimage_mem_nhds ((hI.prod hU).mem_nhds ⟨ht, hx⟩)] with w hw
  exact hf w hw.1 hw.2

/-- The partial derivatives in the space directions. -/
theorem pd_succ_spaceTime (i : Fin n) : pd i.succ f z = pd i (F (z 0)) (spacePart z) := by
  have h1 : HasFDerivAt (F (z 0)) _ (spacePart z) :=
    (hasFDerivAt_family hI hU hF ht hx).comp (f := fun x => (z 0, x)) (spacePart z)
      ((hasFDerivAt_const (z 0) _).prodMk (hasFDerivAt_id _))
  rw [pd, pd, (hasFDerivAt_spaceTime hI hU hF hf ht hx).fderiv, h1.fderiv]
  have h2 : spacePartL (vec i.succ) = vec i := spacePart_vec_succ i
  simp [h2]

/-- The partial derivative in the time direction. -/
theorem pd_zero_spaceTime {F' : ℝ}
    (hF' : HasDerivWithinAt (fun s => F s (spacePart z)) F' I (z 0)) : pd 0 f z = F' := by
  have h1 : HasDerivAt (fun s => F s (spacePart z)) _ (z 0) :=
    (hasFDerivAt_family hI hU hF ht hx).comp_hasDerivAt (f := fun s => (s, spacePart z)) (z 0)
      ((hasDerivAt_id (z 0)).prodMk (hasDerivAt_const (z 0) _))
  rw [(hF'.hasDerivAt (hI.mem_nhds ht)).unique h1, pd,
    (hasFDerivAt_spaceTime hI hU hF hf ht hx).fderiv]
  have h2 : spacePartL (vec 0) = (0 : Space n) := spacePart_vec_zero
  simp [h2]

end Functions

/-! ### The symbols of the connection -/

/-- The connection has no torsion. -/
theorem spaceTimeConnection_symm (hg : ∀ y u v, g (z 0) y u v = g (z 0) y v u)
    (u v : Space (n + 1)) : spaceTimeConnection μ g z u v = spaceTimeConnection μ g z v u := by
  simp only [spaceTimeConnection]
  rw [_root_.Riemannian.christoffel_comm hg, mul_comm (u 0) (v 0), sub_right_comm _ (u 0 • _)]

/-- The symbols with three space indices are the Christoffel symbols. -/
theorem spaceTimeConnection_space (i j k : Fin n) :
    spaceTimeConnection μ g z (vec i.succ) (vec j.succ) k.succ =
      gamma (g (z 0)) k i j (spacePart z) := by
  simp [spaceTimeConnection, spacePart_vec_succ, gamma]

/-- The symbols with the time as upper index: only `Γ^0_00 = -μ` is not zero. -/
theorem spaceTimeConnection_time (a b : Fin (n + 1)) :
    spaceTimeConnection μ g z (vec a) (vec b) 0 = if a = 0 ∧ b = 0 then -μ else 0 := by
  by_cases h : a = 0 ∧ b = 0
  · simp [spaceTimeConnection, h]
  · have h' : (vec a : Space (n + 1)) 0 * (vec b : Space (n + 1)) 0 = 0 := by
      rcases not_and_or.1 h with h | h <;> simp [Ne.symm h]
    change -(μ * ((vec a : Space (n + 1)) 0 * (vec b : Space (n + 1)) 0)) = _
    rw [h', if_neg h, mul_zero, neg_zero]

section Symbols

variable (hm : IsMetricOn (g (z 0)) U) (hx : spacePart z ∈ U)

include hm hx

/-- The symbols `Γ^k_i0 = -(R_i^k + μ δ_i^k)`. -/
theorem spaceTimeConnection_mixed (i k : Fin n) :
    spaceTimeConnection μ g z (vec i.succ) (vec 0) k.succ =
      -(ricciUp (g (z 0)) i k (spacePart z) + if i = k then μ else 0) := by
  have h1 := ScalarCurvatureSanity.ricciEndomorphism_apply hm hx (vec i) k
  have h2 : ricciUp (g (z 0)) i k (spacePart z) =
      ricciEndomorphism (g (z 0)) (spacePart z) (vec i) k := h1.symm ▸
    Finset.sum_congr rfl fun l _ => congrArg (ginv (g (z 0)) k l (spacePart z) * ·)
      (ric_symm hm hx l i)
  have h3 : christoffel (g (z 0)) (spacePart z) (vec i) 0 = 0 := by
    rw [← _root_.Riemannian.christoffelCLM_apply, map_zero]
  rw [h2]
  simp [spaceTimeConnection, spacePart_vec_zero, spacePart_vec_succ, h3, Pi.single_apply,
    @eq_comm _ k]

/-- The symbols `Γ^k_00 = -½ ∇^k R`. -/
theorem spaceTimeConnection_acceleration (k : Fin n) :
    spaceTimeConnection μ g z (vec 0) (vec 0) k.succ =
      -gradScal (g (z 0)) k (spacePart z) / 2 := by
  have hs : scalarCurvature (g (z 0)) =ᶠ[𝓝 (spacePart z)] scal (g (z 0)) :=
    eventually_of_mem (hm.isOpen.mem_nhds hx) fun y hy =>
      IndexNotation.scalarCurvature_eq_scal hm hy
  have h1 := ScalarCurvatureSanity.gradient_apply hm hx (scalarCurvature (g (z 0))) k
  rw [hs.fderiv_eq] at h1
  have h3 : christoffel (g (z 0)) (spacePart z) 0 0 = 0 := by
    rw [← _root_.Riemannian.christoffelCLM_apply, map_zero]
  have h4 : ricciEndomorphism (g (z 0)) (spacePart z) 0 = 0 := by
    ext k
    rw [ScalarCurvatureSanity.ricciEndomorphism_apply hm hx]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [_root_.Riemannian.RicciSanity.ricci_symm hm hx, ScalarCurvatureSanity.ricci_eq_sum hm hx]
    simp
  have h5 : spaceTimeConnection μ g z (vec 0) (vec 0) k.succ =
      -(gradient (g (z 0)) (scalarCurvature (g (z 0))) (spacePart z) k) / 2 := by
    simp [spaceTimeConnection, spacePart_vec_zero, h3, h4]
    ring
  exact h5.trans (congrArg (-· / 2) h1)

/-- The symbols are linear in the second vector. -/
theorem spaceTimeConnection_eq_sum (u w : Space (n + 1)) (d : Fin (n + 1)) :
    spaceTimeConnection μ g z u w d = ∑ m, w m * spaceTimeConnection μ g z u (vec m) d := by
  have h1 : ∀ (a b : Space n) k, christoffel (g (z 0)) (spacePart z) a b k =
      ∑ j, b j * christoffel (g (z 0)) (spacePart z) a (vec j) k := fun a b k => by
    simp only [← _root_.Riemannian.christoffelCLM_apply]
    conv_lhs => rw [← sum_smul_vec b]
    simp
  have h2 : ∀ (b : Space n) k, ricciEndomorphism (g (z 0)) (spacePart z) b k =
      ∑ j, b j * ricciEndomorphism (g (z 0)) (spacePart z) (vec j) k := fun b k => by
    simp only [ScalarCurvatureSanity.ricciEndomorphism_apply hm hx, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [_root_.Riemannian.RicciSanity.ricci_symm hm hx, ScalarCurvatureSanity.ricci_eq_sum hm hx,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.Riemannian.RicciSanity.ricci_symm hm hx (vec l)]
    ring
  rw [Fin.sum_univ_succ]
  induction d using Fin.cases with
  | zero =>
    change -(μ * (u 0 * w 0)) = w 0 * -(μ * (u 0 * (vec 0 : Space (n + 1)) 0)) +
      ∑ j : Fin n, w j.succ * -(μ * (u 0 * (vec j.succ : Space (n + 1)) 0))
    simp
    ring
  | succ k =>
    have h3 : ∀ w : Space (n + 1), spaceTimeConnection μ g z u w k.succ =
        christoffel (g (z 0)) (spacePart z) (spacePart u) (spacePart w) k -
          u 0 * (ricciEndomorphism (g (z 0)) (spacePart z) (spacePart w) k + μ * spacePart w k) -
          w 0 * (ricciEndomorphism (g (z 0)) (spacePart z) (spacePart u) k + μ * spacePart u k) -
          u 0 * w 0 / 2 * gradient (g (z 0)) (scalarCurvature (g (z 0))) (spacePart z) k :=
      fun _ => rfl
    have h4 : ∀ j, spacePart w j = w j.succ := fun _ => rfl
    simp only [h3, spacePart_vec_zero, spacePart_vec_succ]
    rw [h1 _ (spacePart w), h2 (spacePart w), h1 _ 0, h2 0]
    simp [h4, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
      mul_left_comm (u 0)]
    ring

end Symbols

/-! ### The solutions of the flow -/

/-- The curvature tensor in components, for symbols that are linear in the second vector. -/
theorem connectionCurvature_component {N : ℕ} {Γ : Space N → Space N → Space N → Space N}
    {z : Space N} (hΓ : ∀ u w d, Γ z u w d = ∑ m, w m * Γ z u (vec m) d)
    (hd : ∀ b c d, DifferentiableAt ℝ (fun y => Γ y (vec b) (vec c) d) z) (a b c d : Fin N) :
    connectionCurvature Γ z (vec a) (vec b) (vec c) d =
      pd a (fun y => Γ y (vec b) (vec c) d) z - pd b (fun y => Γ y (vec a) (vec c) d) z +
        ∑ m, Γ z (vec b) (vec c) m * Γ z (vec a) (vec m) d -
        ∑ m, Γ z (vec a) (vec c) m * Γ z (vec b) (vec m) d := by
  have h : ∀ a b, fderiv ℝ (fun y => Γ y (vec b) (vec c)) z (vec a) d =
      pd a (fun y => Γ y (vec b) (vec c) d) z := fun a b => by
    have h1 : DifferentiableAt ℝ (fun y => Γ y (vec b) (vec c)) z :=
      differentiableAt_euclidean.2 fun m => hd b c m
    exact congrArg (· (vec a)) ((EuclideanSpace.proj (𝕜 := ℝ) d).hasFDerivAt.comp z
      h1.hasFDerivAt).fderiv.symm
  rw [← hΓ, ← hΓ, ← h, ← h]
  rfl

/-- Sums of the mixed symbols with other symbols. -/
theorem sum_delta (A B : Fin n → ℝ) (j : Fin n) :
    ∑ x, -(A x + if j = x then μ else 0) * B x = -∑ x, B x * A x - μ * B j := by
  simp [add_mul, Finset.sum_add_distrib, mul_comm (B _)]
  ring

/-- Sums of other symbols with the mixed symbols. -/
theorem sum_delta' (A B : Fin n → ℝ) (k : Fin n) :
    ∑ x, B x * -(A x + if x = k then μ else 0) = -∑ x, B x * A x - μ * B k := by
  simp [mul_add, Finset.sum_add_distrib]
  ring

section Flow

variable (hI : IsOpen I) (hg : IsMetricFamilyOn g I U) (ht : z 0 ∈ I) (hx : spacePart z ∈ U)

include hI hg ht hx

/-- The symbols are differentiable on space-time. -/
theorem differentiableAt_symbol (b c d : Fin (n + 1)) :
    DifferentiableAt ℝ (fun w => spaceTimeConnection μ g w (vec b) (vec c) d) z := by
  have hU := hg.isOpen
  have hm : ∀ (i k : Fin n) (f : Space (n + 1) → ℝ), (∀ w : Space (n + 1), w 0 ∈ I →
      spacePart w ∈ U → f w = -(ricciUp (g (w 0)) i k (spacePart w) + if i = k then μ else 0)) →
      DifferentiableAt ℝ f z := fun i k f hf =>
    (hasFDerivAt_spaceTime hI hU (F := fun t x => -(ricciUp (g t) i k x + if i = k then μ else 0))
      ((CosmologicalFlow.contDiffOn_ricciUp hg i k).add contDiffOn_const).neg hf
      ht hx).differentiableAt
  induction d using Fin.cases with
  | zero =>
    simp only [spaceTimeConnection_time]
    exact differentiableAt_const _
  | succ k =>
    induction b using Fin.cases with
    | zero =>
      induction c using Fin.cases with
      | zero =>
        exact (hasFDerivAt_spaceTime hI hU (F := fun t x => -gradScal (g t) k x / 2)
          ((CosmologicalFlow.contDiffOn_gradScal hg k).neg.div_const 2)
          (fun w h1 h2 => spaceTimeConnection_acceleration (hg.isMetricOn _ h1) h2 k)
          ht hx).differentiableAt
      | succ j =>
        refine hm j k _ fun w h1 h2 => ?_
        rw [spaceTimeConnection_symm (hg.isMetricOn _ h1).symm,
          spaceTimeConnection_mixed (hg.isMetricOn _ h1) h2]
    | succ i =>
      induction c using Fin.cases with
      | zero =>
        exact hm i k _ fun w h1 h2 => spaceTimeConnection_mixed (hg.isMetricOn _ h1) h2 i k
      | succ j =>
        exact (hasFDerivAt_spaceTime hI hU (F := fun t x => gamma (g t) k i j x)
          (hg.contDiffOn_gamma k i j) (fun w _ _ => spaceTimeConnection_space i j k) ht
          hx).differentiableAt

/-- The curvature of space-time in components. -/
theorem connectionCurvature_spaceTime (a b c d : Fin (n + 1)) :
    connectionCurvature (spaceTimeConnection μ g) z (vec a) (vec b) (vec c) d =
      pd a (fun w => spaceTimeConnection μ g w (vec b) (vec c) d) z -
        pd b (fun w => spaceTimeConnection μ g w (vec a) (vec c) d) z +
        ∑ m, spaceTimeConnection μ g z (vec b) (vec c) m *
          spaceTimeConnection μ g z (vec a) (vec m) d -
        ∑ m, spaceTimeConnection μ g z (vec a) (vec c) m *
          spaceTimeConnection μ g z (vec b) (vec m) d :=
  connectionCurvature_component (spaceTimeConnection_eq_sum (hg.isMetricOn _ ht) hx)
    (differentiableAt_symbol hI hg ht hx) a b c d

/-- The components of the curvature in the space directions are those of the metric. -/
theorem connectionCurvature_space (i j k l : Fin n) :
    connectionCurvature (spaceTimeConnection μ g) z (vec i.succ) (vec j.succ) (vec k.succ) l.succ =
      riem (g (z 0)) i j k l (spacePart z) := by
  have h1 : ∀ i j,
      pd i.succ (fun w => spaceTimeConnection μ g w (vec j.succ) (vec k.succ) l.succ) z =
        pd i (gamma (g (z 0)) l j k) (spacePart z) := fun i j =>
    pd_succ_spaceTime hI hg.isOpen (F := fun t x => gamma (g t) l j k x) (hg.contDiffOn_gamma l j k)
      (fun w _ _ => spaceTimeConnection_space j k l) ht hx i
  rw [connectionCurvature_spaceTime hI hg ht hx, riem_eq (hg.isMetricOn _ ht) hx, h1, h1]
  simp [Fin.sum_univ_succ, spaceTimeConnection_time, spaceTimeConnection_space, mul_comm]

/-- The derivatives of the mixed symbols in the space directions. -/
theorem pd_mixed (i j k : Fin n) {f : Space (n + 1) → ℝ} (hf : ∀ w : Space (n + 1), w 0 ∈ I →
      spacePart w ∈ U → f w = -(ricciUp (g (w 0)) j k (spacePart w) + if j = k then μ else 0)) :
    pd i.succ f z = -pd i (ricciUp (g (z 0)) j k) (spacePart z) := by
  have hU := hg.isOpen
  rw [pd_succ_spaceTime hI hU (F := fun t x => -(ricciUp (g t) j k x + if j = k then μ else 0))
    ((CosmologicalFlow.contDiffOn_ricciUp hg j k).add contDiffOn_const).neg hf ht hx, pd_neg,
    pd_add (f := ricciUp (g (z 0)) j k) (h := fun _ => if j = k then μ else 0)
      (differentiableAt_of_contDiffOn hU (contDiffOn_slice (F := fun t x => ricciUp (g t) j k x)
        (CosmologicalFlow.contDiffOn_ricciUp hg j k) ht) hx) (differentiableAt_const _),
    pd_const, add_zero]

/-- The component `R(∂_i, ∂_j) ∂_t = -P_ij^k ∂_k` of the curvature. -/
theorem connectionCurvature_space_space_time (i j k : Fin n) :
    connectionCurvature (spaceTimeConnection μ g) z (vec i.succ) (vec j.succ) (vec 0) k.succ =
      -∑ l, ginv (g (z 0)) k l (spacePart z) * harnackP (g (z 0)) ![i, j, l] (spacePart z) := by
  have hm := hg.isMetricOn _ ht
  have h1 : ∀ i j, pd i.succ (fun w => spaceTimeConnection μ g w (vec j.succ) (vec 0) k.succ) z =
      -pd i (ricciUp (g (z 0)) j k) (spacePart z) := fun i j => pd_mixed hI hg ht hx i j k
    fun w h1 h2 => spaceTimeConnection_mixed (hg.isMetricOn _ h1) h2 j k
  rw [connectionCurvature_spaceTime hI hg ht hx, h1, h1]
  simp only [Fin.sum_univ_succ, spaceTimeConnection_time, spaceTimeConnection_mixed hm hx,
    spaceTimeConnection_space, CosmologicalFlow.pd_ricciUp hm hx, HarnackSanity.harnackP_eq,
    sum_delta, gamma_symm hm _ _ j i, Fin.succ_ne_zero, false_and, if_false, zero_mul, zero_add,
    mul_sub, Finset.sum_sub_distrib,
    cov2_symm hm hx (fun y hy p q => ric_symm hm hy p q) _ _ i,
    cov2_symm hm hx (fun y hy p q => ric_symm hm hy p q) _ _ j]
  ring

variable (hμ : ∀ t ∈ I, ∀ y ∈ U, ∀ a b, HasDerivWithinAt (fun s => gram (g s) y a b)
    (-2 * (ric (g t) a b y + μ * gram (g t) y a b)) I t)

include hμ

/-- The component `R(∂_i, ∂_t) ∂_j = P_j^k_i ∂_k` of the curvature. -/
theorem connectionCurvature_space_time_space (i j k : Fin n) :
    connectionCurvature (spaceTimeConnection μ g) z (vec i.succ) (vec 0) (vec j.succ) k.succ =
      ∑ l, ginv (g (z 0)) k l (spacePart z) * harnackP (g (z 0)) ![j, l, i] (spacePart z) := by
  have hm := hg.isMetricOn _ ht
  have hs : ∀ (j : Fin n) (k : Fin (n + 1)) (w : Space (n + 1)), w 0 ∈ I → spacePart w ∈ U →
      spaceTimeConnection μ g w (vec 0) (vec j.succ) k =
        spaceTimeConnection μ g w (vec j.succ) (vec 0) k := fun j k w h1 _ => by
    rw [spaceTimeConnection_symm (hg.isMetricOn _ h1).symm]
  have h1 : pd i.succ (fun w => spaceTimeConnection μ g w (vec 0) (vec j.succ) k.succ) z =
      -pd i (ricciUp (g (z 0)) j k) (spacePart z) := pd_mixed hI hg ht hx i j k
    fun w h1 h2 => (hs j k.succ w h1 h2).trans
      (spaceTimeConnection_mixed (hg.isMetricOn _ h1) h2 j k)
  have h2 : pd 0 (fun w => spaceTimeConnection μ g w (vec i.succ) (vec j.succ) k.succ) z =
      gammaRate (g (z 0)) k i j (spacePart z) :=
    pd_zero_spaceTime hI hg.isOpen (F := fun t x => gamma (g t) k i j x) (hg.contDiffOn_gamma k i j)
      (fun w _ _ => spaceTimeConnection_space i j k) ht hx
      (CosmologicalFlow.hasDerivWithinAt_gamma hg hμ ht hx k i j)
  have h3 : gammaRate (g (z 0)) k i j (spacePart z) =
      ∑ l, ginv (g (z 0)) k l (spacePart z) * cov2 (g (z 0)) (ric (g (z 0))) l j i (spacePart z) -
      ∑ l, ginv (g (z 0)) k l (spacePart z) * cov2 (g (z 0)) (ric (g (z 0))) i l j (spacePart z) -
      ∑ l, ginv (g (z 0)) k l (spacePart z) *
        cov2 (g (z 0)) (ric (g (z 0))) j l i (spacePart z) := by
    have hc := fun a b c => cov2_symm hm hx (fun y hy p q => ric_symm hm hy p q) a b c
    simp only [gammaRate, gammaRateLower, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hc i j l, hc j i l, hc l i j]; ring
  rw [connectionCurvature_spaceTime hI hg ht hx, h1, h2]
  simp only [Fin.sum_univ_succ, hs _ _ z ht hx, spaceTimeConnection_time,
    spaceTimeConnection_mixed hm hx, spaceTimeConnection_space, CosmologicalFlow.pd_ricciUp hm hx,
    HarnackSanity.harnackP_eq, sum_delta, sum_delta' (fun x => ricciUp (g (z 0)) x k (spacePart z)),
    Fin.succ_ne_zero, false_and, if_false, zero_mul, zero_add, mul_sub, Finset.sum_sub_distrib, h3]
  ring

/-- The component `R(∂_i, ∂_t) ∂_t = M_i^k ∂_k` of the curvature. -/
theorem connectionCurvature_space_time_time (i k : Fin n) :
    connectionCurvature (spaceTimeConnection μ g) z (vec i.succ) (vec 0) (vec 0) k.succ =
      ∑ l, ginv (g (z 0)) k l (spacePart z) * (harnackM (g (z 0)) 1 ![i, l] (spacePart z) +
        (μ - 1 / 2) * ric (g (z 0)) i l (spacePart z)) := by
  have hm := hg.isMetricOn _ ht
  have hs : ∀ (j : Fin n) (k : Fin (n + 1)), spaceTimeConnection μ g z (vec 0) (vec j.succ) k =
      spaceTimeConnection μ g z (vec j.succ) (vec 0) k := fun j k => by
    rw [spaceTimeConnection_symm hm.symm]
  have h1 : pd i.succ (fun w => spaceTimeConnection μ g w (vec 0) (vec 0) k.succ) z =
      -pd i (gradScal (g (z 0)) k) (spacePart z) / 2 := by
    rw [pd_succ_spaceTime hI hg.isOpen (F := fun t x => -gradScal (g t) k x / 2)
      ((CosmologicalFlow.contDiffOn_gradScal hg k).neg.div_const 2)
      (fun w h1 h2 => spaceTimeConnection_acceleration (hg.isMetricOn _ h1) h2 k) ht hx]
    have hd : DifferentiableAt ℝ (gradScal (g (z 0)) k) (spacePart z) :=
      differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_slice
        (F := fun t x => gradScal (g t) k x) (CosmologicalFlow.contDiffOn_gradScal hg k) ht) hx
    simp only [div_eq_inv_mul]
    rw [pd_const_mul (f := fun x => -gradScal (g (z 0)) k x) hd.neg, pd_neg]
  have h2 : pd 0 (fun w => spaceTimeConnection μ g w (vec i.succ) (vec 0) k.succ) z =
      -(2 * ∑ m, ricciUp (g (z 0)) m k (spacePart z) * ricciUp (g (z 0)) i m (spacePart z) +
        2 * μ * ricciUp (g (z 0)) i k (spacePart z) +
        ∑ l, ginv (g (z 0)) k l (spacePart z) * ricRate (g (z 0)) l i (spacePart z)) :=
    pd_zero_spaceTime hI hg.isOpen
      (F := fun t x => -(ricciUp (g t) i k x + if i = k then μ else 0))
      ((CosmologicalFlow.contDiffOn_ricciUp hg i k).add contDiffOn_const).neg
      (fun w h1 h2 => spaceTimeConnection_mixed (hg.isMetricOn _ h1) h2 i k) ht hx
      ((CosmologicalFlow.hasDerivWithinAt_ricciUp hg hμ ht hx i k).add_const _).neg
  have h3 : ∑ x, -(ricciUp (g (z 0)) i x (spacePart z) + if i = x then μ else 0) *
      -(ricciUp (g (z 0)) x k (spacePart z) + if x = k then μ else 0) =
      ∑ m, ricciUp (g (z 0)) m k (spacePart z) * ricciUp (g (z 0)) i m (spacePart z) +
        2 * μ * ricciUp (g (z 0)) i k (spacePart z) + μ * if i = k then μ else 0 := by
    rw [sum_delta]
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, neg_mul, Finset.sum_neg_distrib]
    ring
  have h4 : ∑ x, -gradScal (g (z 0)) x (spacePart z) / 2 * gamma (g (z 0)) k i x (spacePart z) =
      -(∑ x, gamma (g (z 0)) k i x (spacePart z) * gradScal (g (z 0)) x (spacePart z)) / 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h5 : ∑ l, ginv (g (z 0)) k l (spacePart z) * (harnackM (g (z 0)) 1 ![i, l] (spacePart z) +
      (μ - 1 / 2) * ric (g (z 0)) i l (spacePart z)) =
      ∑ l, ginv (g (z 0)) k l (spacePart z) * ricRate (g (z 0)) l i (spacePart z) +
        ∑ l, ginv (g (z 0)) k l (spacePart z) * ricSq (g (z 0)) l i (spacePart z) -
        (∑ l, ginv (g (z 0)) k l (spacePart z) *
          hess (g (z 0)) (scal (g (z 0))) i l (spacePart z)) / 2 +
        μ * ricciUp (g (z 0)) i k (spacePart z) := by
    rw [ricciUp, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hr : riemRic (g (z 0)) i l (spacePart z) = riemRic (g (z 0)) l i (spacePart z) :=
      HarnackSanity.curvatureAction_symm hm hx (S := ricciComponents (g (z 0)))
        (fun p q => ric_symm hm hx p q) i l
    rw [HarnackSanity.harnackM_symm hm hx, HarnackSanity.harnackM_eq hm hx, ricRate, hr,
      ric_symm hm hx i l, hess_symm hm (contDiffOn_scal hm) hx i l]
    ring
  rw [connectionCurvature_spaceTime hI hg ht hx, h1, h2, h5, ← CosmologicalFlow.sum_ricciUp_mul]
  simp only [Fin.sum_univ_succ, hs, spaceTimeConnection_time,
    spaceTimeConnection_mixed hm hx, spaceTimeConnection_acceleration hm hx,
    spaceTimeConnection_space, CosmologicalFlow.pd_gradScal hm hx, h3, h4, Fin.succ_ne_zero,
    false_and, if_false, true_and, if_true]
  ring

/-- The inverse metric is parallel in the coordinate directions. -/
theorem contravariantDerivative_vec (a b c : Fin (n + 1)) :
    contravariantDerivative (spaceTimeConnection μ g) (spaceTimeInverseMetric g) z (vec a) b c =
      0 := by
  have hm := hg.isMetricOn _ ht
  have hs : ∀ (j : Fin n) (k : Fin (n + 1)), spaceTimeConnection μ g z (vec 0) (vec j.succ) k =
      spaceTimeConnection μ g z (vec j.succ) (vec 0) k := fun j k => by
    rw [spaceTimeConnection_symm hm.symm]
  have h0 : ∀ (w : Space (n + 1)) c, spaceTimeInverseMetric g w 0 c = 0 := fun _ _ => rfl
  have h0' : ∀ (w : Space (n + 1)) c, spaceTimeInverseMetric g w c 0 = 0 := fun w c => by
    induction c using Fin.cases <;> rfl
  have h1 : ∀ (w : Space (n + 1)) (j k : Fin n), spaceTimeInverseMetric g w j.succ k.succ =
      ginv (g (w 0)) j k (spacePart w) := fun _ _ _ => rfl
  have h2 : ∀ i j k, pd i.succ (fun w => spaceTimeInverseMetric g w j.succ k.succ) z =
      pd i (ginv (g (z 0)) j k) (spacePart z) := fun i j k =>
    pd_succ_spaceTime hI hg.isOpen (F := fun t x => ginv (g t) j k x) (hg.contDiffOn_ginv j k)
      (fun w _ _ => rfl) ht hx i
  have h3 := fun j k => pd_zero_spaceTime hI hg.isOpen (F := fun t x => ginv (g t) j k x)
    (f := fun w => spaceTimeInverseMetric g w j.succ k.succ) (hg.contDiffOn_ginv j k)
    (fun w _ _ => rfl) ht hx (CosmologicalFlow.hasDerivWithinAt_ginv hg hμ ht hx j k)
  have h4 : contravariantDerivative (spaceTimeConnection μ g) (spaceTimeInverseMetric g) z (vec a)
      b c = pd a (fun w => spaceTimeInverseMetric g w b c) z +
        ∑ d, spaceTimeConnection μ g z (vec a) (vec d) b * spaceTimeInverseMetric g z d c +
        ∑ d, spaceTimeConnection μ g z (vec a) (vec d) c * spaceTimeInverseMetric g z b d := rfl
  rw [h4]
  induction b using Fin.cases with
  | zero =>
    simp [Fin.sum_univ_succ, h0, spaceTimeConnection_time, pd_const]
  | succ j =>
    induction c using Fin.cases with
    | zero =>
      simp [Fin.sum_univ_succ, h0', spaceTimeConnection_time, pd_const]
    | succ k =>
      induction a using Fin.cases with
      | zero =>
        have h5 : ∑ x, ginv (g (z 0)) x k (spacePart z) * ricciUp (g (z 0)) x j (spacePart z) =
            ∑ a, ∑ b, ginv (g (z 0)) j a (spacePart z) * ric (g (z 0)) a b (spacePart z) *
              ginv (g (z 0)) b k (spacePart z) := by
          simp only [ricciUp, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        have h6 : ∑ x, ginv (g (z 0)) j x (spacePart z) * ricciUp (g (z 0)) x k (spacePart z) =
            ∑ a, ∑ b, ginv (g (z 0)) j a (spacePart z) * ric (g (z 0)) a b (spacePart z) *
              ginv (g (z 0)) b k (spacePart z) := by
          simp only [ricciUp, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [ginv_symm hm _ k b, ric_symm hm hx b a]
          ring
        have h7 : ∀ (l : Fin n) (B : Fin n → ℝ),
            ∑ x, -(ricciUp (g (z 0)) x l (spacePart z) + if x = l then μ else 0) * B x =
              -∑ x, B x * ricciUp (g (z 0)) x l (spacePart z) - μ * B l := fun l B => by
          rw [← sum_delta' fun x => ricciUp (g (z 0)) x l (spacePart z)]
          exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        rw [h3]
        simp only [Fin.sum_univ_succ, h0, h0', h1, hs, spaceTimeConnection_mixed hm hx, mul_zero,
          zero_add, h7, h5, h6]
        ring
      | succ i =>
        rw [h2, pd_ginv hm hx]
        simp [Fin.sum_univ_succ, h0, h0', h1, spaceTimeConnection_space]
        ring

end Flow

/-- The inverse metric on space-time acts on the space part of covectors. -/
theorem spaceTimeInverseMetric_mulVec (a : Fin (n + 1) → ℝ) :
    (spaceTimeInverseMetric g z).mulVec a =
      Fin.cons 0 ((gram (g (z 0)) (spacePart z))⁻¹.mulVec (Fin.tail a)) := by
  ext b
  induction b using Fin.cases with
  | zero => simp [Matrix.mulVec, dotProduct, spaceTimeInverseMetric]
  | succ k => 
    simp [Matrix.mulVec, dotProduct, spaceTimeInverseMetric, Fin.sum_univ_succ, Fin.tail]
    rfl

/-- The Harnack tensor on space-time with the constant `μ` in place of `1 / 2`. -/
noncomputable def curvatureForm (μ : ℝ) (g : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) :
    CovariantTensor (n + 1) 4 := fun J z =>
  harnackTensor (g (z 0)) 1 (spacePart z) J + (μ - 1 / 2) *
    kulkarniNomizu (Matrix.of (Fin.cons 0 fun i => Fin.cons 0 fun j =>
      ricciComponents (g (z 0)) ![i, j] (spacePart z))) (Matrix.single 0 0 1) J

section Components

variable (i j k l : Fin n)

/-- The components of the curvature form in the space directions are those of the curvature. -/
theorem curvatureForm_space : curvatureForm μ g ![i.succ, j.succ, k.succ, l.succ] z =
    ∑ q, riem (g (z 0)) i j k q (spacePart z) * gram (g (z 0)) (spacePart z) q l := by
  have h : ∀ a : Fin n, (0 : Fin (n + 1)) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
  simp [curvatureForm, kulkarniNomizu, harnackTensor, h]
  exact bilin_eq_sum _ _ _

/-- The components of the curvature form with the time as third index. -/
theorem curvatureForm_space_space_time : curvatureForm μ g ![i.succ, j.succ, 0, l.succ] z =
    -harnackP (g (z 0)) ![i, j, l] (spacePart z) := by
  have h : ∀ a : Fin n, (0 : Fin (n + 1)) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
  simp [curvatureForm, kulkarniNomizu, harnackTensor, h]

/-- The components of the curvature form with the time as second index. -/
theorem curvatureForm_space_time_space : curvatureForm μ g ![i.succ, 0, k.succ, l.succ] z =
    harnackP (g (z 0)) ![k, l, i] (spacePart z) := by
  have h : ∀ a : Fin n, (0 : Fin (n + 1)) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
  simp [curvatureForm, kulkarniNomizu, harnackTensor, h]

/-- The components of the curvature form with the time as second and third index. -/
theorem curvatureForm_space_time_time : curvatureForm μ g ![i.succ, 0, 0, l.succ] z =
    harnackM (g (z 0)) 1 ![i, l] (spacePart z) +
      (μ - 1 / 2) * ric (g (z 0)) i l (spacePart z) := by
  have h : ∀ a : Fin n, (0 : Fin (n + 1)) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
  simp [curvatureForm, kulkarniNomizu, harnackTensor, h]
  exact Or.inl rfl

end Components

/-- The curvature form of a metric has the symmetries of a curvature operator. -/
theorem isCurvatureOperator_curvatureForm (hm : IsMetricOn (g (z 0)) U) (hx : spacePart z ∈ U) :
    IsCurvatureOperator fun J => curvatureForm μ g J z := by
  have h1 := HarnackSanity.isCurvatureOperator_harnackTensor hm hx 1
  have h2 := isCurvatureOperator_kulkarniNomizu
    (h := Matrix.of (Fin.cons 0 fun i => Fin.cons 0 fun j =>
      ricciComponents (g (z 0)) ![i, j] (spacePart z)))
    (k := (Matrix.single 0 0 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (by
      ext a b
      induction a using Fin.cases <;> induction b using Fin.cases <;> try rfl
      exact ric_symm hm hx _ _) (by
      ext a b
      simp [Matrix.single_apply, and_comm])
  refine ⟨fun i j k l => ?_, fun i j k l => ?_⟩
  · simp only [curvatureForm, h1.antisymm i j k l, h2.antisymm i j k l]
    ring
  · simp only [curvatureForm, h1.pair_symm i j k l, h2.pair_symm i j k l]

/-- **The theorem of Chow and Chu.** For every solution of `∂_t g = -2 (Ric + μ g)` the inverse
metric on space-time is parallel, and the curvature tensor of the space-time connection consists of
the curvature of the metric and of Hamilton's quantities. -/
theorem isSpaceTimeStructure (hI : IsOpen I) (hg : IsMetricFamilyOn g I U)
    (hμ : ∀ t ∈ I, ∀ y ∈ U, ∀ a b, HasDerivWithinAt (fun s => gram (g s) y a b)
      (-2 * (ric (g t) a b y + μ * gram (g t) y a b)) I t) :
    IsSpaceTimeStructure μ (spaceTimeConnection μ g) (spaceTimeInverseMetric g)
      (curvatureForm μ g) {z | z 0 ∈ I ∧ spacePart z ∈ U} where
  symm z hz := spaceTimeConnection_symm (hg.isMetricOn _ hz.1).symm
  posSemidef z hz := by
    have hm := hg.isMetricOn _ hz.1
    refine .of_dotProduct_mulVec_nonneg ?_ fun a => ?_
    · ext a b
      induction a using Fin.cases <;> induction b using Fin.cases <;> try rfl
      exact ginv_symm hm _ _ _
    · have h := (posDef_gram hm hz.2).inv.posSemidef.dotProduct_mulVec_nonneg (Fin.tail a)
      rw [spaceTimeInverseMetric_mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero,
        zero_add]
      exact h
  mulVec_eq_zero_iff z hz a := by
    have hm := hg.isMetricOn _ hz.1
    have hu := Matrix.mulVec_injective_iff_isUnit.2 (posDef_gram hm hz.2).inv.isUnit
    rw [spaceTimeInverseMetric_mulVec]
    refine ⟨fun h i => ?_, fun h => ?_⟩
    · have h1 : Fin.tail a = 0 := hu (by
        rw [Matrix.mulVec_zero]
        exact funext fun j => congrFun h j.succ)
      exact congrFun h1 i
    · have h1 : Fin.tail a = 0 := funext h
      rw [h1, Matrix.mulVec_zero]
      exact funext fun j => by induction j using Fin.cases <;> rfl
  parallel z hz u := by
    have hm := hg.isMetricOn _ hz.1
    have h1 : ∀ d b, spaceTimeConnection μ g z u (vec d) b =
        ∑ a, u a * spaceTimeConnection μ g z (vec a) (vec d) b := fun d b => by
      rw [spaceTimeConnection_symm hm.symm, spaceTimeConnection_eq_sum hm hz.2]
      exact Finset.sum_congr rfl fun a _ => by rw [spaceTimeConnection_symm hm.symm]
    have h2 : ∀ (b : Fin (n + 1)) (B : Fin (n + 1) → ℝ),
        ∑ d, spaceTimeConnection μ g z u (vec d) b * B d =
          ∑ a, u a * ∑ d, spaceTimeConnection μ g z (vec a) (vec d) b * B d := fun b B => by
      simp only [h1, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    ext b c
    have h3 := fun a => contravariantDerivative_vec hI hg hz.1 hz.2 hμ a b c
    simp only [contravariantDerivative, Matrix.of_apply] at h3 ⊢
    rw [fderiv_apply_eq_sum, h2, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← mul_add, ← mul_add]
    exact mul_eq_zero_of_right _ (h3 a)
  isCurvatureOperator z hz := isCurvatureOperator_curvatureForm (hg.isMetricOn _ hz.1) hz.2
  curvature_eq z hz a b c d := by
    have hm := hg.isMetricOn _ hz.1
    have hS := isCurvatureOperator_curvatureForm (μ := μ) hm hz.2
    have h0 : ∀ c, spaceTimeInverseMetric g z 0 c = 0 := fun _ => rfl
    have h0' : ∀ c, spaceTimeInverseMetric g z c 0 = 0 := fun c => by
      induction c using Fin.cases <;> rfl
    have h1 : ∀ j k : Fin n, spaceTimeInverseMetric g z j.succ k.succ =
        ginv (g (z 0)) j k (spacePart z) := fun _ _ => rfl
    have hsw : ∀ a b c d,
        connectionCurvature (spaceTimeConnection μ g) z (vec a) (vec b) (vec c) d =
          -connectionCurvature (spaceTimeConnection μ g) z (vec b) (vec a) (vec c) d :=
      fun a b c d => by
        simp only [connectionCurvature, PiLp.add_apply, PiLp.sub_apply]
        ring
    change connectionCurvature (spaceTimeConnection μ g) z (vec a) (vec b) (vec c) d = _
    induction d using Fin.cases with
    | zero =>
      rw [connectionCurvature_spaceTime hI hg hz.1 hz.2]
      simp only [spaceTimeConnection_time, pd_const, Fin.sum_univ_succ, h0', Fin.succ_ne_zero,
        and_false, and_true, if_false, mul_zero, Finset.sum_const_zero, add_zero, sub_zero,
        zero_add]
      split_ifs <;> simp_all
    | succ l =>
      have hK : ∀ (i : Fin n) c,
          connectionCurvature (spaceTimeConnection μ g) z (vec i.succ) (vec 0) (vec c) l.succ =
            ∑ m : Fin n, curvatureForm μ g ![i.succ, 0, c, m.succ] z *
              ginv (g (z 0)) m l (spacePart z) := fun i c => by
        induction c using Fin.cases with
        | zero =>
          rw [connectionCurvature_space_time_time hI hg hz.1 hz.2 hμ]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [curvatureForm_space_time_time, ginv_symm hm _ l m, mul_comm]
        | succ k =>
          rw [connectionCurvature_space_time_space hI hg hz.1 hz.2 hμ]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [curvatureForm_space_time_space, ginv_symm hm _ l m, mul_comm]
      simp only [Fin.sum_univ_succ, h0, h1, mul_zero, zero_add]
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero =>
          rw [self_eq_neg.1 (hsw 0 0 c l.succ), Finset.sum_eq_zero fun m _ => ?_]
          rw [self_eq_neg.1 (hS.antisymm 0 0 c m.succ), zero_mul]
        | succ j =>
          rw [hsw, hK, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hS.antisymm j.succ 0 c m.succ, neg_mul]
      | succ i =>
        induction b using Fin.cases with
        | zero => exact hK i c
        | succ j =>
          induction c using Fin.cases with
          | zero =>
            rw [connectionCurvature_space_space_time hI hg hz.1 hz.2, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [curvatureForm_space_space_time, ginv_symm hm _ l m]
            ring
          | succ k =>
            simp only [connectionCurvature_space hI hg hz.1 hz.2, curvatureForm_space]
            exact riem_eq_sum_lowered hm hz.2 i j k l
  time_eq z hz a b := by
    have hm := hg.isMetricOn _ hz.1
    have h0 : ∀ c, spaceTimeInverseMetric g z 0 c = 0 := fun _ => rfl
    have h0' : ∀ c, spaceTimeInverseMetric g z c 0 = 0 := fun c => by
      induction c using Fin.cases <;> rfl
    have h1 : ∀ j k : Fin n, spaceTimeInverseMetric g z j.succ k.succ =
        ginv (g (z 0)) j k (spacePart z) := fun _ _ => rfl
    have hr : ∀ (a : Fin (n + 1)) (m : Fin n), ricciContraction (spaceTimeInverseMetric g z)
        (fun J => curvatureForm μ g J z) a m.succ =
          ∑ i : Fin n, ∑ l : Fin n, ginv (g (z 0)) i l (spacePart z) *
            curvatureForm μ g ![i.succ, a, m.succ, l.succ] z := fun a m => by
      simp [ricciContraction, Fin.sum_univ_succ, h0, h0', h1]
    change spaceTimeConnection μ g z (vec a) (vec 0) b = _
    rw [Matrix.mul_apply, Fin.sum_univ_succ, h0, mul_zero, zero_add]
    induction b using Fin.cases with
    | zero =>
      simp only [h0', spaceTimeConnection_time, mul_zero, Finset.sum_const_zero, neg_zero, zero_sub,
        and_true]
      split_ifs <;> simp
    | succ k =>
      simp only [h1, hr]
      induction a using Fin.cases with
      | zero =>
        have hs : scalarCurvature (g (z 0)) =ᶠ[𝓝 (spacePart z)] scal (g (z 0)) :=
          eventually_of_mem (hm.isOpen.mem_nhds hz.2) fun y hy =>
            IndexNotation.scalarCurvature_eq_scal hm hy
        have h2 : ∀ m, ∑ i, ∑ l, ginv (g (z 0)) i l (spacePart z) *
            curvatureForm μ g ![i.succ, 0, m.succ, l.succ] z =
              pd m (scal (g (z 0))) (spacePart z) / 2 := fun m => by
          have h3 := HarnackSanity.trace_harnackP hm hz.2 m
          rw [hs.fderiv_eq] at h3
          refine Eq.trans ?_ h3
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
          rw [curvatureForm_space_time_space, ginv_symm hm _ i l]
          rfl
        rw [spaceTimeConnection_acceleration hm hz.2, if_neg (Fin.succ_ne_zero k).symm, sub_zero,
          neg_div, gradScal, Finset.sum_div]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun m _ => ?_)
        rw [h2, ginv_symm hm _ k m]
        ring
      | succ j =>
        have h2 : ∀ m, ∑ i, ∑ l, ginv (g (z 0)) i l (spacePart z) *
            curvatureForm μ g ![i.succ, j.succ, m.succ, l.succ] z =
              ric (g (z 0)) m j (spacePart z) := fun m => by
          rw [ric_symm hm hz.2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [riem_eq_sum_lowered hm hz.2]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [curvatureForm_space, ginv_symm hm _ i l, mul_comm]
        rw [spaceTimeConnection_mixed hm hz.2, ricciUp, neg_add']
        simp only [Fin.succ_inj]
        refine congrArg₂ (· - ·) (congrArg Neg.neg (Finset.sum_congr rfl fun m _ => ?_)) rfl
        rw [h2, ginv_symm hm _ k m, mul_comm]

/-- For `μ = 1 / 2` the curvature tensor of space-time consists of Hamilton's quantities: it is the
Harnack tensor at the time `1`. -/
theorem curvatureForm_half (J : Fin 4 → Fin (n + 1)) (z : Space (n + 1)) :
    curvatureForm (1 / 2) g J z = harnackTensor (g (z 0)) 1 (spacePart z) J := by
  simp [curvatureForm]

set_option maxSynthPendingDepth 3 in
/-- A Ricci flow `G` on positive times gives a solution for `μ = 1 / 2`, with the time `log t`. -/
theorem isSpaceTimeStructure_of_isFlowOn {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hG : IsFlowOn G (Set.Ioi 0) U) :
    IsSpaceTimeStructure (1 / 2)
      (spaceTimeConnection (1 / 2) fun s y => Real.exp (-s) • G (Real.exp s) y)
      (spaceTimeInverseMetric fun s y => Real.exp (-s) • G (Real.exp s) y)
      (fun J z => harnackTensor (fun y => Real.exp (-z 0) • G (Real.exp (z 0)) y) 1 (spacePart z) J)
      {z | spacePart z ∈ U} := by
  have hf : IsMetricFamilyOn (fun s y => Real.exp (-s) • G (Real.exp s) y) Set.univ U := by
    refine ⟨Set.ordConnected_univ, Set.nontrivial_univ, fun s _ => ?_, ?_⟩
    · have hm := hG.isMetricOn (Real.exp s)
      refine ⟨hm.isOpen, hm.contDiffOn.const_smul _, fun y u v => ?_, fun y hy u hu => ?_⟩
      · exact congrArg (Real.exp (-s) * ·) (hm.symm y u v)
      · exact mul_pos (Real.exp_pos _) (hm.pos y hy u hu)
    · have h : ContDiff ℝ ∞ fun p : ℝ × Space n => (Real.exp p.1, p.2) :=
        (Real.contDiff_exp.comp contDiff_fst).prodMk contDiff_snd
      exact (Real.contDiff_exp.comp contDiff_fst.neg).contDiffOn.smul
        (hG.contDiffOn.comp h.contDiffOn fun p hp => ⟨Real.exp_pos _, hp.2⟩)
  have h := isSpaceTimeStructure (μ := 1 / 2) isOpen_univ hf fun s _ y hy a b => by
    have h1 : ric (fun y => Real.exp (-s) • G (Real.exp s) y) a b y = ric (G (Real.exp s)) a b y :=
      _root_.Riemannian.RicciSanity.ricci_const_smul (Real.exp_ne_zero (-s)) (G (Real.exp s)) y
        (vec a) (vec b)
    have h2 : HasDerivAt (fun r => gram (G (Real.exp r)) y a b)
        (-2 * ric (G (Real.exp s)) a b y * Real.exp s) s := by
      have h3 := (hG.hasDerivWithinAt _ (Real.exp_pos s) y hy a b).hasDerivAt
        (Ioi_mem_nhds (Real.exp_pos s))
      exact h3.comp s (Real.hasDerivAt_exp s)
    have h4 := ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).mul h2
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    rw [h1]
    have h5 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have h6 : gram (fun y => Real.exp (-s) • G (Real.exp s) y) y a b =
      Real.exp (-s) * gram (G (Real.exp s)) y a b := rfl
    rw [h6, Function.comp_apply]
    linear_combination (-2 * ric (G (Real.exp s)) a b y) * h5
  have hS : curvatureForm (1 / 2) (fun s y => Real.exp (-s) • G (Real.exp s) y) = _ :=
    funext fun J => funext fun z => curvatureForm_half J z
  rw [hS] at h
  simpa only [Set.mem_univ, true_and] using h

/-- A metric with `Ric = -μ g` is a constant solution. -/
theorem isSpaceTimeStructure_of_einstein {m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hm : IsMetricOn m U)
    (hE : ∀ y ∈ U, ∀ u v, _root_.Riemannian.ricci m y u v = -μ * m y u v) :
    IsSpaceTimeStructure μ (spaceTimeConnection μ fun _ => m) (spaceTimeInverseMetric fun _ => m)
      (curvatureForm μ fun _ => m) {z | spacePart z ∈ U} := by
  have hf : IsMetricFamilyOn (fun _ => m) Set.univ U :=
    ⟨Set.ordConnected_univ, Set.nontrivial_univ, fun _ _ => hm,
      hm.contDiffOn.comp contDiffOn_snd fun p hp => hp.2⟩
  have h := isSpaceTimeStructure (μ := μ) isOpen_univ hf fun t _ y hy a b =>
    (hasDerivWithinAt_const t _ _).congr_deriv (by
      have h1 : ric m a b y = -μ * gram m y a b := hE y hy _ _
      rw [h1]
      ring)
  simpa using h

/-- Hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` is a constant solution for `μ = 2`. The curvature
tensor of space-time is that of constant curvature `-1`, extended by zero to the time direction. -/
theorem isSpaceTimeStructure_hyperbolic (h : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    (hh : ∀ z, h z = Matrix.diagonal ![0, 1, Real.exp (z 1) ^ 2, Real.exp (z 1) ^ 2]) :
    IsSpaceTimeStructure 2 (spaceTimeConnection 2 fun _ => warpedMetric Real.exp Real.exp)
      (spaceTimeInverseMetric fun _ => warpedMetric Real.exp Real.exp)
      (fun J z => -(1 / 2) * kulkarniNomizu (h z) (h z) J) Set.univ := by
  have hm : IsMetricOn (warpedMetric Real.exp Real.exp) Set.univ :=
    ⟨isOpen_univ, _root_.Riemannian.contDiff_warpedMetric_exp.contDiffOn, fun z u v => by
      rw [_root_.Riemannian.warpedMetric_apply, _root_.Riemannian.warpedMetric_apply]
      ring, fun z _ => _root_.Riemannian.warpedMetric_exp_pos z⟩
  have hE : ∀ y ∈ (Set.univ : Set E3), ∀ u v,
      _root_.Riemannian.ricci (warpedMetric Real.exp Real.exp) y u v =
        -2 * warpedMetric Real.exp Real.exp y u v := fun y _ u v => by
    rw [Warped.ricci_eq Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt
      (Real.exp_ne_zero _) (Real.exp_ne_zero _), _root_.Riemannian.warpedMetric_apply]
    simp only [Real.deriv_exp]
    field_simp
    ring
  have hS : curvatureForm 2 (fun _ => warpedMetric Real.exp Real.exp) =
      fun J z => -(1 / 2) * kulkarniNomizu (h z) (h z) J := by
    funext J z
    have hx : spacePart z ∈ Set.univ := trivial
    have hJ : J = ![J 0, J 1, J 2, J 3] := by
      ext i
      fin_cases i <;> rfl
    have hn : ∀ a : Fin 3, (0 : Fin 4) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
    have h0 : ∀ b, h z 0 b = 0 := fun b => by rw [hh, Matrix.diagonal_apply]; simp
    have h0' : ∀ b, h z b 0 = 0 := fun b => by
      rw [hh, Matrix.diagonal_apply]
      split_ifs with hb <;> simp [hb]
    have h1 : ∀ i j : Fin 3, h z i.succ j.succ =
        gram (warpedMetric Real.exp Real.exp) (spacePart z) i j := fun i j => by
      rw [hh, Matrix.diagonal_apply, gram, Matrix.of_apply, _root_.Riemannian.warpedMetric_apply]
      fin_cases i <;> fin_cases j <;> simp [spacePart, Fin.tail]
    have hR : ∀ i j, ricciComponents (warpedMetric Real.exp Real.exp) ![i, j] (spacePart z) =
        -2 * gram (warpedMetric Real.exp Real.exp) (spacePart z) i j := fun i j => hE _ hx _ _
    have hC : ∀ i j k l, warpedMetric Real.exp Real.exp (spacePart z)
        (_root_.Riemannian.curvature (warpedMetric Real.exp Real.exp) (spacePart z) (vec i) (vec j)
          (vec k)) (vec l) = gram (warpedMetric Real.exp Real.exp) (spacePart z) i k *
            gram (warpedMetric Real.exp Real.exp) (spacePart z) j l -
          gram (warpedMetric Real.exp Real.exp) (spacePart z) j k *
            gram (warpedMetric Real.exp Real.exp) (spacePart z) i l := fun i j k l => by
      have := ConnectionCurvatureSanity.connectionCurvature_hyperbolic (spacePart z) (vec i) (vec j)
        (vec k)
      rw [ConnectionCurvatureSanity.connectionCurvature_christoffel] at this
      rw [this]
      simp [gram]
    have hP := fun i j k => HarnackSanity.harnackP_of_einstein hm hx hE i j k
    have hM := fun i j => HarnackSanity.harnackM_of_einstein hm hx hE 1 i j
    rw [hJ]
    generalize J 0 = a, J 1 = b, J 2 = c, J 3 = d
    induction a using Fin.cases <;> induction b using Fin.cases <;> induction c using Fin.cases <;>
      induction d using Fin.cases <;>
      simp [curvatureForm, harnackTensor, hP, hM, kulkarniNomizu, hR, h0, h0', h1, hC, hn]
    all_goals ring
  have h := isSpaceTimeStructure_of_einstein (μ := 2) hm hE
  rw [hS] at h
  simpa using h

/-! ### Small examples -/

/-- The symbols for the metric `dr² + r⁴ dμ² + dλ²` at all times. -/
theorem spaceTimeConnection_revolutionSurface (c : ℝ) (z : EuclideanSpace ℝ (Fin 4))
    (hz : z 1 ≠ 0) (u v : EuclideanSpace ℝ (Fin 4)) :
    spaceTimeConnection c (fun _ => RevolutionSurface.metric) z u v =
      !₂[-(c * (u 0 * v 0)),
        -(2 * z 1 ^ 3 * (u 2 * v 2)) + (2 / z 1 ^ 2 - c) * (u 0 * v 1 + u 1 * v 0) -
          4 / z 1 ^ 3 * (u 0 * v 0),
        2 / z 1 * (u 1 * v 2 + u 2 * v 1) + (2 / z 1 ^ 2 - c) * (u 0 * v 2 + u 2 * v 0),
        -(c * (u 0 * v 3 + u 3 * v 0))] := by
  have h : spacePart z 0 ≠ 0 := hz
  rw [spaceTimeConnection]
  simp only [RevolutionSurface.christoffel_eq h, RevolutionSurface.ricciEndomorphism_eq h,
    RevolutionSurface.gradient_scalarCurvature h]
  ext i
  fin_cases i <;> simp [spacePart, Fin.tail, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The inverse metric for the metric `dr² + r⁴ dμ² + dλ²`. -/
theorem spaceTimeInverseMetric_revolutionSurface (z : EuclideanSpace ℝ (Fin 4)) (hz : z 1 ≠ 0) :
    spaceTimeInverseMetric (fun _ => RevolutionSurface.metric) z =
      Matrix.diagonal ![0, 1, 1 / z 1 ^ 4, 1] := by
  have h : spacePart z 0 ≠ 0 := hz
  rw [spaceTimeInverseMetric, RevolutionSurface.inverseMetric_eq h]
  ext i j
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => exact (Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm).symm
  | succ i =>
    induction j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Matrix.of_apply, Fin.cons_succ, Matrix.diagonal_apply, Fin.succ_inj,
        Matrix.cons_val_succ]
      rfl

/-- Flat space of the metric `e^{-2t} (dx² + dy²)`, which is a solution for `μ = 1`. -/
theorem isSpaceTimeStructure_shrinking :
    IsSpaceTimeStructure (n := 2) 1
      (fun _ u v => (u 0 * v 0) • EuclideanSpace.single 0 1 - u 0 • v - v 0 • u)
      (fun z => Real.exp (2 * z 0) • Matrix.diagonal ![0, 1, 1]) 0 Set.univ where
  symm _ _ u v := by
    rw [mul_comm (u 0), sub_right_comm]
  posSemidef z _ := by
    have h : (Matrix.diagonal ![0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef :=
      .diagonal fun i => by fin_cases i <;> simp
    exact h.smul (Real.exp_pos _).le
  mulVec_eq_zero_iff z _ a := by
    rw [funext_iff, Fin.forall_fin_succ]
    simp [Fin.forall_fin_two, Matrix.mulVec_diagonal, Matrix.smul_mulVec]
  parallel z _ u := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (2 * z 0)) 
        (Real.exp (2 * z 0) • (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) z :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := z)).const_mul 2).exp
    ext b c
    have h2 : ∀ r : ℝ, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (2 * z 0) * r) z u =
        2 * u 0 * Real.exp (2 * z 0) * r := fun r => by
      rw [(h1.mul_const r).fderiv]
      simp
      ring
    simp only [contravariantDerivative, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, h2]
    fin_cases b <;> fin_cases c <;> simp [Fin.sum_univ_three] <;> ring
  isCurvatureOperator _ _ := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => rfl⟩
  curvature_eq z _ a b c d := by
    have h : ∀ u v w, connectionCurvature (fun _ u v : EuclideanSpace ℝ (Fin 3) =>
        (u 0 * v 0) • EuclideanSpace.single 0 1 - u 0 • v - v 0 • u) z u v w = 0 := fun u v w => by
      ext d
      fin_cases d <;> simp [connectionCurvature] <;> ring
    rw [h]
    simp
  time_eq _ _ a b := by
    have h : ∀ c : ℝ, ricciContraction (c • Matrix.diagonal ![0, 1, 1])
        (fun _ => 0 : (Fin 4 → Fin 3) → ℝ) = 0 := fun c => by
      ext
      simp [ricciContraction]
    simp [h, @eq_comm _ b a]

/-- Flat space-time with two space directions: all symbols and the curvature vanish. -/
theorem isSpaceTimeStructure_flat :
    IsSpaceTimeStructure (n := 2) 0 (fun _ _ _ => 0) (fun _ => Matrix.diagonal ![0, 1, 1]) 0
      Set.univ where
  symm _ _ _ _ := rfl
  posSemidef _ _ := .diagonal fun i => by fin_cases i <;> simp
  mulVec_eq_zero_iff _ _ a := by
    rw [funext_iff, Fin.forall_fin_succ]
    simp [Fin.forall_fin_two, Matrix.mulVec_diagonal]
  parallel _ _ _ := by
    ext b c
    simp [contravariantDerivative]
  isCurvatureOperator _ _ := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => rfl⟩
  curvature_eq _ _ _ _ _ _ := by simp [connectionCurvature]
  time_eq _ _ a b := by
    have h : ricciContraction (Matrix.diagonal ![0, 1, 1])
        (fun _ => 0 : (Fin 4 → Fin 3) → ℝ) = 0 := by
      ext
      simp [ricciContraction]
    simp [h]

/-- A frame of space that turns with the time: its connection has torsion. -/
theorem not_isSpaceTimeStructure_torsion :
    ¬ IsSpaceTimeStructure (n := 2) 0
      (fun _ u v => u 0 • (v 1 • EuclideanSpace.single 2 1 - v 2 • EuclideanSpace.single 1 1))
      (fun _ => Matrix.diagonal ![0, 1, 1]) 0 Set.univ := fun h => by
  have h1 := congrArg (· 2) (h.symm 0 trivial (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1))
  simp at h1

/-- The inverse metric is not negative. -/
theorem not_isSpaceTimeStructure_negative :
    ¬ IsSpaceTimeStructure (n := 2) 0 (fun _ _ _ => 0) (fun _ => Matrix.diagonal ![0, -1, -1]) 0
      Set.univ := fun h => by
  have h1 := (h.posSemidef 0 trivial).diag_nonneg (i := 1)
  simp at h1
  norm_num at h1

/-- The inverse metric does not vanish in the space directions. -/
theorem not_isSpaceTimeStructure_zero :
    ¬ IsSpaceTimeStructure (n := 2) 0 (fun _ _ _ => 0) (fun _ => 0) 0 Set.univ := fun h => by
  have h1 := (h.mulVec_eq_zero_iff 0 trivial 1).1 (Matrix.zero_mulVec _) 0
  simp at h1

/-- The inverse metric is parallel. -/
theorem not_isSpaceTimeStructure_growing :
    ¬ IsSpaceTimeStructure (n := 2) 0 (fun _ _ _ => 0)
      (fun z => Matrix.diagonal ![0, Real.exp (z 0), Real.exp (z 0)]) 0 Set.univ := fun h => by
  have h1 := congrFun (congrFun (h.parallel 0 trivial (EuclideanSpace.single 0 1)) 1) 1
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0))
      (Real.exp ((0 : EuclideanSpace ℝ (Fin 3)) 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) 0 :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt (x := 0)).exp
  simp [contravariantDerivative, h2.fderiv] at h1

/-- The four-tensor is antisymmetric, also where the inverse metric does not see it. -/
theorem not_isSpaceTimeStructure_symmetric :
    ¬ IsSpaceTimeStructure (n := 2) 0 (fun _ _ _ => 0) (fun _ => Matrix.diagonal ![0, 1, 1])
      (fun J _ => if J = 0 then 1 else 0) Set.univ := fun h => by
  have h1 := (h.isCurvatureOperator 0 trivial).antisymm 0 0 0 0
  have h2 : ![0, 0, 0, 0] = (0 : Fin 4 → Fin 3) := by decide
  simp [h2] at h1
  norm_num at h1

/-- The four-tensor is the curvature tensor of the connection. -/
theorem not_isSpaceTimeStructure_curved :
    ¬ IsSpaceTimeStructure (n := 2) 0 (fun _ _ _ => 0) (fun _ => Matrix.diagonal ![0, 1, 1])
      (fun J _ => kulkarniNomizu (Matrix.single 0 0 1) (Matrix.single 1 1 1) J) Set.univ :=
  fun h => by
  have h1 := h.curvature_eq 0 trivial 1 0 0 1
  simp [connectionCurvature, kulkarniNomizu, Matrix.single_apply] at h1

/-- Flat space-time belongs to the constant `μ = 0` alone. -/
theorem not_isSpaceTimeStructure_constant :
    ¬ IsSpaceTimeStructure (n := 2) 1 (fun _ _ _ => 0) (fun _ => Matrix.diagonal ![0, 1, 1]) 0
      Set.univ := fun h => by
  have h1 := h.time_eq 0 trivial 0 0
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at h1

end Published3.Riemannian.SpaceTimeSanity
