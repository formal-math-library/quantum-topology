import Canon.Skein.Foam.Web
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

open Set Metric LaurentPolynomial CategoryTheory Real Simplicial
open scoped Manifold ContDiff

namespace Kuperberg.Sanity

open LabeledManifoldGraph LabeledManifoldGraph.WithCrossings ManifoldGraph

/-- The plane has empty boundary.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem boundary_plane : 𝓘(ℝ, ℂ).boundary ℂ = ∅ := by
  exact ModelWithCorners.Boundaryless.boundary_eq_empty

/-- A nonzero derivative gives a nonzero manifold derivative within `[0, 1]`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem mfderivWithin_Icc_ne_zero {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivAt γ γ' t) (h' : γ' ≠ 0) : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t ≠ 0 := by
  rw [mfderivWithin_eq_fderivWithin,
    h.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  intro h0
  apply h'
  have key : ∀ L : ℝ →L[ℝ] ℂ, L = 0 → L 1 = 0 := fun L hL => by simp [hL]
  simpa using key _ h0

/-- The empty web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
noncomputable def emptyWeb : PlaneDiagram where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 0
  edge := Fin.elim0
  loop := Fin.elim0
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem i := i.elim0
  cell_notMem := by rintro (i | i) <;> exact i.elim0
  cell_inj := by rintro (i | i) <;> exact i.elim0
  valence_ne_two _ hv := False.elim hv
  valence_ext _ hv := False.elim hv
  label c _ := Sum.elim (fun i => i.elim0) (fun i => i.elim0) c
  involutive := by intro x; cases x <;> rfl
  label_not := by rintro (i | i) <;> exact i.elim0
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := False.elim hx
  opposite p := p.1.elim0
  transverse p := p.1.elim0

/-- The empty web has empty support.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem emptyWeb_support : emptyWeb.support = ∅ := by
  refine subset_empty_iff.1 ?_
  rintro y (hy | hy)
  · exact hy
  · obtain ⟨c, -⟩ := mem_iUnion.1 hy
    rcases c with i | i <;> exact i.elim0

/-- No disc meets the empty web in a blob.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem emptyWeb_not_isBlob (φ : ℂ → ℂ) (v x : ℕ) (r : ℕ∞) : ¬ IsBlob φ emptyWeb v x r := by
  intro h
  have := h.2.2.2.nonempty
  rw [emptyWeb_support, empty_inter] at this
  exact not_nonempty_empty this

/-- Degenerate case: the empty web is a closed web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem emptyWeb_isClosedWeb : IsClosedWeb emptyWeb := by
  refine ⟨⟨empty_inter _, ?_, fun p => p.1.elim0, fun v hv => False.elim hv.1⟩, rfl⟩
  rintro (i | i) <;> exact i.elim0

/-- The circle `|z| = 1/2`, `t ↦ e^{2πit}/2`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
noncomputable def circ (t : ℝ) : ℂ := Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) / 2

/-- The circle has modulus `1/2`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circ_norm (t : ℝ) : ‖circ t‖ = 1 / 2 := by
  unfold circ
  rw [norm_div, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The derivative of the circle.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circ_hasDerivAt (t : ℝ) :
    HasDerivAt circ (Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) *
      (((2 * π : ℝ) : ℂ) * Complex.I) / 2) t := by
  have hp : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) t := by
    simpa using (hasDerivAt_id' t).const_mul (2 * π)
  exact ((hp.ofReal_comp.mul_const Complex.I).cexp).div_const 2

/-- The circle is smooth.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circ_contDiff : ContDiff ℝ ∞ circ := by
  have h : ContDiff ℝ ∞ (fun y : ℝ => (((2 * π * y : ℝ) : ℂ))) :=
    Complex.ofRealCLM.contDiff.comp (f := fun y : ℝ => 2 * π * y) (by fun_prop)
  exact ((h.mul contDiff_const).cexp).div_const 2

/-- The circle is `1`-periodic.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circ_periodic : Function.Periodic circ 1 := by
  intro t
  unfold circ
  rw [show (((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I) =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- The circle is injective on `[0, 1)`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circ_injOn : InjOn circ (Ico 0 1) := by
  intro s hs s' hs' h
  have h2 : Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((2 * π * s' : ℝ) : ℂ) * Complex.I) := by
    unfold circ at h
    linear_combination 2 * h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have hc : ((s : ℂ)) = s' + n := by
    have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply mul_left_cancel₀ hpi
    push_cast at hn
    linear_combination hn
  have hr : s = s' + n := by exact_mod_cast hc
  have h1 : (n : ℝ) < 1 := by linarith [hs.2, hs'.1]
  have h2 : (-1 : ℝ) < n := by linarith [hs.1, hs'.2]
  have hn0 : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  rw [hr, hn0]
  simp

/-- The circle `|z| = 1/2` with both orientations labelled `σ`, `-σ` (`σ = 0`: unoriented).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
noncomputable def circleDiagram (σ : SignType) : PlaneDiagram where
  V := ∅
  finite_V := finite_empty
  nE := 0
  nC := 1
  edge := Fin.elim0
  loop _ := circ
  contMDiffOn_edge i := i.elim0
  mfderivWithin_edge_ne_zero i := i.elim0
  contMDiff_loop _ := contMDiff_iff_contDiff.2 circ_contDiff
  mfderiv_loop_ne_zero _ t := by
    rw [mfderiv_eq_fderiv, (circ_hasDerivAt t).hasFDerivAt.fderiv]
    intro h
    have key : ∀ L : ℝ →L[ℝ] ℂ, L = 0 → L 1 = 0 := fun L hL => by simp [hL]
    have := key _ h
    simp at this
  periodic_loop _ := circ_periodic
  edge_end_mem i := i.elim0
  cell_notMem := by
    rintro (i | j) s hs
    · exact i.elim0
    · rw [boundary_plane]; simp
  cell_inj := by
    rintro (i | j) (i' | j') s s' hs hs' h
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · exact ⟨congrArg _ (Subsingleton.elim j j'), circ_injOn hs hs' h⟩
  valence_ne_two _ hv := False.elim hv
  valence_ext _ hv := False.elim hv
  label c b := Sum.elim (fun i => i.elim0) (fun _ => cond b σ (-σ)) c
  involutive := by intro x; cases x <;> rfl
  label_not := by
    rintro (i | j) b
    · exact i.elim0
    · cases b <;> simp
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := False.elim hx
  opposite p := p.1.elim0
  transverse p := p.1.elim0

/-- The support of the circle diagram is the circle.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circleDiagram_support (σ : SignType) : (circleDiagram σ).support = range circ := by
  apply Subset.antisymm
  · rintro y (hy | hy)
    · exact False.elim hy
    · obtain ⟨c, t, -, rfl⟩ := mem_iUnion.1 hy
      rcases c with i | j
      · exact i.elim0
      · exact ⟨t, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨.inr (0 : Fin 1), t, mem_univ t, rfl⟩)

/-- A single vertex-free (oriented) loop is a closed web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem circle_isClosedWeb : IsClosedWeb (circleDiagram 1) := by
  refine ⟨⟨empty_inter _, ?_, fun p => p.1.elim0, fun v hv => False.elim hv.1⟩, rfl⟩
  rintro (i | j) b
  · exact i.elim0
  · cases b
    · exact (by decide : (-1 : SignType) ≠ 0)
    · exact (by decide : (1 : SignType) ≠ 0)

/-- Non-instance: an unoriented loop (label `0`) is not a closed web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem unorientedCircle_not_isClosedWeb : ¬ IsClosedWeb (circleDiagram 0) :=
  fun h => h.1.2.1 (.inr (0 : Fin 1)) true rfl

/-- Every vertex of a closed web is trivalent (no crossing survives).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 6.
Catalogue: qt-def-closed-web-kuperberg-spider. -/
theorem IsClosedWeb.valence_eq_three {D : PlaneDiagram} (h : IsClosedWeb D) {v : ℂ}
    (hv : v ∈ D.V) : D.valence v = 3 := by
  have hv' : v ∈ D.V \ 𝓘(ℝ, ℂ).boundary ℂ := ⟨hv, by rw [boundary_plane]; exact id⟩
  rcases h.1.2.2.2 v hv' with hx | ⟨h3, -⟩
  · rw [h.2] at hx; exact False.elim hx
  · exact h3

/-- The circle at `0`, `1/2`, `1`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_zero : circ 0 = 1 / 2 := by simp [circ]

/-- The circle at `1/2` is `-1/2`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_half : circ (1 / 2) = -1 / 2 := by
  unfold circ
  rw [show (((2 * π * (1 / 2) : ℝ) : ℂ) * Complex.I) = π * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

/-- The circle at `1` is `1/2`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_one : circ 1 = 1 / 2 := by
  have := circ_periodic 0
  rw [zero_add] at this
  rw [this, circ_zero]

/-- Real part of the circle.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_re (s : ℝ) : (circ s).re = cos (2 * π * s) / 2 := by
  unfold circ; rw [Complex.div_ofNat_re, Complex.exp_ofReal_mul_I_re]

/-- Imaginary part of the circle.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_im (s : ℝ) : (circ s).im = sin (2 * π * s) / 2 := by
  unfold circ; rw [Complex.div_ofNat_im, Complex.exp_ofReal_mul_I_im]

/-- Integer translates of the parameter do not move the circle.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_sub_int (s : ℝ) (n : ℤ) : circ (s - n) = circ s := by
  simpa using circ_periodic.sub_int_mul_eq (x := s) n

/-- The circle has nonzero derivative.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_deriv_ne_zero (t : ℝ) : Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) *
    (((2 * π : ℝ) : ℂ) * Complex.I) / 2 ≠ 0 := by
  have : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  simp [Complex.exp_ne_zero]

/-- Theta edges from `-1/2` to `1/2`: the diameter `t ↦ t - 1/2`, the upper half
`t ↦ circ ((1 - t)/2)` and the lower half `t ↦ circ ((t + 1)/2)` of the circle `|z| = 1/2`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
noncomputable def thetaEdge (k : Fin 3) (t : ℝ) : ℂ :=
  match k with
  | 0 => ((t - 1 / 2 : ℝ) : ℂ)
  | 1 => circ ((1 - t) / 2)
  | 2 => circ ((t + 1) / 2)

/-- The ends of a theta edge.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_end (k : Fin 3) (b : Bool) :
    thetaEdge k (if b then 1 else 0) = if b then 1 / 2 else -1 / 2 := by
  fin_cases k <;> cases b
  · show (((0 : ℝ) - 1 / 2 : ℝ) : ℂ) = -1 / 2; push_cast; ring
  · show (((1 : ℝ) - 1 / 2 : ℝ) : ℂ) = 1 / 2; push_cast; ring
  · show circ ((1 - 0) / 2) = -1 / 2
    rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num, circ_half]
  · show circ ((1 - 1) / 2) = 1 / 2
    rw [show ((1 : ℝ) - 1) / 2 = 0 by norm_num, circ_zero]
  · show circ ((0 + 1) / 2) = -1 / 2
    rw [show ((0 : ℝ) + 1) / 2 = 1 / 2 by norm_num, circ_half]
  · show circ ((1 + 1) / 2) = 1 / 2
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, circ_one]

/-- Theta edges are smooth.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_contDiff (k : Fin 3) : ContDiff ℝ ∞ (thetaEdge k) := by
  fin_cases k
  · exact Complex.ofRealCLM.contDiff.comp (f := fun t : ℝ => t - 1 / 2)
      (contDiff_id.sub contDiff_const)
  · exact circ_contDiff.comp (f := fun t : ℝ => (1 - t) / 2)
      ((contDiff_const.sub contDiff_id).div_const _)
  · exact circ_contDiff.comp (f := fun t : ℝ => (t + 1) / 2)
      ((contDiff_id.add contDiff_const).div_const _)

/-- Theta edges have nonzero derivative.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_hasDerivAt (k : Fin 3) (t : ℝ) :
    ∃ γ', γ' ≠ 0 ∧ HasDerivAt (thetaEdge k) γ' t := by
  fin_cases k
  · refine ⟨1, one_ne_zero, ?_⟩
    have := ((hasDerivAt_id' t).sub_const (1 / 2 : ℝ)).ofReal_comp
    exact this.congr_deriv (by simp)
  · have hf : HasDerivAt (fun y : ℝ => (1 - y) / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).div_const 2
    exact ⟨(-1 / 2 : ℝ) • _, smul_ne_zero (by norm_num) (circ_deriv_ne_zero _),
      (circ_hasDerivAt ((1 - t) / 2)).scomp (h := fun y : ℝ => (1 - y) / 2) t hf⟩
  · have hf : HasDerivAt (fun y : ℝ => (y + 1) / 2) (1 / 2) t := by
      simpa using ((hasDerivAt_id' t).add_const (1 : ℝ)).div_const 2
    exact ⟨(1 / 2 : ℝ) • _, smul_ne_zero (by norm_num) (circ_deriv_ne_zero _),
      (circ_hasDerivAt ((t + 1) / 2)).scomp (h := fun y : ℝ => (y + 1) / 2) t hf⟩

/-- Each of `±1/2` is the end of exactly three theta edge ends.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_card_ends (b₀ : Bool) :
    Nat.card {p : Fin 3 × Bool //
      thetaEdge p.1 (if p.2 then 1 else 0) = if b₀ then 1 / 2 else -1 / 2} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p : Fin 3 × Bool => p.2 = b₀)
    (fun p => by
      rcases p with ⟨k, b⟩
      rw [thetaEdge_end]
      cases b <;> cases b₀ <;> norm_num))]
  rw [Nat.card_eq_fintype_card]
  cases b₀ <;> rfl

/-- The diameter lies strictly inside the circle.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem norm_thetaEdge_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ‖thetaEdge 0 t‖ < 1 / 2 := by
  show ‖((t - 1 / 2 : ℝ) : ℂ)‖ < 1 / 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

/-- The arcs are on the circle, at the parameters `(1 - t)/2` and `(t + 1)/2`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_arc (t : ℝ) :
    thetaEdge 1 t = circ ((1 - t) / 2) ∧ thetaEdge 2 t = circ ((t + 1) / 2) := ⟨rfl, rfl⟩

/-- The theta graph (the circle `|z| = 1/2` and its horizontal diameter) with vertices `±1/2`, edge
`k` labelled `σ k` in its direction `-1/2 → 1/2`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
noncomputable def thetaDiagram (σ : Fin 3 → SignType) : PlaneDiagram where
  V := {-1 / 2, 1 / 2}
  finite_V := (finite_singleton _).insert _
  nE := 3
  nC := 0
  edge := thetaEdge
  loop := Fin.elim0
  contMDiffOn_edge k := (contMDiff_iff_contDiff.2 (thetaEdge_contDiff k)).contMDiffOn
  mfderivWithin_edge_ne_zero k _ ht := by
    obtain ⟨γ', h0, hγ⟩ := thetaEdge_hasDerivAt k _
    exact mfderivWithin_Icc_ne_zero ht hγ h0
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by
    rw [thetaEdge_end]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  cell_notMem := by
    rintro (k | j) s hs
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      show thetaEdge k s ∉ ({-1 / 2, 1 / 2} : Set ℂ) ∪ 𝓘(ℝ, ℂ).boundary ℂ
      rw [boundary_plane, union_empty]
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · have h := norm_thetaEdge_zero hs
        rintro (e | e) <;> rw [e] at h <;> norm_num at h
      · have hp : (1 - s) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rintro (e | e)
        · have := circ_injOn hp ⟨by norm_num, by norm_num⟩ (e.trans circ_half.symm)
          linarith [hs.1]
        · have := circ_injOn hp ⟨le_rfl, by norm_num⟩ (e.trans circ_zero.symm)
          linarith [hs.2]
      · have hp : (s + 1) / 2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rintro (e | e)
        · have := circ_injOn hp ⟨by norm_num, by norm_num⟩ (e.trans circ_half.symm)
          linarith [hs.1]
        · have := circ_injOn hp ⟨le_rfl, by norm_num⟩ (e.trans circ_zero.symm)
          linarith [hs.1]
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · have hs : s ∈ Ioo (0 : ℝ) 1 := hs
      have hs' : s' ∈ Ioo (0 : ℝ) 1 := hs'
      have h : thetaEdge k s = thetaEdge k' s' := h
      have n1 : ∀ u, ‖circ u‖ = 1 / 2 := circ_norm
      have p1 : ∀ u ∈ Ioo (0 : ℝ) 1, (1 - u) / 2 ∈ Ico (0 : ℝ) 1 :=
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have p2 : ∀ u ∈ Ioo (0 : ℝ) 1, (u + 1) / 2 ∈ Ico (0 : ℝ) 1 :=
        fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
      fin_cases k <;> fin_cases k' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢
      · have := congrArg Complex.re h
        simp only [thetaEdge] at this
        simp at this
        exact ⟨trivial, by linarith⟩
      · have := norm_thetaEdge_zero hs; rw [h] at this
        simp [thetaEdge, n1] at this
      · have := norm_thetaEdge_zero hs; rw [h] at this
        simp [thetaEdge, n1] at this
      · have := norm_thetaEdge_zero hs'; rw [← h] at this
        simp [thetaEdge, n1] at this
      · have := circ_injOn (p1 s hs) (p1 s' hs') h
        exact ⟨trivial, by linarith⟩
      · have := circ_injOn (p1 s hs) (p2 s' hs') h
        linarith [hs.1, hs'.1]
      · have := norm_thetaEdge_zero hs'; rw [← h] at this
        simp [thetaEdge, n1] at this
      · have := circ_injOn (p2 s hs) (p1 s' hs') h
        linarith [hs.1, hs'.1]
      · have := circ_injOn (p2 s hs) (p2 s' hs') h
        exact ⟨trivial, by linarith⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    rcases hv with rfl | rfl
    · have := thetaEdge_card_ends false
      simp only [Bool.false_eq_true, if_false] at this
      rw [this]; decide
    · have := thetaEdge_card_ends true
      simp only [if_true] at this
      rw [this]; decide
  valence_ext _ _ hb := by rw [boundary_plane] at hb; exact False.elim hb
  label c b := Sum.elim (fun k => cond b (σ k) (-σ k)) (fun j => j.elim0) c
  involutive := by intro x; cases x <;> rfl
  label_not := by
    rintro (k | j) b
    · cases b <;> simp
    · exact j.elim0
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := False.elim hx
  opposite _ _ _ hp := False.elim hp
  transverse _ _ hp := False.elim hp

/-- Characterisation, existence: the coherently oriented theta graph is a theta web.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem theta_isThetaWeb : IsThetaWeb (thetaDiagram fun _ => 1) := by
  refine ⟨⟨⟨?_, ?_, fun p hp => False.elim hp, ?_⟩, rfl⟩, rfl, ncard_pair (by norm_num)⟩
  · rw [boundary_plane]; exact inter_empty _
  · rintro (k | j) b
    · cases b
      · exact (by decide : (-1 : SignType) ≠ 0)
      · exact (by decide : (1 : SignType) ≠ 0)
    · exact j.elim0
  · rintro v ⟨hv, -⟩
    right
    rcases hv with rfl | rfl
    · refine ⟨thetaEdge_card_ends false, -1, fun p hp => ?_⟩
      rcases p with ⟨k, b⟩
      cases b
      · rfl
      · have hp : thetaEdge k (if true then 1 else 0) = -1 / 2 := hp
        rw [thetaEdge_end k true] at hp
        norm_num at hp
    · refine ⟨thetaEdge_card_ends true, 1, fun p hp => ?_⟩
      rcases p with ⟨k, b⟩
      cases b
      · have hp : thetaEdge k (if false then 1 else 0) = 1 / 2 := hp
        rw [thetaEdge_end k false] at hp
        norm_num at hp
      · rfl

/-- Non-instance: the theta graph with one edge reversed (vertex `-1/2` neither sink nor source)
is not a theta web.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem reversedTheta_not_isThetaWeb : ¬ IsThetaWeb (thetaDiagram ![1, 1, -1]) := by
  rintro ⟨⟨⟨-, -, -, hv⟩, -⟩, -, -⟩
  have hm : (-1 / 2 : ℂ) ∈ (thetaDiagram ![1, 1, -1]).V \ 𝓘(ℝ, ℂ).boundary ℂ :=
    ⟨Or.inl rfl, by rw [boundary_plane]; exact id⟩
  rcases hv (-1 / 2) hm with hx | ⟨-, s, hs⟩
  · exact False.elim hx
  · have e : ∀ k : Fin 3, (thetaDiagram ![1, 1, -1]).endPt (k, false) = -1 / 2 := fun k => by
      show thetaEdge k (if false then 1 else 0) = -1 / 2
      rw [thetaEdge_end k false]; rfl
    have h0 := hs ((0 : Fin 3), false) (e 0)
    have h2 := hs ((2 : Fin 3), false) (e 2)
    exact absurd (h0.trans h2.symm) (by decide)

/-- Non-instance: a loop is not a theta web.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circle_not_isThetaWeb : ¬ IsThetaWeb (circleDiagram 1) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- A single circle is a digon web.
See more: Khovanov, sl(3) link homology, §6, unnumbered, prose.
Catalogue: qt-def-digon-web. -/
theorem circle_isDigonWeb : IsDigonWeb (circleDiagram 1) :=
  .circle circle_isClosedWeb rfl rfl

/-- Non-instance: the empty web is not a digon web (it is not reduced to a circle).
See more: Khovanov, sl(3) link homology, §6, unnumbered, prose.
Catalogue: qt-def-digon-web. -/
theorem emptyWeb_not_isDigonWeb : ¬ IsDigonWeb emptyWeb := by
  intro h
  cases h with
  | circle _ _ h3 => exact absurd h3 (by decide)
  | digon φ _ _ _ hb _ _ => exact emptyWeb_not_isBlob φ 2 0 2 hb

variable (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ) (φ : ℂ → ℂ) (D D' : PlaneDiagram)

/-- The `1`-flattening of a crossing of sign `1` (right-handed; ⸤negative⸥ in Figure 8) is the
oriented smoothing: no vertex in the disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem IsFlattening.pos_one (h : IsFlattening o φ D D' 1 true) :
    D'.V ∩ φ '' closedBall 0 1 = ∅ := by
  have h' := h.2.2.2.2.2.2.2
  rw [if_pos (by decide)] at h'
  exact h'.1

/-- The `0`-flattening of a crossing of sign `-1` (left-handed; ⸤positive⸥ in Figure 8) is the
oriented smoothing: no vertex in the disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem IsFlattening.neg_zero (h : IsFlattening o φ D D' (-1) false) :
    D'.V ∩ φ '' closedBall 0 1 = ∅ := by
  have h' := h.2.2.2.2.2.2.2
  rw [if_pos (by decide)] at h'
  exact h'.1

/-- The `0`-flattening of a crossing of sign `1` (right-handed; ⸤negative⸥ in Figure 8) is the
`H`-web: two vertices in the disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem IsFlattening.pos_zero (h : IsFlattening o φ D D' 1 false) :
    (D'.V ∩ φ '' closedBall 0 1).ncard = 2 := by
  have h' := h.2.2.2.2.2.2.2
  rw [if_neg (by decide)] at h'
  exact h'.1

/-- The `1`-flattening of a crossing of sign `-1` (left-handed; ⸤positive⸥ in Figure 8) is the
`H`-web: two vertices in the disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem IsFlattening.neg_one (h : IsFlattening o φ D D' (-1) true) :
    (D'.V ∩ φ '' closedBall 0 1).ncard = 2 := by
  have h' := h.2.2.2.2.2.2.2
  rw [if_neg (by decide)] at h'
  exact h'.1

/-- Either flattening removes the crossing: no crossing of `D'` in the disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem IsFlattening.X_inter_eq_empty {s : SignType} {f : Bool}
    (h : IsFlattening o φ D D' s f) : D'.X ∩ φ '' closedBall 0 1 = ∅ := by
  have h' := h.2.2.2.2.2.2.2
  split_ifs at h' with hc
  · rw [← subset_empty_iff, ← h'.1]
    exact inter_subset_inter_left _ fun x hx => (D'.X_subset hx).1
  · have hfin : (D'.X ∩ φ '' closedBall 0 1).Finite :=
      D'.finite_V.subset fun x hx => (D'.X_subset hx.1).1
    exact (ncard_eq_zero hfin).1 h'.2.1

/-- Test (rule (i)): a circle has bracket `[3] = q² + 1 + q⁻²`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem circle_isKuperbergBracket :
    IsKuperbergBracket (circleDiagram 1) (T 2 + 1 + T (-2)) := by
  have hsub : ∀ y ∈ (circleDiagram 1).support, ‖y‖ = 1 / 2 := by
    rw [circleDiagram_support]; rintro _ ⟨t, rfl⟩; exact circ_norm t
  have hball : ∀ y ∈ (circleDiagram 1).support, y ∈ ball (0 : ℂ) 1 := fun y hy => by
    rw [mem_ball_zero_iff, hsub y hy]; norm_num
  have hagree : AgreeOffDisc id (circleDiagram 1) emptyWeb := by
    simp only [AgreeOffDisc, AgreesOff, image_id]
    refine ⟨⟨?_, rfl, ?_⟩, ⟨?_, rfl, ?_⟩, ?_, rfl, ?_, ?_, ?_⟩
    · refine Subset.antisymm (fun y hy => absurd (hball y hy.1) hy.2) (fun y hy => ?_)
      rw [emptyWeb_support] at hy; exact False.elim hy.1
    · rintro (i | j) s - hs
      · exact i.elim0
      · exact absurd (show circ s ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff, circ_norm]; norm_num)
          hs
    · refine Subset.antisymm (fun y hy => ?_) (fun y hy => absurd (hball y hy.1) hy.2)
      rw [emptyWeb_support] at hy; exact False.elim hy.1
    · rintro (i | i) <;> exact i.elim0
    · exact disjoint_bot_left
    · intro x hx; exact False.elim hx.1
    · rintro y ⟨hy, hy'⟩
      rw [image_id, mem_sphere_zero_iff_norm, hsub y hy] at hy'
      norm_num at hy'
    · rintro y ⟨hy, -⟩
      rw [emptyWeb_support] at hy; exact False.elim hy
  have hblob : IsBlob id (circleDiagram 1) 0 0 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((∅ : Set ℂ) ∩ _).ncard = 0; simp
    · show ((∅ : Set ℂ) ∩ _).ncard = 0; simp
    · rw [encard_eq_zero, eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hy'⟩
      rw [image_id, mem_sphere_zero_iff_norm, hsub y hy] at hy'
      norm_num at hy'
    · rw [image_id, inter_eq_left.2, circleDiagram_support]
      · exact isConnected_range circ_contDiff.continuous
      · intro y hy; rw [mem_closedBall_zero_iff, hsub y hy]; norm_num
  have h := IsKuperbergBracket.circle id circle_isClosedWeb
    (Manifold.IsSmoothEmbedding.id) hagree hblob
    (by rw [emptyWeb_support, empty_inter])
    (IsKuperbergBracket.empty emptyWeb_isClosedWeb rfl rfl)
  rwa [mul_one] at h

/-- Degenerate case: the bracket of the empty web is `1`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem kuperbergBracket_emptyWeb : kuperbergBracket ⟨emptyWeb, emptyWeb_isClosedWeb⟩ = 1 := by
  have hex : ∃ p, IsKuperbergBracket emptyWeb p :=
    ⟨1, .empty emptyWeb_isClosedWeb rfl rfl⟩
  have huniq : ∀ p, IsKuperbergBracket emptyWeb p → p = 1 := by
    intro p h
    cases h with
    | empty => rfl
    | circle φ _ _ _ hb _ _ => exact absurd hb (emptyWeb_not_isBlob φ 0 0 0)
    | digon φ _ _ _ hb _ _ => exact absurd hb (emptyWeb_not_isBlob φ 2 0 2)
    | square φ _ _ _ _ hb _ _ _ _ _ _ => exact absurd hb (emptyWeb_not_isBlob φ 4 0 4)
  unfold kuperbergBracket
  rw [dif_pos hex]
  exact huniq _ hex.choose_spec

/-- An affine map `z ↦ a z + b`, `a ≠ 0`, is a smooth embedding of the plane.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem isSmoothEmbedding_affine (a b : ℂ) (ha : a ≠ 0) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => a * z + b) := by
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)
  have he : ∀ z, e z = a * z + b := fun z => rfl
  have hes : ∀ z, e.symm z = a⁻¹ * (z - b) := fun z => by
    apply e.injective; rw [e.apply_symm_apply, he]; field_simp; ring
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun x => ?_, ?_⟩
  · refine Manifold.IsImmersionAtOfComplement.mk_of_charts (.prodUnique ℝ ℂ PUnit.{1})
      e.toOpenPartialHomeomorph (chartAt ℂ (a * x + b)) (by simp) (by simp) ?_
      (IsManifold.chart_mem_maximalAtlas _) (by simp [chartAt_self_eq]) ?_
    · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn, contMDiffOn_iff_contDiffOn,
        contMDiffOn_iff_contDiffOn]
      refine ⟨?_, ?_⟩
      · exact (ContDiff.contDiffOn (by fun_prop)).congr fun z _ => he z
      · exact (ContDiff.contDiffOn (by fun_prop)).congr fun z _ => hes z
    · intro z _
      simp [hes, ha, chartAt_self_eq]
  · exact e.isEmbedding

/-- The digon disc `z ↦ (19/32) z + (5/32) i`: it meets the circle `|z| = 1/2` in `Im z > -1/4`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
noncomputable def digonDisc (z : ℂ) : ℂ := ((19 / 32 : ℝ) : ℂ) * z + 5 / 32 * Complex.I

/-- The digon disc is a smooth embedding.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem isSmoothEmbedding_digonDisc :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ digonDisc :=
  isSmoothEmbedding_affine _ _ (by norm_num)

/-- Images under the digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem mem_digonDisc_iff (S : Set ℂ) (y : ℂ) :
    y ∈ digonDisc '' S ↔ ((32 / 19 : ℝ) : ℂ) * (y - 5 / 32 * Complex.I) ∈ S := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    convert hz using 1
    simp only [digonDisc]; push_cast; ring
  · intro h
    exact ⟨_, h, by simp only [digonDisc]; push_cast; ring⟩

/-- The squared distance to the centre `(5/32) i` of the digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
noncomputable def digonDist (y : ℂ) : ℝ := y.re ^ 2 + (y.im - 5 / 32) ^ 2

/-- The rescaled squared norm is `(32/19)²` times `digonDist`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem norm_sq_digon (y : ℂ) :
    ‖((32 / 19 : ℝ) : ℂ) * (y - 5 / 32 * Complex.I)‖ ^ 2 = 1024 / 361 * digonDist y := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [digonDist]
  ring

/-- The open digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem mem_digonBall (y : ℂ) : y ∈ digonDisc '' ball 0 1 ↔ digonDist y < 361 / 1024 := by
  rw [mem_digonDisc_iff, mem_ball_zero_iff]
  have h := norm_sq_digon y
  have h0 := norm_nonneg (((32 / 19 : ℝ) : ℂ) * (y - 5 / 32 * Complex.I))
  constructor <;> intro h' <;> nlinarith

/-- The rim of the digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem mem_digonSphere (y : ℂ) : y ∈ digonDisc '' sphere 0 1 ↔ digonDist y = 361 / 1024 := by
  rw [mem_digonDisc_iff, mem_sphere_zero_iff_norm]
  have h := norm_sq_digon y
  have h0 := norm_nonneg (((32 / 19 : ℝ) : ℂ) * (y - 5 / 32 * Complex.I))
  constructor
  · intro h'; rw [h'] at h; linarith
  · intro h'
    exact (pow_eq_one_iff_of_nonneg h0 two_ne_zero).1 (by linarith)

/-- The closed digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem mem_digonClosedBall (y : ℂ) :
    y ∈ digonDisc '' closedBall 0 1 ↔ digonDist y ≤ 361 / 1024 := by
  rw [mem_digonDisc_iff, mem_closedBall_zero_iff]
  have h := norm_sq_digon y
  have h0 := norm_nonneg (((32 / 19 : ℝ) : ℂ) * (y - 5 / 32 * Complex.I))
  constructor <;> intro h' <;> nlinarith

/-- No point of the open digon disc is on its rim.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem digonBall_notMem_sphere {y : ℂ} (h : y ∈ digonDisc '' ball 0 1) :
    y ∉ digonDisc '' sphere 0 1 := by
  rw [mem_digonBall] at h; rw [mem_digonSphere]; intro h'; linarith

/-- Position of `sin (π t)` against `1/2` for `t ∈ [0, 1]`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem sin_pi_mul_sign {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (sin (π * t) < 1 / 2 ↔ t < 1 / 6 ∨ 5 / 6 < t) ∧
      (sin (π * t) = 1 / 2 ↔ t = 1 / 6 ∨ t = 5 / 6) ∧
      (sin (π * t) ≤ 1 / 2 ↔ t ≤ 1 / 6 ∨ 5 / 6 ≤ t) := by
  have key : ∀ u ∈ Icc (0 : ℝ) (1 / 2), (sin (π * u) < 1 / 2 ↔ u < 1 / 6) ∧
      (sin (π * u) = 1 / 2 ↔ u = 1 / 6) := by
    intro u hu
    have h6 : sin (π * (1 / 6)) = 1 / 2 := by
      rw [show π * (1 / 6) = π / 6 by ring, sin_pi_div_six]
    have m1 : π * u ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by nlinarith [pi_pos, hu.1], by nlinarith [pi_pos, hu.2]⟩
    have m2 : π * (1 / 6) ∈ Icc (-(π / 2)) (π / 2) :=
      ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    rw [← h6]
    refine ⟨(strictMonoOn_sin.lt_iff_lt m1 m2).trans ?_,
      (strictMonoOn_sin.injOn.eq_iff m1 m2).trans ?_⟩
    · constructor <;> intro h <;> nlinarith [pi_pos]
    · constructor <;> intro h
      · exact mul_left_cancel₀ pi_pos.ne' h
      · rw [h]
  have imp : ((t < 1 / 6 ∨ 5 / 6 < t) → sin (π * t) < 1 / 2) ∧
      (t ∈ Ioo (1 / 6) (5 / 6) → 1 / 2 < sin (π * t)) ∧
      ((t = 1 / 6 ∨ t = 5 / 6) → sin (π * t) = 1 / 2) := by
    rcases le_total t (1 / 2) with h | h
    · obtain ⟨k1, k2⟩ := key t ⟨ht.1, h⟩
      refine ⟨fun h' => k1.2 (h'.resolve_right (by linarith)), fun h' => ?_,
        fun h' => k2.2 (h'.resolve_right (by intro e; linarith))⟩
      rcases lt_trichotomy (sin (π * t)) (1 / 2) with c | c | c
      · linarith [k1.1 c, h'.1]
      · linarith [k2.1 c, h'.1]
      · exact c
    · obtain ⟨k1, k2⟩ := key (1 - t) ⟨by linarith [ht.2], by linarith⟩
      have sym : sin (π * t) = sin (π * (1 - t)) := by
        rw [show π * (1 - t) = π - π * t by ring, sin_pi_sub]
      rw [sym]
      refine ⟨fun h' => k1.2 (by rcases h' with h' | h' <;> linarith), fun h' => ?_,
        fun h' => k2.2 (by rcases h' with h' | h' <;> linarith)⟩
      rcases lt_trichotomy (sin (π * (1 - t))) (1 / 2) with c | c | c
      · linarith [k1.1 c, h'.2]
      · linarith [k2.1 c, h'.2]
      · exact c
  obtain ⟨a, b, c⟩ := imp
  refine ⟨⟨fun h => ?_, a⟩, ⟨fun h => ?_, c⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc; push Not at hc
    rcases hc.1.eq_or_lt with e | e
    · linarith [c (Or.inl e.symm)]
    rcases hc.2.eq_or_lt with e' | e'
    · linarith [c (Or.inr e')]
    · linarith [b ⟨e, e'⟩]
  · by_contra hc; push Not at hc
    rcases lt_or_gt_of_ne hc.1 with e | e
    · linarith [a (Or.inl e)]
    rcases lt_or_gt_of_ne hc.2 with e' | e'
    · linarith [b ⟨e, e'⟩]
    · linarith [a (Or.inr e')]
  · by_contra hc; push Not at hc
    linarith [b hc]
  · rcases h with h | h
    · rcases h.eq_or_lt with e | e
      · exact (c (Or.inl e)).le
      · exact (a (Or.inl e)).le
    · rcases h.eq_or_lt with e | e
      · exact (c (Or.inr e.symm)).le
      · exact (a (Or.inr e)).le

/-- `digonDist` on the theta edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem digonDist_thetaEdge (t : ℝ) :
    digonDist (thetaEdge 0 t) = (t - 1 / 2) ^ 2 + 25 / 1024 ∧
      digonDist (thetaEdge 1 t) = 281 / 1024 - 5 / 32 * sin (π * t) ∧
      digonDist (thetaEdge 2 t) = 281 / 1024 + 5 / 32 * sin (π * t) := by
  have hc : ∀ s, digonDist (circ s) = 281 / 1024 - 5 / 16 * (circ s).im := fun s => by
    have h := sin_sq_add_cos_sq (2 * π * s)
    simp only [digonDist, circ_re, circ_im]
    linear_combination (1 / 4) * h
  refine ⟨?_, ?_, ?_⟩
  · show digonDist ((t - 1 / 2 : ℝ) : ℂ) = _
    simp only [digonDist, Complex.ofReal_re, Complex.ofReal_im]; ring
  · show digonDist (circ ((1 - t) / 2)) = _
    rw [hc, circ_im, show 2 * π * ((1 - t) / 2) = π - π * t by ring, sin_pi_sub]; ring
  · show digonDist (circ ((t + 1) / 2)) = _
    rw [hc, circ_im, show 2 * π * ((t + 1) / 2) = π * t + π by ring, sin_add_pi]; ring

/-- The diameter and the upper arc lie in the open digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem thetaEdge_mem_digonBall {k : Fin 3} (hk : k ≠ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    thetaEdge k t ∈ digonDisc '' ball 0 1 := by
  rw [mem_digonBall]
  obtain ⟨h0, h1, -⟩ := digonDist_thetaEdge t
  fin_cases k
  · show digonDist (thetaEdge 0 t) < _
    rw [h0]; nlinarith [mul_nonneg ht.1 (sub_nonneg.2 ht.2)]
  · show digonDist (thetaEdge 1 t) < _
    have := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, ht.1] : 0 ≤ π * t)
      (by nlinarith [pi_pos, ht.2])
    rw [h1]; linarith
  · exact absurd rfl hk

/-- Where the lower arc meets the digon disc: inside for `t < 1/6` or `t > 5/6`, on the rim at
`t = 1/6, 5/6`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem thetaEdge_two_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (thetaEdge 2 t ∈ digonDisc '' ball 0 1 ↔ t < 1 / 6 ∨ 5 / 6 < t) ∧
      (thetaEdge 2 t ∈ digonDisc '' sphere 0 1 ↔ t = 1 / 6 ∨ t = 5 / 6) ∧
      (thetaEdge 2 t ∈ digonDisc '' closedBall 0 1 ↔ t ≤ 1 / 6 ∨ 5 / 6 ≤ t) := by
  obtain ⟨h1, h2, h3⟩ := sin_pi_mul_sign ht
  rw [mem_digonBall, mem_digonSphere, mem_digonClosedBall, (digonDist_thetaEdge t).2.2, ← h1,
    ← h2, ← h3]
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- The ends of the theta edges at the parameters `0` and `1`.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_zero_one (k : Fin 3) : thetaEdge k 0 = -1 / 2 ∧ thetaEdge k 1 = 1 / 2 :=
  ⟨by simpa using thetaEdge_end k false, by simpa using thetaEdge_end k true⟩

/-- The points of the circle on the theta edges.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_eq_thetaEdge {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (u ≤ 1 / 2 → circ u = thetaEdge 1 (1 - 2 * u) ∧ 1 - 2 * u ∈ Icc (0 : ℝ) 1) ∧
      (1 / 2 ≤ u → circ u = thetaEdge 2 (2 * u - 1) ∧ 2 * u - 1 ∈ Icc (0 : ℝ) 1) :=
  ⟨fun h => ⟨by show circ u = circ ((1 - (1 - 2 * u)) / 2); congr 1; ring,
      by constructor <;> linarith [hu.1]⟩,
    fun h => ⟨by show circ u = circ ((2 * u - 1 + 1) / 2); congr 1; ring,
      by constructor <;> linarith [hu.2]⟩⟩

/-- Theta edge points are in the support.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem thetaEdge_mem_support (σ : Fin 3 → SignType) (k : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : thetaEdge k t ∈ (thetaDiagram σ).support :=
  Or.inr (mem_iUnion.2 ⟨.inl k, t, ht, rfl⟩)

/-- The circle lies in the theta web.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem circ_mem_theta_support (σ : Fin 3 → SignType) (s : ℝ) :
    circ s ∈ (thetaDiagram σ).support := by
  rw [← circ_sub_int s ⌊s⌋]
  have hu : s - ⌊s⌋ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  rcases le_total (s - ⌊s⌋) (1 / 2) with h | h
  · obtain ⟨e, he⟩ := (circ_eq_thetaEdge hu).1 h
    rw [e]; exact thetaEdge_mem_support σ 1 he
  · obtain ⟨e, he⟩ := (circ_eq_thetaEdge hu).2 h
    rw [e]; exact thetaEdge_mem_support σ 2 he

/-- A point of the theta web is on the diameter or the upper arc, or on the lower arc.
See more: Khovanov, sl(3) link homology, Figure 3.
Catalogue: qt-def-theta-web. -/
theorem mem_theta_support {σ : Fin 3 → SignType} {y : ℂ} (hy : y ∈ (thetaDiagram σ).support) :
    (∃ k, k ≠ 2 ∧ ∃ t ∈ Icc (0 : ℝ) 1, thetaEdge k t = y) ∨
      ∃ t ∈ Icc (0 : ℝ) 1, thetaEdge 2 t = y := by
  rcases hy with hy | hy
  · left
    rcases hy with rfl | rfl
    · exact ⟨0, by decide, 0, ⟨le_rfl, zero_le_one⟩, (thetaEdge_zero_one 0).1⟩
    · exact ⟨0, by decide, 1, ⟨zero_le_one, le_rfl⟩, (thetaEdge_zero_one 0).2⟩
  · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
    rcases c with k | j
    · by_cases hk : k = (2 : Fin 3)
      · subst hk; exact Or.inr ⟨t, ht, rfl⟩
      · exact Or.inl ⟨k, hk, t, ht, rfl⟩
    · exact j.elim0

/-- The vertices `±1/2` lie in the open digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem theta_V_subset (σ : Fin 3 → SignType) :
    (thetaDiagram σ).V ⊆ digonDisc '' ball 0 1 := by
  rintro y (rfl | rfl)
  · rw [← (thetaEdge_zero_one 0).1]
    exact thetaEdge_mem_digonBall (by decide) ⟨le_rfl, zero_le_one⟩
  · rw [← (thetaEdge_zero_one 0).2]
    exact thetaEdge_mem_digonBall (by decide) ⟨zero_le_one, le_rfl⟩

/-- Off the open digon disc the theta web is the lower arc for `t ∈ [1/6, 5/6]`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem theta_support_notMem_ball {σ : Fin 3 → SignType} {y : ℂ}
    (hy : y ∈ (thetaDiagram σ).support) (h : y ∉ digonDisc '' ball 0 1) :
    ∃ t ∈ Icc (1 / 6 : ℝ) (5 / 6), thetaEdge 2 t = y := by
  rcases mem_theta_support hy with ⟨k, hk, t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · exact absurd (thetaEdge_mem_digonBall hk ht) h
  · refine ⟨t, ?_, rfl⟩
    by_contra hc
    simp only [mem_Icc, not_and_or, not_le] at hc
    exact h ((thetaEdge_two_mem ht).1.2 hc)

/-- The theta web meets the rim of the digon disc at the lower arc's `t = 1/6, 5/6`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem theta_support_sphere {σ : Fin 3 → SignType} {y : ℂ}
    (hy : y ∈ (thetaDiagram σ).support) (h : y ∈ digonDisc '' sphere 0 1) :
    ∃ t, (t = 1 / 6 ∨ t = 5 / 6) ∧ thetaEdge 2 t = y := by
  obtain ⟨t, ht, rfl⟩ := theta_support_notMem_ball hy fun h' => digonBall_notMem_sphere h' h
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨t, (thetaEdge_two_mem ht').2.1.1 h, rfl⟩

/-- A circle point off the open digon disc has parameter in `[7/12, 11/12]`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem circ_notMem_digonBall {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h : circ u ∉ digonDisc '' ball 0 1) : 7 / 12 ≤ u ∧ u ≤ 11 / 12 := by
  rcases le_total u (1 / 2) with h' | h'
  · obtain ⟨e, he⟩ := (circ_eq_thetaEdge hu).1 h'
    exact absurd (e ▸ thetaEdge_mem_digonBall (by decide) he) h
  · obtain ⟨e, he⟩ := (circ_eq_thetaEdge hu).2 h'
    rw [e] at h
    have hn : ¬ (2 * u - 1 < 1 / 6 ∨ 5 / 6 < 2 * u - 1) := fun hc =>
      h ((thetaEdge_two_mem he).1.2 hc)
    push Not at hn
    constructor <;> linarith [hn.1, hn.2]

/-- Circle points with parameter in `[0, 7/12] ∪ [11/12, 1]` lie in the closed digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem circ_mem_digonClosedBall {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (7 / 12) ∪ Icc (11 / 12) 1) :
    circ u ∈ digonDisc '' closedBall 0 1 := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := by
    rcases hu with hu | hu
    · exact ⟨hu.1, by linarith [hu.2]⟩
    · exact ⟨by linarith [hu.1], hu.2⟩
  rcases le_total u (1 / 2) with h' | h'
  · obtain ⟨e, he⟩ := (circ_eq_thetaEdge hu').1 h'
    rw [e]; exact image_mono ball_subset_closedBall (thetaEdge_mem_digonBall (by decide) he)
  · obtain ⟨e, he⟩ := (circ_eq_thetaEdge hu').2 h'
    rw [e]
    refine (thetaEdge_two_mem he).2.2.2 ?_
    rcases hu with hu | hu
    · left; linarith [hu.2]
    · right; linarith [hu.1]

/-- The circle lies in the theta web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem circle_support_subset (σ : Fin 3 → SignType) :
    (circleDiagram 1).support ⊆ (thetaDiagram σ).support := by
  rw [circleDiagram_support]
  rintro _ ⟨s, rfl⟩
  exact circ_mem_theta_support σ s

/-- At the rim points `t = 1/6, 5/6` the lower arc crosses the rim of the digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem thetaEdge_two_rim_closure {T : Set ℂ} (hT : ∀ t ∈ Icc (0 : ℝ) 1, thetaEdge 2 t ∈ T)
    {t₀ : ℝ} (h₀ : t₀ = 1 / 6 ∨ t₀ = 5 / 6) :
    thetaEdge 2 t₀ ∈ closure (T ∩ digonDisc '' ball 0 1) ∧
      thetaEdge 2 t₀ ∈ closure (T \ digonDisc '' closedBall 0 1) := by
  have hc : Continuous (thetaEdge 2) := (thetaEdge_contDiff 2).continuous
  have inside : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 / 6 ∨ 5 / 6 < t →
      thetaEdge 2 t ∈ T ∩ digonDisc '' ball 0 1 :=
    fun t ht h => ⟨hT t ht, (thetaEdge_two_mem ht).1.2 h⟩
  have outside : ∀ t ∈ Ioo (1 / 6 : ℝ) (5 / 6),
      thetaEdge 2 t ∈ T \ digonDisc '' closedBall 0 1 := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hT t ht', fun h => ?_⟩
    rcases (thetaEdge_two_mem ht').2.2.1 h with h | h <;> linarith [ht.1, ht.2]
  rcases h₀ with rfl | rfl
  · refine ⟨mem_closure_of_tendsto ((hc.tendsto _).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 / 6)))) ?_,
      mem_closure_of_tendsto ((hc.tendsto _).mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 / 6)))) ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 6 by norm_num)] with t ht
      exact inside t ⟨ht.1.le, by linarith [ht.2]⟩ (Or.inl ht.2)
    · filter_upwards [Ioo_mem_nhdsGT (show (1 / 6 : ℝ) < 5 / 6 by norm_num)] with t ht
      exact outside t ht
  · refine ⟨mem_closure_of_tendsto ((hc.tendsto _).mono_left
        (nhdsWithin_le_nhds (s := Ioi (5 / 6)))) ?_,
      mem_closure_of_tendsto ((hc.tendsto _).mono_left
        (nhdsWithin_le_nhds (s := Iio (5 / 6)))) ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT (show (5 / 6 : ℝ) < 1 by norm_num)] with t ht
      exact inside t ⟨by linarith [ht.1], ht.2.le⟩ (Or.inr ht.1)
    · filter_upwards [Ioo_mem_nhdsLT (show (1 / 6 : ℝ) < 5 / 6 by norm_num)] with t ht
      exact outside t ht

/-- The theta web and the circle agree off the digon disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem theta_agreeOffDisc :
    AgreeOffDisc digonDisc (thetaDiagram fun _ => 1) (circleDiagram 1) := by
  have hsupp : (thetaDiagram fun _ => 1).support \ digonDisc '' ball 0 1 =
      (circleDiagram 1).support \ digonDisc '' ball 0 1 := by
    ext y; constructor
    · rintro ⟨hy, hyS⟩
      obtain ⟨t, -, rfl⟩ := theta_support_notMem_ball hy hyS
      exact ⟨by rw [circleDiagram_support]; exact ⟨_, rfl⟩, hyS⟩
    · rintro ⟨hy, hyS⟩
      exact ⟨circle_support_subset _ hy, hyS⟩
  have hV : (thetaDiagram fun _ => 1).V \ digonDisc '' ball 0 1 =
      (circleDiagram 1).V \ digonDisc '' ball 0 1 := by
    rw [sdiff_eq_empty.2 (theta_V_subset _)]; exact (empty_sdiff _).symm
  have hT : ∀ T : Set ℂ, (∀ t ∈ Icc (0 : ℝ) 1, thetaEdge 2 t ∈ T) →
      ∀ y ∈ (thetaDiagram fun _ => 1).support ∩ digonDisc '' sphere 0 1,
        y ∈ closure (T ∩ digonDisc '' ball 0 1) ∧
          y ∈ closure (T \ digonDisc '' closedBall 0 1) := by
    rintro T hT y ⟨hy, hs⟩
    obtain ⟨t, ht, rfl⟩ := theta_support_sphere hy hs
    exact thetaEdge_two_rim_closure hT ht
  refine ⟨⟨hsupp, hV, ?_⟩, ⟨hsupp.symm, hV.symm, ?_⟩, ?_, rfl, fun x hx => False.elim hx.1,
    hT _ fun t ht => thetaEdge_mem_support _ 2 ht, fun y hy => hT _ (fun t _ => ?_) y
      ⟨circle_support_subset _ hy.1, hy.2⟩⟩
  · rintro (k | j) s hs hsS
    · have hk : k = (2 : Fin 3) := by
        by_contra hk; exact hsS (thetaEdge_mem_digonBall hk hs)
      subst hk
      refine ⟨.inr (⟨0, Nat.one_pos⟩ : Fin 1), false, fun t => (t + 1) / 2, 1, one_pos, ?_,
        fun _ _ => trivial,
        fun t _ => rfl, ?_⟩
      · show StrictMonoOn (fun t : ℝ => (t + 1) / 2) _
        intro a _ b _ hab; show (a + 1) / 2 < (b + 1) / 2; linarith
      · intro b; cases b <;> rfl
    · exact j.elim0
  · rintro (i | j) s - hsS
    · exact i.elim0
    · have hf : Int.fract s = s - ⌊s⌋ := rfl
      have hcirc : circ (Int.fract s) ∉ digonDisc '' ball 0 1 := by
        rw [hf, circ_sub_int]; exact hsS
      obtain ⟨h1, h2⟩ := circ_notMem_digonBall ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ hcirc
      refine ⟨.inl (2 : Fin 3), false, fun t => 2 * (t - ⌊s⌋) - 1, 1 / 12, by norm_num, ?_, ?_,
        ?_, ?_⟩
      · show StrictMonoOn (fun t : ℝ => 2 * (t - ⌊s⌋) - 1) _
        intro a _ b _ hab; show 2 * (a - ⌊s⌋) - 1 < 2 * (b - ⌊s⌋) - 1; linarith
      · rintro t ⟨-, ht1, ht2⟩
        show 2 * (t - ⌊s⌋) - 1 ∈ Icc (0 : ℝ) 1
        constructor <;> linarith
      · rintro t -
        show circ t = circ ((2 * (t - ⌊s⌋) - 1 + 1) / 2)
        rw [show (2 * (t - ⌊s⌋) - 1 + 1) / 2 = t - ⌊s⌋ by ring, circ_sub_int]
      · intro b; cases b <;> rfl
  · exact disjoint_left.2 fun y hy hs => digonBall_notMem_sphere (theta_V_subset _ hy) hs
  · rw [circleDiagram_support]; exact ⟨_, rfl⟩

/-- In the digon disc the theta web is a connected piece with two vertices and two rim points.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem theta_isBlob : IsBlob digonDisc (thetaDiagram fun _ => 1) 2 0 2 := by
  have hB : ∀ {k : Fin 3}, k ≠ 2 → ∀ {t}, t ∈ Icc (0 : ℝ) 1 →
      thetaEdge k t ∈ digonDisc '' closedBall 0 1 :=
    fun hk _ ht => image_mono ball_subset_closedBall (thetaEdge_mem_digonBall hk ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inter_eq_left.2 ((theta_V_subset _).trans (image_mono ball_subset_closedBall))]
    exact ncard_pair (by norm_num)
  · show ((∅ : Set ℂ) ∩ _).ncard = 0
    simp
  · have hrim : (thetaDiagram fun _ => 1).support ∩ digonDisc '' sphere 0 1 =
        {thetaEdge 2 (1 / 6), thetaEdge 2 (5 / 6)} := by
      ext y; constructor
      · rintro ⟨hy, hs⟩
        obtain ⟨t, ht, rfl⟩ := theta_support_sphere hy hs
        rcases ht with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have m : ∀ t, (t = 1 / 6 ∨ t = 5 / 6) →
            thetaEdge 2 t ∈ (thetaDiagram fun _ => 1).support ∩ digonDisc '' sphere 0 1 := by
          intro t h
          have ht : t ∈ Icc (0 : ℝ) 1 := by rcases h with rfl | rfl <;> norm_num
          exact ⟨thetaEdge_mem_support _ 2 ht, (thetaEdge_two_mem ht).2.1.2 h⟩
        rintro (rfl | rfl)
        · exact m _ (Or.inl rfl)
        · exact m _ (Or.inr rfl)
    rw [hrim, encard_pair]
    intro h
    have := circ_injOn (show (1 / 6 + 1) / 2 ∈ Ico (0 : ℝ) 1 by norm_num)
      (show (5 / 6 + 1) / 2 ∈ Ico (0 : ℝ) 1 by norm_num) h
    norm_num at this
  · have hK : (thetaDiagram fun _ => 1).support ∩ digonDisc '' closedBall 0 1 =
        ((thetaEdge 0 '' Icc 0 1 ∪ thetaEdge 1 '' Icc 0 1) ∪ thetaEdge 2 '' Icc 0 (1 / 6)) ∪
          thetaEdge 2 '' Icc (5 / 6) 1 := by
      ext y; constructor
      · rintro ⟨hy, hyK⟩
        rcases mem_theta_support hy with ⟨k, hk, t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · fin_cases k
          · exact Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩))
          · exact absurd rfl hk
        · rcases (thetaEdge_two_mem ht).2.2.1 hyK with h | h
          · exact Or.inl (Or.inr ⟨t, ⟨ht.1, h⟩, rfl⟩)
          · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
      · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        · exact ⟨thetaEdge_mem_support _ 0 ht, hB (by decide) ht⟩
        · exact ⟨thetaEdge_mem_support _ 1 ht, hB (by decide) ht⟩
        · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
          exact ⟨thetaEdge_mem_support _ 2 ht', (thetaEdge_two_mem ht').2.2.2 (Or.inl ht.2)⟩
        · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          exact ⟨thetaEdge_mem_support _ 2 ht', (thetaEdge_two_mem ht').2.2.2 (Or.inr ht.1)⟩
    rw [hK]
    have ic : ∀ (k : Fin 3) (a b : ℝ), a ≤ b → IsConnected (thetaEdge k '' Icc a b) :=
      fun k a b hab => (isConnected_Icc hab).image _ (thetaEdge_contDiff k).continuous.continuousOn
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have o1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine (((ic 0 0 1 zero_le_one).union ?_ (ic 1 0 1 zero_le_one)).union ?_
      (ic 2 0 (1 / 6) (by norm_num))).union ?_ (ic 2 (5 / 6) 1 (by norm_num))
    · exact ⟨-1 / 2, ⟨0, z0, (thetaEdge_zero_one 0).1⟩, ⟨0, z0, (thetaEdge_zero_one 1).1⟩⟩
    · exact ⟨-1 / 2, Or.inl ⟨0, z0, (thetaEdge_zero_one 0).1⟩,
        ⟨0, ⟨le_rfl, by norm_num⟩, (thetaEdge_zero_one 2).1⟩⟩
    · exact ⟨1 / 2, Or.inl (Or.inl ⟨1, o1, (thetaEdge_zero_one 0).2⟩),
        ⟨1, ⟨by norm_num, le_rfl⟩, (thetaEdge_zero_one 2).2⟩⟩

/-- In the digon disc the circle is an arc between the two rim points.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket. -/
theorem circle_isArcs : IsArcs digonDisc (circleDiagram 1) := by
  refine ⟨empty_inter _, ?_⟩
  rintro (i | j) t - ht
  · exact i.elim0
  have hf : Int.fract t = t - ⌊t⌋ := rfl
  have hu := Int.fract_nonneg t
  have hu' := Int.fract_lt_one t
  have hjoin : ∀ a b : ℝ, (∀ r ∈ Icc a b, circ r ∈ digonDisc '' closedBall 0 1) →
      ∀ r₀ ∈ Icc a b, ∀ r₁ ∈ Icc a b, (circleDiagram 1).JoinedIn (digonDisc '' closedBall 0 1)
        (Quot.mk _ (.inr j, r₀)) (Quot.mk _ (.inr j, r₁)) := by
    intro a b hab r₀ h₀ r₁ h₁
    refine ⟨(fun r => Quot.mk _ (.inr j, r)) '' Icc a b,
      isPreconnected_Icc.image _ (continuous_quot_mk.comp
        (continuous_const.prodMk continuous_id)).continuousOn, ⟨r₀, h₀, rfl⟩, ⟨r₁, h₁, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨.inr j, r, trivial, hab r hr, rfl⟩
  have hshift : ∀ r, circ r = circ (r - ⌊t⌋) := fun r => (circ_sub_int r ⌊t⌋).symm
  rcases le_or_gt (Int.fract t) (7 / 12) with h | h
  · refine ⟨circ (⌊t⌋ + 7 / 12), ?_, .inr j, ⌊t⌋ + 7 / 12, rfl,
      hjoin t (⌊t⌋ + 7 / 12) ?_ t ⟨le_rfl, by linarith⟩ _ ⟨by linarith, le_rfl⟩⟩
    · rw [hshift, show (⌊t⌋ : ℝ) + 7 / 12 - ⌊t⌋ = 7 / 12 by ring,
        ((circ_eq_thetaEdge (show (7 / 12 : ℝ) ∈ Icc 0 1 by norm_num)).2 (by norm_num)).1]
      exact (thetaEdge_two_mem (by norm_num)).2.1.2 (Or.inl (by norm_num))
    · intro r hr
      rw [hshift]
      exact circ_mem_digonClosedBall (Or.inl ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  · have hK : circ (Int.fract t) ∈ digonDisc '' closedBall 0 1 := by
      rw [hf, ← hshift]; exact ht
    obtain ⟨e, he⟩ := (circ_eq_thetaEdge ⟨hu, hu'.le⟩).2 (by linarith)
    rw [e] at hK
    have h11 : 11 / 12 ≤ Int.fract t := by
      rcases (thetaEdge_two_mem he).2.2.1 hK with h' | h' <;> linarith
    refine ⟨circ (⌊t⌋ + 11 / 12), ?_, .inr j, ⌊t⌋ + 11 / 12, rfl,
      hjoin (⌊t⌋ + 11 / 12) t ?_ t ⟨by linarith, le_rfl⟩ _ ⟨le_rfl, by linarith⟩⟩
    · rw [hshift, show (⌊t⌋ : ℝ) + 11 / 12 - ⌊t⌋ = 11 / 12 by ring,
        ((circ_eq_thetaEdge (show (11 / 12 : ℝ) ∈ Icc 0 1 by norm_num)).2 (by norm_num)).1]
      exact (thetaEdge_two_mem (by norm_num)).2.1.2 (Or.inr (by norm_num))
    · intro r hr
      rw [hshift]
      exact circ_mem_digonClosedBall (Or.inr ⟨by linarith [hr.1], by linarith [hr.2]⟩)

/-- `⟨Θ⟩ = [3][2]`, by one digon removal (Khovanov's `+[2]`) and the circle rule.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 7.
Catalogue: qt-def-kuperberg-bracket, qt-def-theta-web. -/
theorem theta_isKuperbergBracket :
    IsKuperbergBracket (thetaDiagram fun _ => 1) ((T 2 + 1 + T (-2)) * (T 1 + T (-1))) := by
  rw [mul_comm]
  exact .digon digonDisc theta_isThetaWeb.1 isSmoothEmbedding_digonDisc theta_agreeOffDisc
    theta_isBlob circle_isArcs circle_isKuperbergBracket

/-- The Figure 10 weights make a curl of sign `1` (right-handed; ⸤negative⸥ in Figure 8) equal to
an arc: `q²[3] - q³[2] = 1` (smoothing, the `1`-flattening: arc and circle; `H`, the
`0`-flattening: arc and digon).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem flatteningWeight_curl_pos :
    flatteningWeight 1 true * (T 2 + 1 + T (-2)) + flatteningWeight 1 false * (T 1 + T (-1)) =
      1 := by
  rw [show flatteningWeight 1 true = T 2 by simp [flatteningWeight],
    show flatteningWeight 1 false = -T 3 by simp [flatteningWeight]]
  simp only [mul_add, mul_one, neg_mul, ← T_add]
  norm_num
  ring

/-- The Figure 10 weights make a curl of sign `-1` (left-handed; ⸤positive⸥ in Figure 8) equal to
an arc: `q⁻²[3] - q⁻³[2] = 1` (smoothing, the `0`-flattening; `H`, the `1`-flattening).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem flatteningWeight_curl_neg :
    flatteningWeight (-1) false * (T 2 + 1 + T (-2)) +
      flatteningWeight (-1) true * (T 1 + T (-1)) = 1 := by
  rw [show flatteningWeight (-1) false = T (-2) by simp [flatteningWeight],
    show flatteningWeight (-1) true = -T (-3) by simp [flatteningWeight]]
  simp only [mul_add, mul_one, neg_mul, ← T_add]
  norm_num
  ring

/-- A crossingless diagram's state sum is its Kuperberg bracket: the circle has `⟨○⟩ = [3]`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem circle_hasStateSum : HasStateSum o (circleDiagram 1) (T 2 + 1 + T (-2)) :=
  .web circle_isKuperbergBracket

/-- A diagram with a flattening has a crossing in the disc, so it is not a closed web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem IsFlattening.not_isClosedWeb {s : SignType} {f : Bool}
    (h : IsFlattening o φ D D' s f) : ¬ IsClosedWeb D := by
  rintro ⟨-, hX⟩
  have hx := h.2.2.2.2.1.2.1
  rw [hX, empty_inter, ncard_empty] at hx
  exact absurd hx (by decide)

/-- Characterisation: for a closed web the state sum is the Kuperberg bracket (no flattening
applies to a crossingless diagram).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 10.
Catalogue: qt-def-sl-3-state-sum-bracket-of-a-link-diagram. -/
theorem HasStateSum.isKuperbergBracket {p : LaurentPolynomial ℤ} (h : HasStateSum o D p)
    (hD : IsClosedWeb D) : IsKuperbergBracket D p := by
  cases h with
  | web h => exact h
  | flatten φ _ h _ _ _ => exact absurd hD (IsFlattening.not_isClosedWeb o φ _ _ h)

/-- The basis `(1, i)` of `ℂ` over `ℝ`, indexed by `Fin (finrank ℝ ℂ)`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def stdBasis : Module.Basis (Fin (Module.finrank ℝ ℂ)) ℝ ℂ :=
  Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)

/-- The standard basis is `(1, i)`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem stdBasis_apply (i : Fin (Module.finrank ℝ ℂ)) :
    stdBasis i = if (i : ℕ) = 0 then 1 else Complex.I := by
  obtain ⟨n, hn⟩ := i
  have hn' : n < 2 := by rwa [Complex.finrank_real_complex] at hn
  interval_cases n <;> simp [stdBasis]

/-- The standard orientation of the plane `ℂ`: the orientation of `(1, i)` at every point.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def stdOrientation : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ where
  toFun _ := stdBasis.orientation
  eventually_det_pos _ := Filter.Eventually.of_forall fun y b b' hb hb' => by
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    exact (Module.Basis.orientation_eq_iff_det_pos b b').1 (hb.trans hb'.symm)

/-- The identity is a disc positive for the standard orientation.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem isOrientedEmbeddedDisc_id : IsOrientedEmbeddedDisc stdOrientation id :=
  ⟨Manifold.IsSmoothEmbedding.id, fun _ => ⟨stdBasis, rfl, fun i => by
    rw [stdBasis_apply, mfderiv_id]; split_ifs <;> rfl⟩⟩

/-- A smooth bump, positive exactly on `|x| < 1/2` and below `1/4`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def glue (x : ℝ) : ℝ := expNegInvGlue (1 / 4 - x ^ 2) / 4

/-- The bump is nonnegative.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem glue_nonneg (x : ℝ) : 0 ≤ glue x := by
  unfold glue; have := expNegInvGlue.nonneg (1 / 4 - x ^ 2); positivity

/-- The bump is below `1/4`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem glue_lt (x : ℝ) : glue x < 1 / 4 := by
  have : expNegInvGlue (1 / 4 - x ^ 2) < 1 := by
    unfold expNegInvGlue
    split_ifs with h
    · norm_num
    · push Not at h
      exact (Real.exp_lt_exp.2 (neg_neg_of_pos (inv_pos.2 h))).trans_eq Real.exp_zero
  unfold glue; linarith

/-- The bump vanishes for `|x| ≥ 1/2`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem glue_eq_zero {x : ℝ} (h : 1 / 2 ≤ |x|) : glue x = 0 := by
  have : 1 / 4 - x ^ 2 ≤ 0 := by nlinarith [sq_abs x, abs_nonneg x]
  rw [glue, expNegInvGlue.zero_of_nonpos this, zero_div]

/-- `x² + glue x` is positive.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem hump_arg_pos (x : ℝ) : 0 < x ^ 2 + glue x := by
  rcases le_or_gt (1 / 2) |x| with h | h
  · nlinarith [sq_abs x, abs_nonneg x, glue_nonneg x]
  · have : 0 < 1 / 4 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    have := expNegInvGlue.pos_of_pos this
    unfold glue; positivity

/-- `√(x² + glue x)`: a smooth positive function equal to `|x|` for `|x| ≥ 1/2`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def hump (x : ℝ) : ℝ := √(x ^ 2 + glue x)

/-- The bump is smooth.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem glue_contDiff : ContDiff ℝ ∞ glue :=
  (expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const 4

/-- The hump is smooth.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem hump_contDiff : ContDiff ℝ ∞ hump :=
  ((contDiff_id.pow 2).add glue_contDiff).sqrt fun x => (hump_arg_pos x).ne'

/-- The hump is `|x|` for `|x| ≥ 1/2`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem hump_eq {x : ℝ} (h : 1 / 2 ≤ |x|) : hump x = |x| := by
  rw [hump, glue_eq_zero h, add_zero, Real.sqrt_sq_eq_abs]

/-- The hump dominates `|x|`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem abs_le_hump (x : ℝ) : |x| ≤ hump x :=
  Real.abs_le_sqrt (by linarith [glue_nonneg x])

/-- The square of the hump.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem hump_sq (x : ℝ) : hump x ^ 2 = x ^ 2 + glue x :=
  Real.sq_sqrt (hump_arg_pos x).le

/-- The hump is positive.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem hump_pos (x : ℝ) : 0 < hump x := Real.sqrt_pos.2 (hump_arg_pos x)

/-- The graph edge `t ↦ x + f(x) i`, `x = a + (b - a) t`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def gEdge (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((a + (b - a) * t : ℝ) : ℂ) + ((f (a + (b - a) * t) : ℝ) : ℂ) * Complex.I

/-- Real part of a graph edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
@[simp] theorem gEdge_re (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (gEdge a b f t).re = a + (b - a) * t := by simp [gEdge]

/-- Imaginary part of a graph edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
@[simp] theorem gEdge_im (a b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (gEdge a b f t).im = f (a + (b - a) * t) := by simp [gEdge]

/-- Graph edges of smooth functions are smooth.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem gEdge_contDiff (a b : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gEdge a b f) := by
  have hx : ContDiff ℝ ∞ (fun t : ℝ => a + (b - a) * t) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    ((Complex.ofRealCLM.contDiff.comp (hf.comp hx)).mul contDiff_const)

/-- The derivative of a graph edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem gEdge_hasDerivAt (a b : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' (a + (b - a) * t)) :
    HasDerivAt (gEdge a b f) (((b - a : ℝ) : ℂ) + ((f' * (b - a) : ℝ) : ℂ) * Complex.I) t := by
  have hx : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
    simpa using ((hasDerivAt_id' t).const_mul (b - a)).const_add a
  exact hx.ofReal_comp.add ((hf.comp t hx).ofReal_comp.mul_const Complex.I)

/-- The manifold derivative within `[0, 1]` of a plane curve, applied to `1`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem mfderivWithin_Icc_apply {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivAt γ γ' t) : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ (Icc 0 1) t (1 : ℝ) : ℂ) = γ' := by
  rw [mfderivWithin_eq_fderivWithin,
    h.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact one_smul ℝ γ'

/-- The outward tangent at an end of a plane curve.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem outwardTangent_eq {γ : ℝ → ℂ} {γ' : ℂ} (b : Bool)
    (h : HasDerivAt γ γ' (if b then 1 else 0)) :
    outwardTangent 𝓘(ℝ, ℂ) γ b = (if b then -1 else 1 : ℝ) • γ' := by
  unfold outwardTangent
  rw [mfderivWithin_Icc_apply (by cases b <;> simp) h]
  rfl

/-- Two plane vectors with nonzero cross product are linearly independent.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem linearIndependent_of_cross {u v : ℂ} (h : u.re * v.im - u.im * v.re ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg Complex.re hst
  have h2 := congrArg Complex.im hst
  simp at h1 h2
  have hs : s * (u.re * v.im - u.im * v.re) = 0 := by linear_combination v.im * h1 - v.re * h2
  have ht : t * (u.re * v.im - u.im * v.re) = 0 := by linear_combination u.re * h2 - u.im * h1
  exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩

/-- Data of the one-crossing web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossA : Fin 5 → ℝ := ![-16 / 5, -16 / 5, 0, 0, -16 / 5]
/-- Right ends of the parameter ranges of the one-crossing web's edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossB : Fin 5 → ℝ := ![0, 0, 16 / 5, 16 / 5, 16 / 5]
/-- The functions whose graphs are the one-crossing web's edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossF : Fin 5 → ℝ → ℝ :=
  ![fun x => -x - 5 * x ^ 2 / 16, fun x => x + 5 * x ^ 2 / 16, fun x => x - 5 * x ^ 2 / 16,
    fun x => -x + 5 * x ^ 2 / 16, fun x => x ^ 2 - 256 / 25]

/-- The edges of the one-crossing web.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossEdge (k : Fin 5) : ℝ → ℂ := gEdge (crossA k) (crossB k) (crossF k)

/-- The edge functions are smooth.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossF_contDiff (k : Fin 5) : ContDiff ℝ ∞ (crossF k) := by
  fin_cases k <;> simp [crossF] <;> fun_prop

/-- Each parameter range is nondegenerate.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossA_lt (k : Fin 5) : crossA k < crossB k := by
  fin_cases k <;> simp [crossA, crossB] <;> norm_num

/-- Which vertex an edge end is at: `0` is `-16/5`, `1` the crossing `0`, `2` is `16/5`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
def crossKind (p : Fin 5 × Bool) : Fin 3 :=
  match p.1, p.2 with
  | 0, b => cond b 1 0
  | 1, b => cond b 1 0
  | 2, b => cond b 2 1
  | 3, b => cond b 2 1
  | 4, b => cond b 2 0

/-- The vertices `-16/5`, `0` (the crossing), `16/5`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossPt : Fin 3 → ℂ := ![((-16 / 5 : ℝ) : ℂ), 0, ((16 / 5 : ℝ) : ℂ)]

/-- The vertices are distinct.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossPt_injective : Function.Injective crossPt := by
  intro i j h
  have := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;> simp [crossPt] at this ⊢ <;> norm_num at this

/-- The end of each edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_end (p : Fin 5 × Bool) :
    crossEdge p.1 (if p.2 then 1 else 0) = crossPt (crossKind p) := by
  obtain ⟨k, b⟩ := p
  apply Complex.ext <;> fin_cases k <;> cases b <;>
    simp [crossEdge, crossA, crossB, crossF, crossKind, crossPt] <;> norm_num

/-- Edges have a derivative with real part `crossB k - crossA k`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_hasDerivAt (k : Fin 5) (t : ℝ) : ∃ γ' : ℂ, γ'.re = crossB k - crossA k ∧
    HasDerivAt (crossEdge k) γ' t :=
  ⟨_, by simp, gEdge_hasDerivAt _ _
    (((crossF_contDiff k).differentiable (by simp)).differentiableAt.hasDerivAt)⟩

/-- Real part of an edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_re (k : Fin 5) (t : ℝ) :
    (crossEdge k t).re = crossA k + (crossB k - crossA k) * t := gEdge_re _ _ _ _

/-- Imaginary part of an edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_im (k : Fin 5) (t : ℝ) :
    (crossEdge k t).im = crossF k (crossA k + (crossB k - crossA k) * t) := gEdge_im _ _ _ _

/-- The vertices have valences `3`, `4`, `3`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_card (k : Fin 3) :
    Nat.card {p : Fin 5 × Bool // crossEdge p.1 (if p.2 then 1 else 0) = crossPt k} =
      ![3, 4, 3] k := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p => crossKind p = k)
    (fun p => by rw [crossEdge_end, crossPt_injective.eq_iff])), Nat.card_eq_fintype_card]
  fin_cases k <;> rfl

/-- The over strand at the crossing: the edges `0` and `3` (the line `y = -x`).
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
def crossOver (p : Fin 5 × Bool) : Bool := decide (p.1 = 0 ∨ p.1 = 3)

/-- Open edges avoid the vertices.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_cell (k : Fin 5) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    crossEdge k s ∉ range crossPt := by
  rintro ⟨j, hj⟩
  have h1 := congrArg Complex.re hj
  have h2 := congrArg Complex.im hj
  rw [crossEdge_re] at h1
  rw [crossEdge_im] at h2
  obtain ⟨s0, s1⟩ := hs
  fin_cases k <;> fin_cases j <;> simp [crossA, crossB, crossF, crossPt] at h1 h2 <;>
    nlinarith

/-- Open edges are disjoint and embedded.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_inj (k k' : Fin 5) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : crossEdge k s = crossEdge k' s') : k = k' ∧ s = s' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [crossEdge_re, crossEdge_re] at h1
  rw [crossEdge_im, crossEdge_im] at h2
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨s0', s1'⟩ := hs'
  have m := mul_pos s0 (sub_pos.2 s1)
  have m' := mul_pos s0' (sub_pos.2 s1')
  fin_cases k <;> fin_cases k' <;> simp [crossA, crossB, crossF] at h1 h2 ⊢ <;>
    (try norm_num at h1) <;> (try exact h1) <;> (try linarith) <;> nlinarith

/-- Slopes `∓1`, `±1` of the edge functions at the crossing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossF_hasDerivAt_zero : HasDerivAt (crossF 0) (-1) 0 ∧ HasDerivAt (crossF 1) 1 0 ∧
    HasDerivAt (crossF 2) 1 0 ∧ HasDerivAt (crossF 3) (-1) 0 := by
  have hq := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 5).div_const 16
  refine ⟨?_, ?_, ?_, ?_⟩
  · show HasDerivAt (fun x : ℝ => -x - 5 * x ^ 2 / 16) (-1) 0
    exact ((hasDerivAt_id' (0 : ℝ)).neg.sub hq).congr_deriv (by norm_num)
  · show HasDerivAt (fun x : ℝ => x + 5 * x ^ 2 / 16) 1 0
    exact ((hasDerivAt_id' (0 : ℝ)).add hq).congr_deriv (by norm_num)
  · show HasDerivAt (fun x : ℝ => x - 5 * x ^ 2 / 16) 1 0
    exact ((hasDerivAt_id' (0 : ℝ)).sub hq).congr_deriv (by norm_num)
  · show HasDerivAt (fun x : ℝ => -x + 5 * x ^ 2 / 16) (-1) 0
    exact ((hasDerivAt_id' (0 : ℝ)).neg.add hq).congr_deriv (by norm_num)

/-- Outward tangents at the crossing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossDir (p : Fin 5 × Bool) : ℂ :=
  ![⟨-16 / 5, 16 / 5⟩, ⟨-16 / 5, -16 / 5⟩, ⟨16 / 5, 16 / 5⟩, ⟨16 / 5, -16 / 5⟩, 0] p.1

/-- The four edge ends at the crossing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossKind_eq_one {p : Fin 5 × Bool} (hp : crossKind p = 1) :
    p = (0, true) ∨ p = (1, true) ∨ p = (2, false) ∨ p = (3, false) := by
  revert p hp; decide

/-- Outward tangents at the crossing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossTangent {p : Fin 5 × Bool} (hp : crossKind p = 1) :
    outwardTangent 𝓘(ℝ, ℂ) (crossEdge p.1) p.2 = crossDir p := by
  obtain ⟨d0, d1, d2, d3⟩ := crossF_hasDerivAt_zero
  have key : ∀ (k : Fin 5) (b : Bool) (f' : ℝ),
      crossA k + (crossB k - crossA k) * (if b then 1 else 0) = 0 → HasDerivAt (crossF k) f' 0 →
      outwardTangent 𝓘(ℝ, ℂ) (crossEdge k) b = (if b then -1 else 1 : ℝ) •
        (((crossB k - crossA k : ℝ) : ℂ) + ((f' * (crossB k - crossA k) : ℝ) : ℂ) * Complex.I) :=
    fun k b f' hx hf => outwardTangent_eq b (gEdge_hasDerivAt _ _ (by rw [hx]; exact hf))
  rcases crossKind_eq_one hp with rfl | rfl | rfl | rfl
  · rw [key 0 true (-1) (by simp [crossA, crossB]) d0]
    apply Complex.ext <;> simp [crossA, crossB, crossDir]
    norm_num
  · rw [key 1 true 1 (by simp [crossA, crossB]) d1]
    apply Complex.ext <;> simp [crossA, crossB, crossDir]
  · rw [key 2 false 1 (by simp [crossA, crossB]) d2]
    apply Complex.ext <;> simp [crossA, crossB, crossDir]
  · rw [key 3 false (-1) (by simp [crossA, crossB]) d3]
    apply Complex.ext <;> simp [crossA, crossB, crossDir]
    norm_num

/-- The middle vertex is the crossing `0`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossPt_one : crossPt 1 = 0 := rfl

/-- An edge end is at the crossing iff its kind is `1`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEnd_mem_iff (p : Fin 5 × Bool) :
    crossEdge p.1 (if p.2 then 1 else 0) ∈ ({0} : Set ℂ) ↔ crossKind p = 1 := by
  rw [crossEdge_end, mem_singleton_iff, ← crossPt_one, crossPt_injective.eq_iff]

/-- A one-crossing web: vertices `±16/5` and the crossing `0`; edges graphs over `x` — upper and
lower left `y = ∓(x + 5x²/16)` on `[-16/5, 0]`, upper and lower right `y = ±(x - 5x²/16)` on
`[0, 16/5]`, bottom `y = x² - 256/25`; all oriented left to right, the strand `y = -x` over.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossDiagram : PlaneDiagram where
  V := range crossPt
  finite_V := finite_range _
  nE := 5
  nC := 0
  edge := crossEdge
  loop := Fin.elim0
  contMDiffOn_edge k :=
    (contMDiff_iff_contDiff.2 (gEdge_contDiff _ _ (crossF_contDiff k))).contMDiffOn
  mfderivWithin_edge_ne_zero k _ ht := by
    obtain ⟨γ', hre, hγ⟩ := crossEdge_hasDerivAt k _
    refine mfderivWithin_Icc_ne_zero ht hγ fun h => ?_
    rw [h, Complex.zero_re] at hre
    linarith [crossA_lt k]
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by rw [crossEdge_end (k, b)]; exact mem_range_self _
  cell_notMem := by
    rintro (k | j) s hs
    · rw [boundary_plane, union_empty]; exact crossEdge_cell k hs
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · obtain ⟨rfl, rfl⟩ := crossEdge_inj k k' hs hs' h; exact ⟨rfl, rfl⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    rw [crossEdge_card]; fin_cases k <;> decide
  valence_ext _ _ hb := by rw [boundary_plane] at hb; exact False.elim hb
  label c b := Sum.elim (fun _ => cond b 1 (-1)) (fun j => j.elim0) c
  involutive := by intro x; cases x <;> rfl
  label_not := by
    rintro (k | j) b
    · cases b <;> simp
    · exact j.elim0
  X := {0}
  X_subset := by rintro _ rfl; exact ⟨⟨1, rfl⟩, by rw [boundary_plane]; exact id⟩
  over := crossOver
  card_strand x hx b := by
    rw [mem_singleton_iff] at hx; subst hx
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p => crossKind p = 1 ∧ crossOver p = b)
      (fun p => by rw [crossEdge_end, ← crossPt_one, crossPt_injective.eq_iff])),
      Nat.card_eq_fintype_card]
    cases b <;> rfl
  opposite p q hpq hp hq ho := by
    rw [crossEnd_mem_iff] at hp
    rw [crossEdge_end, crossEdge_end, crossPt_injective.eq_iff, hp] at hq
    rw [crossTangent hp, crossTangent hq]
    rcases (by decide : ∀ p q : Fin 5 × Bool, p ≠ q → crossKind p = 1 → crossKind q = 1 →
        crossOver q = crossOver p → (p = (0, true) ∧ q = (3, false)) ∨
          (p = (3, false) ∧ q = (0, true)) ∨ (p = (1, true) ∧ q = (2, false)) ∨
          (p = (2, false) ∧ q = (1, true))) p q hpq hp hq ho with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨⟨-1, by norm_num, by apply Complex.ext <;> simp [crossDir] <;> norm_num⟩, rfl⟩
  transverse p q hp hq ho := by
    rw [crossEnd_mem_iff] at hp
    rw [crossEdge_end, crossEdge_end, crossPt_injective.eq_iff, hp] at hq
    rw [crossTangent hp, crossTangent hq]
    apply linearIndependent_of_cross
    rcases crossKind_eq_one hp with rfl | rfl | rfl | rfl <;>
      rcases crossKind_eq_one hq with rfl | rfl | rfl | rfl <;>
      simp [crossOver] at ho <;> simp [crossDir] <;> norm_num

/-- Edge ends at `-16/5` are starts of edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossKind_zero {p : Fin 5 × Bool} (hp : crossKind p = 0) : p.2 = false := by
  revert p hp; decide

/-- Edge ends at `16/5` are ends of edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossKind_two {p : Fin 5 × Bool} (hp : crossKind p = 2) : p.2 = true := by
  revert p hp; decide

/-- The one-crossing web is an A2-web of the plane: `-16/5` a source, `16/5` a sink.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossDiagram_isA2Web : crossDiagram.IsA2Web ∅ 0 := by
  refine ⟨by rw [boundary_plane]; exact inter_empty _, ?_, fun p hp => False.elim hp, ?_⟩
  · rintro (k | j) b
    · cases b
      · exact (by decide : (-1 : SignType) ≠ 0)
      · exact (by decide : (1 : SignType) ≠ 0)
    · exact j.elim0
  · rintro v ⟨⟨k, rfl⟩, -⟩
    have ends : ∀ p : Fin 5 × Bool, crossDiagram.endPt p = crossPt k → crossKind p = k :=
      fun p hp => crossPt_injective ((crossEdge_end p).symm.trans hp)
    fin_cases k
    · right
      refine ⟨crossEdge_card 0, -1, fun p hp => ?_⟩
      have := crossKind_zero (ends p hp)
      obtain ⟨k, b⟩ := p; subst this; rfl
    · exact Or.inl rfl
    · right
      refine ⟨crossEdge_card 2, 1, fun p hp => ?_⟩
      have := crossKind_two (ends p hp)
      obtain ⟨k, b⟩ := p; subst this; rfl

/-- The upper smoothing arc lies strictly between `0` and `256/25 - x²`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem q0_bounds {x : ℝ} (hx : |x| < 16 / 5) :
    0 < hump x - 5 * x ^ 2 / 16 ∧ hump x - 5 * x ^ 2 / 16 < 256 / 25 - x ^ 2 := by
  have ha := abs_nonneg x
  have hsq := sq_abs x
  rcases le_or_gt (1 / 2) |x| with h | h
  · rw [hump_eq h]
    have m1 : 0 < |x| * (1 - 5 * |x| / 16) := mul_pos (by linarith) (by linarith)
    have m2 : 0 < (16 / 5 - |x|) * (11 * |x| / 16 + 16 / 5) := mul_pos (by linarith) (by linarith)
    constructor <;> nlinarith
  · have h1 := hump_sq x
    have h2 := glue_lt x
    have h3 := hump_pos x
    have h4 := abs_le_hump x
    have hh : hump x < 1 := by nlinarith
    constructor
    · by_cases hx0 : x = 0
      · subst hx0; simpa using h3
      · have m1 : 0 < |x| * (1 - 5 * |x| / 16) := mul_pos (abs_pos.2 hx0) (by linarith)
        nlinarith
    · nlinarith

/-- The functions whose graphs are the smoothing's edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def smoothF : Fin 3 → ℝ → ℝ :=
  ![fun x => hump x - 5 * x ^ 2 / 16, fun x => -(hump x - 5 * x ^ 2 / 16),
    fun x => x ^ 2 - 256 / 25]

/-- The edges of the smoothing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def smoothEdge (k : Fin 3) : ℝ → ℂ := gEdge (-16 / 5) (16 / 5) (smoothF k)

/-- The smoothing's edge functions are smooth.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothF_contDiff (k : Fin 3) : ContDiff ℝ ∞ (smoothF k) := by
  have := hump_contDiff
  fin_cases k <;> simp [smoothF] <;> fun_prop

/-- The vertices `±16/5` of the smoothing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def smoothPt : Fin 2 → ℂ := ![((-16 / 5 : ℝ) : ℂ), ((16 / 5 : ℝ) : ℂ)]

/-- The smoothing's vertices are distinct.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothPt_injective : Function.Injective smoothPt := by
  intro i j h
  have := congrArg Complex.re h
  fin_cases i <;> fin_cases j <;> simp [smoothPt] at this ⊢ <;> norm_num at this

/-- Which vertex an edge end of the smoothing is at.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
def smoothKind (p : Fin 3 × Bool) : Fin 2 := cond p.2 1 0

/-- The end of each smoothing edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothEdge_end (p : Fin 3 × Bool) :
    smoothEdge p.1 (if p.2 then 1 else 0) = smoothPt (smoothKind p) := by
  obtain ⟨k, b⟩ := p
  have e1 : hump (16 / 5) = 16 / 5 := by rw [hump_eq (by norm_num [abs_of_pos])]; norm_num
  have e2 : hump (-(16 / 5)) = 16 / 5 := by rw [hump_eq (by norm_num [abs_of_pos])]; norm_num
  apply Complex.ext <;> fin_cases k <;> cases b <;>
    simp [smoothEdge, smoothF, smoothKind, smoothPt] <;> norm_num [e1, e2]

/-- The smoothing's vertices are trivalent.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothEdge_card (k : Fin 2) :
    Nat.card {p : Fin 3 × Bool // smoothEdge p.1 (if p.2 then 1 else 0) = smoothPt k} = 3 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun p => smoothKind p = k)
    (fun p => by rw [smoothEdge_end, smoothPt_injective.eq_iff])), Nat.card_eq_fintype_card]
  fin_cases k <;> rfl

/-- Open smoothing edges are disjoint and embedded.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothEdge_inj (k k' : Fin 3) {s s' : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) (h : smoothEdge k s = smoothEdge k' s') : k = k' ∧ s = s' := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [smoothEdge, gEdge_re, gEdge_im] at h1 h2
  have hss : s = s' := by linarith
  subst hss
  refine ⟨?_, rfl⟩
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨b1, b2⟩ := q0_bounds (x := -16 / 5 + (16 / 5 - -16 / 5) * s)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  fin_cases k <;> fin_cases k' <;> simp [smoothF] at h2 ⊢ <;> linarith

/-- The oriented smoothing of `crossDiagram` at its crossing: the theta graph with vertices
`±16/5`, arcs `y = ±(hump x - 5x²/16)` and the bottom edge `y = x² - 256/25`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def smoothDiagram : PlaneDiagram where
  V := range smoothPt
  finite_V := finite_range _
  nE := 3
  nC := 0
  edge := smoothEdge
  loop := Fin.elim0
  contMDiffOn_edge k :=
    (contMDiff_iff_contDiff.2 (gEdge_contDiff _ _ (smoothF_contDiff k))).contMDiffOn
  mfderivWithin_edge_ne_zero k _ ht := by
    refine mfderivWithin_Icc_ne_zero ht (gEdge_hasDerivAt _ _
      (((smoothF_contDiff k).differentiable (by simp)).differentiableAt.hasDerivAt)) fun h => ?_
    have := congrArg Complex.re h
    norm_num at this
  contMDiff_loop j := j.elim0
  mfderiv_loop_ne_zero j := j.elim0
  periodic_loop j := j.elim0
  edge_end_mem k b := by rw [smoothEdge_end (k, b)]; exact mem_range_self _
  cell_notMem := by
    rintro (k | j) s ⟨s0, s1⟩
    · rw [boundary_plane, union_empty]
      show smoothEdge k s ∉ range smoothPt
      rintro ⟨i, hi⟩
      have := congrArg Complex.re hi
      simp only [smoothEdge, gEdge_re] at this
      fin_cases i <;> simp [smoothPt] at this <;> norm_num at this <;> linarith
    · exact j.elim0
  cell_inj := by
    rintro (k | j) (k' | j') s s' hs hs' h
    · obtain ⟨rfl, rfl⟩ := smoothEdge_inj k k' hs hs' h; exact ⟨rfl, rfl⟩
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  valence_ne_two v hv := by
    obtain ⟨k, rfl⟩ := hv
    show Nat.card _ ≠ 2
    rw [smoothEdge_card]; decide
  valence_ext _ _ hb := by rw [boundary_plane] at hb; exact False.elim hb
  label c b := Sum.elim (fun _ => cond b 1 (-1)) (fun j => j.elim0) c
  involutive := by intro x; cases x <;> rfl
  label_not := by
    rintro (k | j) b
    · cases b <;> simp
    · exact j.elim0
  X := ∅
  X_subset := empty_subset _
  over _ := false
  card_strand _ hx := False.elim hx
  opposite _ _ _ hp := False.elim hp
  transverse _ _ hp := False.elim hp

/-- The smoothing is an A2-web of the plane.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothDiagram_isA2Web : smoothDiagram.IsA2Web ∅ 0 := by
  refine ⟨by rw [boundary_plane]; exact inter_empty _, ?_, fun p hp => False.elim hp, ?_⟩
  · rintro (k | j) b
    · cases b
      · exact (by decide : (-1 : SignType) ≠ 0)
      · exact (by decide : (1 : SignType) ≠ 0)
    · exact j.elim0
  · rintro v ⟨⟨k, rfl⟩, -⟩
    right
    refine ⟨smoothEdge_card k, cond (k = 1) 1 (-1), fun p hp => ?_⟩
    have := smoothPt_injective ((smoothEdge_end p).symm.trans hp)
    obtain ⟨i, b⟩ := p
    subst this
    cases b <;> rfl

/-- `u² + (u - 5u²/16)²`: the squared norm of the point `(±u, ±(u - 5u²/16))`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def rimPoly (u : ℝ) : ℝ := u ^ 2 + (u - 5 * u ^ 2 / 16) ^ 2

/-- `(±u, ±(u - 5u²/16))` is inside, on or in the closed unit disc iff `u <, =, ≤ 4/5`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem rimPoly_iff {u : ℝ} (hu : 0 ≤ u) : (rimPoly u < 1 ↔ u < 4 / 5) ∧
    (rimPoly u = 1 ↔ u = 4 / 5) ∧ (rimPoly u ≤ 1 ↔ u ≤ 4 / 5) := by
  have e : rimPoly u - 1 =
      (u - 4 / 5) * ((25 / 256) * u * (u - 14 / 5) ^ 2 + 51 / 64 * u + 5 / 4) := by
    unfold rimPoly; ring
  have hQ : 0 < (25 / 256) * u * (u - 14 / 5) ^ 2 + 51 / 64 * u + 5 / 4 := by positivity
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc; push Not at hc; nlinarith
  · nlinarith
  · have : (u - 4 / 5) * ((25 / 256) * u * (u - 14 / 5) ^ 2 + 51 / 64 * u + 5 / 4) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · linarith
  · subst h; unfold rimPoly; norm_num
  · by_contra hc; push Not at hc; nlinarith
  · nlinarith

/-- The unit disc, circle and closed disc in coordinates.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem normSq_lt_iff (z : ℂ) : (z ∈ ball (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 < 1) ∧
    (z ∈ sphere (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 = 1) ∧
    (z ∈ closedBall (0 : ℂ) 1 ↔ z.re ^ 2 + z.im ^ 2 ≤ 1) := by
  have h : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h0 := norm_nonneg z
  rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, ← h]
  refine ⟨⟨fun h' => by nlinarith, fun h' => by nlinarith⟩, ⟨fun h' => by rw [h']; norm_num,
    fun h' => (pow_eq_one_iff_of_nonneg h0 two_ne_zero).1 h'⟩,
    ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩⟩

/-- The left edges meet the unit disc for `t > 3/4`, its rim at `t = 3/4`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_left_mem {k : Fin 5} (hk : k = 0 ∨ k = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (crossEdge k t ∈ ball (0 : ℂ) 1 ↔ 3 / 4 < t) ∧
      (crossEdge k t ∈ sphere (0 : ℂ) 1 ↔ t = 3 / 4) ∧
      (crossEdge k t ∈ closedBall (0 : ℂ) 1 ↔ 3 / 4 ≤ t) := by
  have hd : (crossEdge k t).re ^ 2 + (crossEdge k t).im ^ 2 = rimPoly (16 / 5 * (1 - t)) := by
    rw [crossEdge_re, crossEdge_im]
    rcases hk with rfl | rfl <;> simp [crossA, crossB, crossF, rimPoly] <;> ring
  obtain ⟨a, b, c⟩ := rimPoly_iff (u := 16 / 5 * (1 - t)) (by nlinarith [ht.2])
  obtain ⟨a', b', c'⟩ := normSq_lt_iff (crossEdge k t)
  rw [a', b', c', hd, a, b, c]
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- The right edges meet the unit disc for `t < 1/4`, its rim at `t = 1/4`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_right_mem {k : Fin 5} (hk : k = 2 ∨ k = 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (crossEdge k t ∈ ball (0 : ℂ) 1 ↔ t < 1 / 4) ∧
      (crossEdge k t ∈ sphere (0 : ℂ) 1 ↔ t = 1 / 4) ∧
      (crossEdge k t ∈ closedBall (0 : ℂ) 1 ↔ t ≤ 1 / 4) := by
  have hd : (crossEdge k t).re ^ 2 + (crossEdge k t).im ^ 2 = rimPoly (16 / 5 * t) := by
    rw [crossEdge_re, crossEdge_im]
    rcases hk with rfl | rfl <;> simp [crossA, crossB, crossF, rimPoly] <;> ring
  obtain ⟨a, b, c⟩ := rimPoly_iff (u := 16 / 5 * t) (by nlinarith [ht.1])
  obtain ⟨a', b', c'⟩ := normSq_lt_iff (crossEdge k t)
  rw [a', b', c', hd, a, b, c]
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- The parabola `y = x² - 256/25` misses the closed unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem bottom_not_mem (a b t : ℝ) :
    gEdge a b (fun x => x ^ 2 - 256 / 25) t ∉ closedBall (0 : ℂ) 1 := by
  rw [(normSq_lt_iff _).2.2, gEdge_re, gEdge_im]
  push Not
  nlinarith [sq_nonneg ((a + (b - a) * t) ^ 2 - 256 / 25 + 1 / 2)]

/-- The bottom edge misses the closed unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossEdge_four_not_mem (t : ℝ) : crossEdge 4 t ∉ closedBall (0 : ℂ) 1 :=
  bottom_not_mem _ _ t

/-- The smoothing's bottom edge misses the closed unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothEdge_two_not_mem (t : ℝ) : smoothEdge 2 t ∉ closedBall (0 : ℂ) 1 :=
  bottom_not_mem _ _ t

/-- The smoothing arcs meet the unit disc for `3/8 < t < 5/8`, its rim at `3/8`, `5/8`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothEdge_mem {k : Fin 3} (hk : k = 0 ∨ k = 1) {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1) :
    (smoothEdge k t ∈ ball (0 : ℂ) 1 ↔ 3 / 8 < t ∧ t < 5 / 8) ∧
      (smoothEdge k t ∈ sphere (0 : ℂ) 1 ↔ t = 3 / 8 ∨ t = 5 / 8) ∧
      (smoothEdge k t ∈ closedBall (0 : ℂ) 1 ↔ 3 / 8 ≤ t ∧ t ≤ 5 / 8) := by
  set x : ℝ := -16 / 5 + (16 / 5 - -16 / 5) * t with hx
  have hd : (smoothEdge k t).re ^ 2 + (smoothEdge k t).im ^ 2 =
      x ^ 2 + (hump x - 5 * x ^ 2 / 16) ^ 2 := by
    simp only [smoothEdge, gEdge_re, gEdge_im, ← hx]
    rcases hk with rfl | rfl <;> simp [smoothF] <;> ring
  obtain ⟨a', b', c'⟩ := normSq_lt_iff (smoothEdge k t)
  rw [a', b', c', hd]
  rcases le_or_gt (1 / 2) |x| with h | h
  · rw [hump_eq h, show x ^ 2 = |x| ^ 2 from (sq_abs x).symm]
    obtain ⟨a, b, c⟩ := rimPoly_iff (abs_nonneg x)
    simp only [rimPoly] at a b c
    rw [a, b, c, abs_lt, abs_le, abs_eq (by norm_num)]
    exact ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩,
      ⟨fun h => by rcases h with h | h <;> [right; left] <;> linarith,
        fun h => by rcases h with h | h <;> [right; left] <;> linarith⟩,
      ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩⟩
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    obtain ⟨q1, -⟩ := q0_bounds (x := x) (by linarith)
    have hs := hump_sq x
    have hg := glue_lt x
    have hin : x ^ 2 + (hump x - 5 * x ^ 2 / 16) ^ 2 < 1 := by
      nlinarith [sq_nonneg x, mul_pos q1 (by positivity : (0 : ℝ) < 5 * x ^ 2 / 16 + 1)]
    exact ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => hin⟩,
      ⟨fun e => absurd e hin.ne, fun e => by rcases e with e | e <;> linarith⟩,
      ⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => hin.le⟩⟩

/-- The smoothing edge carrying each crossing-web edge off the disc, and the parameter change.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
def crossToSmooth : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]

/-- The parameter change from a crossing-web edge to its smoothing edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
noncomputable def crossParam (k : Fin 5) (t : ℝ) : ℝ :=
  ![t / 2, t / 2, (1 + t) / 2, (1 + t) / 2, t] k

/-- Where a crossing-web edge agrees with its smoothing edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
def crossCond (k : Fin 5) (x : ℝ) : Prop :=
  ![x ≤ -1 / 2, x ≤ -1 / 2, 1 / 2 ≤ x, 1 / 2 ≤ x, True] k

/-- The edge functions agree with the smoothing's where `crossCond` holds.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossF_eq_smoothF (k : Fin 5) {x : ℝ} (h : crossCond k x) :
    crossF k x = smoothF (crossToSmooth k) x := by
  fin_cases k <;> simp [crossCond, crossF, smoothF, crossToSmooth] at h ⊢ <;>
    (try (rw [hump_eq (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]; try ring)) <;>
    (rw [hump_eq (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith)];
      try ring)

/-- Crossing-web edges agree with smoothing edges where `crossCond` holds.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_eq_smooth (k : Fin 5) (t : ℝ)
    (h : crossCond k (crossA k + (crossB k - crossA k) * t)) :
    crossEdge k t = smoothEdge (crossToSmooth k) (crossParam k t) := by
  have hx : -16 / 5 + (16 / 5 - -16 / 5) * crossParam k t =
      crossA k + (crossB k - crossA k) * t := by
    fin_cases k <;> simp [crossParam, crossA, crossB] <;> ring
  apply Complex.ext
  · rw [crossEdge_re]; simp only [smoothEdge, gEdge_re]; exact hx.symm
  · rw [crossEdge_im]; simp only [smoothEdge, gEdge_im]; rw [hx]; exact crossF_eq_smoothF k h

/-- The parameter change maps `[0, 1]` into `[0, 1]`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossParam_mem (k : Fin 5) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    crossParam k t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨t0, t1⟩ := ht
  fin_cases k <;> simp [crossParam] <;> constructor <;> linarith

/-- The parameter change is increasing.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossParam_strictMono (k : Fin 5) : StrictMono (crossParam k) := by
  intro a b hab
  fin_cases k <;> simp [crossParam] <;> linarith

/-- Off the open disc, near a parameter `s`, each crossing-web edge runs along a smoothing edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_match (k : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : crossEdge k s ∉ ball (0 : ℂ) 1) {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1)
    (hts : t ∈ Ioo (s - 1 / 32) (s + 1 / 32)) :
    crossEdge k t = smoothEdge (crossToSmooth k) (crossParam k t) := by
  have kl : k = 0 ∨ k = 1 → s ≤ 3 / 4 := fun hk => by
    rw [(crossEdge_left_mem hk hs).1] at hout; push Not at hout; exact hout
  have kr : k = 2 ∨ k = 3 → 1 / 4 ≤ s := fun hk => by
    rw [(crossEdge_right_mem hk hs).1] at hout; push Not at hout; exact hout
  apply cross_eq_smooth
  obtain ⟨h1, h2⟩ := hts
  fin_cases k
  · have := kl (Or.inl rfl); simp [crossCond, crossA, crossB]; linarith
  · have := kl (Or.inr rfl); simp [crossCond, crossA, crossB]; linarith
  · have := kr (Or.inl rfl); simp [crossCond, crossA, crossB]; linarith
  · have := kr (Or.inr rfl); simp [crossCond, crossA, crossB]; linarith
  · simp [crossCond]

/-- The one-crossing web is the union of its edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem mem_crossSupport {y : ℂ} :
    y ∈ crossDiagram.support ↔ ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, crossEdge k t = y := by
  constructor
  · rintro (⟨j, rfl⟩ | hy)
    · obtain ⟨p, rfl⟩ := (by decide : ∀ j, ∃ p, crossKind p = j) j
      exact ⟨p.1, _, by cases p.2 <;> simp, crossEdge_end p⟩
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases c with k | j
      · exact ⟨k, t, ht, rfl⟩
      · exact j.elim0
  · rintro ⟨k, t, ht, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨.inl k, t, ht, rfl⟩)

/-- The smoothing is the union of its edges.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem mem_smoothSupport {y : ℂ} :
    y ∈ smoothDiagram.support ↔ ∃ k, ∃ t ∈ Icc (0 : ℝ) 1, smoothEdge k t = y := by
  constructor
  · rintro (⟨j, rfl⟩ | hy)
    · obtain ⟨p, rfl⟩ := (by decide : ∀ j, ∃ p, smoothKind p = j) j
      exact ⟨p.1, _, by cases p.2 <;> simp, smoothEdge_end p⟩
    · obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hy
      rcases c with k | j
      · exact ⟨k, t, ht, rfl⟩
      · exact j.elim0
  · rintro ⟨k, t, ht, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨.inl k, t, ht, rfl⟩)

/-- Off the open disc, near a parameter `s`, each smoothing edge runs along a crossing-web edge.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smooth_match (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hout : smoothEdge k s ∉ ball (0 : ℂ) 1) : ∃ k' : Fin 5, ∃ ψ : ℝ → ℝ, StrictMono ψ ∧
      ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - 1 / 32) (s + 1 / 32),
        ψ t ∈ Icc (0 : ℝ) 1 ∧ smoothEdge k t = crossEdge k' (ψ t) := by
  have back : ∀ (k' : Fin 5) (ψ : ℝ → ℝ), StrictMono ψ → (∀ t, crossParam k' (ψ t) = t) →
      crossToSmooth k' = k → (∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - 1 / 32) (s + 1 / 32),
        ψ t ∈ Icc (0 : ℝ) 1 ∧ crossCond k' (crossA k' + (crossB k' - crossA k') * ψ t)) →
      ∃ k' : Fin 5, ∃ ψ : ℝ → ℝ, StrictMono ψ ∧
        ∀ t ∈ Icc (0 : ℝ) 1 ∩ Ioo (s - 1 / 32) (s + 1 / 32),
          ψ t ∈ Icc (0 : ℝ) 1 ∧ smoothEdge k t = crossEdge k' (ψ t) :=
    fun k' ψ hψ hinv hk h => ⟨k', ψ, hψ, fun t ht => ⟨(h t ht).1, by
      rw [cross_eq_smooth k' _ (h t ht).2, hinv, hk]⟩⟩
  have two : StrictMono (fun t : ℝ => 2 * t) := fun a b h => by simp only; linarith
  have two' : StrictMono (fun t : ℝ => 2 * t - 1) := fun a b h => by simp only; linarith
  have side : k = 0 ∨ k = 1 → s ≤ 3 / 8 ∨ 5 / 8 ≤ s := fun hk => by
    rw [(smoothEdge_mem hk hs).1] at hout
    by_contra hc; push Not at hc; exact hout ⟨hc.1, hc.2⟩
  fin_cases k
  · rcases side (Or.inl rfl) with h | h
    · refine back 0 _ two (fun t => by simp [crossParam]) rfl fun t ⟨⟨a, b⟩, c, d⟩ => ?_
      simp [crossCond, crossA, crossB]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · refine back 2 _ two' (fun t => by simp [crossParam]) rfl fun t ⟨⟨a, b⟩, c, d⟩ => ?_
      simp [crossCond, crossA, crossB]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rcases side (Or.inr rfl) with h | h
    · refine back 1 _ two (fun t => by simp [crossParam]) rfl fun t ⟨⟨a, b⟩, c, d⟩ => ?_
      simp [crossCond, crossA, crossB]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · refine back 3 _ two' (fun t => by simp [crossParam]) rfl fun t ⟨⟨a, b⟩, c, d⟩ => ?_
      simp [crossCond, crossA, crossB]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · exact back 4 id strictMono_id (fun t => rfl) rfl fun t ht => ⟨ht.1, trivial⟩

/-- Only the crossing vertex lies in the closed unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossPt_mem_ball_iff (j : Fin 3) : crossPt j ∈ closedBall (0 : ℂ) 1 ↔ j = 1 := by
  rw [(normSq_lt_iff _).2.2]
  fin_cases j <;> simp [crossPt] <;> norm_num

/-- No vertex of the one-crossing web is on the unit circle.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossPt_notMem_sphere (j : Fin 3) : crossPt j ∉ sphere (0 : ℂ) 1 := by
  rw [(normSq_lt_iff _).2.1]
  fin_cases j <;> simp [crossPt] <;> norm_num

/-- The smoothing's vertices are off the closed unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smoothPt_notMem (j : Fin 2) : smoothPt j ∉ closedBall (0 : ℂ) 1 := by
  rw [(normSq_lt_iff _).2.2]
  fin_cases j <;> simp [smoothPt] <;> norm_num

/-- The crossing is in the open unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem zero_mem_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/-- The web and its smoothing coincide off the open unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_support_sdiff : crossDiagram.support \ ball 0 1 =
    smoothDiagram.support \ ball 0 1 := by
  ext y; constructor
  · rintro ⟨hy, hb⟩
    obtain ⟨k, t, ht, rfl⟩ := mem_crossSupport.1 hy
    refine ⟨mem_smoothSupport.2 ⟨crossToSmooth k, crossParam k t, crossParam_mem k ht, ?_⟩, hb⟩
    exact (cross_match k ht hb ht ⟨by linarith, by linarith⟩).symm
  · rintro ⟨hy, hb⟩
    obtain ⟨k, t, ht, rfl⟩ := mem_smoothSupport.1 hy
    obtain ⟨k', ψ, -, h⟩ := smooth_match k ht hb
    obtain ⟨h1, h2⟩ := h t ⟨ht, by linarith, by linarith⟩
    exact ⟨mem_crossSupport.2 ⟨k', _, h1, h2.symm⟩, hb⟩

/-- The web and its smoothing have the same vertices off the open unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_V_sdiff : crossDiagram.V \ ball 0 1 = smoothDiagram.V \ ball 0 1 := by
  ext y; constructor
  · rintro ⟨⟨j, rfl⟩, hb⟩
    refine ⟨?_, hb⟩
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact absurd zero_mem_ball hb
    · exact ⟨1, rfl⟩
  · rintro ⟨⟨j, rfl⟩, hb⟩
    refine ⟨?_, hb⟩
    fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩

/-- A curve entering `A` on one side of `t₀` and `B` on the other is at `t₀` in both closures.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem rim_closure {γ : ℝ → ℂ} (hγ : Continuous γ) {t₀ a b : ℝ} (ha : a < t₀) (hb : t₀ < b)
    {A B : Set ℂ} (hA : ∀ t ∈ Ioo a t₀, γ t ∈ A) (hB : ∀ t ∈ Ioo t₀ b, γ t ∈ B) :
    γ t₀ ∈ closure A ∧ γ t₀ ∈ closure B :=
  ⟨mem_closure_of_tendsto ((hγ.tendsto _).mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ha) hA),
    mem_closure_of_tendsto ((hγ.tendsto _).mono_left nhdsWithin_le_nhds)
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hb) hB)⟩

/-- The one-crossing web meets the unit circle transversally.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_rimTransverse : crossDiagram.RimTransverse id := by
  rintro y ⟨hy, hs⟩
  rw [image_id] at hs ⊢
  obtain ⟨k, t, ht, rfl⟩ := mem_crossSupport.1 hy
  have hc : Continuous (crossEdge k) := (gEdge_contDiff _ _ (crossF_contDiff k)).continuous
  have sup : ∀ r ∈ Icc (0 : ℝ) 1, crossEdge k r ∈ crossDiagram.support :=
    fun r hr => mem_crossSupport.2 ⟨k, r, hr, rfl⟩
  rw [image_id]
  by_cases hk : k = 0 ∨ k = 1
  · obtain ⟨a, b, c⟩ := crossEdge_left_mem hk ht
    rw [b.1 hs]
    refine (rim_closure (A := crossDiagram.support \ closedBall 0 1) hc
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num) ?_ ?_).symm
    · rintro r ⟨r1, r2⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact ⟨sup r hr, fun h => by
        have := ((crossEdge_left_mem hk hr).2.2).1 h; linarith⟩
    · rintro r ⟨r1, r2⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact ⟨sup r hr, (crossEdge_left_mem hk hr).1.2 r1⟩
  by_cases hk' : k = 2 ∨ k = 3
  · obtain ⟨a, b, c⟩ := crossEdge_right_mem hk' ht
    rw [b.1 hs]
    refine rim_closure hc (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
      ?_ ?_
    · rintro r ⟨r1, r2⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact ⟨sup r hr, (crossEdge_right_mem hk' hr).1.2 r2⟩
    · rintro r ⟨r1, r2⟩
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact ⟨sup r hr, fun h => by
        have := ((crossEdge_right_mem hk' hr).2.2).1 h; linarith⟩
  · have : k = 4 := by omega
    subst this
    exact absurd (sphere_subset_closedBall hs) (crossEdge_four_not_mem t)

/-- The smoothing meets the unit circle transversally.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smooth_rimTransverse : smoothDiagram.RimTransverse id := by
  rintro y ⟨hy, hs⟩
  rw [image_id] at hs ⊢
  obtain ⟨k, t, ht, rfl⟩ := mem_smoothSupport.1 hy
  have hc : Continuous (smoothEdge k) := (gEdge_contDiff _ _ (smoothF_contDiff k)).continuous
  have sup : ∀ r ∈ Icc (0 : ℝ) 1, smoothEdge k r ∈ smoothDiagram.support :=
    fun r hr => mem_smoothSupport.2 ⟨k, r, hr, rfl⟩
  rw [image_id]
  by_cases hk : k = 0 ∨ k = 1
  · have mem := fun r (hr : r ∈ Icc (0 : ℝ) 1) => smoothEdge_mem hk hr
    rcases (mem t ht).2.1.1 hs with rfl | rfl
    · refine (rim_closure (A := smoothDiagram.support \ closedBall 0 1) hc
        (show (1 / 4 : ℝ) < 3 / 8 by norm_num) (show (3 / 8 : ℝ) < 1 / 2 by norm_num) ?_ ?_).symm
      · rintro r ⟨r1, r2⟩
        have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ⟨sup r hr, fun h => by have := ((mem r hr).2.2).1 h; linarith⟩
      · rintro r ⟨r1, r2⟩
        have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ⟨sup r hr, (mem r hr).1.2 ⟨r1, by linarith⟩⟩
    · refine rim_closure hc (show (1 / 2 : ℝ) < 5 / 8 by norm_num)
        (show (5 / 8 : ℝ) < 3 / 4 by norm_num) ?_ ?_
      · rintro r ⟨r1, r2⟩
        have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ⟨sup r hr, (mem r hr).1.2 ⟨by linarith, r2⟩⟩
      · rintro r ⟨r1, r2⟩
        have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact ⟨sup r hr, fun h => by have := ((mem r hr).2.2).1 h; linarith⟩
  · have : k = 2 := by omega
    subst this
    exact absurd (sphere_subset_closedBall hs) (smoothEdge_two_not_mem t)

/-- The one-crossing web and its smoothing agree off the unit disc.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_agreeOffDisc : AgreeOffDisc id crossDiagram smoothDiagram := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, cross_rimTransverse, smooth_rimTransverse⟩
  · rw [image_id]; exact cross_support_sdiff
  · rw [image_id]; exact cross_V_sdiff
  · rintro (k | j) s hs hout
    · rw [image_id] at hout
      refine ⟨.inl (crossToSmooth k), false, crossParam k, 1 / 32, by norm_num,
        (crossParam_strictMono k).strictMonoOn _, fun t ht => crossParam_mem k ht.1,
        fun t ht => cross_match k hs hout ht.1 ht.2, fun b => by cases b <;> rfl⟩
    · exact j.elim0
  · rw [image_id]; exact cross_support_sdiff.symm
  · rw [image_id]; exact cross_V_sdiff.symm
  · rintro (k | j) s hs hout
    · rw [image_id] at hout
      obtain ⟨k', ψ, hψ, h⟩ := smooth_match k hs hout
      exact ⟨.inl k', false, ψ, 1 / 32, by norm_num, hψ.strictMonoOn _,
        fun t ht => (h t ht).1, fun t ht => (h t ht).2, fun b => by cases b <;> rfl⟩
    · exact j.elim0
  · rw [image_id]
    exact disjoint_left.2 fun y ⟨j, hj⟩ hs => crossPt_notMem_sphere j (hj ▸ hs)
  · rw [image_id]
    show ({0} : Set ℂ) \ ball 0 1 = ∅ \ ball 0 1
    rw [empty_sdiff, sdiff_eq_empty, singleton_subset_iff]; exact zero_mem_ball
  · rintro x ⟨hx, hb⟩
    rw [mem_singleton_iff.1 hx, image_id] at hb
    exact absurd (ball_subset_closedBall zero_mem_ball) hb

/-- In the unit disc the web is one connected crossing with four rim points.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_isBlob : IsBlob id crossDiagram 1 1 4 := by
  simp only [IsBlob, image_id]
  have h0 : crossEdge 0 1 = 0 ∧ crossEdge 1 1 = 0 ∧ crossEdge 2 0 = 0 ∧ crossEdge 3 0 = 0 :=
    ⟨crossEdge_end (0, true), crossEdge_end (1, true), crossEdge_end (2, false),
      crossEdge_end (3, false)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : crossDiagram.V ∩ closedBall 0 1 = {0} := by
      ext y; constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        rw [(crossPt_mem_ball_iff j).1 hj]; rfl
      · rintro rfl; exact ⟨⟨1, rfl⟩, ball_subset_closedBall zero_mem_ball⟩
    rw [this, ncard_singleton]
  · show (({0} : Set ℂ) ∩ closedBall 0 1).ncard = 1
    rw [inter_eq_left.2 (singleton_subset_iff.2 (ball_subset_closedBall zero_mem_ball)),
      ncard_singleton]
  · have hrim : crossDiagram.support ∩ sphere 0 1 =
        {crossEdge 0 (3 / 4), crossEdge 1 (3 / 4), crossEdge 2 (1 / 4), crossEdge 3 (1 / 4)} := by
      ext y; constructor
      · rintro ⟨hy, hs⟩
        obtain ⟨k, t, ht, rfl⟩ := mem_crossSupport.1 hy
        fin_cases k
        · rw [(crossEdge_left_mem (Or.inl rfl) ht).2.1.1 hs]; exact Or.inl rfl
        · rw [(crossEdge_left_mem (Or.inr rfl) ht).2.1.1 hs]; exact Or.inr (Or.inl rfl)
        · rw [(crossEdge_right_mem (Or.inl rfl) ht).2.1.1 hs]; exact Or.inr (Or.inr (Or.inl rfl))
        · rw [(crossEdge_right_mem (Or.inr rfl) ht).2.1.1 hs]; exact Or.inr (Or.inr (Or.inr rfl))
        · exact absurd (sphere_subset_closedBall hs) (crossEdge_four_not_mem t)
      · have q : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
        have q' : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
        rintro (rfl | rfl | rfl | rfl)
        · exact ⟨mem_crossSupport.2 ⟨_, _, q, rfl⟩, (crossEdge_left_mem (Or.inl rfl) q).2.1.2 rfl⟩
        · exact ⟨mem_crossSupport.2 ⟨_, _, q, rfl⟩, (crossEdge_left_mem (Or.inr rfl) q).2.1.2 rfl⟩
        · exact ⟨mem_crossSupport.2 ⟨_, _, q', rfl⟩,
            (crossEdge_right_mem (Or.inl rfl) q').2.1.2 rfl⟩
        · exact ⟨mem_crossSupport.2 ⟨_, _, q', rfl⟩,
            (crossEdge_right_mem (Or.inr rfl) q').2.1.2 rfl⟩
    have ne : ∀ k k' : Fin 5, k ≠ k' → ∀ t t', t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 →
        crossEdge k t ≠ crossEdge k' t' := fun k k' hk t t' ht ht' h =>
      hk (crossEdge_inj k k' ht ht' h).1
    have a : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have b : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rw [hrim, encard_insert_of_notMem, encard_insert_of_notMem, encard_pair]
    · norm_num
    · exact ne 2 3 (by decide) _ _ b b
    · rintro (h | h)
      · exact ne 1 2 (by decide) _ _ a b h
      · exact ne 1 3 (by decide) _ _ a b h
    · rintro (h | h | h)
      · exact ne 0 1 (by decide) _ _ a a h
      · exact ne 0 2 (by decide) _ _ a b h
      · exact ne 0 3 (by decide) _ _ a b h
  · have hK : crossDiagram.support ∩ closedBall 0 1 =
        (crossEdge 0 '' Icc (3 / 4) 1 ∪ crossEdge 1 '' Icc (3 / 4) 1) ∪
          (crossEdge 2 '' Icc 0 (1 / 4) ∪ crossEdge 3 '' Icc 0 (1 / 4)) := by
      ext y; constructor
      · rintro ⟨hy, hb⟩
        obtain ⟨k, t, ht, rfl⟩ := mem_crossSupport.1 hy
        fin_cases k
        · exact Or.inl (Or.inl ⟨t, ⟨(crossEdge_left_mem (Or.inl rfl) ht).2.2.1 hb, ht.2⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨t, ⟨(crossEdge_left_mem (Or.inr rfl) ht).2.2.1 hb, ht.2⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨t, ⟨ht.1, (crossEdge_right_mem (Or.inl rfl) ht).2.2.1 hb⟩, rfl⟩)
        · exact Or.inr (Or.inr ⟨t, ⟨ht.1, (crossEdge_right_mem (Or.inr rfl) ht).2.2.1 hb⟩, rfl⟩)
        · exact absurd hb (crossEdge_four_not_mem t)
      · rintro (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)) | (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩))
        · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          exact ⟨mem_crossSupport.2 ⟨_, _, ht', rfl⟩,
            (crossEdge_left_mem (Or.inl rfl) ht').2.2.2 ht.1⟩
        · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
          exact ⟨mem_crossSupport.2 ⟨_, _, ht', rfl⟩,
            (crossEdge_left_mem (Or.inr rfl) ht').2.2.2 ht.1⟩
        · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
          exact ⟨mem_crossSupport.2 ⟨_, _, ht', rfl⟩,
            (crossEdge_right_mem (Or.inl rfl) ht').2.2.2 ht.2⟩
        · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
          exact ⟨mem_crossSupport.2 ⟨_, _, ht', rfl⟩,
            (crossEdge_right_mem (Or.inr rfl) ht').2.2.2 ht.2⟩
    rw [hK]
    have ic : ∀ (k : Fin 5) (a b : ℝ), a ≤ b → IsConnected (crossEdge k '' Icc a b) :=
      fun k a b hab => (isConnected_Icc hab).image _
        (gEdge_contDiff _ _ (crossF_contDiff k)).continuous.continuousOn
    have o : (1 : ℝ) ∈ Icc (3 / 4 : ℝ) 1 := by norm_num
    have z : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 4) := by norm_num
    have m0 : (0 : ℂ) ∈ crossEdge 0 '' Icc (3 / 4) 1 := ⟨1, o, h0.1⟩
    have m1 : (0 : ℂ) ∈ crossEdge 1 '' Icc (3 / 4) 1 := ⟨1, o, h0.2.1⟩
    have m2 : (0 : ℂ) ∈ crossEdge 2 '' Icc 0 (1 / 4) := ⟨0, z, h0.2.2.1⟩
    have m3 : (0 : ℂ) ∈ crossEdge 3 '' Icc 0 (1 / 4) := ⟨0, z, h0.2.2.2⟩
    exact ((ic 0 (3 / 4) 1 (by norm_num)).union ⟨0, m0, m1⟩
      (ic 1 (3 / 4) 1 (by norm_num))).union ⟨0, Or.inl m0, Or.inl m2⟩
      ((ic 2 0 (1 / 4) (by norm_num)).union ⟨0, m2, m3⟩ (ic 3 0 (1 / 4) (by norm_num)))

/-- The crossing is positive: outgoing over `(1, -1)`, outgoing under `(1, 1)`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem cross_crossingSign : CrossingSign id crossDiagram 1 := by
  have e3 : crossEdge 3 0 = 0 := crossEdge_end (3, false)
  have e2 : crossEdge 2 0 = 0 := crossEdge_end (2, false)
  refine ⟨((3 : Fin 5), false), ((2 : Fin 5), false), ⟨?_, ?_⟩, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · show crossEdge 3 0 ∈ ({0} : Set ℂ); rw [e3]; rfl
  · show crossEdge 3 0 ∈ id '' closedBall 0 1
    rw [e3, image_id]; exact ball_subset_closedBall zero_mem_ball
  · show crossEdge 2 0 = crossEdge 3 0; rw [e2, e3]
  · refine ⟨_, _, _, rfl, by rw [mfderiv_id]; rfl, by rw [mfderiv_id]; rfl, ?_⟩
    show SignType.sign ((outwardTangent 𝓘(ℝ, ℂ) (crossEdge 3) false).re *
        (outwardTangent 𝓘(ℝ, ℂ) (crossEdge 2) false).im -
      (outwardTangent 𝓘(ℝ, ℂ) (crossEdge 3) false).im *
        (outwardTangent 𝓘(ℝ, ℂ) (crossEdge 2) false).re) = 1
    rw [crossTangent (p := (3, false)) rfl, crossTangent (p := (2, false)) rfl]
    simp [crossDir]
    norm_num

/-- Each point of a smoothing arc in the disc is strand-joined to the rim.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smooth_reach (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hK : smoothEdge k t ∈ closedBall (0 : ℂ) 1) : ∃ y ∈ sphere (0 : ℂ) 1,
      smoothDiagram.Reaches (closedBall 0 1) (Quot.mk _ (.inl k, t)) y := by
  by_cases hk : k = 0 ∨ k = 1
  · obtain ⟨t1, t2⟩ := (smoothEdge_mem hk ht).2.2.1 hK
    have q : (3 / 8 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    refine ⟨smoothEdge k (3 / 8), (smoothEdge_mem hk q).2.1.2 (Or.inl rfl), .inl k, 3 / 8, rfl,
      (fun r => Quot.mk _ (.inl k, r)) '' Icc (3 / 8) t,
      isPreconnected_Icc.image _ (continuous_quot_mk.comp
        (continuous_const.prodMk continuous_id)).continuousOn,
      ⟨t, ⟨t1, le_rfl⟩, rfl⟩, ⟨3 / 8, ⟨le_rfl, t1⟩, rfl⟩, ?_⟩
    rintro _ ⟨r, ⟨r1, r2⟩, rfl⟩
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    exact ⟨.inl k, r, hr, (smoothEdge_mem hk hr).2.2.2 ⟨r1, by linarith⟩, rfl⟩
  · have : k = 2 := by omega
    subst this
    exact absurd hK (smoothEdge_two_not_mem t)

/-- In the unit disc the smoothing is two vertex-free arcs.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem smooth_isArcs : IsArcs id smoothDiagram := by
  simp only [IsArcs, image_id]
  refine ⟨eq_empty_of_forall_notMem fun y ⟨⟨j, hj⟩, hb⟩ => smoothPt_notMem j (hj ▸ hb), ?_⟩
  rintro (k | j) t ht hK
  · exact smooth_reach k ht hK
  · exact j.elim0

/-- Instance: the `1`-flattening of the crossing of `crossDiagram` in the unit disc, of sign `1`
(right-handed; ⸤negative⸥ in Figure 8), is `smoothDiagram`, for the standard orientation of `ℂ`.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossDiagram_isFlattening :
    IsFlattening stdOrientation id crossDiagram smoothDiagram 1 true :=
  ⟨isOrientedEmbeddedDisc_id, crossDiagram_isA2Web, smoothDiagram_isA2Web, cross_agreeOffDisc,
    cross_isBlob, Or.inl rfl, cross_crossingSign, by rw [if_pos (by decide)]; exact smooth_isArcs⟩

/-- Non-instance: `smoothDiagram` is not the `0`-flattening of that crossing: the `0`-flattening
of a crossing of sign `1` is the `H`-web, with two vertices in the disc, and `smoothDiagram` has
none there.
See more: Khovanov, sl(3) link homology, §2, unnumbered, prose; Figure 9.
Catalogue: qt-def-flattening-resolution-of-a-crossing. -/
theorem crossDiagram_not_isFlattening_zero :
    ¬ IsFlattening stdOrientation id crossDiagram smoothDiagram 1 false := by
  intro h
  have h2 := IsFlattening.pos_zero stdOrientation id crossDiagram smoothDiagram h
  rw [smooth_isArcs.1, ncard_empty] at h2
  exact absurd h2 (by decide)

end Kuperberg.Sanity

namespace FullFlagVariety3.Sanity

open Module

/-- The standard basis vector `e i` of `ℂ³`.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
noncomputable abbrev e (i : Fin 3) : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single i 1

/-- The coordinate flag `⟨e₀⟩ ⊂ e₂^⊥` is a point of `Fl₃`.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
theorem coordinateFlag_mem :
    ∃ F : FullFlagVariety3, F.1 = (ℂ ∙ e 0, (ℂ ∙ e 2)ᗮ) := by
  have : Fact (finrank ℂ (EuclideanSpace ℂ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have hne : ∀ i : Fin 3, e i ≠ 0 := fun i h => by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v i) h
    simp at this
  refine ⟨⟨(ℂ ∙ e 0, (ℂ ∙ e 2)ᗮ), ?_, finrank_span_singleton (hne 0), ?_⟩, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_single_left]
  · exact Submodule.finrank_orthogonal_span_singleton (hne 2)

/-- Non-instance: `(0, ℂ³)` is not a flag (dimensions `0`, `3`).
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
theorem not_bot_top : ¬ ∃ F : FullFlagVariety3, F.1 = (⊥, ⊤) := by
  rintro ⟨⟨V, -, h1, -⟩, rfl⟩
  simp at h1

/-- Test, lines: for a flag `V₁ ⊂ V₂`, `V₂^⊥` and `V₁^⊥ ∩ V₂` are lines (so with `V₁`, three
pairwise orthogonal lines).
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
theorem orthogonalLines (F : FullFlagVariety3) :
    finrank ℂ F.1.2ᗮ = 1 ∧
      finrank ℂ (F.1.1ᗮ ⊓ F.1.2 : Submodule ℂ (EuclideanSpace ℂ (Fin 3))) = 1 := by
  obtain ⟨⟨V₁, V₂⟩, hle, h1, h2⟩ := F
  dsimp only at hle h1 h2 ⊢
  have a := Submodule.finrank_add_finrank_orthogonal V₂
  have b := Submodule.finrank_add_inf_finrank_orthogonal hle
  simp only [finrank_euclideanSpace, Fintype.card_fin] at a
  constructor <;> omega

/-- Test, embedding: `(V₁, V₂) ↦ (V₁, V₁^⊥ ∩ V₂, V₂^⊥)` into triples of lines is injective.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
theorem orthogonalLines_injective :
    Function.Injective fun F : FullFlagVariety3 => (F.1.1, F.1.1ᗮ ⊓ F.1.2, F.1.2ᗮ) := by
  rintro ⟨⟨V₁, V₂⟩, hV⟩ ⟨⟨W₁, W₂⟩, hW⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, -, h3⟩ := h
  have : V₂ = W₂ := by
    rw [← Submodule.orthogonal_orthogonal (K := V₂), h3, Submodule.orthogonal_orthogonal]
  subst this
  rfl

/-- Kills the indiscrete topology: `Fl₃` is Hausdorff, its topology being induced by the injective
map `(V₁, V₂) ↦ (P_{V₁}, P_{V₂})` into pairs of orthogonal projections.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-full-flag-variety. -/
theorem t2Space : T2Space FullFlagVariety3 := by
  have hinj : Function.Injective (fun V : FullFlagVariety3 =>
      (V.val.1.starProjection, V.val.2.starProjection)) := by
    intro V W h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    apply Subtype.ext; apply Prod.ext
    · have := congrArg (fun P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
        LinearMap.range (P : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) h1
      simpa using this
    · have := congrArg (fun P : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) =>
        LinearMap.range (P : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) h2
      simpa using this
  exact (Topology.IsEmbedding.mk ⟨rfl⟩ hinj).t2Space

end FullFlagVariety3.Sanity

namespace Kuperberg.Sanity

/-- Degenerate case: `F(Θ)` vanishes below degree `-3`.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-homology-of-the-theta-web. -/
theorem thetaWebHomology_isZero {i : ℤ} (hi : i < -3) : Limits.IsZero (thetaWebHomology i) := by
  rw [thetaWebHomology, if_neg (by omega)]
  exact ModuleCat.isZero_of_subsingleton _

/-- The grading shift `{-3}`: the bottom degree `-3` of `F(Θ)` is `H⁰(Fl₃; ℤ)`.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-homology-of-the-theta-web. -/
theorem thetaWebHomology_neg_three : thetaWebHomology (-3) =
    ModuleCat.of ℤ ((TopCat.of FullFlagVariety3).singularCohomology ℤ 0) := by
  rw [thetaWebHomology, if_pos (by norm_num)]
  rfl

/-- `F(Θ)` is nonzero in degree `-3`: the constant cochain `1` on the singular `0`-simplices of
`Fl₃` (a point exists) is a cocycle, and there are no coboundaries in degree `0`.
See more: Khovanov, sl(3) link homology, §1, unnumbered, prose.
Catalogue: qt-def-homology-of-the-theta-web. -/
theorem thetaWebHomology_neg_three_not_isZero : ¬ Limits.IsZero (thetaWebHomology (-3)) := by
  obtain ⟨F, -⟩ := FullFlagVariety3.Sanity.coordinateFlag_mem
  intro h
  rw [thetaWebHomology_neg_three, ModuleCat.isZero_iff_subsingleton] at h
  let σ : (TopCat.toSSet.obj (TopCat.of FullFlagVariety3)) _⦋0⦌ :=
    ((TopCat.of FullFlagVariety3).toSSetObjEquiv _).symm (ContinuousMap.const _ F)
  let c : (TopCat.of FullFlagVariety3).SimplexCochain ℤ 0 := fun _ => 1
  have hc : c ∈ (TopCat.of FullFlagVariety3).singularCocycles ℤ 0 := by
    rw [AddMonoidHom.mem_ker]
    funext τ
    simp [c, TopCat.singularCoboundary, Fin.sum_univ_two]
  have h0 := h.elim (QuotientAddGroup.mk ⟨c, hc⟩) 0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  change c ∈ (⊥ : AddSubgroup _) at h0
  rw [AddSubgroup.mem_bot] at h0
  have := congrFun h0 σ
  simp [c] at this

end Kuperberg.Sanity
