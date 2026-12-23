/-
The Jacobian of a shear in an open simplex.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Triangulation.PositiveOrdering
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Shear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# The Jacobian of a shear

In the affine coordinates of an open simplex of dimension at least two a shear along the edge from
the vertex `i` to the vertex `j` adds to a point a multiple of a fixed vector.  Its Jacobian
determinant is the derivative of the reparametrisation along the edge, hence positive.

## Main definitions

* `TuraevViro.Surfaces.simplexShear F i j`: the shear in affine coordinates.
* `TuraevViro.Surfaces.HasPositiveJacobian`: maps of the open simplex with positive Jacobian.

## Main results

* `TuraevViro.Surfaces.exists_hasFDerivAt_simplexShear`: the Jacobian of a shear is positive.
* `TuraevViro.Surfaces.HasPositiveJacobian.preserves`: such maps preserve the orientation.
-/

open Function Set
open scoped Manifold

noncomputable section

namespace TuraevViro.Surfaces

variable {d : ℕ}

/-- The barycentric coordinates of a point of `ℝᵈ`. -/
def bary (u : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons (1 - ∑ l, u l) fun l => u l

/-- The shear along the edge from `i` to `j`, in affine coordinates. -/
def simplexShear (F : ℝ → ℝ → ℝ) (i j : Fin (d + 1)) (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  u + shearCoeff F i j (bary u) •
    WithLp.toLp 2 fun l : Fin d => (Pi.single j 1 - Pi.single i 1 : Fin (d + 1) → ℝ) l.succ

theorem sum_bary (u : EuclideanSpace ℝ (Fin d)) : ∑ k, bary u k = 1 := by
  simp [bary, Fin.sum_univ_succ]

theorem bary_pos {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ TriangulationB.openSimplex d)
    (k : Fin (d + 1)) : 0 < bary u k := by
  refine Fin.cases ?_ (fun l => ?_) k
  · simpa [bary] using hu.2
  · simpa [bary] using hu.1 l

/-- The barycentric coordinates of a sheared point. -/
theorem bary_add_smul (i j : Fin (d + 1)) (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    bary (u + c •
      WithLp.toLp 2 fun l : Fin d => (Pi.single j 1 - Pi.single i 1 : Fin (d + 1) → ℝ) l.succ) =
    bary u + c • (Pi.single j 1 - Pi.single i 1 : Fin (d + 1) → ℝ) := by
  have h0 : ∑ k, (Pi.single j 1 - Pi.single i 1 : Fin (d + 1) → ℝ) k = 0 := by simp
  rw [Fin.sum_univ_succ] at h0
  funext k
  refine Fin.cases ?_ (fun l => ?_) k
  · simp only [bary, Fin.cons_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (-c) * h0
  · simp [bary]

/-- **The Jacobian of a shear is positive.** -/
theorem exists_hasFDerivAt_simplexShear {F : ℝ → ℝ → ℝ}
    (hF : ∀ r s, 0 < r → ∃ D : ℝ, 0 < D ∧ ContDiffAt ℝ 1 (uncurry F) (r, s) ∧
      HasDerivAt (F r) D s)
    (hd : 2 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ TriangulationB.openSimplex d) :
    ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt (simplexShear F i j) L u ∧ 0 < L.det := by
  set w : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun l : Fin d => (Pi.single j 1 - Pi.single i 1 : Fin (d + 1) → ℝ) l.succ with hw
  set T := bary u i + bary u j with hT
  have hT0 : 0 < T := add_pos (bary_pos hu i) (bary_pos hu j)
  have hT1 : 0 < 1 - T := by
    obtain ⟨k, hk⟩ : ∃ k, k ∉ ({i, j} : Finset (Fin (d + 1))) := by
      by_contra! h
      have := Finset.card_le_card (fun k _ => h k : Finset.univ ⊆ ({i, j} : Finset (Fin (d + 1))))
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hij] at this
      omega
    have : ∑ m ∈ insert k ({i, j} : Finset (Fin (d + 1))), bary u m ≤ ∑ m, bary u m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => (bary_pos hu m).le
    rw [Finset.sum_insert hk, Finset.sum_pair hij, sum_bary] at this
    linarith [bary_pos hu k]
  obtain ⟨D, hD, hFc, hFd⟩ := hF (1 - T) (bary u j / T) hT1
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => shearCoeff F i j (bary x)
  have hψ : DifferentiableAt ℝ ψ u := by
    have hb : ∀ k, Differentiable ℝ fun x : EuclideanSpace ℝ (Fin d) => bary x k := fun k => by
      refine Fin.cases ?_ (fun l => ?_) k <;> simp only [bary, Fin.cons_zero, Fin.cons_succ] <;>
        fun_prop
    have hq : DifferentiableAt ℝ (fun x => (1 - (bary x i + bary x j),
        bary x j / (bary x i + bary x j))) u :=
      ((differentiableAt_const _).sub ((hb i u).add (hb j u))).prodMk
        ((hb j u).mul (((hb i u).add (hb j u)).inv hT0.ne'))
    exact (((hb i u).add (hb j u)).mul ((hFc.differentiableAt one_ne_zero).comp u hq)).sub (hb j u)
  -- along the side only the proportion of the two coordinates changes
  have hl : ∀ t : ℝ, bary (u + t • w) = bary u + t • (Pi.single j 1 - Pi.single i 1) :=
    bary_add_smul i j u
  have hψd : HasDerivAt (fun t : ℝ => ψ (u + t • w)) (D - 1) 0 := by
    have he : (fun t : ℝ => ψ (u + t • w)) =
        fun t => T * F (1 - T) ((bary u j + t) / T) - (bary u j + t) := funext fun t => by
      simp [ψ, shearCoeff, hl, hij, hij.symm, hT]
      ring_nf
    rw [he]
    have h1 : HasDerivAt (fun t : ℝ => bary u j + t) 1 0 := (hasDerivAt_id 0).const_add _
    have h2 : HasDerivAt (fun t : ℝ => F (1 - T) ((bary u j + t) / T)) (D * (1 / T)) 0 :=
      HasDerivAt.comp (h₂ := F (1 - T)) 0 (by simpa using hFd) (h1.div_const T)
    refine ((h2.const_mul T).sub h1).congr_deriv ?_
    field_simp
  set φ := fderiv ℝ ψ u
  have hφ : φ w = D - 1 := by
    have hc : HasDerivAt (fun t : ℝ => u + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
    exact (HasFDerivAt.comp_hasDerivAt (l := ψ) 0 (by simpa using hψ.hasFDerivAt) hc).unique hψd
  refine ⟨ContinuousLinearMap.id ℝ _ + φ.smulRight w,
    (hasFDerivAt_id u).add (hψ.hasFDerivAt.smul_const w), ?_⟩
  have hdet : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + φ.smulRight w).det = 1 + φ w :=
    LinearMap.transvection.det (φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) w
  rw [hdet, hφ]
  linarith

/-- The map of the open simplex has a derivative with positive determinant everywhere. -/
def HasPositiveJacobian (θ : TriangulationB.openSimplex d → TriangulationB.openSimplex d) : Prop :=
  ∃ Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d), (∀ t, (θ t).1 = Φ t.1) ∧
    ∀ t : TriangulationB.openSimplex d, ∃ L : EuclideanSpace ℝ (Fin d) →L[ℝ] _,
      HasFDerivAt Φ L t.1 ∧ 0 < L.det

namespace HasPositiveJacobian

/-- The inverse of such a homeomorphism is one. -/
theorem symm {θ : TriangulationB.openSimplex d ≃ₜ TriangulationB.openSimplex d}
    (h : HasPositiveJacobian θ) : HasPositiveJacobian θ.symm := by
  classical
  obtain ⟨Φ, hΦ, hL⟩ := h
  let Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u =>
    if h : u ∈ TriangulationB.openSimplex d then θ.symm ⟨u, h⟩ else u
  have hΨ : ∀ t : TriangulationB.openSimplex d, (θ.symm t).1 = Ψ t.1 := fun t => by
    simp only [Ψ, dif_pos (show t.1 ∈ TriangulationB.openSimplex d from t.2), Subtype.coe_eta]
  refine ⟨Ψ, hΨ, fun t => ?_⟩
  obtain ⟨L, hL, hdet⟩ := hL (θ.symm t)
  let A := L.toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hc : ContinuousAt Ψ t.1 := by
    refine ((TriangulationB.openSimplex d).isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
      (g := Ψ) (x := t)).1 ?_
    exact (continuous_subtype_val.comp θ.symm.continuous).continuousAt.congr
      (.of_forall fun t => hΨ t)
  have hA : HasFDerivAt Φ (A : EuclideanSpace ℝ (Fin d) →L[ℝ] _) (Ψ t.1) := by
    rw [← hΨ]
    exact hL
  refine ⟨_, HasFDerivAt.of_local_left_inverse hc hA ?_, ?_⟩
  · filter_upwards [(TriangulationB.openSimplex d).isOpen.mem_nhds t.2] with u hu
    rw [show u = (⟨u, hu⟩ : TriangulationB.openSimplex d).1 from rfl, ← hΨ, ← hΦ,
      θ.apply_symm_apply]
  · rw [ContinuousLinearEquiv.det_coe_symm]
    exact inv_pos.2 hdet

/-- Such a continuous map is differentiable and preserves the orientation. -/
theorem preserves {θ : TriangulationB.openSimplex d → TriangulationB.openSimplex d}
    (h : HasPositiveJacobian θ) (t : TriangulationB.openSimplex d) :
    MDifferentiableAt (𝓡 d) (𝓡 d) θ t ∧
      ((Manifold.Orientation.euclidean d).restrictOpens (TriangulationB.openSimplex d)).PreservesAt
        ((Manifold.Orientation.euclidean d).restrictOpens (TriangulationB.openSimplex d)) θ t := by
  classical
  obtain ⟨Φ, hΦ, hL⟩ := h
  obtain ⟨L, hL, hdet⟩ := hL t
  let eu := Manifold.Orientation.euclidean d
  have hval : ∀ s : TriangulationB.openSimplex d, MDifferentiableAt (𝓡 d) (𝓡 d)
      Subtype.val s := fun s =>
    (contMDiff_subtype_val (n := 1) s).mdifferentiableAt one_ne_zero
  have hΦD : ∀ s : TriangulationB.openSimplex d, Φ s ∈ TriangulationB.openSimplex d := fun s => by
    rw [← hΦ]
    exact (θ s).2
  have hθ : θ = fun s => ⟨Φ s, hΦD s⟩ := funext fun s => Subtype.ext (hΦ s)
  subst hθ
  have hθd : MDifferentiableAt (𝓡 d) (𝓡 d)
      (fun s : TriangulationB.openSimplex d => (⟨Φ s, hΦD s⟩ : TriangulationB.openSimplex d)) t :=
    let ρ : EuclideanSpace ℝ (Fin d) → TriangulationB.openSimplex d := fun u =>
      if h : u ∈ TriangulationB.openSimplex d then ⟨u, h⟩ else t
    have hρd : MDifferentiableAt (𝓡 d) (𝓡 d) ρ (Φ t.1) := by
      have hc : ContMDiffAt (𝓡 d) (𝓡 d) 1 (fun x : TriangulationB.openSimplex d => ρ x)
          ⟨Φ t, hΦD t⟩ := contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun x => dif_pos x.2)
      exact (contMDiffAt_subtype_iff.1 hc).mdifferentiableAt one_ne_zero
    (hρd.comp t.1 hL.differentiableAt.mdifferentiableAt |>.comp t (hval t)).congr_of_eventuallyEq
      (.of_forall fun s => (dif_pos (hΦD s)).symm)
  refine ⟨hθd, Manifold.Orientation.PreservesAt.of_comp_left
    (eu.restrictOpens_preserves (TriangulationB.openSimplex d) ⟨Φ t, hΦD t⟩) ?_ (hval _) hθd⟩
  refine (show eu.PreservesAt eu Φ t from ?_).comp
    (eu.restrictOpens_preserves (TriangulationB.openSimplex d) t)
    hL.differentiableAt.mdifferentiableAt (hval t)
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, hL.fderiv,
    show (fun l => L (EuclideanSpace.single l (1 : ℝ))) =
      fun l => (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) (EuclideanSpace.single l (1 : ℝ)) from rfl,
    Manifold.Orientation.basisFun_det_apply_single]
  exact hdet

end HasPositiveJacobian

end TuraevViro.Surfaces
