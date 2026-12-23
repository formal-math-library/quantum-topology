import Canon.Other.Proofs.Lemmas.Topology.CutLoop
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The loops of a sphere in its own dimension

Every loop of dimension `n` of the `n`-sphere is a power of the identity: it is homotopic to the
cut-off loop of a smooth map with finitely many regular zeros, which splits along hyperplanes into
loops with one zero, and each of these is the identity or its inverse.
-/

noncomputable section

open Set Metric unitInterval Topology.Homotopy
open scoped Topology

namespace Canon

namespace CubeLoop

open LinkHomology

variable {n : ℕ}

/-- The homotopy class of a loop of the sphere of its dimension. -/
abbrev loopClass (f : Ω^ (Fin (n + 1)) (SphereWedge (n + 1) Unit) SphereWedge.base) :
    HomotopyGroup.Pi (n + 1) (SphereWedge (n + 1) Unit) SphereWedge.base :=
  Quotient.mk _ f

/-- The powers of the identity. -/
abbrev identityPowers (n : ℕ) :
    Subgroup (HomotopyGroup.Pi (n + 1) (SphereWedge (n + 1) Unit) SphereWedge.base) :=
  Subgroup.zpowers (loopClass (identityLoop (n + 1)))

/-- A frontier point of the cube has a coordinate `0` or `1`. -/
theorem frontier_cube {N : ℕ} {y : Fin N → ℝ} (hy : y ∈ frontier (Icc (0 : Fin N → ℝ) 1)) :
    ∃ i, y i = 0 ∨ y i = 1 := by
  rw [isClosed_Icc.frontier_eq, ← Set.pi_univ_Icc, interior_pi_set finite_univ] at hy
  obtain ⟨h, hn⟩ := hy
  simp only [mem_univ_pi, Pi.zero_apply, Pi.one_apply, interior_Icc, mem_Ioo, not_forall,
    not_and_or, not_lt] at h hn
  obtain ⟨i, hi⟩ := hn
  exact ⟨i, hi.imp (fun e => le_antisymm e (h i).1) fun e => le_antisymm (h i).2 e⟩

/-- Cut data on all of the cube. -/
def cubeData {N : ℕ} (Φ : C(Fin N → ℝ, Fin N → ℝ))
    (h : ∀ y ∈ frontier (Icc (0 : Fin N → ℝ) 1), 1 / 2 ≤ ‖Φ y‖) : CutData N where
  support := Icc 0 1
  isClosed_support := isClosed_Icc
  subset_cube := subset_rfl
  map := Φ
  le_norm := h

/-- Off the zeros of a continuous map on a compact set a large multiple keeps out of the ball. -/
theorem exists_scale {X : Type*} [TopologicalSpace X] {N : ℕ} {K : Set X} (hK : IsCompact K)
    {f : X → Fin N → ℝ} (hf : ContinuousOn f K) (h : ∀ y ∈ K, f y ≠ 0) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ y ∈ K, 1 / 2 ≤ ‖s • f y‖ := by
  obtain ⟨c, hc, hle⟩ := hK.exists_forall_le' hf.norm (a := 0) fun y hy => norm_pos_iff.2 (h y hy)
  refine ⟨1 / (2 * c), by positivity, fun s hs y hy => ?_⟩
  have h0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  rw [norm_smul, Real.norm_of_nonneg h0.le]
  calc 1 / 2 = 1 / (2 * c) * c := by field_simp
    _ ≤ s * ‖f y‖ := mul_le_mul hs (hle y hy) hc.le h0.le

/-- The linear map of a matrix about a point, times a number. -/
def affineMap {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (a : Fin N → ℝ) (s : ℝ) :
    C(Fin N → ℝ, Fin N → ℝ) :=
  ⟨fun y => s • M.mulVec (y - a),
    ((continuous_const (y := M)).matrix_mulVec (continuous_id.sub continuous_const)).const_smul s⟩

/-- A diagonal of signs keeps norms. -/
theorem norm_mulVec_diagonal_sign {N : ℕ} {d : Fin N → ℝ} (hd : ∀ i, |d i| = 1)
    (v : Fin N → ℝ) : ‖(Matrix.diagonal d).mulVec v‖ = ‖v‖ := by
  have h : ∀ i, ‖(Matrix.diagonal d).mulVec v i‖ = ‖v i‖ := fun i => by
    rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hd, one_mul]
  simp only [Pi.norm_def]
  exact congrArg _ (Finset.sup_congr rfl fun i _ => Subtype.ext (h i))

/-- A diagonal of signs about a point of the open cube gives the identity or its inverse. -/
theorem diagonalEntry_data_mem (i : Fin (n + 1)) {e : ℝ} (he : e = 1 ∨ e = -1)
    {a : Fin (n + 1) → ℝ} (ha : ∀ j, 0 < a j ∧ a j < 1) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → ∀ h, loopClass (cubeData (affineMap (diagonalEntry i e) a s) h).loop ∈
      identityPowers n := by
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ j, d ≤ a j ∧ d ≤ 1 - a j :=
    ⟨Finset.univ.inf' Finset.univ_nonempty fun j => min (a j) (1 - a j),
      (Finset.lt_inf'_iff _).2 fun j _ => lt_min (ha j).1 (by linarith [(ha j).2]),
      fun j => ⟨(Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_left _ _),
        (Finset.inf'_le _ (Finset.mem_univ j)).trans (min_le_right _ _)⟩⟩
  refine ⟨max 2 (1 / (2 * d)), fun s hs h => ?_⟩
  have hnorm : ∀ v, ‖(diagonalEntry i e).mulVec v‖ = ‖v‖ := norm_mulVec_diagonal_sign fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rcases he with rfl | rfl <;> simp
    · simp [hj]
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hsd : 1 / 2 ≤ s * d := calc
    1 / 2 = 1 / (2 * d) * d := by field_simp
    _ ≤ s * d := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hs) hd0.le
  have hbound : ∀ u : I, ∀ y ∈ frontier (Icc (0 : Fin (n + 1) → ℝ) 1), 1 / 2 ≤
      ‖((1 - (u : ℝ)) * s + u) • (diagonalEntry i e).mulVec
        (y - fun j => (1 - (u : ℝ)) * a j + u * (1 / 2))‖ := fun u y hy => by
    obtain ⟨j, hj⟩ := frontier_cube hy
    have h0 : 0 ≤ 1 - (u : ℝ) := by linarith [u.2.2]
    have hsu : 0 ≤ (1 - (u : ℝ)) * s + u := add_nonneg (mul_nonneg h0 (by linarith)) u.2.1
    rw [norm_smul, hnorm, Real.norm_of_nonneg hsu]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) hsu)
    have hdist : (1 - (u : ℝ)) * d + u / 2 ≤ ‖y j - ((1 - (u : ℝ)) * a j + u * (1 / 2))‖ := by
      rcases hj with e' | e' <;> rw [e', Real.norm_eq_abs]
      · exact le_trans (by nlinarith [(hd j).1]) (neg_le_abs _)
      · exact le_trans (by nlinarith [(hd j).2]) (le_abs_self _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdist hsu)
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (show (0 : ℝ) ≤ s * d - 1 / 2 by linarith),
      mul_nonneg (mul_nonneg h0 u.2.1) (show (0 : ℝ) ≤ s / 2 + d - 1 by linarith)]
  have h1 : ∀ y ∈ frontier (Icc (0 : Fin (n + 1) → ℝ) 1),
      1 / 2 ≤ ‖affineMap (diagonalEntry i e) (fun _ => 1 / 2) 1 y‖ := fun y hy => by
    have := hbound 1 y hy
    simpa [affineMap] using this
  have hhom : GenLoop.Homotopic (cubeData (affineMap (diagonalEntry i e) a s) h).loop
      (cubeData (affineMap (diagonalEntry i e) (fun _ => 1 / 2) 1) h1).loop :=
    CutData.homotopic_of_family _ _ rfl
      (fun p => ((1 - (p.1 : ℝ)) * s + p.1) • (diagonalEntry i e).mulVec
        (p.2 - fun j => (1 - (p.1 : ℝ)) * a j + p.1 * (1 / 2)))
      (by fun_prop) (fun y _ => by simp [cubeData, affineMap])
      (fun y _ => by simp [cubeData, affineMap]) hbound
  rw [show loopClass (cubeData (affineMap (diagonalEntry i e) a s) h).loop = loopClass
    (cubeData (affineMap (diagonalEntry i e) (fun _ => 1 / 2) 1) h1).loop from Quotient.sound hhom]
  have happ : ∀ y, (cubeData (affineMap (diagonalEntry i e) (fun _ => 1 / 2) 1) h1).loop y =
      SphereWedge.mk () (toUnitCube (n + 1) fun j =>
        Function.update (1 : Fin (n + 1) → ℝ) i e j * ((y j : ℝ) - 1 / 2) + 1 / 2) := fun y => by
    rw [CutData.loop_apply]
    refine (if_pos (show cubeCoe (n + 1) y ∈ Icc (0 : Fin (n + 1) → ℝ) 1 from
      ⟨fun j => (y j).2.1, fun j => (y j).2.2⟩)).trans ?_
    refine congrArg (SphereWedge.mk ()) (congrArg (toUnitCube (n + 1)) (funext fun j => ?_))
    simp [cubeData, affineMap, cubeCoe, diagonalEntry, Matrix.mulVec_diagonal]
  rcases he with rfl | rfl
  · convert Subgroup.mem_zpowers (loopClass (identityLoop (n + 1))) using 2
    refine GenLoop.ext _ _ fun y => ?_
    rw [happ]
    refine congrArg (SphereWedge.mk ()) (funext fun j => ?_)
    show projIcc (0 : ℝ) 1 zero_le_one _ = y j
    dsimp only
    rw [show Function.update (1 : Fin (n + 1) → ℝ) i 1 j * ((y j : ℝ) - 1 / 2) + 1 / 2 = y j by
      rcases eq_or_ne j i with rfl | hj <;> simp [*], projIcc_val]
  · convert Subgroup.inv_mem _ (Subgroup.mem_zpowers (loopClass (identityLoop (n + 1)))) using 1
    refine Eq.trans ?_ (HomotopyGroup.inv_spec (i := i)).symm
    refine congrArg loopClass (GenLoop.ext _ _ fun y => ?_)
    rw [happ]
    refine congrArg (SphereWedge.mk ()) (funext fun j => ?_)
    show projIcc (0 : ℝ) 1 zero_le_one _ = _
    rcases eq_or_ne j i with rfl | hj
    · dsimp only
      rw [show Function.update (1 : Fin (n + 1) → ℝ) j (-1) j * ((y j : ℝ) - 1 / 2) + 1 / 2 =
        (σ (y j) : ℝ) by simp; ring, projIcc_val]
      simp
    · dsimp only
      rw [show Function.update (1 : Fin (n + 1) → ℝ) i (-1) j * ((y j : ℝ) - 1 / 2) + 1 / 2 = y j by
        simp [hj], projIcc_val]
      simp [hj]

/-- The loop of an invertible linear map about a point of the open cube is the identity or its
inverse. -/
theorem linear_data_mem {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.det ≠ 0)
    {a : Fin (n + 1) → ℝ} (ha : ∀ j, 0 < a j ∧ a j < 1) :
    ∃ s₀ : ℝ, ∀ s, s₀ ≤ s → ∀ h, loopClass (cubeData (affineMap M a s) h).loop ∈
      identityPowers n := by
  obtain ⟨e, he, hj⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      JoinedIn (invertibleMatrices (Fin (n + 1))) M (diagonalEntry 0 e) := by
    have h1 : diagonalEntry (0 : Fin (n + 1)) (1 : ℝ) = 1 := by simp [diagonalEntry]
    rcases hM.lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, ?_⟩
      have := joinedIn_det_ne_zero_mul
        (joinedIn_det_ne_zero_one (M := M * diagonalEntry 0 (-1))
          (by rw [Matrix.det_mul, det_diagonalEntry]; linarith))
        (JoinedIn.refl (F := invertibleMatrices (Fin (n + 1))) (x := diagonalEntry 0 (-1))
          (by simp [det_diagonalEntry]))
      rwa [mul_assoc, diagonalEntry_mul, neg_mul_neg, one_mul, h1, mul_one, one_mul] at this
    · exact ⟨1, .inl rfl, h1 ▸ joinedIn_det_ne_zero_one h⟩
  obtain ⟨γ, hγ⟩ := hj
  have hne : ∀ p ∈ (univ : Set I) ×ˢ frontier (Icc (0 : Fin (n + 1) → ℝ) 1),
      (γ p.1).mulVec (p.2 - a) ≠ 0 := fun p hp e0 => by
    obtain ⟨j, hj⟩ := frontier_cube hp.2
    have h0 : p.2 - a = 0 := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hγ p.1)))
      (e0.trans (Matrix.mulVec_zero _).symm)
    rw [sub_eq_zero] at h0
    rcases hj with e1 | e1 <;> rw [h0] at e1 <;> linarith [(ha j).1, (ha j).2]
  obtain ⟨s₁, hs₁, hb⟩ := exists_scale (isCompact_univ.prod
    ((isCompact_Icc (a := (0 : Fin (n + 1) → ℝ)) (b := 1)).of_isClosed_subset isClosed_frontier
      (isClosed_Icc.frontier_subset))) (f := fun p => (γ p.1).mulVec (p.2 - a))
      (((γ.continuous.comp continuous_fst).matrix_mulVec
        (continuous_snd.sub continuous_const)).continuousOn) hne
  obtain ⟨s₂, hs⟩ := diagonalEntry_data_mem 0 he ha
  refine ⟨max s₁ s₂, fun s hs' h => ?_⟩
  have h1 : ∀ y ∈ frontier (Icc (0 : Fin (n + 1) → ℝ) 1),
      1 / 2 ≤ ‖affineMap (diagonalEntry 0 e) a s y‖ := fun y hy => by
    have := hb s ((le_max_left _ _).trans hs') (1, y) ⟨trivial, hy⟩
    rwa [γ.target] at this
  rw [show loopClass (cubeData (affineMap M a s) h).loop =
    loopClass (cubeData (affineMap (diagonalEntry 0 e) a s) h1).loop from Quotient.sound
      (CutData.homotopic_of_family _ _ rfl (fun p => s • (γ p.1).mulVec (p.2 - a))
        (((γ.continuous.comp continuous_fst).matrix_mulVec
          (continuous_snd.sub continuous_const)).const_smul s)
        (fun y _ => by simp [cubeData, affineMap]) (fun y _ => by simp [cubeData, affineMap])
        fun t y hy => hb s ((le_max_left _ _).trans hs') (t, y) ⟨trivial, hy⟩)]
  exact hs s ((le_max_right _ _).trans hs') h1

/-- A multiple of a map as cut data. -/
def scaleData {N : ℕ} {K : Set (Fin N → ℝ)} (hK : IsClosed K) (hK' : K ⊆ Icc 0 1)
    (Q : C(Fin N → ℝ, Fin N → ℝ)) (s : ℝ) (h : ∀ y ∈ frontier K, 1 / 2 ≤ ‖s • Q y‖) :
    CutData N :=
  ⟨K, hK, hK', s • Q, h⟩

/-- Larger multiples give homotopic loops. -/
theorem homotopic_scale {N : ℕ} {K : Set (Fin N → ℝ)} (hK : IsClosed K) (hK' : K ⊆ Icc 0 1)
    (Q : C(Fin N → ℝ, Fin N → ℝ)) {s t : ℝ} (h0 : 0 < s) (hst : s ≤ t)
    (h : ∀ y ∈ frontier K, 1 / 2 ≤ ‖s • Q y‖)
    (h' : ∀ y ∈ frontier K, 1 / 2 ≤ ‖t • Q y‖) :
    GenLoop.Homotopic (scaleData hK hK' Q s h).loop (scaleData hK hK' Q t h').loop :=
  CutData.homotopic_of_family _ _ rfl (fun p => ((1 - (p.1 : ℝ)) * s + p.1 * t) • Q p.2)
    (by fun_prop) (fun y _ => by simp [scaleData]) (fun y _ => by simp [scaleData])
    fun u y hy => by
      refine (h y hy).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h0.le]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := mul_nonneg u.2.1 (sub_nonneg.2 hst)
      exact le_trans (by linarith) (le_abs_self _)

/-- One regular zero gives the identity or its inverse. -/
theorem single_zero_mem {K : Set (Fin (n + 1) → ℝ)} (hK : IsClosed K) (hK' : K ⊆ Icc 0 1)
    (Q : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) {a : Fin (n + 1) → ℝ} (ha : a ∈ interior K)
    (hz : ∀ y ∈ K, Q y = 0 → y = a) (hQa : Q a = 0)
    {A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} (hA : HasFDerivAt Q A a) (hdet : A.det ≠ 0)
    {s : ℝ} (hs : 0 < s) (h : ∀ y ∈ frontier K, 1 / 2 ≤ ‖s • Q y‖) :
    loopClass (scaleData hK hK' Q s h).loop ∈ identityPowers n := by
  classical
  let M := LinearMap.toMatrix' (A : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
  have hM : M.det ≠ 0 := by rwa [LinearMap.det_toMatrix']
  have hMv : ∀ v, M.mulVec v = A v := fun v => LinearMap.toMatrix'_mulVec _ v
  have hinj : ∀ v, A v = 0 → v = 0 := fun v hv => Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM))
    ((hMv v).trans (hv.trans (Matrix.mulVec_zero M).symm))
  obtain ⟨C, hC, hanti⟩ := (A : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 hinj : LinearMap.ker (A : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ) = ⊥)
  have hlow : ∀ v, ‖v‖ ≤ C * ‖A v‖ := fun v => by simpa using hanti.le_mul_dist v 0
  have hC' : (0 : ℝ) < C := hC
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ y ∈ closedBall a r, y ∈ interior K ∧
      ‖Q y - A (y - a)‖ ≤ 1 / (2 * C) * ‖y - a‖ := by
    have h1 := (hasFDerivAt_iff_isLittleO.1 hA).def (show (0 : ℝ) < 1 / (2 * C) by positivity)
    simp only [hQa, sub_zero] at h1
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (Filter.inter_mem (isOpen_interior.mem_nhds ha) h1)
    exact ⟨r, hr, fun y hy => hsub hy⟩
  have hB : closedBall a r ⊆ K := fun y hy => interior_subset (hball y hy).1
  have hI : ∀ j, 0 < a j ∧ a j < 1 := fun j => by
    have := interior_mono hK' ha
    rw [← Set.pi_univ_Icc, interior_pi_set finite_univ, mem_univ_pi] at this
    simpa using this j
  have hseg : ∀ (u : I) y, y ∈ closedBall a r →
      1 / (2 * C) * ‖y - a‖ ≤ ‖(1 - (u : ℝ)) • Q y + (u : ℝ) • A (y - a)‖ := fun u y hy => by
    have he : (1 - (u : ℝ)) • Q y + (u : ℝ) • A (y - a) =
        A (y - a) + (1 - (u : ℝ)) • (Q y - A (y - a)) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
    rw [he]
    have h1 : ‖y - a‖ / C ≤ ‖A (y - a)‖ := (div_le_iff₀' hC').2 (hlow _)
    have h2 : ‖(1 - (u : ℝ)) • (Q y - A (y - a))‖ ≤ 1 / (2 * C) * ‖y - a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 u.2.2)]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith [u.2.1])) (hball y hy).2
    have h3 := norm_sub_norm_le (A (y - a)) (-((1 - (u : ℝ)) • (Q y - A (y - a))))
    rw [norm_neg, sub_neg_eq_add] at h3
    have h4 : ‖y - a‖ / C = 2 * (1 / (2 * C) * ‖y - a‖) := by field_simp
    linarith
  obtain ⟨s₁, hs₁, hfar⟩ := exists_scale
    ((isCompact_Icc.of_isClosed_subset hK hK').diff (isOpen_ball (x := a) (ε := r)))
    Q.continuous.continuousOn fun y hy h0 =>
      hy.2 ((hz y hy.1 h0).symm ▸ mem_ball_self hr)
  obtain ⟨s₂, hlin⟩ := linear_data_mem hM hI
  let t := max (max s s₁) (max s₂ (C / r))
  have ht0 : 0 < t := hs.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hts : s ≤ t := (le_max_left _ _).trans (le_max_left _ _)
  have ht1 : s₁ ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hout : ∀ u : I, ∀ y ∈ closedBall a r, r ≤ ‖y - a‖ →
      1 / 2 ≤ ‖t • ((1 - (u : ℝ)) • Q y + (u : ℝ) • A (y - a))‖ := fun u y hy hyr => by
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    calc 1 / 2 = C / r * (1 / (2 * C) * r) := by field_simp
      _ ≤ t * ‖(1 - (u : ℝ)) • Q y + (u : ℝ) • A (y - a)‖ := mul_le_mul
          ((le_max_right _ _).trans (le_max_right _ _))
          ((mul_le_mul_of_nonneg_left hyr (by positivity)).trans (hseg u y hy)) (by positivity)
          ht0.le
  have hfr : ∀ y ∈ frontier (closedBall a r), r ≤ ‖y - a‖ := fun y hy => by
    rw [frontier_closedBall a hr.ne', mem_sphere, dist_eq_norm] at hy
    exact hy.ge
  have hfrB : ∀ y ∈ frontier (closedBall a r), y ∈ closedBall a r :=
    fun y hy => isClosed_closedBall.frontier_subset hy
  have hKt : ∀ y ∈ frontier K, 1 / 2 ≤ ‖t • Q y‖ := fun y hy => (h y hy).trans (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_right hts (norm_nonneg _))
  let dB : CutData (n + 1) := scaleData isClosed_closedBall (hB.trans hK') Q t fun y hy => by
    simpa using hout 0 y (hfrB y hy) (hfr y hy)
  let dA : CutData (n + 1) := ⟨closedBall a r, isClosed_closedBall, hB.trans hK',
    affineMap M a t, fun y hy => by simpa [affineMap, hMv] using hout 1 y (hfrB y hy) (hfr y hy)⟩
  have hAout : ∀ y, r ≤ ‖y - a‖ → 1 / 2 ≤ ‖affineMap M a t y‖ := fun y hy => by
    show 1 / 2 ≤ ‖t • M.mulVec (y - a)‖
    rw [norm_smul, Real.norm_of_nonneg ht0.le, hMv]
    calc 1 / 2 ≤ C / r * (r / C) := by
          rw [show (C : ℝ) / r * (r / C) = 1 by field_simp]; norm_num
      _ ≤ t * ‖A (y - a)‖ := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
          ((div_le_iff₀' hC').2 (hy.trans (hlow _))) (by positivity) ht0.le
  have hcube : ∀ y ∈ frontier (Icc (0 : Fin (n + 1) → ℝ) 1), 1 / 2 ≤ ‖affineMap M a t y‖ :=
    fun y hy => hAout y (by
      by_contra hlt
      have := interior_mono hK' 
        (hball y (mem_closedBall.2 (dist_eq_norm y a ▸ (not_le.1 hlt).le))).1
      exact hy.2 this)
  rw [show loopClass (scaleData hK hK' Q s h).loop =
    loopClass (cubeData (affineMap M a t) hcube).loop from Quotient.sound (by
      refine (homotopic_scale hK hK' Q hs hts h hKt).trans ?_
      have e1 : (scaleData hK hK' Q t hKt).loop = dB.loop := GenLoop.ext _ _ fun y => by
        by_cases hy : cubeCoe (n + 1) y ∈ closedBall a r
        · rw [CutData.loop_apply, CutData.loop_apply, if_pos (show cubeCoe (n + 1) y ∈
            (scaleData hK hK' Q t hKt).support from hB hy),
            if_pos (show cubeCoe (n + 1) y ∈ dB.support from hy)]
          rfl
        · rw [(scaleData hK hK' Q t hKt).loop_eq_base fun hy' => hfar t ht1 _
            ⟨hy', fun hb => hy (ball_subset_closedBall hb)⟩,
            dB.loop_eq_base fun hy' => absurd hy' hy]
      have e2 : dA.loop = (cubeData (affineMap M a t) hcube).loop := GenLoop.ext _ _ fun y => by
        have hI' : cubeCoe (n + 1) y ∈ Icc (0 : Fin (n + 1) → ℝ) 1 :=
          ⟨fun j => (y j).2.1, fun j => (y j).2.2⟩
        by_cases hy : cubeCoe (n + 1) y ∈ closedBall a r
        · rw [CutData.loop_apply, CutData.loop_apply, if_pos (show cubeCoe (n + 1) y ∈ dA.support
            from hy), if_pos (show cubeCoe (n + 1) y ∈
              (cubeData (affineMap M a t) hcube).support from hI')]
          rfl
        · rw [dA.loop_eq_base fun hy' => absurd hy' hy,
            (cubeData (affineMap M a t) hcube).loop_eq_base fun _ => hAout _ (by
              rw [mem_closedBall, dist_eq_norm, not_le] at hy
              exact hy.le)]
      rw [e1, ← e2]
      exact CutData.homotopic_of_family dB dA rfl
        (fun p => t • ((1 - (p.1 : ℝ)) • Q p.2 + (p.1 : ℝ) • A (p.2 - a)))
        (by fun_prop) (fun y _ => by simp [dB, scaleData])
        (fun y _ => by simp [dA, affineMap, hMv])
        fun u y hy => hout u y (hfrB y hy) (hfr y hy))]
  exact hlin t ((le_max_left _ _).trans (le_max_right _ _)) hcube

/-- Finitely many regular zeros give a power of the identity. -/
theorem finite_zeros_mem (Q : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)) :
    ∀ (c : ℕ) {K : Set (Fin (n + 1) → ℝ)} (hK : IsClosed K) (hK' : K ⊆ Icc 0 1)
      {Z : Finset (Fin (n + 1) → ℝ)}, Z.card ≤ c → (∀ y, y ∈ Z ↔ y ∈ K ∧ Q y = 0) →
      (∀ y ∈ Z, y ∈ interior K ∧ ∃ A : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ),
        HasFDerivAt Q A y ∧ A.det ≠ 0) →
      ∀ {s : ℝ}, 0 < s → ∀ h, loopClass (scaleData hK hK' Q s h).loop ∈ identityPowers n := by
  intro c
  induction c with
  | zero =>
    intro K hK hK' Z hc hZ _ s hs h
    obtain ⟨t₀, ht₀, ht⟩ := exists_scale (isCompact_Icc.of_isClosed_subset hK hK')
      Q.continuous.continuousOn fun y hy h0 =>
        Finset.notMem_empty y (Finset.card_eq_zero.1 (Nat.le_zero.1 hc) ▸ (hZ y).2 ⟨hy, h0⟩)
    rw [show loopClass (scaleData hK hK' Q s h).loop =
      loopClass (scaleData hK hK' Q (max s t₀) fun y hy =>
        ht _ (le_max_right _ _) y (hK.frontier_subset hy)).loop from
      Quotient.sound (homotopic_scale hK hK' Q hs (le_max_left _ _) h _),
      CutData.loop_eq_const _ fun y hy => ht _ (le_max_right _ _) y hy]
    exact one_mem _
  | succ c ih =>
    intro K hK hK' Z hc hZ hreg s hs h
    rcases le_or_gt Z.card c with h' | h'
    · exact ih hK hK' h' hZ hreg hs h
    rcases le_or_gt Z.card 1 with h1 | h1
    · obtain ⟨a, rfl⟩ : ∃ a, Z = {a} := Finset.card_eq_one.1 (by omega)
      obtain ⟨ha, A, hA, hd⟩ := hreg a (Finset.mem_singleton_self a)
      exact single_zero_mem hK hK' Q ha
        (fun y hy h0 => Finset.mem_singleton.1 ((hZ y).2 ⟨hy, h0⟩))
        ((hZ a).1 (Finset.mem_singleton_self a)).2 hA hd hs h
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hpq
    wlog hlt : p i < q i generalizing p q
    · exact this q hq p hp hpq.symm (Ne.symm hi) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hi))
    obtain ⟨b, hb, hbZ⟩ :=
      ((Ioo_infinite hlt).sdiff (Z.image fun z => z i).finite_toSet).nonempty
    have hcube : ∀ z ∈ Z, ∀ j, z j ∈ Icc (0 : ℝ) 1 := fun z hz j =>
      ⟨(hK' ((hZ z).1 hz).1).1 j, (hK' ((hZ z).1 hz).1).2 j⟩
    have hb0 : 0 ≤ b := ((hcube p hp i).1.trans_lt hb.1).le
    have hb1 : b ≤ 1 := (hb.2.trans_le (hcube q hq i).2).le
    have hzb : ∀ y ∈ K ∩ {y | y i = b}, Q y ≠ 0 := fun y hy h0 =>
      hbZ (Finset.mem_image.2 ⟨y, (hZ y).2 ⟨hy.1, h0⟩, hy.2⟩)
    obtain ⟨t₀, -, ht⟩ := exists_scale ((isCompact_Icc.of_isClosed_subset hK hK').inter_right
      (isClosed_eq (continuous_apply i) continuous_const)) Q.continuous.continuousOn hzb
    let t := max s t₀
    have hKt : ∀ y ∈ frontier K, 1 / 2 ≤ ‖t • Q y‖ := fun y hy => (h y hy).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg (hs.le.trans (le_max_left _ _))]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    let H₀ : Set (Fin (n + 1) → ℝ) := {y | y i ≤ b}
    let H₁ : Set (Fin (n + 1) → ℝ) := {y | b ≤ y i}
    have hH₀ : IsClosed H₀ := isClosed_le (continuous_apply i) continuous_const
    have hH₁ : IsClosed H₁ := isClosed_le continuous_const (continuous_apply i)
    have hf₀ : frontier H₀ ⊆ {y | y i = b} :=
      frontier_le_subset_eq (continuous_apply i) continuous_const
    have hf₁ : frontier H₁ ⊆ {y | y i = b} :=
      (frontier_le_subset_eq continuous_const (continuous_apply i)).trans fun y hy => hy.symm
    let d := scaleData hK hK' Q t hKt
    have hside : ∀ (H : Set (Fin (n + 1) → ℝ)) (hH : IsClosed H) (hf : frontier H ⊆ {y | y i = b})
        (w : Fin (n + 1) → ℝ), w ∈ Z → w ∉ H →
        loopClass (d.restrict H hH fun y hy => ht t (le_max_right _ _) y ⟨hy.1, hf hy.2⟩).loop ∈
          identityPowers n := fun H hH hf w hw hwH => by
      classical
      refine ih (K := K ∩ H) (hK.inter hH) (inter_subset_left.trans hK')
        (Z := Z.filter (· ∈ H)) ?_ (fun y => ?_) (fun y hy => ?_)
        (hs.trans_le (le_max_left _ _)) (d.restrict H hH fun y hy =>
          ht t (le_max_right _ _) y ⟨hy.1, hf hy.2⟩).le_norm
      · exact Nat.lt_succ_iff.1 (lt_of_lt_of_le
          (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨w, hw, hwH⟩)) hc)
      · rw [Finset.mem_filter, hZ, mem_inter_iff]; tauto
      · rw [Finset.mem_filter] at hy
        refine ⟨?_, (hreg y hy.1).2⟩
        rw [interior_inter]
        exact ⟨(hreg y hy.1).1, by_contra fun hn => hbZ (Finset.mem_image.2
          ⟨y, hy.1, hf ⟨subset_closure hy.2, hn⟩⟩)⟩
    rw [show loopClass (scaleData hK hK' Q s h).loop = loopClass d.loop from
      Quotient.sound (homotopic_scale hK hK' Q hs (le_max_left _ _) h hKt)]
    have htr := homotopic_transAt_of_hyperplane (F := d.loop) i hb0 hb1
      (fun y hy => d.loop_eq_base fun hy' => ht t (le_max_right _ _) _ ⟨hy', hy⟩)
      (fun y => d.restrict_loop_apply hH₀
        (fun y hy => ht t (le_max_right _ _) y ⟨hy.1, hf₀ hy.2⟩) y)
      (fun y => d.restrict_loop_apply hH₁
        (fun y hy => ht t (le_max_right _ _) y ⟨hy.1, hf₁ hy.2⟩) y)
    rw [show loopClass d.loop = _ from (Quotient.sound htr).trans HomotopyGroup.mul_spec.symm]
    exact mul_mem (hside H₁ hH₁ hf₁ p hp (not_le.2 hb.1))
      (hside H₀ hH₀ hf₀ q hq (not_le.2 hb.2))

/-- The distance of a point of the collapsed cube from the centre, the base point being at
distance `1/2`. -/
def centreDistance (N : ℕ) : C(SphereWedge N Unit, ℝ) :=
  ⟨Quot.lift (Sum.elim (fun z => min ‖fun i => (z.2 i : ℝ) - 1 / 2‖ (1 / 2)) fun _ => 1 / 2) (by
      rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
      refine min_eq_right ((?_ : (1 : ℝ) / 2 ≤ |(p i : ℝ) - 1 / 2|).trans
        (norm_le_pi_norm (fun j => (p j : ℝ) - 1 / 2) i))
      rcases hi with (e : p i = 0) | (e : p i = 1) <;> norm_num [e]),
    continuous_quot_lift _ (Continuous.sumElim (continuous_sigma fun _ => by fun_prop)
      continuous_const)⟩

/-- The coordinates of the cube are within `1/2` of the centre. -/
theorem abs_cube_sub_le (y : I) : |(y : ℝ) - 1 / 2| ≤ 1 / 2 :=
  abs_le.2 ⟨by linarith [y.2.1], by linarith [y.2.2]⟩

/-- The distance from the centre of a point of the cube. -/
theorem centreDistance_mk {N : ℕ} (p : Fin N → I) :
    centreDistance N (SphereWedge.mk () p) = ‖fun i => (p i : ℝ) - 1 / 2‖ :=
  min_eq_left ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_cube_sub_le (p i))

/-- The cutoff of the coordinates near the rim of the collapsed cube. -/
def rimCutoff (r : ℝ) : ℝ := max 0 (min 1 (2 - 4 * r))

/-- The coordinates of the collapsed cube about the centre, cut off near the rim. -/
def centreCoordinates (N : ℕ) : C(SphereWedge N Unit, Fin N → ℝ) :=
  ⟨Quot.lift (Sum.elim (fun z => rimCutoff ‖fun i => (z.2 i : ℝ) - 1 / 2‖ •
      fun i => (z.2 i : ℝ) - 1 / 2) fun _ => 0) (by
      rintro a b ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
      have h : (1 : ℝ) / 2 ≤ ‖fun j => (p j : ℝ) - 1 / 2‖ := by
        refine le_trans ?_ (norm_le_pi_norm _ i)
        rcases hi with (e : p i = 0) | (e : p i = 1) <;> norm_num [e]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [rimCutoff, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_smul]),
    continuous_quot_lift _ (Continuous.sumElim (continuous_sigma fun _ => by
      unfold rimCutoff; fun_prop) continuous_const)⟩

/-- Near the centre the cut-off coordinates are the coordinates. -/
theorem centreCoordinates_mk {N : ℕ} {p : Fin N → I}
    (h : ‖fun i => (p i : ℝ) - 1 / 2‖ ≤ 1 / 4) :
    centreCoordinates N (SphereWedge.mk () p) = fun i => (p i : ℝ) - 1 / 2 := by
  show rimCutoff ‖fun i => (p i : ℝ) - 1 / 2‖ • (fun i => (p i : ℝ) - 1 / 2) = _
  rw [rimCutoff, min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]

/-- A point of the collapsed cube is the base point or comes from the cube. -/
theorem eq_base_or_mk {N : ℕ} (w : SphereWedge N Unit) :
    w = SphereWedge.base ∨ ∃ p, w = SphereWedge.mk () p := by
  induction w using Quot.ind with
  | mk x => rcases x with ⟨u, p⟩ | u; exacts [.inr ⟨p, rfl⟩, .inl rfl]

/-- Near the centre the coordinates measure the distance. -/
theorem norm_centreCoordinates {N : ℕ} {w : SphereWedge N Unit}
    (h : centreDistance N w ≤ 1 / 4) : ‖centreCoordinates N w‖ = centreDistance N w := by
  rcases eq_base_or_mk w with rfl | ⟨p, rfl⟩
  · exact absurd h (by show ¬((1 : ℝ) / 2 ≤ 1 / 4); norm_num)
  · rw [centreDistance_mk] at h
    rw [centreCoordinates_mk h, centreDistance_mk]

/-- The collapsed cube stretched about its centre, from the identity to the factor eight. -/
def centreStretch (N : ℕ) : C(I × SphereWedge N Unit, SphereWedge N Unit) where
  toFun a := Quot.lift (Sum.elim (fun z => collapseOutside N
      ((1 + 7 * (a.1 : ℝ)) • fun i => (z.2 i : ℝ) - 1 / 2)) fun _ => SphereWedge.base) (by
    rintro x y ⟨⟨x, p⟩, rfl, rfl, i, hi⟩
    refine collapseOutside_eq_base (le_trans ?_ (norm_le_pi_norm _ i))
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith [a.1.2.1])]
    rcases hi with (e : p i = 0) | (e : p i = 1) <;> norm_num [e] <;> linarith [a.1.2.1]) a.2
  continuous_toFun := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    refine (Continuous.comp (g := Sum.elim
      (fun a : I × (Σ _ : Unit, Fin N → I) => collapseOutside N
        ((1 + 7 * (a.1 : ℝ)) • fun i => (a.2.2 i : ℝ) - 1 / 2))
      fun _ : I × Unit => SphereWedge.base) (f := Homeomorph.prodSumDistrib)
      (Continuous.sumElim ((map_continuous _).comp ?_) continuous_const)
      (Homeomorph.prodSumDistrib).continuous).congr fun a => ?_
    · refine (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp
        continuous_fst))).smul ((?_ : Continuous fun z : Σ _ : Unit, Fin N → I =>
          fun i => (z.2 i : ℝ) - 1 / 2).comp continuous_snd)
      exact continuous_sigma fun _ => by fun_prop
    · rcases a with ⟨u, z | z⟩ <;> rfl

theorem centreStretch_base {N : ℕ} (t : I) :
    centreStretch N (t, SphereWedge.base) = SphereWedge.base :=
  rfl

theorem centreStretch_zero {N : ℕ} (w : SphereWedge N Unit) : centreStretch N (0, w) = w := by
  rcases eq_base_or_mk w with rfl | ⟨p, rfl⟩
  · rfl
  · show collapseOutside N _ = _
    simp [collapseOutside, toUnitCube, projIcc_val]

/-- Stretched by eight, the collapsed cube keeps a neighbourhood of the centre. -/
theorem centreStretch_one {N : ℕ} (w : SphereWedge N Unit) :
    centreStretch N (1, w) = if centreDistance N w ≤ 3 / 16
      then collapseOutside N ((8 : ℝ) • centreCoordinates N w) else SphereWedge.base := by
  rcases eq_base_or_mk w with rfl | ⟨p, rfl⟩
  · rw [show centreDistance N SphereWedge.base = (1 : ℝ) / 2 from rfl, if_neg (by norm_num),
      centreStretch_base]
  · show collapseOutside N _ = _
    rw [centreDistance_mk]
    split_ifs with h
    · rw [centreCoordinates_mk (h.trans (by norm_num))]
      norm_num
    · refine collapseOutside_eq_base ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      norm_num
      linarith [not_le.1 h]

/-- Stretching the collapsed cube about its centre gives a loop homotopic to the original one. -/
theorem homotopic_stretched (f : Ω^ (Fin (n + 1)) (SphereWedge (n + 1) Unit) SphereWedge.base)
    (d : CutData (n + 1))
    (hs : d.support = {y | centreDistance (n + 1) (extend f y) ≤ 3 / 16} ∩ Icc 0 1)
    (hd : ∀ y ∈ d.support, d.map y = (8 : ℝ) • centreCoordinates (n + 1) (extend f y)) :
    GenLoop.Homotopic f d.loop := by
  refine ⟨⟨⟨⟨fun p => centreStretch (n + 1) (p.1, f p.2), (map_continuous _).comp
    (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))⟩,
    fun y => centreStretch_zero (f y), fun y => ?_⟩, fun t y hy => ?_⟩⟩
  · show centreStretch (n + 1) (1, f y) = d.loop y
    have hext : extend f (cubeCoe (n + 1) y) = f y := congrArg f (toUnitCube_cubeCoe y)
    have hmem : cubeCoe (n + 1) y ∈ d.support ↔ centreDistance (n + 1) (f y) ≤ 3 / 16 := by
      rw [hs, mem_inter_iff, mem_ofPred_eq, hext]
      exact and_iff_left ⟨fun j => (y j).2.1, fun j => (y j).2.2⟩
    rw [CutData.loop_apply, centreStretch_one]
    by_cases h : centreDistance (n + 1) (f y) ≤ 3 / 16
    · rw [if_pos h, if_pos (hmem.2 h), hd _ (hmem.2 h), hext]
    · rw [if_neg h, if_neg (fun hy => h (hmem.1 hy))]
  · show centreStretch (n + 1) (t, f y) = f y
    rw [show f y = SphereWedge.base from f.2 y hy, centreStretch_base]

/-- A continuous map is near one for which zero is a regular value. -/
theorem exists_approx_regular {N : ℕ} {G : (Fin N → ℝ) → Fin N → ℝ} (hG : Continuous G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : C(Fin N → ℝ, Fin N → ℝ), (∀ y, ‖Q y - G y‖ ≤ ε) ∧ ∀ y, Q y = 0 →
      ∃ A : (Fin N → ℝ) →L[ℝ] Fin N → ℝ, HasFDerivAt Q A y ∧ A.det ≠ 0 := by
  obtain ⟨P, hP, hPG, -⟩ := hG.exists_contDiff_approx (n := 1) (ε := fun _ => ε / 2)
    continuous_const fun _ => half_pos hε
  let C := {y | (fderiv ℝ P y).det = 0}
  have h0 : MeasureTheory.volume (P '' C) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun y _ => ((hP.differentiable one_ne_zero) y).hasFDerivAt.hasFDerivWithinAt)
      fun y hy => hy
  obtain ⟨c, hc, hc'⟩ : ((ball (0 : Fin N → ℝ) (ε / 2)) \ P '' C).Nonempty :=
    MeasureTheory.nonempty_of_measure_ne_zero (μ := MeasureTheory.volume) (by
      rw [MeasureTheory.measure_sdiff_null h0]
      exact (measure_ball_pos _ _ (half_pos hε)).ne')
  refine ⟨⟨fun y => P y - c, hP.continuous.sub continuous_const⟩, fun y => ?_, fun y hy =>
    ⟨_, ((hP.differentiable one_ne_zero) y).hasFDerivAt.sub_const c,
      fun hdet => hc' ⟨y, hdet, sub_eq_zero.1 hy⟩⟩⟩
  show ‖P y - c - G y‖ ≤ ε
  rw [show P y - c - G y = P y - G y - c by abel]
  have h1 := hPG y
  rw [dist_eq_norm] at h1
  linarith [norm_sub_le (P y - G y) c, mem_ball_zero_iff.1 hc]

/-- A map with zero as a regular value has finitely many zeros in a compact set. -/
theorem finite_regular_zeros {N : ℕ} (Q : C(Fin N → ℝ, Fin N → ℝ)) {K : Set (Fin N → ℝ)}
    (hK : IsCompact K)
    (hreg : ∀ y, Q y = 0 → ∃ A : (Fin N → ℝ) →L[ℝ] Fin N → ℝ, HasFDerivAt Q A y ∧ A.det ≠ 0) :
    {y | y ∈ K ∧ Q y = 0}.Finite := by
  have hcl : IsCompact {y | y ∈ K ∧ Q y = 0} :=
    hK.inter_right (isClosed_eq Q.continuous continuous_const)
  refine hcl.finite (isDiscrete_iff_nhdsNE.2 fun a ha => Filter.empty_mem_iff_bot.1 ?_)
  rw [mem_ofPred_eq] at ha
  obtain ⟨A, hA, hdet⟩ := hreg a ha.2
  have hinj : ∀ v, A v = 0 → v = 0 := fun v hv => by
    by_contra hne
    refine hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 ?_)
    exact fun hb => hne ((Submodule.mem_bot ℝ).1 (hb ▸ LinearMap.mem_ker.2 hv))
  obtain ⟨C, -, hC⟩ := (A : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ).exists_antilipschitzWith
    (LinearMap.ker_eq_bot'.2 hinj :
      LinearMap.ker (A : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ) = ⊥)
  have h1 := (hasFDerivAt_iff_isLittleO.1 hA).def
    (show (0 : ℝ) < 1 / (2 * (C + 1)) by positivity)
  rw [Filter.mem_inf_principal']
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with y hy hya
  refine Or.inl fun hyz => hya ?_
  rw [ha.2, sub_zero, hyz.2, zero_sub, norm_neg] at hy
  have h2 : ‖y - a‖ ≤ C * ‖A (y - a)‖ := by simpa using hC.le_mul_dist (y - a) 0
  have h3 : (C : ℝ) * (1 / (2 * (C + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h4 : ‖y - a‖ ≤ 1 / 2 * ‖y - a‖ := calc
    ‖y - a‖ ≤ C * (1 / (2 * (C + 1)) * ‖y - a‖) :=
      h2.trans (mul_le_mul_of_nonneg_left hy C.coe_nonneg)
    _ ≤ 1 / 2 * ‖y - a‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- Every loop of dimension `n + 1` of the sphere of that dimension is a power of the identity. -/
theorem mem_identityPowers (f : Ω^ (Fin (n + 1)) (SphereWedge (n + 1) Unit) SphereWedge.base) :
    loopClass f ∈ identityPowers n := by
  classical
  let G : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun y => centreCoordinates (n + 1) (extend f y)
  have hG : Continuous G := (map_continuous _).comp (map_continuous (extend f))
  let R : (Fin (n + 1) → ℝ) → ℝ := fun y => centreDistance (n + 1) (extend f y)
  have hR : Continuous R := (map_continuous _).comp (map_continuous (extend f))
  obtain ⟨Q, hQG, hreg⟩ := exists_approx_regular hG (show (0 : ℝ) < 1 / 32 by norm_num)
  let K := {y | R y ≤ 3 / 16} ∩ Icc (0 : Fin (n + 1) → ℝ) 1
  have hK : IsClosed K := (isClosed_le hR continuous_const).inter isClosed_Icc
  have hRb : ∀ y ∈ frontier (Icc (0 : Fin (n + 1) → ℝ) 1), R y = 1 / 2 := fun y hy => by
    obtain ⟨i, hi⟩ := frontier_cube hy
    have : extend f y = SphereWedge.base := f.2 _ ⟨i, hi.imp
      (fun e => Subtype.ext (by simp [toUnitCube, e]))
      fun e => Subtype.ext (by simp [toUnitCube, e])⟩
    show centreDistance (n + 1) (extend f y) = 1 / 2
    rw [this]
    rfl
  have hfr : ∀ y ∈ frontier K, R y = 3 / 16 := fun y hy => by
    rcases frontier_inter_subset _ _ hy with h | h
    · exact frontier_le_subset_eq hR continuous_const h.1
    · have h' : R y ≤ 3 / 16 := (isClosed_le hR continuous_const).closure_eq.subset h.1
      rw [hRb y h.2] at h'
      norm_num at h'
  have hbound : ∀ u : I, ∀ y ∈ frontier K,
      1 / 2 ≤ ‖(8 : ℝ) • ((1 - (u : ℝ)) • G y + (u : ℝ) • Q y)‖ := fun u y hy => by
    have hn : ‖G y‖ = 3 / 16 :=
      (norm_centreCoordinates (show R y ≤ 1 / 4 by rw [hfr y hy]; norm_num)).trans (hfr y hy)
    have he : (1 - (u : ℝ)) • G y + (u : ℝ) • Q y = G y + (u : ℝ) • (Q y - G y) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have h2 : ‖(u : ℝ) • (Q y - G y)‖ ≤ 1 / 32 := by
      rw [norm_smul, Real.norm_of_nonneg u.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.2.2).trans (hQG y)
    have h3 := norm_sub_norm_le (G y) (-((u : ℝ) • (Q y - G y)))
    rw [norm_neg, sub_neg_eq_add] at h3
    rw [norm_smul, he, Real.norm_of_nonneg (by norm_num)]
    linarith
  let dG : CutData (n + 1) := ⟨K, hK, inter_subset_right, (8 : ℝ) • ⟨G, hG⟩,
    fun y hy => by simpa using hbound 0 y hy⟩
  have h8 : ∀ y ∈ frontier K, 1 / 2 ≤ ‖(8 : ℝ) • Q y‖ := fun y hy => by
    simpa using hbound 1 y hy
  have hd : loopClass f = loopClass (scaleData hK inter_subset_right Q 8 h8).loop :=
    Quotient.sound ((homotopic_stretched f dG rfl fun y _ => rfl).trans
      (CutData.homotopic_of_family dG (scaleData hK inter_subset_right Q 8 h8) rfl
        (fun p => (8 : ℝ) • ((1 - (p.1 : ℝ)) • G p.2 + (p.1 : ℝ) • Q p.2))
        (by fun_prop) (fun y _ => by simp [dG]) (fun y _ => by simp [scaleData]) hbound))
  rw [hd]
  have hint : ∀ y ∈ K, Q y = 0 → y ∈ interior K := fun y hy h0 => by_contra fun hn => by
    have := h8 y ⟨subset_closure hy, hn⟩
    simp [h0] at this
    norm_num at this
  have hfin := finite_regular_zeros Q (isCompact_Icc.of_isClosed_subset hK inter_subset_right)
    hreg
  exact finite_zeros_mem Q _ hK inter_subset_right (Z := hfin.toFinset) le_rfl
    (fun y => hfin.mem_toFinset)
    (fun y hy => ⟨hint y (hfin.mem_toFinset.1 hy).1 (hfin.mem_toFinset.1 hy).2,
      hreg y (hfin.mem_toFinset.1 hy).2⟩) (by norm_num) h8

end CubeLoop

end Canon

end
