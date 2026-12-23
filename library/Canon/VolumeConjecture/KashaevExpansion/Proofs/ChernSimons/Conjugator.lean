/-
The groups of two positive structures of finite volume are conjugate by a Möbius transformation.
-/
import Canon.Bridge.Proofs.Hyperbolic.Rigidity
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.IdentityLift
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.PeriodicEnds

/-!
# The conjugator of two positive structures

By rigidity the lift `F` of the identity between two structures of finite volume is equivariant
for the conjugation by an isometry `g`, so `g⁻¹ F` commutes with the group.  Such a map has
bounded displacement if there is no cusp, and otherwise commutes with the lattice of a cusp and
keeps its horoballs, so in both cases it has positive Jacobian.  If both structures are positive
for one orientation, so has `F`, and hence `g` is a Möbius transformation.

## Main results

* `VolumeConjecture.Expansion.exists_moebius_map_conj_eq`
-/

noncomputable section

open Filter Topology Set Metric
open scoped MatrixGroups Manifold
open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CoordinateModels

namespace VolumeConjecture.Expansion

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {κ : Type*}

/-- A translation of a cusp of a cusp cover is in the group. -/
theorem moebius_translation_mem (C : Canon.CuspCover (otherGroup Γ) κ) (i : κ) (m n : ℤ) :
    moebius (C.frame i * Canon.UpperHalfSpace3.translationMatrix
      (m * C.first i + n * C.second i) * (C.frame i)⁻¹) ∈ Γ := by
  have h := C.translation_mem i m n
  obtain ⟨γ, hγ, he⟩ := h
  exact isometryGroupEquiv.injective (he.trans (isometryGroupEquiv_moebius _).symm) ▸ hγ

/-- A horizontal translation in the coordinates `(x, y, log t)`. -/
theorem logChart_add_horizontal (w : ℂ) (y : EuclideanSpace ℝ (Fin 3)) :
    logChart (y + horizontal w) =
      moebius (Canon.UpperHalfSpace3.translationMatrix w) (logChart y) := by
  refine toOther.injective ?_
  show _ = toOther (Canon.UpperHalfSpace3.translationMatrix w • logChart y)
  rw [toOther_smul]
  refine Canon.UpperHalfSpace3.ext ?_ ?_
  · rw [Canon.UpperHalfSpace3.translationMatrix_smul_base, toOther_base, toOther_base]
    apply Complex.ext <;> simp [logChart, horizontal]
  · rw [Canon.UpperHalfSpace3.translationMatrix_smul_height, toOther_height, toOther_height]
    simp [logChart, horizontal]

/-- The height of a point in the frame of a cusp. -/
def cuspHeight (C : Canon.CuspCover (otherGroup Γ) κ) (i : κ) (p : UpperHalfSpace) : ℝ :=
  (moebius (C.frame i)⁻¹ p).t

/-- The height in a cusp is that in the other model. -/
theorem cuspHeight_eq (C : Canon.CuspCover (otherGroup Γ) κ) (i : κ) (p : UpperHalfSpace) :
    cuspHeight C i p = ((C.frame i)⁻¹ • toOther p).height := by
  rw [← toOther_smul, toOther_height]
  rfl

/-- Points high in cusps that differ by the group are high in one cusp, and the element keeps the
height there. -/
theorem cuspHeight_eq_of_mem (C : Canon.CuspCover (otherGroup Γ) κ) {i k : κ}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ Γ) {p : UpperHalfSpace}
    (hi : C.height i < cuspHeight C i p) (hk : C.height k < cuspHeight C k (γ p)) :
    i = k ∧ ∀ q, cuspHeight C i (γ q) = cuspHeight C i q := by
  rw [cuspHeight_eq] at hi hk
  rw [← otherGroupEquiv_smul ⟨γ, hγ⟩] at hk
  obtain ⟨rfl, m, n, h⟩ := C.eq_of_mem i k _ _ hi hk
  refine ⟨rfl, fun q => ?_⟩
  rw [cuspHeight_eq, cuspHeight_eq, ← otherGroupEquiv_smul ⟨γ, hγ⟩,
    show otherGroupEquiv Γ ⟨γ, hγ⟩ = C.translation i m n from Subtype.ext h]
  exact C.height_translation_smul i m n _

/-- The heights of the translates of a compact set in a cusp are bounded. -/
theorem exists_cuspHeight_le (C : Canon.CuspCover (otherGroup Γ) κ) (i : κ)
    {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ T : ℝ, ∀ γ ∈ Γ, ∀ q ∈ K, cuspHeight C i (γ q) ≤ T := by
  set o : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ γ ∈ Γ, cuspHeight C i (γ o) ≤ H := by
    by_cases hex : ∃ γ ∈ Γ, C.height i < cuspHeight C i (γ o)
    · obtain ⟨γ, hγ, hh⟩ := hex
      refine ⟨max (C.height i) (cuspHeight C i (γ o)), fun δ hδ => ?_⟩
      rcases le_or_gt (cuspHeight C i (δ o)) (C.height i) with h | h
      · exact h.trans (le_max_left _ _)
      · obtain ⟨-, heq⟩ := cuspHeight_eq_of_mem C (mul_mem hδ (inv_mem hγ)) hh
          (show C.height i < cuspHeight C i ((δ * γ⁻¹) (γ o)) by
            rwa [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self])
        have := heq (γ o)
        rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at this
        exact this.le.trans (le_max_right _ _)
    · push Not at hex
      exact ⟨_, hex⟩
  refine ⟨H * Real.exp R, fun γ hγ q hq => ?_⟩
  refine (t_le_mul_exp_dist (moebius (C.frame i)⁻¹ (γ q)) (moebius (C.frame i)⁻¹ (γ o))).trans ?_
  rw [(moebius (C.frame i)⁻¹).dist_eq, γ.dist_eq]
  have h0 : (moebius (C.frame i)⁻¹ (γ o)).t ≤ H := hH γ hγ
  gcongr
  · exact (UpperHalfSpace.t_pos _).le.trans h0
  · exact hR hq

/-- A point of the group's orbit is in the compact part or high in a cusp. -/
theorem exists_mem_core_or_high (C : Canon.CuspCover (otherGroup Γ) κ) (p : UpperHalfSpace) :
    ∃ γ ∈ Γ, γ p ∈ toOther ⁻¹' C.core ∨ ∃ k, C.height k < cuspHeight C k (γ p) := by
  obtain ⟨δ, hδ⟩ := C.exists_smul_mem (toOther p)
  obtain ⟨⟨γ, hγ⟩, rfl⟩ := (otherGroupEquiv Γ).surjective δ
  simp only [otherGroupEquiv_smul] at hδ
  exact ⟨γ, hγ, hδ.imp_right fun ⟨k, hk⟩ => ⟨k, by rwa [cuspHeight_eq]⟩⟩

/-- A homeomorphism commuting with the group keeps the upper end of each cusp away from the
lower end. -/
theorem exists_upper_bound_of_commute (hlift : ∀ γ ∈ Γ, ∃ A : SL(2, ℂ), moebius A = γ)
    (C : Canon.CuspCover (otherGroup Γ) κ) (h : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hcomm : ∀ γ ∈ Γ, ∀ p, h (γ p) = γ (h p)) (i : κ) :
    ∃ T c : ℝ, 0 < T ∧ 0 < c ∧
      ∀ p : UpperHalfSpace, T < p.t → c <
        (moebius (C.frame i)⁻¹ (h (moebius (C.frame i) p))).t := by
  set A := C.frame i
  set h' := fun p => moebius A⁻¹ (h (moebius A p)) with hh'
  have hcore : IsCompact (h.symm '' (toOther ⁻¹' C.core)) :=
    (toOther.toHomeomorph.isCompact_preimage.2 C.isCompact_core).image h.symm.continuous
  obtain ⟨T₀, hT₀⟩ := exists_cuspHeight_le C i hcore
  set T := max T₀ 1
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hsome : ∀ p : UpperHalfSpace, T < p.t →
      ∃ γ ∈ Γ, ∃ k, C.height k < cuspHeight C k (γ (h (moebius A p))) := fun p hp => by
    obtain ⟨γ, hγ, hcase | hcase⟩ := exists_mem_core_or_high C (h (moebius A p))
    · exfalso
      rw [← hcomm γ hγ] at hcase
      have h1 := hT₀ γ⁻¹ (inv_mem hγ) _ ⟨_, hcase, h.symm_apply_apply _⟩
      rw [IsometryEquiv.inv_apply_self] at h1
      have h2 : cuspHeight C i (moebius A p) = p.t := by
        show (moebius A⁻¹ (moebius A p)).t = _
        rw [map_inv, IsometryEquiv.inv_apply_self]
      linarith [le_max_left T₀ 1]
    · exact ⟨γ, hγ, hcase⟩
  set P := {y : EuclideanSpace ℝ (Fin 3) | Real.log T < y 2}
  have hP : IsPreconnected P := (convex_halfSpace_gt
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).toLinearMap.isLinear _).isPreconnected
  have hPt : ∀ y ∈ P, T < (logChart y).t := fun y hy => by
    simpa [logChart] using (Real.log_lt_iff_lt_exp hT).1 hy
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, Real.log T + 1]
  have hy₀ : y₀ ∈ P := by simp [P, y₀]
  obtain ⟨γ, hγ, k, hk⟩ := hsome _ (hPt _ hy₀)
  set U := {y : EuclideanSpace ℝ (Fin 3) |
    C.height k < cuspHeight C k (γ (h (moebius A (logChart y))))}
  have hcont : ∀ (k' : κ) (γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace), Continuous fun y =>
      cuspHeight C k' (γ' (h (moebius A (logChart y)))) := fun k' γ' =>
    (continuous_snd.comp continuous_coords).comp ((moebius _).continuous.comp (γ'.continuous.comp
      (h.continuous.comp ((moebius A).continuous.comp logChartHomeomorph.continuous))))
  have hsub : P ⊆ U := by
    refine hP.subset_of_closure_inter_subset (isOpen_lt continuous_const (hcont k γ))
      ⟨y₀, hy₀, hk⟩ ?_
    rintro y ⟨hy, hyP⟩
    obtain ⟨γ', hγ', k', hk'⟩ := hsome _ (hPt _ hyP)
    obtain ⟨u, hu', hu⟩ := mem_closure_iff.1 hy _
      (isOpen_lt continuous_const (hcont k' γ')) hk'
    obtain ⟨rfl, heq⟩ := cuspHeight_eq_of_mem C (mul_mem hγ (inv_mem hγ')) hu'
      (show C.height k < cuspHeight C k ((γ * γ'⁻¹) (γ' (h (moebius A (logChart u))))) by
        rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]; exact hu)
    have := heq (γ' (h (moebius A (logChart y))))
    rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at this
    exact lt_of_lt_of_eq hk' this.symm
  obtain ⟨G, rfl⟩ := hlift γ hγ
  set B := (C.frame k)⁻¹ * G * A
  have hB : ∀ p : UpperHalfSpace, T < p.t → C.height k < (B • h' p).t := fun p hp => by
    have h1 := hsub (show logChartHomeomorph.symm p ∈ P by
      show Real.log T < (WithLp.toLp 2 ![p.z.re, p.z.im, Real.log p.t] :
        EuclideanSpace ℝ (Fin 3)) 2
      simpa using Real.log_lt_log hT hp)
    rw [show U = {y | _} from rfl, mem_ofPred_eq,
      show logChart (logChartHomeomorph.symm p) = p from logChartHomeomorph.apply_symm_apply p]
      at h1
    refine lt_of_lt_of_eq h1 ?_
    show _ = (moebius B (moebius A⁻¹ (h (moebius A p)))).t
    simp [B, cuspHeight, map_mul, map_inv]
  have hB0 : B 1 0 = 0 := by
    by_contra hc
    set w := C.first i
    have hw : w ≠ 0 := (C.linearIndependent i).ne_zero 0
    set p : UpperHalfSpace := UpperHalfSpace.mk 0 (T + 1) (by linarith)
    set a := Complex.normSq (B 1 0 * (h' p).z + B 1 1)
    obtain ⟨n, hn⟩ := exists_nat_gt
      ((Real.sqrt ((h' p).t / C.height k) + Real.sqrt a) / ‖B 1 0 * w‖)
    have hperp : h' (moebius (Canon.UpperHalfSpace3.translationMatrix (n * w)) p) =
        moebius (Canon.UpperHalfSpace3.translationMatrix (n * w)) (h' p) := by
      have hmem := moebius_translation_mem C i n 0
      rw [Int.cast_zero, zero_mul, add_zero, Int.cast_natCast] at hmem
      have h1 := hcomm _ hmem (moebius A p)
      simp only [A, map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at h1
      simp only [hh', map_inv, A, w]
      rw [h1, IsometryEquiv.inv_apply_self]
    have hlog : ∀ u : UpperHalfSpace,
        (moebius (Canon.UpperHalfSpace3.translationMatrix (n * w)) u).z = u.z + n * w ∧
          (moebius (Canon.UpperHalfSpace3.translationMatrix (n * w)) u).t = u.t := fun u => by
      constructor <;> show _ = _
      · rw [← toOther_base, ← toOther_base u]
        exact (congrArg _ (toOther_smul _ u)).trans
          (Canon.UpperHalfSpace3.translationMatrix_smul_base _ _)
      · rw [← toOther_height, ← toOther_height u]
        exact (congrArg _ (toOther_smul _ u)).trans
          (Canon.UpperHalfSpace3.translationMatrix_smul_height _ _)
    have h2 := hB (moebius (Canon.UpperHalfSpace3.translationMatrix (n * w)) p)
      (by rw [(hlog p).2]; simp [p])
    rw [hperp, smul_t] at h2
    simp only [denom, (hlog (h' p)).1, (hlog (h' p)).2] at h2
    have hpos := (h' p).t_pos
    have hkpos := C.height_pos k
    have hcw : 0 < ‖B 1 0 * w‖ := norm_pos_iff.2 (mul_ne_zero hc hw)
    rw [div_lt_iff₀ hcw] at hn
    have h3 : Real.sqrt ((h' p).t / C.height k) < ‖B 1 0 * ((h' p).z + n * w) + B 1 1‖ := by
      have h4 : ‖B 1 0 * (n * w)‖ ≤
          ‖B 1 0 * ((h' p).z + n * w) + B 1 1‖ + ‖B 1 0 * (h' p).z + B 1 1‖ := by
        refine le_trans (le_of_eq (congrArg _ ?_)) (norm_sub_le _ _)
        ring
      rw [show B 1 0 * (n * w) = (n : ℂ) * (B 1 0 * w) by ring, norm_mul,
        Complex.norm_natCast] at h4
      rw [show Real.sqrt a = ‖B 1 0 * (h' p).z + B 1 1‖ by
        simp only [a, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]] at hn
      linarith
    have h5 : (h' p).t / C.height k < Complex.normSq (B 1 0 * ((h' p).z + n * w) + B 1 1) := by
      rw [Complex.normSq_eq_norm_sq]
      exact (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) h3)).1 h3
    rw [div_lt_iff₀ hkpos] at h5
    have hN := pos_of_mul_pos_left (hpos.trans h5) hkpos.le
    rw [lt_div_iff₀ (add_pos_of_pos_of_nonneg hN
      (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)))] at h2
    nlinarith [mul_nonneg (mul_nonneg hkpos.le (Complex.normSq_nonneg (B 1 0)))
      (sq_nonneg (h' p).t)]
  have hd : B 1 1 ≠ 0 := fun h0 => by
    have := B.det_coe
    rw [Matrix.det_fin_two, hB0, h0] at this
    simp at this
  refine ⟨T, C.height k * Complex.normSq (B 1 1), hT,
    mul_pos (C.height_pos k) (Complex.normSq_pos.2 hd), fun p hp => ?_⟩
  have h1 := hB p hp
  rw [smul_t] at h1
  simp only [denom, hB0, zero_mul, zero_add, map_zero, add_zero] at h1
  exact (lt_div_iff₀ (Complex.normSq_pos.2 hd)).1 h1

/-- A homeomorphism commuting with a group with a cusp cover has positive Jacobian in suitable
coordinates. -/
theorem exists_det_pos_of_commute (hlift : ∀ γ ∈ Γ, ∃ A : SL(2, ℂ), moebius A = γ)
    (C : Canon.CuspCover (otherGroup Γ) κ) (h : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (hcomm : ∀ γ ∈ Γ, ∀ p, h (γ p) = γ (h p)) :
    ∃ A : SL(2, ℂ), ∀ (x : EuclideanSpace ℝ (Fin 3))
      (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (fun x => logChartHomeomorph.symm
        (moebius A⁻¹ (h (moebius A (logChart x))))) D x →
        D.det ≠ 0 → 0 < D.det := by
  by_cases hκ : IsEmpty κ
  · refine ⟨1, fun x D hD hne => ?_⟩
    obtain ⟨R, hR⟩ := ((toOther.toHomeomorph.isCompact_preimage.2 C.isCompact_core).image
      (h.continuous.dist continuous_id)).bddAbove
    refine det_pos_of_dist_le h (R := R) (fun p => ?_) (hD.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)) hne
    obtain ⟨γ, hγ, hc | ⟨k, -⟩⟩ := exists_mem_core_or_high C p
    · have : dist (h (γ p)) (γ p) ≤ R := hR ⟨_, hc, rfl⟩
      rwa [hcomm γ hγ, γ.dist_eq] at this
    · exact hκ.elim k
  obtain ⟨i⟩ := not_isEmpty_iff.1 hκ
  obtain ⟨T, c, hT, hc, hupper⟩ := exists_upper_bound_of_commute hlift C h hcomm i
  refine ⟨C.frame i, fun x D hD hne => ?_⟩
  let f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    ((((logChartHomeomorph.trans (moebius (C.frame i)).toHomeomorph).trans h).trans
      (moebius (C.frame i)⁻¹).toHomeomorph).trans logChartHomeomorph.symm)
  refine det_pos_of_periodic f (C.linearIndependent i) (T := Real.log T) (c := Real.log c)
    (fun m n y => ?_) (fun y hy => ?_) hD hne
  · refine logChartHomeomorph.injective ?_
    show logChartHomeomorph (logChartHomeomorph.symm (moebius (C.frame i)⁻¹
      (h (moebius (C.frame i) (logChart (y + horizontal _)))))) = logChart (f y + horizontal _)
    rw [Homeomorph.apply_symm_apply, logChart_add_horizontal, logChart_add_horizontal,
      show logChart (f y) = moebius (C.frame i)⁻¹ (h (moebius (C.frame i) (logChart y))) from
        logChartHomeomorph.apply_symm_apply _]
    have h1 := hcomm _ (moebius_translation_mem C i m n) (moebius (C.frame i) (logChart y))
    simp only [map_mul, map_inv, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at h1 ⊢
    rw [h1, IsometryEquiv.inv_apply_self]
  · have h1 := hupper (logChart y) (by
      simpa [logChart] using (Real.log_lt_iff_lt_exp hT).1 hy)
    show Real.log c < Real.log _
    exact Real.log_lt_log hc h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {S S' : CompleteStructure M}

/-- The groups of two positive structures of finite volume, the second of at least the volume of
the first, are conjugate by a Möbius transformation. -/
theorem exists_moebius_map_conj_eq_of_volume_le (hS : S.IsPositive o) (hS' : S'.IsPositive o)
    (hv : S.volume ≠ ⊤) (hv' : S'.volume ≠ ⊤) (hle : S.volume ≤ S'.volume) :
    ∃ B : SL(2, ℂ), S'.Γ = S.Γ.map (MulAut.conj (moebius B)).toMonoidHom := by
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hv.lt_top
  obtain ⟨d, -, hd, hdf⟩ := S'.exists_isFundamentalDomain_ne_top hv'.lt_top
  have hlift : ∀ γ ∈ S.Γ, ∃ A : SL(2, ℂ), moebius A = γ := fun γ hγ =>
    exists_moebius_eq_of_isPositive hS hγ
  obtain ⟨κ, hκ, ⟨C⟩⟩ := S.isUniformizingGroup.exists_cuspCover_of_measure_ne_top (fun δ => by
    obtain ⟨⟨γ, hγ⟩, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨A, rfl⟩ := hlift γ hγ
    exact ⟨A, (isometryGroupEquiv_moebius A).symm⟩) hs hsf
  obtain ⟨F, θ, hF, hθ⟩ := exists_lift_id S S'
  let F₀ : Canon.UpperHalfSpace3 ≃ₜ Canon.UpperHalfSpace3 :=
    (toOther.toHomeomorph.symm.trans F).trans toOther.toHomeomorph
  let θ₀ : otherGroup S.Γ ≃* otherGroup S'.Γ :=
    ((otherGroupEquiv S.Γ).symm.trans θ).trans (otherGroupEquiv S'.Γ)
  have hF₀ : ∀ (δ : otherGroup S.Γ) p, F₀ (δ • p) = θ₀ δ • F₀ p := fun δ p => by
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
    obtain ⟨q, rfl⟩ := toOther.surjective p
    simp only [θ₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, otherGroupEquiv_smul]
    show toOther (F (toOther.symm (toOther (γ.1 q)))) =
      otherGroupEquiv S'.Γ (θ γ) • toOther (F (toOther.symm (toOther q)))
    rw [IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply, hθ, otherGroupEquiv_smul]
  have hle' := (S.volume_eq_hyperbolicMeasure hs).symm.trans_le
    (hle.trans (S'.volume_eq_hyperbolicMeasure hd).le)
  obtain ⟨g₀, hg₀⟩ := C.exists_conj_of_equiv S.isUniformizingGroup S'.isUniformizingGroup
    hs hsf hd hle' hdf θ₀ F₀ hF₀
  set g := isometryGroupEquiv.symm g₀
  have hg : ∀ γ : S.Γ, (θ γ).1 = g * γ.1 * g⁻¹ := fun γ => by
    apply isometryGroupEquiv.injective
    rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    have h := hg₀ (otherGroupEquiv S.Γ γ)
    simp only [θ₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
    exact h
  have hcomm : ∀ γ ∈ S.Γ, ∀ p, g⁻¹ (F (γ p)) = γ (g⁻¹ (F p)) := fun γ hγ p => by
    rw [hθ ⟨γ, hγ⟩, hg, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      IsometryEquiv.inv_apply_self]
  obtain ⟨A, hA⟩ := exists_det_pos_of_commute hlift C
    (F.trans (g⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace).toHomeomorph) hcomm
  -- the Jacobians of the three factors
  set x : EuclideanSpace ℝ (Fin 3) := 0
  set y := logChartHomeomorph.symm (moebius A (logChart x))
  set z := logChartHomeomorph.symm (F (logChart y))
  obtain ⟨Da, hDa, hane, haiff⟩ := hasFDerivAt_logChart_isometry (moebius A) x
  obtain ⟨DF, hDF, hFpos⟩ := exists_hasFDerivAt_det_pos_of_lift hS hS' F.continuous hF y
  obtain ⟨Db, hDb, hbne, hbiff⟩ := hasFDerivAt_logChart_isometry (moebius A⁻¹ * g⁻¹) z
  have hchart : ∀ p, logChart (logChartHomeomorph.symm p) = p :=
    logChartHomeomorph.apply_symm_apply
  have hall : HasFDerivAt (fun x => logChartHomeomorph.symm
      (moebius A⁻¹ (g⁻¹ (F (moebius A (logChart x)))))) (Db.comp (DF.comp Da)) x := by
    refine ((hDb.comp y hDF).comp x hDa).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_)
    simp [Function.comp_def, hchart]
  have hdet : (Db.comp (DF.comp Da)).det = Db.det * (DF.det * Da.det) := by
    simp [ContinuousLinearMap.det, LinearMap.det_comp]
  have hpos := hA x _ hall (hdet ▸ mul_ne_zero hbne (mul_ne_zero hFpos.ne' hane))
  rw [hdet, mul_pos_iff_of_pos_right (mul_pos hFpos (haiff.2 ⟨A, rfl⟩))] at hpos
  obtain ⟨Q, hQ⟩ := hbiff.1 hpos
  have hgB : g = moebius (Q⁻¹ * A⁻¹) := by
    rw [map_mul, map_inv moebius Q, hQ, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨Q⁻¹ * A⁻¹, ?_⟩
  rw [← hgB]
  ext δ
  rw [Subgroup.mem_map]
  constructor
  · intro hδ
    obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
    exact ⟨γ.1, γ.2, (hg γ).symm.trans (congrArg Subtype.val hγ)⟩
  · rintro ⟨γ, hγ, rfl⟩
    show g * γ * g⁻¹ ∈ S'.Γ
    rw [← hg ⟨γ, hγ⟩]
    exact (θ _).2

/-- **The groups of two positive structures of finite volume on an oriented manifold are
conjugate by a Möbius transformation.** -/
theorem exists_moebius_map_conj_eq (hS : S.IsPositive o) (hS' : S'.IsPositive o)
    (hv : S.volume ≠ ⊤) (hv' : S'.volume ≠ ⊤) :
    ∃ B : SL(2, ℂ), S'.Γ = S.Γ.map (MulAut.conj (moebius B)).toMonoidHom := by
  rcases le_total S.volume S'.volume with hle | hle
  · exact exists_moebius_map_conj_eq_of_volume_le hS hS' hv hv' hle
  · obtain ⟨B, hB⟩ := exists_moebius_map_conj_eq_of_volume_le hS' hS hv' hv hle
    refine ⟨B⁻¹, ?_⟩
    rw [hB, Subgroup.map_map]
    conv_lhs => rw [← Subgroup.map_id S'.Γ]
    congr 1
    ext1 γ
    simp [mul_assoc]

end VolumeConjecture.Expansion

end
