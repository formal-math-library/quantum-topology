import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.GeometricCycle
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.RegionFrame
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DiagramOctahedra.SolutionVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.Rigidity

/-!
# The solution with the volume of the knot is unique

By volume rigidity the representation of a solution with the volume of the knot is the holonomy of
the hyperbolic structure.  So two solutions of the equations of a diagram with this volume agree up
to the choice of the eigenvalues.

## Main results

* `KashaevVolumeConjecture.DiagramOctahedra.exists_forall_conj_of_sum_eq`
* `KashaevVolumeConjecture.DiagramOctahedra.IsRegionSolution.eq_of_sum_eq`
-/

noncomputable section

open Diagram Diagram.PD Hyperbolic Hyperbolic.CompleteStructure FiniteTypeFoundations Knot
open Matrix hiding trace_conj
open Jorgensen (trace_conj)
open KashaevVolumeConjecture.RepresentationVolume (eq_of_moebius_eq)
open scoped Manifold MatrixGroups OnePoint ComplexConjugate

namespace KashaevVolumeConjecture.DiagramOctahedra

variable {P : PD} {o : P.Orientation} {d₀ : P.Dart}

/-- **A representation with the volume of the knot is the holonomy** up to conjugation. -/
theorem exists_forall_conj_of_sum_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} (hD : P.IsDiagramOf o L)
    (e : X ≃ₜ ↥L.toSphere.complement) (hΓ : S.IsOriented) (hS : S.volume < ⊤) (d₀ : P.Dart) :
    ∃ (φ : DehnGroup P d₀ ≃* S.Γ) (v : ℝ), |v| = S.volume.toReal ∧
      ∀ (ρ : DehnGroup P d₀ →* SL(2, ℂ)) (f p : P.Dart → OnePoint ℂ),
        (∀ d y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d) →
        (∀ d, p (P.nextCorner d) = p d) →
        (∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) →
        blochWignerHom (∑ d, sign d • cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
          (f (underDart d))) = v →
        ∃ B : SL(2, ℂ), ∀ y, moebius (ρ y) = moebius B * φ y * (moebius B)⁻¹ := by
  let _ := infinityAction hΓ
  obtain ⟨φ, c, hpar, hc, hmax⟩ := exists_hasMaximalVolume hD e hΓ hS d₀
  obtain ⟨u, hu⟩ := exists_not_isParabolicFixedPoint S
  obtain ⟨-, m, l, g, a, b, -, h, -⟩ := exists_holonomy hD e hΓ hS (d₀.1, true)
  have hv := (hmax u u hu hu).abs_eq
  have hv0 : blochWignerHom (∑ d, sign d • PreBloch.tupleSymbol
      (vertices φ.toMonoidHom c u u d)) ≠ 0 := fun h0 => by
    rw [h0, abs_zero, eq_comm, ENNReal.toReal_eq_zero_iff] at hv
    exact hv.elim S.volume_ne_zero hS.ne
  -- two parabolic fixed points
  obtain ⟨d, hd⟩ : ∃ d, c (overDart d) ≠ c (underDart d) := by
    by_contra! hn
    refine hv0 ?_
    rw [Finset.sum_eq_zero fun d _ => ?_, map_zero]
    rw [PreBloch.tupleSymbol_of_not_injective fun hi => absurd (hi (a₁ := 2) (a₂ := 3) (hn d))
      (by decide), smul_zero]
  have hmove : ∀ (γ : S.Γ) w, IsParabolicFixedPoint S.Γ w → IsParabolicFixedPoint S.Γ (γ • w) :=
    fun γ w => CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ)
  obtain ⟨y, hy⟩ := exists_edgePoints hΓ h hpar (φ := φ.toMonoidHom) (u := u) (v := u) hc
    fun d d' => ⟨fun e => hu (by rw [← e]; exact hpar d), fun e => hu (by
      have h1 := hmove (φ.toMonoidHom (DehnGroup.of P d₀ d'))⁻¹ _ (hpar d)
      rwa [e, inv_smul_smul] at h1)⟩
  refine ⟨φ, _, hv, fun ρ f p hf hp hY hsum => ?_⟩
  obtain ⟨ψ, hψ, hψsum⟩ := exists_sum_cornerSymbol_eq hΓ h ρ hf hp hY u hc
  obtain ⟨B, -, hB⟩ := VolumeRigidity.exists_moebiusAtInfinity_of_volume_eq hΓ h hS.ne (hpar _)
    (hpar _) hd facePair_involutive sign_facePair hv0 (by rw [← hψsum, hsum])
    (fun γ => ⟨ρ (φ.symm γ), fun w => by rw [← hψ, φ.apply_symm_apply]⟩) fun F => ⟨_, hy F⟩
  exact ⟨B, fun y => hB _ _ (hψ y)⟩

/-- The change of frame at a corner determines the number of the crossing. -/
theorem Represents.cornerMatrix_injective {b : Bool} {δ δ' t t' : ℂ} {w : PSL(2, ℂ)}
    (h : Represents (cornerMatrix b δ t) w) (h' : Represents (cornerMatrix b δ' t') w) :
    δ = δ' := by
  obtain ⟨g, c, hg, rfl⟩ := h
  obtain ⟨g', c', hg', hw⟩ := h'
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 hw)
  have h1 : ∀ i j, g i j = r * g' i j := fun i j => by
    have h2 : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
    rw [h2, Matrix.SpecialLinearGroup.coe_mul, ← hr]
    simp [mul_comm]
  have hc : c ≠ 0 := fun hc => by
    have h2 := g.2
    rw [hg, hc, zero_smul, det_zero] at h2
    exact zero_ne_one h2
  have e : ∀ i j, c * cornerMatrix b δ t i j = r * (c' * cornerMatrix b δ' t' i j) := fun i j => by
    have h2 := h1 i j
    rw [show g i j = _ from congrFun (congrFun hg i) j,
      show g' i j = _ from congrFun (congrFun hg' i) j] at h2
    exact h2
  have e0 := e 1 0
  cases b
  · have e1 := e 1 1
    simp [cornerMatrix] at e0 e1
    exact mul_left_cancel₀ hc (by rw [e0, ← mul_assoc, ← e1])
  · have e1 := e 0 0
    simp [cornerMatrix] at e0 e1
    exact mul_left_cancel₀ hc (by rw [e0, ← mul_assoc, ← e1])

/-- The complex conjugate of a solution. -/
theorem IsRegionSolution.conj {x : P.Dart → ℂ} {δ : P.Crossing → ℂ}
    (h : IsRegionSolution P d₀ x δ) :
    IsRegionSolution P d₀ (fun d => conj (x d)) fun c => conj (δ c) where
  apply_nextCorner d := congrArg _ (h.apply_nextCorner d)
  ne_zero d := (map_ne_zero _).2 (h.ne_zero d)
  base d hd := by simp [h.base d hd]
  not_base := h.not_base
  corner d hd := by
    have h1 := (map_ne_zero (starRingEnd ℂ)).2 (h.corner d hd)
    simpa [crossingFactor] using h1
  crossing d hd := by
    have h1 := congrArg (starRingEnd ℂ) (h.crossing d hd)
    simpa [CrossingEquation] using h1
  region d hd := by
    have h1 := congrArg (starRingEnd ℂ) (h.region d hd)
    simpa [map_prod] using h1
  region_of_sq d hd hd' := by
    have h1 := congrArg (starRingEnd ℂ) (h.region_of_sq d hd (by
      rw [← map_pow, ← map_one (starRingEnd ℂ)] at hd'
      exact (starRingEnd ℂ).injective hd'))
    simpa using h1

/-- The matrices of two regions determine the frame in which they have their normal form. -/
theorem mk_eq_of_conj_regionMatrix {s t : ℂ} (hst : s ≠ t) {A B : SL(2, ℂ)}
    (hs : A * regionMatrix s * A⁻¹ = B * regionMatrix s * B⁻¹)
    (ht : A * regionMatrix t * A⁻¹ = B * regionMatrix t * B⁻¹) :
    (QuotientGroup.mk A : PSL(2, ℂ)) = QuotientGroup.mk B := by
  have key : ∀ r, A * regionMatrix r * A⁻¹ = B * regionMatrix r * B⁻¹ →
      A⁻¹ * B * regionMatrix r = regionMatrix r * (A⁻¹ * B) := fun r hr => by
    calc A⁻¹ * B * regionMatrix r = A⁻¹ * (B * regionMatrix r * B⁻¹) * B := by group
      _ = regionMatrix r * (A⁻¹ * B) := by rw [← hr]; group
  obtain ⟨h1, h2⟩ := apply_of_mul_regionMatrix (key s hs)
  have h3 : (A⁻¹ * B) 1 0 = 0 := mul_left_cancel₀ (sub_ne_zero.2 hst) (by
    linear_combination (apply_of_mul_regionMatrix (key t ht)).2 - h2)
  have h4 := (A⁻¹ * B).2
  rw [h3, neg_zero] at h1
  rw [h3, mul_zero, add_zero] at h2
  rw [det_fin_two, h1, h2] at h4
  refine QuotientGroup.eq.2 (Matrix.SpecialLinearGroup.mem_center_iff.2
    ⟨(A⁻¹ * B) 1 1, by rw [Fintype.card_fin]; linear_combination h4, ?_⟩)
  ext i j
  fin_cases i <;> fin_cases j
  exacts [h2.symm, h1.symm, h3.symm, rfl]

/-- The frames of a solution. -/
theorem IsRegionSolution.exists_frame {x : P.Dart → ℂ} {δ : P.Crossing → ℂ}
    (h : IsRegionSolution P d₀ x δ) (hc : P.IsConnected) :
    ∃ (ρ : DehnGroup P d₀ →* SL(2, ℂ)) (M : P.Dart → SL(2, ℂ)) (f p : P.Dart → OnePoint ℂ),
      (∀ d, ¬P.nextCorner.SameCycle d₀ d →
        ρ (DehnGroup.of P d₀ d) = M d * regionMatrix (x d + (x d)⁻¹) * (M d)⁻¹) ∧
      (∀ d, ¬P.nextCorner.SameCycle d₀ (P.rot d) → ρ (DehnGroup.of P d₀ (P.rot d)) =
        M d * regionMatrix (x (P.rot d) + (x (P.rot d))⁻¹) * (M d)⁻¹) ∧
      (∀ d, IsInner d₀ d → Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹))
        (QuotientGroup.mk (change M d))) ∧
      ρ (DehnGroup.meridian P d₀ d₀) ≠ 1 ∧
      (∀ d, ρ (DehnGroup.meridian P d₀ d) ≠ 1 →
        ∀ y, moebiusAtInfinity (ρ (DehnGroup.meridian P d₀ d)) y = y ↔ y = f d) ∧
      (∀ d, p (P.nextCorner d) = p d) ∧
      (∀ d, moebiusAtInfinity (ρ (DehnGroup.of P d₀ d)) (p d) = p d) ∧
      ∀ d, blochWignerHom (cornerSymbol (ρ (DehnGroup.of P d₀ d)) (p d) (f (overDart d))
        (f (underDart d))) =
          -(Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d)) := by
  obtain ⟨K, hin, hone, hcross, hregion⟩ := h.exists_corners
  obtain ⟨F, hF, hF'⟩ := exists_frames hc d₀ K hcross hregion
  obtain ⟨ρ, f, p, hρ, h'⟩ := h.exists_representation_of_frames hin hone hF hF'
  choose M hM using fun d => QuotientGroup.mk_surjective (F d)
  refine ⟨ρ, M, f, p, fun d hd => by rw [hρ d _ (hM d), if_neg hd], fun d hd => ?_,
    fun d hd => ?_, h'⟩
  · have h1 : P.rot d = P.nextCorner (P.edge d) := congrArg P.rot (P.edge_edge d).symm
    rw [h1, Equiv.Perm.sameCycle_apply_right] at hd
    rw [h1, DehnGroup.of_nextCorner, h.apply_nextCorner,
      hρ (P.edge d) _ ((hM d).trans (hF d).symm), if_neg hd]
  · have h1 := hF' (P.rotPerm.symm d)
    rw [rot_rotPerm_symm, ← hM, ← hM] at h1
    have h2 : (QuotientGroup.mk (change M d) : PSL(2, ℂ)) = K d := by
      rw [change, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1, inv_mul_cancel_left]
    rw [h2]
    exact hin d hd

/-- **The solution with the volume of the knot is unique** up to the choice of the eigenvalues: two
solutions with the same sum agree if this sum is the volume of the knot up to sign. -/
theorem IsRegionSolution.eq_of_sum_eq {x x' : P.Dart → ℂ} {δ δ' : P.Crossing → ℂ}
    (h : IsRegionSolution P d₀ x δ) (h' : IsRegionSolution P d₀ x' δ')
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (hK : K.IsHyperbolic)
    (hv : |∑ d, sign d * (Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d))| =
      (Hyperbolic.volume ↥K.complement).toReal)
    (heq : ∑ d, sign d *
        (Complex.blochWigner (δ' d.1 * x' d) + Complex.blochWigner (δ' d.1 / x' d)) =
      ∑ d, sign d * (Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d))) :
    (∀ d, x' d + (x' d)⁻¹ = x d + (x d)⁻¹) ∧ δ' = δ := by
  obtain ⟨L, hL, hD⟩ := hP
  obtain ⟨e⟩ := hL.nonempty_homeomorph_complement
  obtain ⟨S, hΓ, hS⟩ := hK
  have hc := PD.isConnected_of_numComponents_eq_one _ hD.numComponents_eq
  rw [toReal_volume_of_hasHyperbolicVolume Knot.Link.isOrientableManifold_complement
    (S.hasHyperbolicVolume hS)] at hv
  obtain ⟨φ, v, hv', hrigid⟩ := exists_forall_conj_of_sum_eq hD e hΓ hS d₀
  obtain ⟨-, -, -, -, -, -, -, -, hvisit, -⟩ := exists_holonomy hD e hΓ hS (d₀.1, true)
  -- the solutions with the value of the holonomy
  have key : ∀ {x δ}, IsRegionSolution P d₀ x δ → ∑ d, sign d *
      (Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d)) = -v →
      ∃ (ρ : DehnGroup P d₀ →* SL(2, ℂ)) (M : P.Dart → SL(2, ℂ)) (B : SL(2, ℂ)),
        (∀ d, ¬P.nextCorner.SameCycle d₀ d →
          ρ (DehnGroup.of P d₀ d) = M d * regionMatrix (x d + (x d)⁻¹) * (M d)⁻¹) ∧
        (∀ d, ¬P.nextCorner.SameCycle d₀ (P.rot d) → ρ (DehnGroup.of P d₀ (P.rot d)) =
          M d * regionMatrix (x (P.rot d) + (x (P.rot d))⁻¹) * (M d)⁻¹) ∧
        (∀ d, IsInner d₀ d → Represents (cornerMatrix (P.isOver d) (δ d.1) (x d + (x d)⁻¹))
          (QuotientGroup.mk (change M d))) ∧
        (∀ d, ρ (DehnGroup.meridian P d₀ d) ≠ 1 ∧
          Matrix.trace (ρ (DehnGroup.meridian P d₀ d)).1 = 2) ∧
        ∀ y, moebius (ρ y) = moebius B * φ y * (moebius B)⁻¹ := fun {x δ} h hv => by
    obtain ⟨ρ, M, f, p, h₁, h₂, hM, h₀, hf, hp, hY, hval⟩ := h.exists_frame hc
    have hm : ∀ d, ρ (DehnGroup.meridian P d₀ d) ≠ 1 := fun d hd =>
      h₀ (map_meridian_eq_one o hvisit hd _)
    obtain ⟨B, hB⟩ := hrigid ρ f p (fun d => hf d (hm d)) hp hY (by
      simp only [map_sum, map_zsmul, hval, smul_neg, Finset.sum_neg_distrib, zsmul_eq_mul]
      rw [hv, neg_neg])
    refine ⟨ρ, M, B, h₁, h₂, hM, fun d => ⟨hm d, ?_⟩, hB⟩
    rw [DehnGroup.meridian, map_mul, map_inv]
    by_cases hd : P.nextCorner.SameCycle d₀ d
    · rw [of_eq_one hd, map_one, one_mul, h₂ d (h.not_base d hd).1, (h.base d hd).2.2, conj_inv,
        trace_conj, regionMatrix_inv]
      norm_num [trace_fin_two]
    by_cases hd' : P.nextCorner.SameCycle d₀ (P.rot d)
    · have hx := h.apply_rotPerm_symm hd'
      rw [rotPerm_symm_rot] at hx
      rw [of_eq_one hd', map_one, inv_one, mul_one, h₁ d hd, hx, trace_conj]
      norm_num [trace_fin_two, regionMatrix]
    · rw [h₁ d hd, h₂ d hd', show ∀ A B C : SL(2, ℂ), A * B * A⁻¹ * (A * C * A⁻¹)⁻¹ =
        A * (B * C⁻¹) * A⁻¹ from fun _ _ _ => by group, trace_conj, regionMatrix_mul_inv]
      norm_num [trace_fin_two]
  have main : ∀ {x x' δ δ'}, IsRegionSolution P d₀ x δ → IsRegionSolution P d₀ x' δ' →
      ∑ d, sign d *
        (Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d)) = -v →
      ∑ d, sign d *
        (Complex.blochWigner (δ' d.1 * x' d) + Complex.blochWigner (δ' d.1 / x' d)) = -v →
      (∀ d, x' d + (x' d)⁻¹ = x d + (x d)⁻¹) ∧ δ' = δ := fun {x x' δ δ'} h h' hv hv' => by
    obtain ⟨ρ, M, B, h₁, h₂, hM, hm, hB⟩ := key h hv
    obtain ⟨ρ', M', B', h₁', h₂', hM', hm', hB'⟩ := key h' hv'
    obtain ⟨C, rfl⟩ : ∃ C, C * B = B' := ⟨B' * B⁻¹, inv_mul_cancel_right _ _⟩
    have hC : ∀ y, ρ' y = C * ρ y * C⁻¹ := DFunLike.congr_fun (f := ρ')
      (g := (MulAut.conj C).toMonoidHom.comp ρ) <|
      MonoidHom.eq_of_eqOn_dense (DehnGroup.closure_range_meridian d₀ hc) <| by
        rintro _ ⟨d, rfl⟩
        refine eq_of_moebius_eq ?_ ?_ ?_
        · rw [hB']
          show _ = moebius (C * ρ (DehnGroup.meridian P d₀ d) * C⁻¹)
          simp only [map_mul, map_inv, hB]
          group
        · exact (hm' d).2.trans ((trace_conj _ _).trans (hm d).2).symm
        · exact ((trace_conj _ _).trans (hm d).2).trans_ne two_ne_zero
    have ht : ∀ d, x' d + (x' d)⁻¹ = x d + (x d)⁻¹ := fun d => by
      by_cases hd : P.nextCorner.SameCycle d₀ d
      · rw [(h.base d hd).2.1, (h'.base d hd).2.1]
      · have h1 := congrArg (fun A : SL(2, ℂ) => Matrix.trace A.1) (hC (DehnGroup.of P d₀ d))
        beta_reduce at h1
        rw [trace_conj, h₁ d hd, h₁' d hd, trace_conj, trace_conj] at h1
        simpa [regionMatrix, trace_fin_two] using h1
    have hframe : ∀ d, ¬P.nextCorner.SameCycle d₀ d → ¬P.nextCorner.SameCycle d₀ (P.rot d) →
        (QuotientGroup.mk (M' d) : PSL(2, ℂ)) = QuotientGroup.mk (C * M d) := fun d hd hd' => by
      have h1 := hC (DehnGroup.of P d₀ d)
      have h2 := hC (DehnGroup.of P d₀ (P.rot d))
      rw [h₁ d hd, h₁' d hd, ht] at h1
      rw [h₂ d hd', h₂' d hd', ht] at h2
      refine mk_eq_of_conj_regionMatrix (s := x d + (x d)⁻¹)
        (t := x (P.rot d) + (x (P.rot d))⁻¹) (fun hst => (hm d).1 ?_) ?_ ?_
      · rw [DehnGroup.meridian, map_mul, map_inv, h₁ d hd, h₂ d hd', hst, mul_inv_cancel]
      · rw [h1]
        group
      · rw [h2]
        group
    refine ⟨ht, funext fun c => ?_⟩
    by_cases hb : ∃ i, P.nextCorner.SameCycle d₀ (c, i)
    · obtain ⟨i, hi⟩ := hb
      exact (h'.base _ hi).1.trans (h.base _ hi).1.symm
    · rw [not_exists] at hb
      have hd : IsInner d₀ (c, 0) := ⟨hb _, hb _, hb _⟩
      have h1 := hM' _ hd
      have h2 : (QuotientGroup.mk (change M' (c, 0)) : PSL(2, ℂ)) =
          QuotientGroup.mk (change M (c, 0)) := by
        rw [change, change, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hframe _ hd.2.1 hd.2.2,
          hframe _ hd.1 (by rw [rot_rotPerm_symm]; exact hd.2.1), ← QuotientGroup.mk_inv,
          ← QuotientGroup.mk_mul]
        congr 1
        group
      rw [h2] at h1
      exact h1.cornerMatrix_injective (hM _ hd)
  rcases abs_eq_abs.1 (hv.trans hv'.symm) with h1 | h1
  · have hconj : ∀ (x : P.Dart → ℂ) (δ : P.Crossing → ℂ), ∑ d, sign d *
        (Complex.blochWigner (conj (δ d.1) * conj (x d)) +
          Complex.blochWigner (conj (δ d.1) / conj (x d))) = -∑ d, sign d *
        (Complex.blochWigner (δ d.1 * x d) + Complex.blochWigner (δ d.1 / x d)) := fun x δ => by
      simp only [← map_mul, ← map_div₀, blochWigner_conj, ← neg_add, mul_neg,
        Finset.sum_neg_distrib]
    obtain ⟨h2, h3⟩ := main h.conj h'.conj ((hconj x δ).trans (congrArg _ h1))
      ((hconj x' δ').trans (congrArg _ (heq.trans h1)))
    simp only [← map_inv₀, ← map_add] at h2
    exact ⟨fun d => (starRingEnd ℂ).injective (h2 d),
      funext fun c => (starRingEnd ℂ).injective (congrFun h3 c)⟩
  · exact main h h' h1 (heq.trans h1)

end KashaevVolumeConjecture.DiagramOctahedra

end
