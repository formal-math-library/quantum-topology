/-
The regulator of the cosets of a cusped cycle is four times the Chern–Simons integral of a gauge.
-/
import Canon.Lemmas.Ptolemy.CosetChains
import Canon.Lemmas.Ptolemy.Hexagon.Variation
import Canon.Lemmas.Ptolemy.PushValue
import Canon.Lemmas.Ptolemy.RegulatorComparison
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellSubdivision
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedGauge
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedPeriod
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedPieces
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeProduct
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SymSquareValue

/-!
# The chain developed from a cusped cycle

The corrected symmetric square of a gauge is equivariant and constant in cosets on horoballs, so it
develops the relative chain of a cycle of cells with ideal vertices into `SL(3, ℂ)`.  The cocycle
of the developed chain is the signed sum of the regulators of the classes of the cosets at the
vertices, and it is the integral of the cubic density over the cells: four times the Chern–Simons
integral of the gauge.

Route: the comparison of the regulator with the cocycle of `SL(3, ℂ)` on the relative complex; the
boundary term of the cocycle cancels on glued faces.

## Main definitions

* `VolumeConjecture.Expansion.squareRepresentation`: the symmetric square of the group.

## Main results

* `VolumeConjecture.Expansion.sum_regulatorHom_eq_chainCocycle`
* `VolumeConjecture.Expansion.sum_regulatorHom_eq_four_mul_chernSimonsIntegral`
-/

noncomputable section

open Finsupp SingularSubdivision Set CuspChains MeasureTheory
open scoped MatrixGroups Matrix.Norms.L2Operator ContDiff Manifold Real

set_option maxSynthPendingDepth 3

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The symmetric square of the lift of the group, a homomorphism. -/
def squareRepresentation (hΓ : S.IsOriented) : S.Γ →* Matrix.SpecialLinearGroup (Fin 3) ℂ :=
  MonoidHom.mk' (fun γ => Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ)) fun γ δ => by
    have h : moebius ((lift hΓ).toFun (γ * δ)) =
        moebius ((lift hΓ).toFun γ * (lift hΓ).toFun δ) := by
      rw [map_mul, moebius_lift, moebius_lift, moebius_lift]
      rfl
    rcases eq_or_eq_neg_of_moebius_eq h with e | e <;> rw [e]
    · rw [map_mul]
    · rw [symPowerRep_three_neg, map_mul]

variable {k : ℕ} {m l : Fin k → S.Γ} {c : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The cosets of the coordinates are equivariant. -/
theorem symSquareCoset_coord_smul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l c a b)
    (γ : S.Γ) (p : S.Cusp) :
    symSquareCoset (h.coord hΓ (letI := cuspAction hΓ; γ • p)) =
      squareRepresentation hΓ γ • symSquareCoset (h.coord hΓ p) := by
  let _ := cuspAction hΓ
  obtain ⟨w, hw⟩ := exists_coord_smul_eq hΓ h γ p
  have hmul : Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ) * Ptolemy.symPowerRep 3 (h.coord hΓ p) =
      Ptolemy.symPowerRep 3 (h.coord hΓ (γ • p)) *
        Ptolemy.symPowerRep 3 (translationMatrix w) := by
    rcases hw with e | e <;> rw [← map_mul, ← map_mul, e]
    exact symPowerRep_three_neg _
  show _ = ((Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ) *
    Ptolemy.symPowerRep 3 (h.coord hΓ p) : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Ptolemy.Coset 3)
  rw [hmul]
  refine (QuotientGroup.mk_mul_of_mem _ ?_).symm
  refine (Ptolemy.mem_unipotentSubgroup_iff _).2 fun j hj i hij => ?_
  rw [coe_symPowerRep_three_translationMatrix, shearSquare_eq]
  fin_cases i <;> interval_cases j <;> simp_all

variable {ι : Type*} [Fintype ι]

/-- **The regulators of the cosets of a cycle are the cocycle of the developed chain.** -/
theorem sum_regulatorHom_eq_chainCocycle (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l c a b)
    {T : ℝ} (hT : 2 ≤ T) (F : C(UpperHalfSpace, Matrix.SpecialLinearGroup (Fin 3) ℂ))
    (hF : ∀ (γ : S.Γ) q, F (γ • q) = squareRepresentation hΓ γ * F q)
    (hball : ∀ p, ∀ q ∈ h.above hΓ T p, (F q : Ptolemy.Coset 3) = symSquareCoset (h.coord hΓ p))
    (σ : letI := cuspAction hΓ; ι → C(Splx 3, (gaugeBalls hΓ h hT).Hat))
    (p : ι → Fin 4 → S.Cusp) (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4)
    (hvert : letI := cuspAction hΓ;
      ∀ t i, σ t (stdSimplex.vertex i) = (gaugeBalls hΓ h hT).ideal (p t i))
    (hoff : letI := cuspAction hΓ; ∀ t u, (∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0) →
      σ t u ∈ range (gaugeBalls hΓ h hT).incl)
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : letI := cuspAction hΓ; ∀ f, ∃ γ : S.Γ,
      γ • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
          (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) ∧
        ∀ i, γ • p f.1 (f.2.succAbove i) = p (pair f).1 ((pair f).2.succAbove i))
    (hd : ∀ t i j, i < j → columnDet (h.coord hΓ (p t i)) (h.coord hΓ (p t j)) ≠ 0) :
    letI := cuspAction hΓ
    ∑ t, ε t • ExtendedBloch.regulatorHom
        (Ptolemy.cosetClass (symSquareCoset ∘ fun i => h.coord hΓ (p t i))) =
      Gauge.chainCocycle 3 (push F 3 (relativePart (gaugeBalls hΓ h hT) 3
        ((gaugeBalls hΓ h hT).toRelative 3 (∑ t, single (σ t) (ε t))))) := by
  let _ := cuspAction hΓ
  let ρ := squareRepresentation hΓ
  let _ : MulAction S.Γ (Ptolemy.Coset 3) := MulAction.compHom _ ρ
  let _ : MulAction S.Γ (Matrix.SpecialLinearGroup (Fin 3) ℂ) := MulAction.compHom _ ρ
  have : ContinuousConstSMul S.Γ (Matrix.SpecialLinearGroup (Fin 3) ℂ) :=
    ⟨fun γ => continuous_const_mul (ρ γ)⟩
  let _ : ∀ j, DistribMulAction S.Γ (Ptolemy.CosetChains 3 j) := fun j =>
    DistribMulAction.compHom _ ρ
  obtain ⟨ψ, η, hψ, hψ₀, hη, hR⟩ :=
    Ptolemy.exists_comparisonMap (n := 3) (by norm_num) Ptolemy.isPathConstant_chainDefect
  let Q := Ptolemy.cosetTuples (G := S.Γ) (n := 3) fun γ => ⟨ρ γ, fun _ => rfl⟩
  have hv : ∀ (γ : S.Γ) q,
      symSquareCoset (h.coord hΓ (γ • q)) = γ • symSquareCoset (h.coord hΓ q) := fun γ q =>
    symSquareCoset_coord_smul hΓ h γ q
  refine ((gaugeBalls hΓ h hT).tupleCycle_eq_value_push (IsCuspCoordinates.projMap S) Q
    (fun γ x hx => Subtype.ext (S.free γ.1 γ.2 x hx)) S.proj_isCoveringMap S.proj_surj
    (fun x y => S.proj_eq_iff_exists_apply_eq.trans
      ⟨fun ⟨γ, hγ, e⟩ => ⟨⟨γ⁻¹, S.Γ.inv_mem hγ⟩, e ▸ γ.symm_apply_apply y⟩,
        fun ⟨γ, e⟩ => ⟨γ.1⁻¹, S.Γ.inv_mem γ.2, e ▸ γ.1.symm_apply_apply x⟩⟩)
    (fun q => symSquareCoset (h.coord hΓ q)) hv F hF
    (fun A => ((A : Matrix.SpecialLinearGroup (Fin 3) ℂ) : Ptolemy.Coset 3)) hball
    (fun j γ => Ptolemy.CosetChains.boundary_smul 3 j (ρ γ))
    (Ptolemy.CosetChains.exists_boundary_eq 3)
    (Ptolemy.CosetChains.exists_boundary_eq_of_augmentation 3) (Ptolemy.CosetChains.ofChain 3)
    (fun j γ => Ptolemy.CosetChains.ofChain_smul 3 j (ρ γ))
    (Ptolemy.CosetChains.boundary_ofChain 3) (Ptolemy.CosetChains.point 3)
    (fun γ => Ptolemy.CosetChains.point_smul 3 (ρ γ)) (Ptolemy.CosetChains.augmentation_point 3)
    (Ptolemy.CosetChains.ofChain_zero_single 3)
    (Ptolemy.CosetChains.ofChain_succ_single_eq_zero 3) ψ
    ⟨fun j γ x => hψ.equivariant j (ρ γ) x, hψ.comm⟩ hψ₀ (Ptolemy.CosetChains.value 3)
    (fun γ => Ptolemy.CosetChains.value_smul 3 (ρ γ)) (Ptolemy.CosetChains.value_boundary 3)
    (fun x => ExtendedBloch.regulatorHom (Ptolemy.cosetClass x)) η (fun γ => hη (ρ γ)) hR
    σ (fun t => symSquareCoset ∘ fun i => h.coord hΓ (p t i)) ε pair
    (fun t => ⟨symSquareCoset_mem_cosetTuples (hd t), hoff t, fun i q hq => ?_⟩)
    hpair hsign (fun f => ?_) _ fun W _ _ _ => congrArg W
      (push_relativePart (IsCuspCoordinates.projMap S) 3 _)).trans
    (Ptolemy.CosetChains.value_ofChain 3 _)
  · obtain rfl : p t i = q := Sum.inr_injective ((hvert t i).symm.trans hq)
    rfl
  · obtain ⟨γ, hγ, hγp⟩ := hglue f
    refine ⟨γ, hγ, funext fun i => ?_⟩
    show γ • symSquareCoset (h.coord hΓ (p f.1 (f.2.succAbove i))) =
      symSquareCoset (h.coord hΓ (p (pair f).1 ((pair f).2.succAbove i)))
    rw [← hγp i, hv]

/-- **The regulators of the cosets of a cusped cycle are four times the integral of a gauge.** -/
theorem sum_regulatorHom_eq_four_mul_chernSimonsIntegral (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l c a b) {g : UpperHalfSpace → SL(2, ℂ)} (hg : S.IsGauge g)
    {T : ℝ} (hT : 2 ≤ T)
    (htri : ∀ (p : S.Cusp) (q : UpperHalfSpace), q ∈ h.above hΓ T p →
      (((h.coord hΓ p)⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    {T' : ℝ} (hT' : 2 ≤ T') (hTT' : 2 * T ≤ T')
    (σ : letI := cuspAction hΓ; ι → C(Splx 3, (gaugeBalls hΓ h hT').Hat))
    (p : ι → Fin 4 → S.Cusp) (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4)
    (hvert : letI := cuspAction hΓ;
      ∀ t i, σ t (stdSimplex.vertex i) = (gaugeBalls hΓ h hT').ideal (p t i))
    (hoff : letI := cuspAction hΓ; ∀ t u, (∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0) →
      σ t u ∈ range (gaugeBalls hΓ h hT').incl)
    (hsmooth : letI := cuspAction hΓ; ∀ t, IsSmoothOffVertices fun u => completedCoords (σ t u))
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : letI := cuspAction hΓ; ∀ f, ∃ γ : S.Γ,
      γ • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
          (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) ∧
        ∀ i, γ • p f.1 (f.2.succAbove i) = p (pair f).1 ((pair f).2.succAbove i))
    (hd : ∀ t i j, i < j → columnDet (h.coord hΓ (p t i)) (h.coord hΓ (p t j)) ≠ 0)
    {U : Set UpperHalfSpace}
    (hint : letI := cuspAction hΓ; ∀ f : ℂ × ℝ → ℂ, ContinuousOn f {y | 0 < y.2} →
      (∀ q, ∀ x ∈ (gaugeBalls hΓ h hT').ball q, f (coords x) = 0) →
      (∀ γ ∈ S.Γ, ∀ x, hyperbolicDensity f (γ x) = hyperbolicDensity f x) →
      ∫ y in coords '' U, f y =
        ∑ t, (ε t : ℂ) * simplexIntegral f fun u => completedCoords (σ t u)) :
    ∑ t, ε t • ExtendedBloch.regulatorHom
        (Ptolemy.cosetClass (symSquareCoset ∘ fun i => h.coord hΓ (p t i))) =
      ((4 * chernSimonsIntegral g U : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)) := by
  classical
  let _ := cuspAction hΓ
  obtain ⟨F, hF, hFball, hFsm, hFden⟩ := exists_correctedSquare hΓ h hg hT htri
  have hsub : ∀ q, ∀ x ∈ (gaugeBalls hΓ h hT').ball q, x ∈ h.above hΓ (2 * T) q := by
    rintro q _ ⟨u, hu, rfl⟩
    exact ⟨u, show 2 * T < u.t from hTT'.trans_lt hu, rfl⟩
  rw [sum_regulatorHom_eq_chainCocycle hΓ h hT' F hF
    (fun q x hx => hFball q x (hsub q x hx)) σ p ε pair hvert hoff hpair hsign hglue hd]
  obtain ⟨J, hJinv, hJball, hJ⟩ := exists_chainCocycle_push_eq
  set r := (gaugeBalls hΓ h hT').toRelative 3 (∑ t, single (σ t) (ε t)) with hr
  have hrsum : r = ∑ t, ε t • (gaugeBalls hΓ h hT').toRelative 3 (single (σ t) 1) := by
    simp [hr, map_sum, ← map_zsmul, smul_single]
  have hsm : ∀ τ ∈ (relativePart (gaugeBalls hΓ h hT') 3 r).support,
      Manifold.IsSmoothOnSimplex 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) 3 (coords ∘ τ) := fun τ hτ => by
    obtain ⟨hτB, hmem⟩ := exists_inl_of_mem_relativePart hτ
    rw [hrsum] at hmem
    obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hmem)
    exact isSmoothOnSimplex_of_mem_toRelative (hsmooth t) (fun i => ⟨_, hvert t i⟩)
      (τ := ⟨τ, hτB⟩) (Finsupp.support_smul ht)
  have hzero : J (sbdry _ 2 (push F 3 (relativePart (gaugeBalls hΓ h hT') 3 r))) = 0 := by
    have hJF : ∀ e : SChain UpperHalfSpace 2,
        J (push F 2 e) = linearCombination ℤ (fun τ => J (single (F.comp τ) 1)) e := fun e => by
      induction e using Finsupp.induction_linear with
      | zero => simp
      | add e e' he he' => simp [map_add, he, he']
      | single τ n =>
        rw [push_single, linearCombination_single, ← smul_single_one, map_zsmul]
    rw [← push_sbdry, hJF]
    refine map_sbdry_relativePart_eq_zero _ (fun γ τ => ?_) (fun q τ hτ => ?_) σ ε pair hpair
      hsign fun f => (hglue f).imp fun γ hγ => hγ.1
    · rw [← hJinv (squareRepresentation hΓ γ) (single (F.comp τ) 1), push_single]
      exact congrArg (fun e => J (single e 1)) (ContinuousMap.ext fun s => hF γ (τ s))
    · refine hJball (F.comp τ) (Ptolemy.symPowerRep 3 (h.coord hΓ q)) fun s => ?_
      exact QuotientGroup.eq.1 (hFball q _ (hsub q _ (hτ ⟨s, rfl⟩))).symm
  rw [hJ F hFsm _ hsm, hzero, add_zero]
  congr 1
  have hcont : ContinuousOn (chernSimonsDensity g) {y | 0 < y.2} :=
    continuousOn_chernSimonsDensity (hg.1.of_le (by simp))
  have hvanish : ∀ q, ∀ x ∈ (gaugeBalls hΓ h hT').ball q, chernSimonsDensity g (coords x) = 0 := by
    intro q x hx
    refine chernSimonsDensity_eq_zero_of_mem_above hΓ h hg htri (p := q) ?_
    obtain ⟨u, hu, rfl⟩ := hsub q x hx
    exact ⟨u, show T < u.t by linarith [show 2 * T < u.t from hu], rfl⟩
  have hval := hint (chernSimonsDensity g) hcont hvanish fun γ hγ x =>
    hyperbolicDensity_chernSimonsDensity_smul hg ⟨γ, hγ⟩ x
  rw [chernSimonsIntegral, show (fun q : UpperHalfSpace => (q.z, q.t)) '' U = coords '' U from rfl,
    hval, Finset.mul_sum]
  -- the pieces of one cell
  have hcell : ∀ τ : C(Splx 3, UpperHalfSpace),
      simplexIntegral (cubicDensity (squareMatrix F)) (coords ∘ τ) =
        4 * simplexIntegral (chernSimonsDensity g) (coords ∘ τ) := fun τ => by
    rw [simplexIntegral, simplexIntegral, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_affineSimplex fun x hx => ?_
    simp only [simplexPullback, simplexCoords, dif_pos hx]
    simp only [Function.comp_apply]
    rw [hFden (coords (τ (Manifold.affineSimplex.toStdSimplex ⟨x, hx⟩))) (t_pos _),
      Complex.real_smul, Complex.real_smul]
    ring
  rw [← linearCombination_apply, linearCombination_relativePart, hrsum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, linearCombination_apply,
    show (fun u => completedCoords (σ t u)) = completedCoords ∘ σ t from rfl,
    ← sum_simplexIntegral_toRelative (hsmooth t) (hoff t) (fun i => ⟨_, hvert t i⟩) hcont hvanish,
    zsmul_eq_mul, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases s with τ | q
  · simp only [Sum.elim_inl, hcell, zsmul_eq_mul]
    ring
  · simp

end VolumeConjecture.Expansion

end
