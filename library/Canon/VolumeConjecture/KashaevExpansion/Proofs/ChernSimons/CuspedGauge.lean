/-
The symmetric square of a gauge, corrected to be constant in cosets on the horoballs of the cusps.
-/
import Canon.Lemmas.Ptolemy.GenericTuple
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Conjugation
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Covariance
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedCorner
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.ExactDensity
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeBalls
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The corrected symmetric square of a gauge

Let a gauge `g` be triangular above the height `T` in the coordinate `C` of every parabolic fixed
point.  There the symmetric square of `g` is `σ₃ C` times the model of a cusp, and moving the two
parameters of the model gives a map `F` to `SL(3, ℂ)` that is equivariant, is equal to `σ₃ g` off
the horoballs of height `T` and lies in the coset of `σ₃ C` above `2 T`.  The cubic density of `F`
is everywhere four times the density of `g`, both being zero above `T`.

## Main definitions

* `VolumeConjecture.Expansion.squareMatrix`: a map to `SL(3, ℂ)` read in coordinates.

## Main results

* `VolumeConjecture.Expansion.chernSimonsDensity_eq_zero_of_mem_above`
* `VolumeConjecture.Expansion.exists_correctedSquare`
-/

noncomputable section

open Filter Topology Set Matrix
open scoped MatrixGroups Matrix.Norms.L2Operator ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure

/-- A map to `SL(3, ℂ)` read in the coordinates `(z, t)`, zero outside the half-space. -/
def squareMatrix (F : UpperHalfSpace → SpecialLinearGroup (Fin 3) ℂ) (y : ℂ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  if h : 0 < y.2 then (F (UpperHalfSpace.mk y.1 y.2 h)).1 else 0

/-- The value at the coordinates of a point. -/
theorem squareMatrix_coords (F : UpperHalfSpace → SpecialLinearGroup (Fin 3) ℂ)
    (q : UpperHalfSpace) : squareMatrix F (coords q) = (F q).1 :=
  dif_pos q.t_pos

/-- The value of a gauge at the coordinates of a point. -/
theorem gaugeMatrix_coords (g : UpperHalfSpace → SL(2, ℂ)) (q : UpperHalfSpace) :
    gaugeMatrix g (coords q) = (g q).1 := by
  rw [gaugeMatrix, gaugeEntries_coords]
  rfl

/-- The symmetric square does not see the sign. -/
theorem symPowerRep_three_neg (A : SL(2, ℂ)) :
    Ptolemy.symPowerRep 3 (-A) = Ptolemy.symPowerRep 3 A := by
  refine Subtype.ext ?_
  simp [coe_symPowerRep_three]

/-- The symmetric square of a translation is a shear. -/
theorem coe_symPowerRep_three_translationMatrix (w : ℂ) :
    (Ptolemy.symPowerRep 3 (translationMatrix w)).1 = shearSquare w := by
  rw [coe_symPowerRep_three, shearSquare_eq]
  simp [translationMatrix]

/-- The symmetric square of matrices is smooth. -/
theorem contDiff_symPowerExtension_three :
    ContDiff ℝ ∞ (Ptolemy.symPowerExtension 3 : Matrix (Fin 2) (Fin 2) ℂ →
      Matrix (Fin 3) (Fin 3) ℂ) := by
  have hcoeff : ∀ (p : MvPolynomial (Fin 2) ℂ) e, ContDiff ℝ ∞ fun A : Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.coeff e (Ptolemy.substitution A p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => exact fun e => by simp [Ptolemy.substitution, contDiff_const]
    | add p q hp hq =>
      intro e
      simp only [map_add, MvPolynomial.coeff_add]
      exact (hp e).add (hq e)
    | mul_X p i hp =>
      intro e
      have he : ∀ j k : Fin 2, ContDiff ℝ ∞ fun A : Matrix (Fin 2) (Fin 2) ℂ => A j k := fun j k =>
        (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ j k)).contDiff
      simp only [map_mul, MvPolynomial.coeff_mul]
      refine ContDiff.sum fun x _ => (hp x.1).mul ?_
      simp only [Ptolemy.substitution, MvPolynomial.aeval_X, Ptolemy.linearForm,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
      exact ContDiff.sum fun j _ => (he j i).mul contDiff_const
  rw [show (Ptolemy.symPowerExtension 3 : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 3) (Fin 3) ℂ) =
    fun A => ∑ i, ∑ j, Ptolemy.symPowerExtension 3 A i j • Matrix.single i j (1 : ℂ) from
      funext fun A => by
        conv_lhs => rw [Matrix.matrix_eq_sum_single (Ptolemy.symPowerExtension 3 A)]
        simp [Matrix.smul_single]]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hcoeff _ _).smul contDiff_const

/-- The cutoff: one up to the height `5 T / 4`, zero from `7 T / 4` on. -/
def cutoff (T t : ℝ) : ℝ :=
  1 - Real.smoothTransition (2 * (t / T - 5 / 4))

/-- The cutoff is one below. -/
theorem cutoff_of_le {T t : ℝ} (hT : 0 < T) (ht : t ≤ 5 / 4 * T) : cutoff T t = 1 := by
  rw [cutoff, Real.smoothTransition.zero_of_nonpos, sub_zero]
  have : t / T ≤ 5 / 4 := by rwa [div_le_iff₀ hT]
  linarith

/-- The cutoff is zero above. -/
theorem cutoff_of_two_mul_le {T t : ℝ} (hT : 0 < T) (ht : 2 * T ≤ t) : cutoff T t = 0 := by
  rw [cutoff, Real.smoothTransition.one_of_one_le, sub_self]
  have : 2 ≤ t / T := by rwa [le_div_iff₀ hT]
  linarith

/-- The cutoff is smooth. -/
theorem contDiff_cutoff (T : ℝ) : ContDiff ℝ ∞ (cutoff T) := by
  unfold cutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The model of a triangular value `b` at a point of height `t` above `z`. -/
def cuspCorrection (T : ℝ) (u : ℂ × ℝ) (b : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  cuspModel (cutoff T u.2 * (b 0 1 * b 0 0) + (1 - cutoff T u.2) * u.1) (cutoff T u.2) (b 0 0 ^ 2)

/-- The corrected symmetric square in the coordinate `C`. -/
def localSquare (C : SL(2, ℂ)) (T : ℝ) (g : UpperHalfSpace → SL(2, ℂ)) (q : UpperHalfSpace) :
    SpecialLinearGroup (Fin 3) ℂ :=
  Ptolemy.symPowerRep 3 C *
    ⟨cuspCorrection T (coords (moebius C⁻¹ q)) (C⁻¹ * g q).1, det_cuspModel _ _ _⟩

variable {C : SL(2, ℂ)} {T : ℝ} {g : UpperHalfSpace → SL(2, ℂ)}

/-- Up to the height `5 T / 4` nothing is changed. -/
theorem localSquare_eq_of_le (hT : 0 < T) {q : UpperHalfSpace}
    (hq : ((C⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (ht : (moebius C⁻¹ q).t ≤ 5 / 4 * T) :
    localSquare C T g q = Ptolemy.symPowerRep 3 (g q) := by
  have e : (⟨cuspCorrection T (coords (moebius C⁻¹ q)) (C⁻¹ * g q).1, det_cuspModel _ _ _⟩ :
      SpecialLinearGroup (Fin 3) ℂ) = Ptolemy.symPowerRep 3 (C⁻¹ * g q) := by
    refine Subtype.ext ?_
    rw [Ptolemy.coe_symPowerRep, symPowerExtension_three_eq_cuspModel hq]
    show cuspCorrection _ _ _ = _
    rw [cuspCorrection, coords_snd, cutoff_of_le hT ht]
    simp
  rw [localSquare, e, ← map_mul, mul_inv_cancel_left]

/-- From the height `2 T` on the values are in the coset of `σ₃ C`. -/
theorem mk_localSquare_of_two_mul_le (hT : 0 < T) {q : UpperHalfSpace}
    (ht : 2 * T ≤ (moebius C⁻¹ q).t) :
    (localSquare C T g q : Ptolemy.Coset 3) = symSquareCoset C := by
  refine QuotientGroup.eq.2 ?_
  have hcancel : ∀ A U : SpecialLinearGroup (Fin 3) ℂ, (A * U)⁻¹ * A = U⁻¹ := fun A U => by group
  refine Eq.mpr (congrArg (· ∈ Ptolemy.unipotentSubgroup 3) (hcancel _ _))
    (Subgroup.inv_mem _ ?_)
  have e : (⟨cuspCorrection T (coords (moebius C⁻¹ q)) (C⁻¹ * g q).1, det_cuspModel _ _ _⟩ :
      SpecialLinearGroup (Fin 3) ℂ).1 = shearSquare (moebius C⁻¹ q).z := by
    show cuspCorrection _ _ _ = _
    rw [cuspCorrection, coords_snd, cutoff_of_two_mul_le hT ht]
    simp [cuspModel, cornerPath_zero, cornerEmbed_one]
  refine (Ptolemy.mem_unipotentSubgroup_iff _).2 fun j hj i hij => ?_
  refine (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i ⟨j, hj⟩) e).trans ?_
  rw [shearSquare_eq]
  fin_cases i <;> interval_cases j <;> simp_all

/-- The local formula read in coordinates is smooth where the value is triangular. -/
theorem contDiffAt_localSquare (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
    {q : UpperHalfSpace} (hq : ((C⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ContDiffAt ℝ ∞ (squareMatrix (localSquare C T g)) (coords q) ∧
      cubicDensity (squareMatrix (localSquare C T g)) (coords q) = 0 := by
  set U : ℂ × ℝ → ℂ × ℝ := coordinateMap (moebius C⁻¹)
  set B : ℂ × ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun y => (C⁻¹).1 * gaugeMatrix g y
  have hopen : {x : ℂ × ℝ | 0 < x.2} ∈ 𝓝 (coords q) := isOpen_upperHalf.mem_nhds q.t_pos
  have hU : ContDiffAt ℝ ∞ U (coords q) := (contDiffOn_coordinateMap _).contDiffAt hopen
  have hb : ∀ i j, ContDiffAt ℝ ∞ (fun y => B y i j) (coords q) := fun i j => by
    have hij := fun l => (contDiff_apply_apply ℝ ℂ l j).contDiffAt.comp (coords q)
      (hg.contDiffAt hopen)
    simp only [B, Matrix.mul_apply, Fin.sum_univ_two]
    exact (contDiffAt_const.mul (hij 0)).add (contDiffAt_const.mul (hij 1))
  have hBq : B (coords q) = (C⁻¹ * g q).1 := by
    show (C⁻¹).1 * gaugeMatrix g (coords q) = _
    rw [gaugeMatrix_coords]
    rfl
  have hμ0 : B (coords q) 0 0 ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun h0 => ?_
    have := (C⁻¹ * g q).2
    rw [det_fin_two, hq, ← hBq, h0] at this
    simp at this
  set r : ℂ × ℝ → ℂ := fun y => (cutoff T (U y).2 : ℂ)
  have hr : ContDiffAt ℝ ∞ r (coords q) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((contDiff_cutoff T).contDiffAt.comp _ hU.snd)
  set ν : ℂ × ℝ → ℂ := fun y => r y * (B y 0 1 * B y 0 0) + (1 - r y) * (U y).1
  have hν : ContDiffAt ℝ ∞ ν (coords q) :=
    (hr.mul ((hb 0 1).mul (hb 0 0))).add ((contDiffAt_const.sub hr).mul hU.fst)
  have hμ : ContDiffAt ℝ ∞ (fun y => B y 0 0 ^ 2) (coords q) := (hb 0 0).pow 2
  have hM := contDiffAt_cuspModel hν hr hμ hμ0
  have hev : squareMatrix (localSquare C T g) =ᶠ[𝓝 (coords q)]
      fun y => (Ptolemy.symPowerRep 3 C).1 * cuspModel (ν y) (r y) (B y 0 0 ^ 2) := by
    filter_upwards [hopen] with y hy
    obtain ⟨p, rfl⟩ : ∃ p, coords p = y := ⟨UpperHalfSpace.mk y.1 y.2 hy, rfl⟩
    rw [squareMatrix_coords]
    simp only [ν, r, B, U, coordinateMap_coords, gaugeMatrix_coords]
    rfl
  refine ⟨(contDiffAt_const.mul hM).congr_of_eventuallyEq hev, ?_⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  rw [cubicDensity_congr hev, cubicDensity, leftLog_const_mul (Ptolemy.symPowerRep 3 C).2
    (hM.differentiableAt hn)]
  exact cubicDensity_cuspModel_eq_zero (hν.differentiableAt hn) (hr.differentiableAt hn)
    (hμ.differentiableAt hn) hμ0

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {c : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The height in the coordinate of a point above a height exceeds it. -/
theorem lt_t_of_mem_above {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l c a b} {p : S.Cusp}
    {q : UpperHalfSpace} (hq : q ∈ h.above hΓ T p) : T < (moebius (h.coord hΓ p)⁻¹ q).t := by
  obtain ⟨u, hu, rfl⟩ := hq
  show T < ((h.coord hΓ p)⁻¹ • h.coord hΓ p • u).t
  rwa [inv_smul_smul]

/-- Above the height of triangularity the density of the gauge is zero. -/
theorem chernSimonsDensity_eq_zero_of_mem_above (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l c a b) (hg : S.IsGauge g)
    (htri : ∀ (p : S.Cusp) (q : UpperHalfSpace), q ∈ h.above hΓ T p →
      (((h.coord hΓ p)⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    {p : S.Cusp} {q : UpperHalfSpace} (hq : q ∈ h.above hΓ T p) :
    chernSimonsDensity g (coords q) = 0 := by
  refine chernSimonsDensity_eq_zero_of_coset q.t_pos
    ((hg.1.contDiffAt (isOpen_upperHalf.mem_nhds q.t_pos)).differentiableAt (by simp))
    ((h.coord hΓ p)⁻¹).1 ((h.coord hΓ p)⁻¹).2 ?_
  rw [← map_coords_nhds q, eventually_map]
  filter_upwards [(h.isOpen_above hΓ T p).mem_nhds hq] with x hx
  rw [gaugeEntries_coords]
  exact htri p x hx

open Classical in
/-- The corrected symmetric square. -/
def correctedSquare (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l c a b) (T : ℝ)
    (g : UpperHalfSpace → SL(2, ℂ)) (q : UpperHalfSpace) : SpecialLinearGroup (Fin 3) ℂ :=
  if hq : ∃ p, q ∈ h.above hΓ T p then localSquare (h.coord hΓ hq.choose) T g q
  else Ptolemy.symPowerRep 3 (g q)

/-- The correction at a point above `T` is the one of its parabolic fixed point. -/
theorem correctedSquare_of_mem {hΓ : S.IsOriented} {h : S.IsCuspCoordinates m l c a b}
    (hT : 1 ≤ T) {p : S.Cusp} {q : UpperHalfSpace} (hq : q ∈ h.above hΓ T p) :
    correctedSquare hΓ h T g q = localSquare (h.coord hΓ p) T g q := by
  have hex : ∃ p, q ∈ h.above hΓ T p := ⟨p, hq⟩
  rw [correctedSquare, dif_pos hex, h.eq_of_mem_above hΓ hT hT hex.choose_spec hq]

/-- **The corrected square is equivariant.** -/
theorem correctedSquare_smul (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l c a b)
    (hg : S.IsGauge g) (hT1 : 1 ≤ T)
    (htri : ∀ (p : S.Cusp) (q : UpperHalfSpace), q ∈ h.above hΓ T p →
      (((h.coord hΓ p)⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (γ : S.Γ) (q : UpperHalfSpace) :
    correctedSquare hΓ h T g (γ • q) =
      Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ) * correctedSquare hΓ h T g q := by
  let _ := cuspAction hΓ
  set L := (lift hΓ).toFun γ
  have hmg : moebius (g (γ • q)) = moebius (L * g q) := by
    rw [map_mul, moebius_lift]
    exact hg.2.1 γ.1 γ.2 q
  have hgg : g (γ • q) = L * g q ∨ g (γ • q) = -(L * g q) := eq_or_eq_neg_of_moebius_eq hmg
  by_cases hex : ∃ p, q ∈ h.above hΓ T p
  · obtain ⟨p, hp⟩ := hex
    have hp' : γ • q ∈ h.above hΓ T (γ • p) := (h.smul_mem_above hΓ T γ p q).2 hp
    rw [correctedSquare_of_mem hT1 hp, correctedSquare_of_mem hT1 hp']
    obtain ⟨w, hw⟩ := exists_coord_smul_eq hΓ h γ p
    set C := h.coord hΓ p
    set C' := h.coord hΓ (γ • p)
    have hC : Ptolemy.symPowerRep 3 L * Ptolemy.symPowerRep 3 C =
        Ptolemy.symPowerRep 3 C' * Ptolemy.symPowerRep 3 (translationMatrix w) := by
      rcases hw with e | e <;> rw [← map_mul, ← map_mul, e]
      exact symPowerRep_three_neg _
    have hinv : C'⁻¹ * L = translationMatrix w * C⁻¹ ∨
        C'⁻¹ * L = -(translationMatrix w * C⁻¹) := by
      rcases hw with e | e
      · left
        rw [show L = L * C * C⁻¹ by group, e]
        group
      · right
        rw [show L = L * C * C⁻¹ by group, e, neg_mul, mul_neg]
        congr 1
        group
    have hu : moebius C'⁻¹ (γ • q) = moebius (translationMatrix w) (moebius C⁻¹ q) := by
      rw [← moebius_lift_apply hΓ γ q]
      show C'⁻¹ • L • q = translationMatrix w • C⁻¹ • q
      rw [← mul_smul, ← mul_smul]
      rcases hinv with e | e
      · rw [e]
      · rw [e]
        exact DFunLike.congr_fun (moebius_neg _) q
    have hb : C'⁻¹ * g (γ • q) = translationMatrix w * (C⁻¹ * g q) ∨
        C'⁻¹ * g (γ • q) = -(translationMatrix w * (C⁻¹ * g q)) := by
      rcases hgg with eg | eg <;> rcases hinv with e | e <;>
        rw [eg] <;> simp only [mul_neg, ← mul_assoc, e, neg_mul, neg_neg, or_true, true_or]
    have htz : moebius (translationMatrix w) (moebius C⁻¹ q) =
        UpperHalfSpace.shift w (moebius C⁻¹ q) := by
      rw [moebius_translationMatrix]
      rfl
    have hB : (C⁻¹ * g q).1 1 0 = 0 := htri p q hp
    have hcorr : cuspCorrection T (coords (moebius C'⁻¹ (γ • q))) (C'⁻¹ * g (γ • q)).1 =
        shearSquare w * cuspCorrection T (coords (moebius C⁻¹ q)) (C⁻¹ * g q).1 := by
      have hd := (C⁻¹ * g q).2
      rw [det_fin_two, hB, mul_zero, sub_zero] at hd
      rw [hu, htz, cuspCorrection, cuspCorrection, ← cuspModel_add]
      have he : ∀ s : ℂ, s * s = 1 → ∀ B B₀ : Matrix (Fin 2) (Fin 2) ℂ, B₀ 1 0 = 0 →
          B₀ 0 0 * B₀ 1 1 = 1 → B = s • ((translationMatrix w).1 * B₀) →
          B 0 1 * B 0 0 = w + B₀ 0 1 * B₀ 0 0 ∧ B 0 0 ^ 2 = B₀ 0 0 ^ 2 := by
        rintro s hs B B₀ h10 hd₀ rfl
        simp only [translationMatrix, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, h10,
          smul_eq_mul]
        simp
        constructor
        · linear_combination (B₀ 0 1 * B₀ 0 0 + w * (B₀ 0 0 * B₀ 1 1)) * hs + w * hd₀
        · linear_combination (B₀ 0 0 ^ 2) * hs
      obtain ⟨h1, h2⟩ := hb.elim
        (fun e => he 1 (by ring) _ _ hB hd ((congrArg Subtype.val e).trans (one_smul _ _).symm))
        (fun e => he (-1) (by ring) _ _ hB hd
          ((congrArg Subtype.val e).trans (neg_one_smul _ _).symm))
      rw [h1, h2]
      rw [show coords (UpperHalfSpace.shift w (moebius C⁻¹ q)) =
        ((moebius C⁻¹ q).z + w, (moebius C⁻¹ q).t) from rfl]
      simp only [coords_fst, coords_snd]
      congr 1
      ring
    refine Subtype.ext ?_
    show (Ptolemy.symPowerRep 3 C').1 * cuspCorrection _ _ _ =
      (Ptolemy.symPowerRep 3 L).1 * ((Ptolemy.symPowerRep 3 C).1 * cuspCorrection _ _ _)
    rw [hcorr, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * cuspCorrection _ _ _) ?_
    rw [← coe_symPowerRep_three_translationMatrix]
    have hval : ∀ A B A' B' : SpecialLinearGroup (Fin 3) ℂ, A * B = A' * B' →
        A'.1 * B'.1 = A.1 * B.1 := fun A B A' B' e => (congrArg Subtype.val e).symm
    exact hval _ _ _ _ hC
  · have hex' : ¬ ∃ p, γ • q ∈ h.above hΓ T p := fun ⟨p, hp⟩ =>
      hex ⟨γ⁻¹ • p, (h.smul_mem_above hΓ T γ (γ⁻¹ • p) q).1 (by rwa [smul_inv_smul])⟩
    rw [correctedSquare, correctedSquare, dif_neg hex, dif_neg hex', ← map_mul]
    rcases hgg with e | e <;> rw [e]
    exact symPowerRep_three_neg _

/-- **The corrected symmetric square of a gauge.** -/
theorem exists_correctedSquare (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l c a b)
    (hg : S.IsGauge g) (hT : 2 ≤ T)
    (htri : ∀ (p : S.Cusp) (q : UpperHalfSpace), q ∈ h.above hΓ T p →
      (((h.coord hΓ p)⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) :
    ∃ F : C(UpperHalfSpace, SpecialLinearGroup (Fin 3) ℂ),
      (∀ (γ : S.Γ) q, F (γ • q) = Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ) * F q) ∧
      (∀ p, ∀ q ∈ h.above hΓ (2 * T) p,
        (F q : Ptolemy.Coset 3) = symSquareCoset (h.coord hΓ p)) ∧
      ContDiffOn ℝ ∞ (squareMatrix F) {y | 0 < y.2} ∧
      ∀ y : ℂ × ℝ, 0 < y.2 → cubicDensity (squareMatrix F) y = 4 * chernSimonsDensity g y := by
  have hT1 : 1 ≤ T := one_le_two.trans hT
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  set F₀ := correctedSquare hΓ h T g with hF₀
  -- off the horoballs nothing is changed nearby
  have hfar : ∀ q, (¬ ∃ p, q ∈ h.above hΓ T p) →
      ∀ᶠ x in 𝓝 q, F₀ x = Ptolemy.symPowerRep 3 (g x) := by
    intro q hq
    filter_upwards [Metric.ball_mem_nhds q (Real.log_pos (by norm_num : (1 : ℝ) < 5 / 4))] with x hx
    by_cases hex : ∃ p, x ∈ h.above hΓ T p
    · obtain ⟨p, hp⟩ := hex
      rw [hF₀, correctedSquare_of_mem hT1 hp]
      refine localSquare_eq_of_le hT0 (htri p x hp) (le_of_not_gt fun hlt => hq ⟨p, ?_⟩)
      refine ⟨moebius (h.coord hΓ p)⁻¹ q, ?_, ?_⟩
      · have h1 := t_le_mul_exp_dist (moebius (h.coord hΓ p)⁻¹ x) (moebius (h.coord hΓ p)⁻¹ q)
        rw [(moebius (h.coord hΓ p)⁻¹).dist_eq] at h1
        have h2 : Real.exp (dist x q) < 5 / 4 := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
          exact Real.exp_lt_exp.2 hx
        have h3 := (moebius (h.coord hΓ p)⁻¹ q).t_pos
        show T < _
        nlinarith
      · show h.coord hΓ p • ((h.coord hΓ p)⁻¹ • q) = q
        exact smul_inv_smul _ _
    · rw [hF₀, correctedSquare, dif_neg hex]
  have hnear : ∀ p q, q ∈ h.above hΓ T p →
      ∀ᶠ x in 𝓝 q, F₀ x = localSquare (h.coord hΓ p) T g x := fun p q hq => by
    filter_upwards [(h.isOpen_above hΓ T p).mem_nhds hq] with x hx
    exact correctedSquare_of_mem hT1 hx
  have hread : ∀ (G : UpperHalfSpace → SpecialLinearGroup (Fin 3) ℂ) q,
      (∀ᶠ x in 𝓝 q, F₀ x = G x) → squareMatrix F₀ =ᶠ[𝓝 (coords q)] squareMatrix G := by
    intro G q hev
    rw [EventuallyEq, ← map_coords_nhds q, eventually_map]
    filter_upwards [hev] with x hx
    rw [squareMatrix_coords, squareMatrix_coords, hx]
  have hfarM : ∀ q : UpperHalfSpace,
      squareMatrix (fun x => Ptolemy.symPowerRep 3 (g x)) =ᶠ[𝓝 (coords q)]
        fun y => Ptolemy.symPowerExtension 3 (gaugeMatrix g y) := fun q => by
    rw [EventuallyEq, ← map_coords_nhds q, eventually_map]
    filter_upwards with x
    rw [squareMatrix_coords, gaugeMatrix_coords, Ptolemy.coe_symPowerRep]
  have hgM : ∀ q : UpperHalfSpace, ContDiffAt ℝ ∞ (gaugeMatrix g) (coords q) := fun q =>
    ofEntries.contDiff.contDiffAt.comp _ (hg.1.contDiffAt (isOpen_upperHalf.mem_nhds q.t_pos))
  have hlocal : ∀ q : UpperHalfSpace, ContDiffAt ℝ ∞ (squareMatrix F₀) (coords q) ∧
      cubicDensity (squareMatrix F₀) (coords q) = 4 * chernSimonsDensity g (coords q) := by
    intro q
    by_cases hex : ∃ p, q ∈ h.above hΓ T p
    · obtain ⟨p, hp⟩ := hex
      obtain ⟨hs, hd⟩ := contDiffAt_localSquare (T := T) hg.1 (htri p q hp)
      have hev := hread _ q (hnear p q hp)
      exact ⟨hs.congr_of_eventuallyEq hev, by
        rw [cubicDensity_congr hev, hd, chernSimonsDensity_eq_zero_of_mem_above hΓ h hg htri hp,
          mul_zero]⟩
    · have hev := (hread _ q (hfar q hex)).trans (hfarM q)
      refine ⟨?_, ?_⟩
      · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        exact (contDiff_symPowerExtension_three.contDiffAt).comp _ (hgM q)
      · rw [cubicDensity_congr hev, cubicDensity_symPowerExtension_three (x := coords q) g q.t_pos
          ((hg.1.contDiffAt (isOpen_upperHalf.mem_nhds q.t_pos)).differentiableAt (by simp))]
  have hon : ∀ y : ℂ × ℝ, 0 < y.2 → ∃ q : UpperHalfSpace, coords q = y := fun y hy =>
    ⟨UpperHalfSpace.mk y.1 y.2 hy, rfl⟩
  have hsm : ContDiffOn ℝ ∞ (squareMatrix F₀) {y | 0 < y.2} := fun y hy => by
    obtain ⟨q, rfl⟩ := hon y hy
    exact (hlocal q).1.contDiffWithinAt
  have hcont : Continuous F₀ := by
    refine Continuous.subtype_mk
      ((hsm.continuousOn.comp_continuous continuous_coords fun q => q.t_pos).congr fun q => ?_) _
    exact squareMatrix_coords F₀ q
  refine ⟨⟨F₀, hcont⟩, fun γ q => ?_, fun p q hq => ?_, hsm, fun y hy => ?_⟩
  · exact correctedSquare_smul hΓ h hg hT1 htri γ q
  · have ht := lt_t_of_mem_above hq
    have hp : q ∈ h.above hΓ T p := by
      obtain ⟨u, hu, rfl⟩ := hq
      exact ⟨u, show T < u.t by linarith [show 2 * T < u.t from hu], rfl⟩
    show (F₀ q : Ptolemy.Coset 3) = _
    rw [hF₀, correctedSquare_of_mem hT1 hp]
    exact mk_localSquare_of_two_mul_le hT0 ht.le
  · obtain ⟨q, rfl⟩ := hon y hy
    exact (hlocal q).2

end VolumeConjecture.Expansion

end
