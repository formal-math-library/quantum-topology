/-
Moves between the model diagrams of the shell.
-/
import Canon.Sutured.DiagramMove
import Canon.Sutured.Models.ShellDiagram

/-!
# Moves between diagrams of the shell

All the diagrams `Sutured.Shell.diagram a b` are isotopic, as the parameters can be varied
linearly.  The crossed ones are admissible, so an isotopy between two of them is an admissible
move, while none leads to a parallel one.  The half turn of the shell about its axis carries the
crossed diagram of slope `a` onto that of slope `-a`, while no diffeomorphism carries a crossed
diagram onto a parallel one.

## Main results

* `Sutured.Shell.isIsotopy_diagram`, `Sutured.Shell.isAdmissibleMove_crossed`.
* `Sutured.Shell.areDiffeomorphic_half_turn`, `Sutured.Shell.not_areDiffeomorphic_parallel`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Sutured.Shell

attribute [local instance] finrank_real_complex_fact'

/-- Any two diagrams of the family are isotopic. -/
theorem isIsotopy_diagram {a b a' b' : ℝ} (h : |a| ≠ |b|) (h' : |a'| ≠ |b'|) :
    BalancedDiagram.IsIsotopy (diagram a b h) (diagram a' b' h') := by
  have key : ∀ c d c' d' : ℝ, Manifold3.IsCircleIsotopy (range equator) ∅
      (fun _ : Fin 1 => equator ∘ equatorCircle c d)
      (fun _ : Fin 1 => equator ∘ equatorCircle c' d') := fun c d c' d' => by
    refine ⟨fun _ p => equator (equatorCircle ((1 - (p.1 : ℝ)) * c + (p.1 : ℝ) * c')
      ((1 - (p.1 : ℝ)) * d + (p.1 : ℝ) * d') p.2), fun _ => ?_, fun _ => by simp [Function.comp_def],
      fun _ => by simp [Function.comp_def], fun t => ⟨fun _ => ⟨?_, ?_⟩, ?_⟩⟩
    · refine contMDiff_equator.continuous.comp (Continuous.subtype_mk ?_ _)
      unfold graphCircle
      fun_prop
    · exact isEmbedding_equator.comp (isSmoothEmbedding_equatorCircle
        ((1 - (t : ℝ)) * c + (t : ℝ) * c') ((1 - (t : ℝ)) * d + (t : ℝ) * d')).isEmbedding
    · rintro _ ⟨z, rfl⟩
      exact ⟨mem_range_self _, notMem_empty _⟩
    · exact fun i j hij => absurd (Subsingleton.elim i j) hij
  exact ⟨rfl, rfl, key _ _ _ _, key _ _ _ _⟩

/-- An isotopy between crossed diagrams is an admissible move. -/
theorem isAdmissibleMove_crossed {a a' : ℝ} (h : |a| ≠ |(0 : ℝ)|) (h' : |a'| ≠ |(0 : ℝ)|) :
    BalancedDiagram.IsAdmissibleMove (diagram a 0 h) (diagram a' 0 h') :=
  ⟨isAdmissible_crossed, isAdmissible_crossed, Or.inl (isIsotopy_diagram h h')⟩

/-- No admissible move leads to a diagram with parallel circles. -/
theorem not_isAdmissibleMove_parallel (D : BalancedDiagram sutures) {b : ℝ} (hb : 0 < b)
    {h : |(0 : ℝ)| ≠ |b|} : ¬ BalancedDiagram.IsAdmissibleMove D (diagram 0 b h) :=
  fun hm => not_isAdmissible_parallel hb hm.2.1

/-- A point of space turned by the angle `θ` about the axis. -/
def spinPoint (θ : ℝ) (x : Space) : Space :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]

/-- Turning does not change norms. -/
theorem norm_spinPoint (θ : ℝ) (x : Space) : ‖spinPoint θ x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [spinPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- A turned point of the shell is in the shell. -/
theorem spinPoint_mem (θ : ℝ) (p : Shell) : spinPoint θ p.val ∈ carrier := by
  show 0 ≤ gauge _
  refine le_of_le_of_eq (show (0 : ℝ) ≤ gauge p.val from p.2) ?_
  simp [gauge, level, norm_spinPoint]

/-- Turning by `φ` and then by `θ` is turning by `θ + φ`. -/
theorem spinPoint_spinPoint (θ φ : ℝ) (x : Space) :
    spinPoint θ (spinPoint φ x) = spinPoint (θ + φ) x := by
  ext i
  fin_cases i <;> simp [spinPoint, Real.cos_add, Real.sin_add] <;> ring

/-- Turning by the angle zero is the identity. -/
theorem spinPoint_zero (x : Space) : spinPoint 0 x = x := by
  ext i
  fin_cases i <;> simp [spinPoint]

/-- Turning is smooth in the angle and the point together. -/
theorem contDiff_spinPoint : ContDiff ℝ ∞ fun a : ℝ × Space => spinPoint a.1 a.2 := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun a : ℝ × Space => a.2 i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun i => ?_
  have hc : ContDiff ℝ ∞ fun a : ℝ × Space => Real.cos a.1 := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun a : ℝ × Space => Real.sin a.1 := Real.contDiff_sin.comp contDiff_fst
  fin_cases i
  · simpa [spinPoint] using (hc.mul (h 0)).sub (hs.mul (h 1))
  · simpa [spinPoint] using (hs.mul (h 0)).add (hc.mul (h 1))
  · simpa [spinPoint] using h 2

/-- The turn of the shell by the angle `θ` about its axis. -/
def spin (θ : ℝ) : Shell ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ Shell where
  toFun p := mk (spinPoint θ p.val) (spinPoint_mem θ p)
  invFun p := mk (spinPoint (-θ) p.val) (spinPoint_mem (-θ) p)
  left_inv p := Shell.ext (by simp [spinPoint_spinPoint, spinPoint_zero])
  right_inv p := Shell.ext (by simp [spinPoint_spinPoint, spinPoint_zero])
  contMDiff_toFun := contMDiff_mk
    ((contDiff_spinPoint.comp (contDiff_const.prodMk contDiff_id)).comp_contMDiff contMDiff_val)
  contMDiff_invFun := contMDiff_mk
    ((contDiff_spinPoint.comp (contDiff_const.prodMk contDiff_id)).comp_contMDiff contMDiff_val)

/-- The underlying point of a turned point. -/
theorem val_spin (θ : ℝ) (p : Shell) : (spin θ p).val = spinPoint θ p.val := rfl

/-- A set kept by every turn is carried onto itself. -/
theorem image_spin_eq {s : Set Shell} (hs : ∀ θ, ∀ p ∈ s, spin θ p ∈ s) (θ : ℝ) :
    spin θ '' s = s :=
  subset_antisymm (image_subset_iff.2 (hs θ)) fun p hp =>
    ⟨spin (-θ) p, hs (-θ) p hp, Shell.ext (by
      rw [val_spin, val_spin, spinPoint_spinPoint, add_neg_cancel, spinPoint_zero])⟩

/-- The sutures, as sets, are kept by the turns. -/
theorem image_spin_suture (θ : ℝ) (i : Fin 2) :
    spin θ '' range (sutures.suture i) = range (sutures.suture i) := by
  refine image_spin_eq (fun φ p hp => ?_) θ
  obtain ⟨z, rfl⟩ := hp
  refine ⟨z * Circle.exp (side i * φ), Shell.ext ?_⟩
  rw [val_spin, suture_sutures_val, suture_sutures_val]
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [spinPoint, side, radius, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The turns keep the boundary and the latitude. -/
theorem spin_mem_iff (θ : ℝ) (p : Shell) :
    (spin θ p ∈ (𝓡∂ 3).boundary Shell ↔ p ∈ (𝓡∂ 3).boundary Shell) ∧
      latitude (spin θ p) = latitude p := by
  refine ⟨?_, ?_⟩
  · simp only [mem_boundary_iff, val_spin, level, norm_spinPoint]
  · rw [latitude, latitude, val_spin, norm_spinPoint]
    simp [spinPoint]

/-- Turning the parameter of the annulus turns its point. -/
theorem spin_equator (θ : ℝ) (w w' : Equator)
    (h : (w' : ℂ) = Complex.exp (θ * Complex.I) * w) : spin θ (equator w) = equator w' := by
  refine Shell.ext ?_
  have hn : Complex.normSq (w' : ℂ) = Complex.normSq (w : ℂ) := by
    rw [h, map_mul, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  rw [val_spin, val_equator, val_equator, equatorPoint, equatorPoint, hn, flat_apply, flat_apply, h]
  ext i
  fin_cases i <;>
    simp [spinPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.mul_re, Complex.mul_im] <;> ring

/-- The half turn carries the circle of slope `c` through `± i` onto that of slope `-c`. -/
theorem spin_pi_circle (c : ℝ) :
    spin Real.pi '' range (equator ∘ equatorCircle c 0) =
      range (equator ∘ equatorCircle (-c) 0) := by
  have h : ∀ c z, spin Real.pi (equator (equatorCircle c 0 z)) =
      equator (equatorCircle (-c) 0 (z * Circle.exp Real.pi)) := fun c z => by
    refine spin_equator _ _ _ ?_
    simp only [coe_equatorCircle, graphCircle, Circle.coe_mul, Circle.coe_exp,
      Complex.exp_pi_mul_I]
    simp
  ext q
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, (h c z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨_, mem_range_self (z * (Circle.exp Real.pi)⁻¹), ?_⟩
    rw [Function.comp_apply, h, inv_mul_cancel_right]
    rfl

/-- The half turn, reached through turns, makes the crossed diagrams of slopes `a` and `-a`
diffeomorphic. -/
theorem areDiffeomorphic_half_turn {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) (h' : |-a| ≠ |(0 : ℝ)|) :
    BalancedDiagram.AreDiffeomorphic (diagram a 0 h) (diagram (-a) 0 h') := by
  refine ⟨fun τ => spin (τ * Real.pi), ?_, fun q => Shell.ext ?_, fun τ => ⟨?_, ?_, ?_⟩, ?_, rfl,
    Equiv.refl _, Equiv.refl _, fun i => ⟨?_, ?_⟩⟩
  · refine contMDiff_mk ?_
    have ht : ContDiff ℝ ∞ fun t : ℝ => t * Real.pi := contDiff_id.mul contDiff_const
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun a : ℝ × Shell => a.1 * Real.pi :=
      ht.comp_contMDiff contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, Space) ∞ fun a : ℝ × Shell => a.2.val :=
      contMDiff_val.comp contMDiff_snd
    show ContMDiff _ _ _ fun a : ℝ × Shell => spinPoint (a.1 * Real.pi) a.2.val
    exact ContDiff.comp_contMDiff (g := fun a : ℝ × Space => spinPoint a.1 a.2)
      (f := fun a : ℝ × Shell => (a.1 * Real.pi, a.2.val)) contDiff_spinPoint (h1.prodMk_space h2)
  · rw [val_spin, zero_mul, spinPoint_zero]
  · refine image_spin_eq (fun φ p hp => ?_) _
    rwa [mem_rPlus_sutures, (spin_mem_iff φ p).1, (spin_mem_iff φ p).2, ← mem_rPlus_sutures]
  · refine image_spin_eq (fun φ p hp => ?_) _
    rwa [mem_rMinus_sutures, (spin_mem_iff φ p).1, (spin_mem_iff φ p).2, ← mem_rMinus_sutures]
  · exact fun i => image_spin_suture _ i
  · show spin (1 * Real.pi) '' range equator = range equator
    refine image_spin_eq (fun φ p hp => ?_) _
    obtain ⟨w, rfl⟩ := hp
    exact ⟨⟨Complex.exp (φ * Complex.I) * w, mul_ne_zero (Complex.exp_ne_zero _) w.ne_zero⟩,
      (spin_equator φ w _ rfl).symm⟩
  · show spin (1 * Real.pi) '' range (equator ∘ equatorCircle a 0) = _
    rw [one_mul, spin_pi_circle]
    rfl
  · show spin (1 * Real.pi) '' range (equator ∘ equatorCircle (-a) (-0)) =
      range (equator ∘ equatorCircle (- -a) (-0))
    rw [one_mul, neg_zero, spin_pi_circle]

/-- The half turn does not fix the lower circle: the two diagrams are different. -/
theorem range_lowerInM_ne {a : ℝ} (h : |a| ≠ |(0 : ℝ)|) (h' : |-a| ≠ |(0 : ℝ)|) :
    range ((diagram a 0 h).lowerInM (0 : Fin 1)) ≠
      range ((diagram (-a) 0 h').lowerInM (0 : Fin 1)) := fun he => by
  have hm : equator (equatorCircle a 0 1) ∈
      range ((diagram (-a) 0 h').lowerInM (0 : Fin 1)) := he ▸ mem_range_self (1 : Circle)
  obtain ⟨z, hz⟩ := hm
  have hmem : equatorCircle a 0 1 ∈ range (equatorCircle (-a) 0) :=
    ⟨z, isEmbedding_equator.injective hz⟩
  rw [mem_range_equatorCircle, coe_equatorCircle, logRadius_graphCircle, cosArg_graphCircle] at hmem
  simp at hmem
  exact h (by rw [show a = 0 by linarith])

/-- A crossed diagram is not diffeomorphic to a parallel one: only in the first do the lower and
the upper circle meet. -/
theorem not_areDiffeomorphic_parallel {a b : ℝ} (h : |a| ≠ |(0 : ℝ)|) (h' : |(0 : ℝ)| ≠ |b|) :
    ¬ BalancedDiagram.AreDiffeomorphic (diagram a 0 h) (diagram 0 b h') := by
  rintro ⟨H, -, -, -, -, hsize, σ, τ, hc⟩
  obtain ⟨hl, hu⟩ := hc (0 : Fin 1)
  change H 1 '' range (equator ∘ equatorCircle a 0) = range (equator ∘ equatorCircle 0 b) at hl
  change H 1 '' range (equator ∘ equatorCircle (-a) (-0)) =
    range (equator ∘ equatorCircle (-0) (-b)) at hu
  have hI : ∀ c : ℝ, equatorCircle c 0 (Circle.exp (Real.pi / 2)) =
      equatorCircle 0 0 (Circle.exp (Real.pi / 2)) := fun c => Subtype.ext (by
    simp [coe_equatorCircle, graphCircle, Circle.coe_exp])
  set q := H 1 (equator (equatorCircle a 0 (Circle.exp (Real.pi / 2))))
  have h1 : q ∈ range (equator ∘ equatorCircle 0 b) :=
    hl ▸ mem_image_of_mem (H 1) (mem_range_self _)
  have h2 : q ∈ range (equator ∘ equatorCircle (-0) (-b)) := by
    refine hu ▸ mem_image_of_mem (H 1) ⟨Circle.exp (Real.pi / 2), ?_⟩
    rw [Function.comp_apply, neg_zero, hI, hI a]
  obtain ⟨z, hz⟩ := h1
  obtain ⟨z', hz'⟩ := h2
  have he : equatorCircle 0 b z = equatorCircle (-0) (-b) z' :=
    isEmbedding_equator.injective (hz.trans hz'.symm)
  refine h' ?_
  rw [show b = 0 by simpa using (equatorCircle_eq_neg he).2]

end Sutured.Shell
