import Canon.Lemmas.HeegaardFloer.PlaneModel
import Canon.Lemmas.HeegaardFloer.Winding
import Canon.Published2.TorusRotation

/-!
# Tests for the rotation of the tangent spaces of a torus

Along the unit circle of the plane the tangent line makes two half turns, and along the real axis
none. The Maslov index of a Whitney disk is the sum of the rotations along its two sides and of the
angles at its corners.
-/

namespace Published2.TorusRotationSanity

open HeegaardFloer HeegaardFloer.PlaneModel Complex Metric
open scoped Manifold Real

section Disk

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S] {d : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Property. Along an arc of the boundary of a disk the rotation is the increase of a boundary
angle. -/
theorem hasTorusRotation_arc_iff {q : (Fin d → S) → X} {c : Fin d → Set S}
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ r : ℝ} :
    HasTorusRotation q c (fun t => diskExtension u (exp (t * I))) (fun t => Ψ (exp (t * I))) t₀ t₁ r ↔
      ∃ ϑ, IsBoundaryAngle q c u Ψ t₀ t₁ ϑ ∧ ϑ t₁ - ϑ t₀ = r := by
  refine exists_congr fun ϑ => ?_
  rw [IsBoundaryAngle, and_assoc, and_congr_right_iff]
  refine fun _ => and_comm.trans (and_congr_left fun _ => ⟨fun h => ?_, ?_⟩)
  · choose! P τ D h using h
    exact ⟨P, τ, D, h⟩
  · rintro ⟨P, τ, D, h⟩ t ht
    exact ⟨P t, τ t, D t, h t ht⟩

/-- Property. The Maslov index of a Whitney disk, in units of `2 π`: the rotations along its two
sides and twice the difference of its corner angles. -/
theorem hasMaslovIndex_iff {q : (Fin d → S) → X} {a b : Fin d → Set S} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} : HasMaslovIndex q a b x y u μ ↔
      ∃ (Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) (r s Θx Θy : ℝ), IsTrivialization u Ψ ∧
        HasTorusRotation q a (fun t => diskExtension u (exp (t * I))) (fun t => Ψ (exp (t * I)))
          (-(π / 2)) (π / 2) r ∧
        HasTorusRotation q b (fun t => diskExtension u (exp (t * I))) (fun t => Ψ (exp (t * I)))
          (π / 2) (3 * π / 2) s ∧
        IsCornerAngle q a b x Θx ∧ IsCornerAngle q a b y Θy ∧ 2 * π * μ = r + s + 2 * (Θy - Θx) := by
  simp only [hasTorusRotation_arc_iff]
  constructor
  · rintro ⟨Ψ, α, β, Θx, Θy, h, h1, h2, hx, hy, hμ⟩
    exact ⟨Ψ, _, _, Θx, Θy, h, ⟨α, h1, rfl⟩, ⟨β, h2, rfl⟩, hx, hy, hμ⟩
  · rintro ⟨Ψ, _, _, Θx, Θy, h, ⟨α, h1, rfl⟩, ⟨β, h2, rfl⟩, hx, hy, hμ⟩
    exact ⟨Ψ, α, β, Θx, Θy, h, h1, h2, hx, hy, hμ⟩

omit [Nonempty S] in
/-- Property. A frame that turns with speed `x` adds `2 d x` to the speed of the rotation. -/
theorem hasTorusRotation_smul_frame {q : (Fin d → S) → X} {c : Fin d → Set S} {γ : ℝ → X}
    {Ψ : ℝ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ r : ℝ} (h : HasTorusRotation q c γ Ψ t₀ t₁ r)
    (x : ℝ) : HasTorusRotation q c γ (fun t => exp ((x * t : ℝ) * I) • Ψ t) t₀ t₁
      (r + 2 * d * x * (t₁ - t₀)) := by
  obtain ⟨ϑ, hϑ, rfl, h⟩ := h
  refine ⟨fun t => ϑ t + 2 * d * x * t, hϑ.add (by fun_prop), by ring, fun t ht => ?_⟩
  obtain ⟨p, τ, D, hp, hτ, hD, hD0, hD2⟩ := h t ht
  refine ⟨p, τ, exp ((x * t : ℝ) * I) ^ d * D, hp, hτ, ?_, mul_ne_zero (by simp) hD0, ?_⟩
  · have := Matrix.det_smul (Matrix.of fun i k : Fin d => Ψ t (mfderiv (ModelWithCorners.pi
      fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p (Pi.single k (τ k))) i) (exp ((x * t : ℝ) * I))
    rw [Fintype.card_fin, ← hD] at this
    exact this.symm
  · rw [mul_pow, hD2, norm_mul, norm_pow, norm_exp_ofReal_mul_I, one_pow, one_mul, ← pow_mul,
      ← exp_nat_mul, mul_left_comm, ← exp_add]
    push_cast
    ring_nf

end Disk

/-- Property. For a curve `A` in the plane with tangent lines spanned by unit vectors `v t` along
the path, the rotation in the constant frame is the increase of an argument `g` of `v ^ 2`. -/
theorem hasTorusRotation_plane_iff {A : Set ℂ} {γ v : ℝ → ℂ} {g : ℝ → ℝ} {t₀ t₁ r : ℝ} (h : t₀ ≤ t₁)
    (hg : ContinuousOn g (Set.Icc t₀ t₁)) (hA : ∀ t, γ t ∈ A)
    (hv : ∀ t τ, IsTangentVector A (γ t) τ ↔ ∃ x : ℝ, τ = x * v t)
    (hvg : ∀ t, v t ^ 2 = exp (g t * I)) :
    HasTorusRotation (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun t _ => γ t)
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ r ↔ r = g t₁ - g t₀ := by
  have hn (t : ℝ) : ‖v t‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← norm_pow, hvg, norm_exp_ofReal_mul_I]
  have hdet (p τ : Fin 1 → ℂ) := det_eq (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) 0 p τ
  have h1 : scalar (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) 0 = 1 := rfl
  constructor
  · rintro ⟨ϑ, hϑ, rfl, h2⟩
    refine ModelDisk.sub_eq_sub_of_exp_eq h hϑ hg fun t ht => ?_
    obtain ⟨p, τ, D, hp, hτ, hD, hD0, hD2⟩ := h2 t ht
    have hp0 : p 0 = γ t := congrFun hp 0
    obtain ⟨x, hx⟩ := (hv t _).1 (hp0 ▸ (hτ 0).2)
    rw [hdet, h1, mul_one, hx] at hD
    subst hD
    rw [norm_mul, hn, mul_one, mul_pow, hvg, norm_real, Real.norm_eq_abs, sq_abs, ofReal_pow] at hD2
    exact (mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul hD0)) hD2).symm
  · rintro rfl
    refine ⟨g, hg, rfl, fun t _ => ⟨fun _ => γ t, fun _ => v t, v t, rfl,
      fun _ => ⟨hA t, (hv t _).2 ⟨1, by simp⟩⟩, ?_, ?_, ?_⟩⟩
    · rw [hdet, h1, mul_one]
    · exact norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    · rw [hn, hvg]
      simp

/-- Value. Along the unit circle the tangent line turns twice as fast as the point moves; the full
circle has the rotation `4 π`, so its Maslov index is `2`. -/
theorem hasTorusRotation_circle_iff {t₀ t₁ r : ℝ} (h : t₀ ≤ t₁) :
    HasTorusRotation (fun p : Fin 1 → ℂ => p) (fun _ => sphere 0 1) (fun t _ => exp (t * I))
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ r ↔ r = 2 * (t₁ - t₀) := by
  refine (hasTorusRotation_plane_iff (v := fun t => I * exp (t * I)) (g := fun t => 2 * t + π) h
    (by fun_prop) (fun t => by simp [norm_exp_ofReal_mul_I]) (fun t τ => ?_) fun t => ?_).trans ?_
  · exact isTangentVector_sphere_iff (norm_exp_ofReal_mul_I t)
  · push_cast
    rw [mul_pow, I_sq, ← exp_nat_mul, add_mul, exp_add, exp_pi_mul_I]
    push_cast
    ring_nf
  · ring_nf

/-- Value. Along the real axis the tangent line does not turn. -/
theorem hasTorusRotation_line_iff {t₀ t₁ r : ℝ} (h : t₀ ≤ t₁) :
    HasTorusRotation (fun p : Fin 1 → ℂ => p) (fun _ => {w : ℂ | w.im = 0}) (fun t _ => t)
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) t₀ t₁ r ↔ r = 0 := by
  refine (hasTorusRotation_plane_iff (v := fun _ => 1) (g := fun _ => 0) h continuousOn_const
    (fun t => ofReal_im t) (fun t τ => isTangentVector_real_iff_exists (ofReal_im t))
    fun t => by simp).trans ?_
  rw [sub_zero]

end Published2.TorusRotationSanity
