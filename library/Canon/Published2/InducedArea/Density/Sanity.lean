/-
Tests of the area form of the symmetric product and of the area density of a map into it.
-/
import Canon.FloerAnalysis.Energy.Sanity
import Canon.Lemmas.Links2.InducedArea.Form
import Canon.Published2.InducedArea.Density

namespace Published2.InducedArea.Density.Sanity

open Published2.SymmetricProductDerivative
open scoped ComplexConjugate Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)

/-! ## The form -/

/-- The form is induced by the product form: the quotient map pulls it back to the sum of the Kähler
forms of the factors, at every tuple of distinct points. -/
theorem form_mfderiv_mk {p : Fin d → S} (hp : Function.Injective p) (v w : Fin d → ℂ) :
    form g (SymmetricProductSpace.mk p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w) =
      ∑ k, g.inner (p k) (Complex.I * v k) (w k) :=
  InducedArea.form_mfderiv_mk g hp v w

/-- On the diagonal the form is taken to be zero. -/
theorem form_mk_of_not_injective {p : Fin d → S} (hp : ¬ Function.Injective p) (v w : Fin d → ℂ) :
    form g (SymmetricProductSpace.mk p) v w = 0 :=
  InducedArea.form_mk_of_not_injective g hp v w

/-- A path of almost complex structures is nearly symmetric, in the sense of the library, exactly if
it is the complex structure of the symmetric product on the open set `V` around the diagonal and
tames the form off `V`. -/
theorem isNearlySymmetricPathFor_iff {V : Set (SymmetricProductSpace S d)}
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    HeegaardFloer.IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ↔
      HeegaardFloer.IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v) ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∉ V, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < form g x v (J s x v) :=
  InducedArea.isNearlySymmetricPathFor_iff g hV J

/-! ## The density -/

/-- Where the map has a differentiable lift to the product, with distinct entries, the density is
the sum of the area densities of the entries of the lift. -/
theorem density_mk {u : ℂ → Fin d → S} {z : ℂ} {A : Fin d → ℂ →L[ℝ] ℂ}
    (hu : ∀ k, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => u w k) z (A k))
    (hz : Function.Injective (u z)) :
    density g (fun w => SymmetricProductSpace.mk (u w)) z =
      ∑ k, g.inner (u z k) (Complex.I * A k 1) (A k Complex.I) := by
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℂ) (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) u z
      (ContinuousLinearMap.pi A) :=
    ⟨continuousAt_pi.2 fun k => (hu k).continuousAt, hasFDerivWithinAt_pi.2 fun k => (hu k).2⟩
  have h₂ := (HasMFDerivAt.comp z (hasMFDerivAt_mk (u z)) h₁).mfderiv
  have h₃ : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun w => SymmetricProductSpace.mk (u w)) z v =
      quotientDeriv (u z) fun k => A k v := fun v =>
    congrArg (fun L : ℂ →L[ℝ] (Fin d → ℂ) => L v) h₂
  refine Eq.trans ?_ (form_mfderiv_mk g hz _ _)
  exact congrArg₂ (form g (SymmetricProductSpace.mk (u z))) (h₃ 1) (h₃ Complex.I)

/-- The density is zero at the points that the map sends to the diagonal. -/
theorem density_eq_zero {u : ℂ → SymmetricProductSpace S d} {z : ℂ} {p : Fin d → S}
    (hp : ¬ Function.Injective p) (hz : u z = SymmetricProductSpace.mk p) : density g u z = 0 := by
  unfold density
  rw [hz]
  exact form_mk_of_not_injective g hp _ _

/-- The density of a map that is holomorphic at `z` is positive if the map is not critical there and
does not meet the diagonal. -/
theorem density_pos {u : ℂ → SymmetricProductSpace S d} {z : ℂ} {A : ℂ →L[ℝ] Fin d → ℂ}
    (hu : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z A) (h : A Complex.I = Complex.I • A 1)
    (h₀ : A 1 ≠ 0) (hz : ∀ p : Fin d → S, SymmetricProductSpace.mk p = u z → Function.Injective p) :
    0 < density g u z := by
  unfold density
  rw [hu.mfderiv]
  exact (form_smul_I_pos g hz h₀).trans_eq (congrArg (form g (u z) (A 1)) h.symm)

/-! ## The plane -/

private theorem inner_euclidean (p v w : ℂ) :
    (FloerAnalysis.EnergySanity.euclidean ℂ).inner p v w = (v * conj w).re := by
  refine (Complex.inner v w).trans ?_
  rw [mul_comm, ← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

private theorem density_pair {f : ℂ → ℂ} {b z : ℂ} {A : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f A z)
    (h : f z ≠ b) :
    density (FloerAnalysis.EnergySanity.euclidean ℂ)
      (fun w => SymmetricProductSpace.mk ![f w, b]) z =
        (Complex.I * A 1 * conj (A Complex.I)).re := by
  have hu : ∀ k, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => ![f w, b] k) z (![A, 0] k) := by
    intro k
    fin_cases k
    · exact hf.hasMFDerivAt
    · exact (hasFDerivAt_const b z).hasMFDerivAt
  refine (density_mk _ hu ?_).trans ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · refine (Fin.sum_univ_two _).trans ?_
    refine (congrArg₂ (· + ·) (inner_euclidean _ _ _) (inner_euclidean _ _ _)).trans ?_
    simp

/-- In the Euclidean plane the map `w ↦ {a w, b}` has the density `|a|²` off the diagonal. -/
theorem density_affine {a b z : ℂ} (h : a * z ≠ b) :
    density (FloerAnalysis.EnergySanity.euclidean ℂ)
      (fun w => SymmetricProductSpace.mk ![a * w, b]) z = ‖a‖ ^ 2 := by
  refine (density_pair (A := a • ContinuousLinearMap.id ℝ ℂ)
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul a) h).trans ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp

/-- In the Euclidean plane the map `w ↦ {w̄, b}` has the density `-1` off the diagonal. -/
theorem density_conj {b z : ℂ} (h : conj z ≠ b) :
    density (FloerAnalysis.EnergySanity.euclidean ℂ)
      (fun w => SymmetricProductSpace.mk ![conj w, b]) z = -1 := by
  refine (density_pair (A := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt h).trans ?_
  simp

/-- On the diagonal the density of the map `w ↦ {w, b}` is zero. -/
theorem density_diagonal (b : ℂ) :
    density (FloerAnalysis.EnergySanity.euclidean ℂ)
      (fun w => SymmetricProductSpace.mk ![w, b]) b = 0 :=
  density_eq_zero _ (p := ![b, b]) (fun h => by simpa using @h 0 1 rfl) rfl

/-- For a holomorphic map into the Euclidean plane, the integral of the density is the energy. -/
theorem lintegral_density_eq_energy {f : ℂ → ℂ} (hf : Differentiable ℂ f) (Ω : Set ℂ) :
    ∫⁻ z in Ω, ENNReal.ofReal (density (FloerAnalysis.EnergySanity.euclidean ℂ)
      (fun w => SymmetricProductSpace.mk ![f w]) z) =
        FloerAnalysis.energy (FloerAnalysis.EnergySanity.euclidean ℂ) Ω f := by
  have hA : ∀ z, HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z := fun z =>
    (hf z).hasFDerivAt.restrictScalars ℝ
  have hv : ∀ z v, fderiv ℂ f z v = v * deriv f z := fun z v => by
    rw [fderiv_eq_smul_deriv, smul_eq_mul]
  have hd : ∀ z, density (FloerAnalysis.EnergySanity.euclidean ℂ)
      (fun w => SymmetricProductSpace.mk ![f w]) z = ‖deriv f z‖ ^ 2 := by
    intro z
    refine (density_mk _ (u := fun w => ![f w]) (A := fun _ => (fderiv ℂ f z).restrictScalars ℝ)
      (fun k => ?_) (Function.injective_of_subsingleton _)).trans ?_
    · rw [Subsingleton.elim k 0]
      exact (hA z).hasMFDerivAt
    · refine (Fin.sum_univ_one _).trans ((inner_euclidean _ _ _).trans ?_)
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hv]
  have he : ∀ z (v : ℂ), (FloerAnalysis.EnergySanity.euclidean ℂ).inner (f z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z v) =
        ‖v * deriv f z‖ ^ 2 := by
    intro z v
    rw [(hA z).hasMFDerivAt.mfderiv, ← hv]
    exact real_inner_self_eq_norm_sq (fderiv ℂ f z v)
  simp only [FloerAnalysis.energy, he, hd, one_mul, norm_mul, Complex.norm_I]
  have h2 : ∀ z, ENNReal.ofReal (‖deriv f z‖ ^ 2 + ‖deriv f z‖ ^ 2) =
      2 * ENNReal.ofReal (‖deriv f z‖ ^ 2) := fun z => by
    rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  simp only [h2]
  rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end Published2.InducedArea.Density.Sanity
