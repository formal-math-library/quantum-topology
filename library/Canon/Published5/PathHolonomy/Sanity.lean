/-
Tests for the holonomy of the formal Knizhnik–Zamolodchikov connection along a path.
-/
import Canon.Lemmas.Published5.PathSeries
import Canon.Lemmas.Published5.PathSolutions
import Canon.Lemmas.Published5.PathTransport

/-!
# Tests for the holonomy along a path

* The equation: as a function of the end of the path, which moves along it, the holonomy solves
  `dI/dt = ω · I` term by term, with `ω` on the left, and it starts with `1`.
* Solutions: the holonomy multiplies the value at the start of any solution of the formal
  Knizhnik–Zamolodchikov equation `KZ.IsFormalSolutionOn` to its value at the end.
* Parallel transport: homotopic paths have the same holonomy, and a path followed by another path
  has the product of the holonomies, the later one on the left.
* Chen's series `KZ.holonomySeries` for the same path has the earlier times on the left: in chord
  diagrams it is the holonomy with all the strands reversed.
* Values: points that move together have the holonomy `1`. Two points that turn around each other by
  the angle `2πθ` have the holonomy `exp (θ u)`, where `u` is the chord. For a half-turn this is the
  element `R` of the theory of associators, and a full turn, a closed path, is not `1`.
-/

namespace Published5

namespace PathHolonomySanity

open StrandChord GradedCompletion

variable {n : ℕ}

/-! ### The differential equation -/

/-- The holonomy begins with `1`. -/
theorem component_zero (c : ℝ → Fin n → ℂ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) 0 (pathHolonomy n c) = 1 :=
  component_zero_pathHolonomy c

/-- As a function of the time `t` the holonomy along the part of a smooth path up to `t` solves the
equation `dI/dt = ω · I`: the derivative of its term of degree `m + 1` is
`(2πi)⁻¹ ∑_{j < k} (c_j'(t) - c_k'(t)) / (c_j(t) - c_k(t)) u_jk` times its term of degree `m`. -/
theorem hasDerivAt {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ 1 c)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, Function.Injective (c t)) (m : ℕ)
    (φ : Module.Dual ℂ (ChordAlgebra ℂ (Fin n))) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t => φ (component (ChordAlgebra.degreePart ℂ (Fin n)) (m + 1)
        (pathHolonomy n fun s => c (t * s))))
      (∑ p : {p : Fin n × Fin n // p.1 < p.2}, (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((deriv c t p.1.1 - deriv c t p.1.2) / (c t p.1.1 - c t p.1.2)) *
        φ (ChordAlgebra.of ℂ (Fin n) (Diagram.chord p.1.1 p.1.2) *
          component (ChordAlgebra.degreePart ℂ (Fin n)) m
            (pathHolonomy n fun s => c (t * s)))) t :=
  hasDerivAt_pathHolonomy hc
    (fun s hs => h s (Set.uIcc_subset_Icc (Set.left_mem_Icc.2 zero_le_one) ht hs)) m φ

/-- The holonomy carries the solutions of the formal Knizhnik–Zamolodchikov equation from the start
of a smooth path to its end. -/
theorem mul_solution {U : Set (Fin n → ℂ)}
    {I : (Fin n → ℂ) → GradedCompletion (ChordDiagram.HorizontalAlgebra.gradedPart ℂ n)}
    (hI : KZ.IsFormalSolutionOn n U I) {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ 1 c)
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ U) :
    pathHolonomy n c * horizontalToChords n (I (c 0)) = horizontalToChords n (I (c 1)) :=
  pathHolonomy_mul_solution hI hc hU

/-! ### Parallel transport -/

section

variable {x y z : TopCat.configurationSpace (Fin n) ℂ}

/-- The connection is flat: piecewise smooth paths of configurations that are homotopic with fixed
ends have the same holonomy. -/
theorem homotopic {γ δ : Path x y} (h : γ.Homotopic δ)
    (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1)
    (hδ : KZ.IsPiecewiseSmooth (KZ.pathPoints δ) 0 1) :
    pathHolonomy n (KZ.pathPoints γ) = pathHolonomy n (KZ.pathPoints δ) :=
  pathHolonomy_eq_of_homotopic h hγ hδ

/-- The holonomy of a path followed by another path is the product, the later path on the left. -/
theorem trans {γ : Path x y} {δ : Path y z} (hγ : KZ.IsPiecewiseSmooth (KZ.pathPoints γ) 0 1)
    (hδ : KZ.IsPiecewiseSmooth (KZ.pathPoints δ) 0 1) :
    pathHolonomy n (KZ.pathPoints (γ.trans δ)) =
      pathHolonomy n (KZ.pathPoints δ) * pathHolonomy n (KZ.pathPoints γ) :=
  pathHolonomy_trans hγ hδ

end

/-- Chen's series, which has the earlier times on the left, in chord diagrams: with all the strands
reversed it is the holonomy, term by term. -/
theorem holonomySeries (c : ℝ → Fin n → ℂ) (m : ℕ) :
    component (ChordAlgebra.degreePart ℂ (Fin n)) m (pathHolonomy n c) =
      reverseStrands ℂ (Fin n) (SharedLemmasB.SingularBraidClosure.onStrands ℂ n
        (ChordDiagram.DrinfeldKohnoLieAlgebra.chordsEquiv ℂ n
          (component (ChordDiagram.DrinfeldKohnoLieAlgebra.envelopingPart ℂ n) m
            (KZ.holonomySeries n c)))) :=
  component_pathHolonomy_eq_reverseStrands c m

/-! ### Values -/

/-- Points that move together have the holonomy `1`. -/
theorem together (z : Fin n → ℂ) (v : ℝ → ℂ) : pathHolonomy n (fun t j => z j + v t) = 1 :=
  pathHolonomy_eq_one fun s j k => by ring

/-- Two points, of which one turns around the other, which rests at `0`, by the angle `2πθ`. -/
noncomputable def turn (θ : ℝ) (t : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (2 * Real.pi * Complex.I * θ * t), 0]

/-- The coefficient of the form for two points that turn around each other is constant. -/
theorem pullbackCoeff_turn (θ : ℝ) :
    KZ.pullbackCoeff 2 (turn θ) ⟨(0, 1), by decide⟩ = fun _ => (θ : ℂ) := funext fun s => by
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * θ * (t : ℂ))
      (2 * Real.pi * Complex.I * θ) s := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 * Real.pi * Complex.I * θ)
  refine (KZ.pullbackCoeff_two h1.cexp).trans ?_
  rw [mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

/-- Two points that turn around each other by the angle `2πθ` have the holonomy `exp (θ u)`. -/
theorem pathHolonomy_turn (θ : ℝ) :
    pathHolonomy 2 (turn θ) =
      exp ((θ : ℂ) • CompletedChordAlgebra.ofDiagram ℂ (Diagram.chord (0 : Fin 2) 1)) := by
  rw [pathHolonomy_two (G := fun t : ℝ => (θ : ℂ) * t) (fun s _ => ?_)
    (by rw [pullbackCoeff_turn]; exact continuousOn_const)]
  · simp
  · rw [pullbackCoeff_turn]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (θ : ℂ)

/-- A half-turn of two points, counterclockwise, has the holonomy `exp (u / 2)` of a crossing. -/
theorem half_turn : pathHolonomy 2 (turn (1 / 2)) =
    (CompletedChordAlgebra.rMatrix ℂ (0 : Fin 2) 1 : CompletedChordAlgebra ℂ (Fin 2)) := by
  rw [pathHolonomy_turn]
  refine congrArg exp (congrArg (· • _) ?_)
  norm_num

/-- A full turn of two points is a closed path, and its holonomy is not `1`. -/
theorem full_turn : turn 1 1 = turn 1 0 ∧ pathHolonomy 2 (turn 1) ≠ 1 := by
  refine ⟨by simp [turn, Complex.exp_two_pi_mul_I], fun h => ?_⟩
  have h1 := component_pathHolonomy_two (c := turn 1) (G := fun t : ℝ => (t : ℂ)) (fun s _ => by
    rw [pullbackCoeff_turn]
    exact Complex.ofRealCLM.hasDerivAt) (by
    rw [pullbackCoeff_turn]
    exact continuousOn_const) 1
  rw [h, component_one, if_neg one_ne_zero] at h1
  simpa [ChordAlgebra.augmentation_of] using congrArg (ChordAlgebra.augmentation ℂ (Fin 2)) h1

/-- Two points that move along a line from the distance `1` to the distance `2`: the term of degree
one is `log 2 / (2πi)` times the chord. -/
theorem component_one_double :
    component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 (pathHolonomy 2 fun t => ![1 + t, 0]) =
      (Complex.log 2 / (2 * Real.pi * Complex.I)) •
        ChordAlgebra.of ℂ (Fin 2) (Diagram.chord 0 1) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ => 1 + (t : ℂ)) 1 s := fun s => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_add 1
  have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 + s : ℂ) ∈ Complex.slitPlane := fun s hs =>
    Or.inl (by simpa using by linarith [hs.1])
  have h3 : KZ.pullbackCoeff 2 (fun t => ![1 + t, 0]) ⟨(0, 1), by decide⟩ =
      fun s : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (1 / (1 + s)) :=
    funext fun s => KZ.pullbackCoeff_two (h1 s)
  rw [component_pathHolonomy_two
    (G := fun t : ℝ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.log (1 + t)) (fun s hs => ?_) ?_]
  · norm_num [div_eq_mul_inv, mul_comm]
  · rw [h3]
    exact continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs =>
      Complex.slitPlane_ne_zero (h2 s hs))
  · rw [h3]
    exact ((h1 s).clog_real (h2 s hs)).const_mul _

end PathHolonomySanity

end Published5
