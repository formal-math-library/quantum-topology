/-
Tests of the commutator of covariant derivatives.
-/
import Canon.Published3.Riemannian.CovariantCommutator
import Canon.Lemmas.Links3.Riemannian.RicciIdentity

/-!
# Tests of the commutator of covariant derivatives

* the Ricci identity: the commutator is minus the action of the curvature tensor on the indices;
* it is antisymmetric in the two directions, and vanishes on functions and for a constant metric;
* for a metric of constant curvature `κ` its value on a one-form `ω` is
  `κ (g_{ac} ω_b − g_{bc} ω_a)`, which is not zero on a sphere.
-/

namespace Published3.Riemannian

open _root_.Riemannian

variable {n m : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- Property. The commutator is antisymmetric in the two directions of differentiation. -/
theorem covariantCommutator_comp_swap (S : CovariantTensor n m) (I : Fin (m + 2) → Fin n) :
    covariantCommutator g S (I ∘ Equiv.swap 0 1) y = -covariantCommutator g S I y := by
  have h : (I ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = I := by
    funext i
    simp
  rw [covariantCommutator, covariantCommutator, h, neg_sub]

/-- Property. The commutator in components: the second covariant derivative in the directions
`a`, `b` minus the one in the directions `b`, `a`. -/
theorem covariantCommutator_cons_cons (S : CovariantTensor n m) (a b : Fin n)
    (J : Fin m → Fin n) :
    covariantCommutator g S (Fin.cons a (Fin.cons b J)) y =
      covariantDerivative g (covariantDerivative g S) (Fin.cons a (Fin.cons b J)) y -
        covariantDerivative g (covariantDerivative g S) (Fin.cons b (Fin.cons a J)) y := by
  have hswap : (Fin.cons a (Fin.cons b J) : Fin (m + 2) → Fin n) ∘ Equiv.swap 0 1 =
      Fin.cons b (Fin.cons a J) := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · simp
    · simp
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne]
      · simp
      · exact Fin.succ_ne_zero _
      · exact fun h => Fin.succ_ne_zero i (Fin.succ_injective _ (by simpa using h))
  rw [covariantCommutator, hswap]
  rfl

/-- Property. **The Ricci identity**: on a covariant tensor field with twice continuously
differentiable components, `∇_a ∇_b S_{i₁…iₘ} − ∇_b ∇_a S_{i₁…iₘ}` is minus the sum of the
`(R(∂_a, ∂_b) ∂_{iₛ})ˡ S_{i₁…l…iₘ}`, with `l` in the place of `iₛ`. -/
theorem covariantCommutator_ricci_identity (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : CovariantTensor n m} (hS : ∀ J, ContDiffAt ℝ 2 (S J) y) (a b : Fin n)
    (J : Fin m → Fin n) :
    covariantCommutator g S (Fin.cons a (Fin.cons b J)) y =
      -∑ s, ∑ l, curvature g y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
        (EuclideanSpace.single (J s) 1) l * S (Function.update J s l) y := by
  rw [covariantCommutator_cons_cons, covariantDerivative_covariantDerivative_sub hg hy hS]

/-- Property. The second covariant derivatives of a function commute. -/
theorem covariantCommutator_function (hg : IsMetricOn g U) (hy : y ∈ U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffAt ℝ 2 f y) (a b : Fin n) :
    covariantCommutator g (fun _ : Fin 0 → Fin n => f) ![a, b] y = 0 := by
  have h := covariantCommutator_ricci_identity hg hy (S := fun _ : Fin 0 → Fin n => f)
    (fun _ => hf) a b ![]
  simpa using h

/-- Property. For a metric that does not depend on the point the covariant derivatives commute. -/
theorem covariantCommutator_const {B : EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hB : ∀ u v, B u v = B v u) (hpos : ∀ u, u ≠ 0 → 0 < B u u)
    {S : CovariantTensor n m} (hS : ∀ J, ContDiffAt ℝ 2 (S J) y) (a b : Fin n)
    (J : Fin m → Fin n) :
    covariantCommutator (fun _ => B) S (Fin.cons a (Fin.cons b J)) y = 0 := by
  have hg : IsMetricOn (fun _ : EuclideanSpace ℝ (Fin n) => B) Set.univ :=
    ⟨isOpen_univ, contDiff_const.contDiffOn, fun _ => hB, fun _ _ => hpos⟩
  have hc : ∀ z u v, christoffel (fun _ : EuclideanSpace ℝ (Fin n) => B) z u v = 0 :=
    fun z u v => by simp [christoffel, christoffelLower]
  rw [covariantCommutator_ricci_identity hg (Set.mem_univ y) hS]
  simp [curvature, hc]

/-- Value. On a metric of constant curvature `κ`, in central coordinates, the commutator of a
one-form `ω` is `∇_a ∇_b ω_c − ∇_b ∇_a ω_c = κ (g_{ac} ω_b − g_{bc} ω_a)`. -/
theorem covariantCommutator_oneForm_centralMetric {κ : ℝ} (hy : 0 < 1 + κ * ‖y‖ ^ 2)
    {ω : CovariantTensor n 1} (hω : ∀ J, ContDiffAt ℝ 2 (ω J) y) (a b c : Fin n) :
    covariantCommutator (centralMetric κ) ω ![a, b, c] y =
      κ * (centralMetric κ y (EuclideanSpace.single a 1) (EuclideanSpace.single c 1) * ω ![b] y -
        centralMetric κ y (EuclideanSpace.single b 1) (EuclideanSpace.single c 1) * ω ![a] y) := by
  have hg : IsMetricOn (centralMetric κ)
      {y : EuclideanSpace ℝ (Fin n) | 0 < 1 + κ * ‖y‖ ^ 2} :=
    ⟨isOpen_centralDomain κ, fun z hz => (contDiffAt_centralMetric (ne_of_gt hz)).contDiffWithinAt,
      centralMetric_symm κ, fun z hz u hu => centralMetric_pos hz hu⟩
  have hu : ∀ l, Function.update ![c] 0 l = ![l] := fun l => by
    funext i
    fin_cases i
    simp
  refine (covariantCommutator_ricci_identity hg hy hω a b ![c]).trans ?_
  simp only [curvature_centralMetric hy, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, hu]
  simp [Finset.sum_sub_distrib, sub_mul, mul_sub]
  ring

/-- Value. On the round sphere of dimension two, in central coordinates, the commutator of the
one-form `dx⁰` has the component `−1` at the origin: covariant derivatives do not commute. -/
theorem covariantCommutator_sphere :
    covariantCommutator (centralMetric 1)
      (fun (J : Fin 1 → Fin 2) (_ : EuclideanSpace ℝ (Fin 2)) => if J 0 = 0 then (1 : ℝ) else 0)
      ![0, 1, 1] 0 = -1 := by
  rw [covariantCommutator_oneForm_centralMetric (by simp) fun _ => contDiffAt_const]
  simp [centralMetric_apply]

end Published3.Riemannian
