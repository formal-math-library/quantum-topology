import Canon.Topology.TorusMeridianLongitude
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Verlinde.MeridianLongitude
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the meridian and the longitude of the standard torus

* The two components are the curves `torusMeridian` and `torusLongitude` of the library.
* Their images are `S¹ × {1}` and `{1} × S¹`; both are simple closed curves, embedded as closed
  subsets; they pass through `(1, 1)` and meet nowhere else.
* Orientation.  The meridian winds once, positively, around the first factor and not at all
  around the second; the longitude the other way round.  So their classes in `H₁(T²) = ℤ²` are
  `(1, 0)` and `(0, 1)`, and the algebraic intersection number `⟨μ, λ⟩`, the determinant of the
  two classes, is `1`, while `⟨λ, μ⟩ = -1` and `⟨μ, μ⟩ = ⟨λ, λ⟩ = 0`.  The local count agrees:
  at the crossing the velocities of `μ` and `λ` are `(i, 0)` and `(0, i)`.
* The exchange of the two factors of the torus exchanges the meridian and the longitude.
* Curves that are not the meridian: the longitude, the diagonal, and the meridian run backwards,
  which has the same image but meets the longitude with the sign `-1`.
-/

noncomputable section

namespace TorusMeridianLongitudeSanity

open Topology

/-- The first curve of the pair is the curve `torusMeridian` of the library. -/
theorem fst_eq_torusMeridian : torusMeridianLongitude.1 = torusMeridian :=
  rfl

/-- The second curve of the pair is the curve `torusLongitude` of the library. -/
theorem snd_eq_torusLongitude : torusMeridianLongitude.2 = torusLongitude :=
  rfl

/-- Values: the meridian is `z ↦ (z, 1)` and the longitude is `z ↦ (1, z)`. -/
theorem apply_eq (z : Circle) :
    torusMeridianLongitude.1 z = (z, 1) ∧ torusMeridianLongitude.2 z = (1, z) :=
  ⟨rfl, rfl⟩

/-- The image of the meridian is the curve `S¹ × {1}`. -/
theorem range_fst : Set.range torusMeridianLongitude.1 = Set.univ ×ˢ {1} := by
  ext ⟨a, b⟩
  simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact (congrArg Prod.snd hz).symm
  · rintro rfl
    exact ⟨a, rfl⟩

/-- The image of the longitude is the curve `{1} × S¹`. -/
theorem range_snd : Set.range torusMeridianLongitude.2 = {1} ×ˢ Set.univ := by
  ext ⟨a, b⟩
  simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, and_true, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, hz⟩
    exact (congrArg Prod.fst hz).symm
  · rintro rfl
    exact ⟨b, rfl⟩

/-- The meridian is a simple closed curve: a closed embedding of the circle in the torus. -/
theorem isClosedEmbedding_fst : IsClosedEmbedding torusMeridianLongitude.1 :=
  torusMeridianLongitude.1.continuous.isClosedEmbedding fun _ _ h => congrArg Prod.fst h

/-- The longitude is a simple closed curve: a closed embedding of the circle in the torus. -/
theorem isClosedEmbedding_snd : IsClosedEmbedding torusMeridianLongitude.2 :=
  torusMeridianLongitude.2.continuous.isClosedEmbedding fun _ _ h => congrArg Prod.snd h

/-- The meridian and the longitude meet in exactly one point, the base point `(1, 1)` of the
torus. -/
theorem range_fst_inter_range_snd :
    Set.range torusMeridianLongitude.1 ∩ Set.range torusMeridianLongitude.2 = {(1, 1)} := by
  rw [range_fst, range_snd, Set.prod_inter_prod, Set.univ_inter, Set.inter_univ,
    Set.singleton_prod_singleton]

/-- Both curves start at the base point `(1, 1)`. -/
theorem apply_one :
    torusMeridianLongitude.1 1 = (1, 1) ∧ torusMeridianLongitude.2 1 = (1, 1) :=
  ⟨rfl, rfl⟩

/-- The exchange of the two factors of the torus carries the meridian to the longitude. -/
theorem swap_comp_fst :
    (⟨Prod.swap, continuous_swap⟩ : C(Circle × Circle, Circle × Circle)).comp
      torusMeridianLongitude.1 = torusMeridianLongitude.2 :=
  rfl

/-! ### Orientation and the intersection number -/

/-- The meridian winds once around the first factor, in the positive sense, and not at all around
the second: its class in `H₁(T²) = ℤ²` is `(1, 0)`. -/
theorem degree_comp_fst :
    Circle.degree (ContinuousMap.fst.comp torusMeridianLongitude.1) = 1 ∧
      Circle.degree (ContinuousMap.snd.comp torusMeridianLongitude.1) = 0 :=
  ⟨Circle.degree_id, Circle.degree_const 1⟩

/-- The longitude winds once around the second factor, in the positive sense, and not at all
around the first: its class in `H₁(T²) = ℤ²` is `(0, 1)`. -/
theorem degree_comp_snd :
    Circle.degree (ContinuousMap.fst.comp torusMeridianLongitude.2) = 0 ∧
      Circle.degree (ContinuousMap.snd.comp torusMeridianLongitude.2) = 1 :=
  ⟨Circle.degree_const 1, Circle.degree_id⟩

/-- The algebraic intersection number of two closed curves on the torus, for the product
orientation.  A curve that winds `a` times around the first factor and `b` times around the
second meets one that winds `c` and `d` times algebraically `a * d - b * c` times, the
determinant of their classes in `H₁(T²) = ℤ²`. -/
def intersectionNumber (γ δ : C(Circle, Circle × Circle)) : ℤ :=
  Circle.degree (ContinuousMap.fst.comp γ) * Circle.degree (ContinuousMap.snd.comp δ) -
    Circle.degree (ContinuousMap.snd.comp γ) * Circle.degree (ContinuousMap.fst.comp δ)

/-- The algebraic intersection number of the meridian and the longitude is `⟨μ, λ⟩ = 1`. -/
theorem intersectionNumber_fst_snd :
    intersectionNumber torusMeridianLongitude.1 torusMeridianLongitude.2 = 1 := by
  simp [intersectionNumber, degree_comp_fst, degree_comp_snd]

/-- In the other order the sign changes: `⟨λ, μ⟩ = -1`.  So the pair is ordered. -/
theorem intersectionNumber_snd_fst :
    intersectionNumber torusMeridianLongitude.2 torusMeridianLongitude.1 = -1 := by
  simp [intersectionNumber, degree_comp_fst, degree_comp_snd]

/-- The self-intersection numbers vanish: `⟨μ, μ⟩ = 0` and `⟨λ, λ⟩ = 0`. -/
theorem intersectionNumber_self :
    intersectionNumber torusMeridianLongitude.1 torusMeridianLongitude.1 = 0 ∧
      intersectionNumber torusMeridianLongitude.2 torusMeridianLongitude.2 = 0 := by
  simp [intersectionNumber, degree_comp_fst, degree_comp_snd]

/-- The local count at the only crossing: run as `t ↦ μ(e^{it})` and `t ↦ λ(e^{it})`, the
meridian and the longitude pass through `(1, 1)` at `t = 0` with the velocities `(i, 0)` and
`(0, i)`, the positive tangent vectors of the first and of the second factor.  In the order
`μ, λ` they form the positive frame of the product orientation, which is the sign `+1` of the
crossing. -/
theorem hasDerivAt_at_crossing :
    HasDerivAt (fun t : ℝ => (((torusMeridianLongitude.1 (Circle.exp t)).1 : ℂ),
        ((torusMeridianLongitude.1 (Circle.exp t)).2 : ℂ))) (Complex.I, 0) 0 ∧
      HasDerivAt (fun t : ℝ => (((torusMeridianLongitude.2 (Circle.exp t)).1 : ℂ),
        ((torusMeridianLongitude.2 (Circle.exp t)).2 : ℂ))) (0, Complex.I) 0 := by
  have he : HasDerivAt (fun t : ℝ => ((Circle.exp t : Circle) : ℂ)) Complex.I 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
    simp only [Circle.coe_exp]
    refine h.congr_deriv ?_
    simp
  have hc : HasDerivAt (fun _ : ℝ => ((1 : Circle) : ℂ)) 0 0 := hasDerivAt_const _ _
  exact ⟨HasDerivAt.prodMk he hc, HasDerivAt.prodMk hc he⟩

/-! ### Curves that are not the meridian -/

/-- The meridian and the longitude are different curves: the point `(-1, 1)` lies on the meridian
and not on the longitude. -/
theorem fst_exp_pi_notMem_range_snd :
    torusMeridianLongitude.1 (Circle.exp Real.pi) ∉ Set.range torusMeridianLongitude.2 := by
  rintro ⟨w, hw⟩
  have h := congrArg (fun p : Circle × Circle => (p.1 : ℂ)) hw
  simp only [torusMeridianLongitude, ContinuousMap.coe_mk, Circle.coe_one, Circle.coe_exp,
    Complex.exp_pi_mul_I] at h
  norm_num at h

/-- The diagonal curve `z ↦ (z, z)` of the torus. -/
def diagonal : C(Circle, Circle × Circle) :=
  ⟨fun z => (z, z), by fun_prop⟩

/-- The diagonal curve is neither the meridian nor the longitude: it meets the longitude once,
as the meridian does, but it also meets the meridian, `⟨μ, δ⟩ = 1`. -/
theorem intersectionNumber_diagonal :
    intersectionNumber torusMeridianLongitude.1 diagonal = 1 ∧
      intersectionNumber diagonal torusMeridianLongitude.2 = 1 := by
  have h1 : Circle.degree (ContinuousMap.fst.comp diagonal) = 1 := Circle.degree_id
  have h2 : Circle.degree (ContinuousMap.snd.comp diagonal) = 1 := Circle.degree_id
  simp [intersectionNumber, degree_comp_fst, degree_comp_snd, h1, h2]

/-- The meridian run backwards, `z ↦ (z⁻¹, 1)`. -/
def reversedMeridian : C(Circle, Circle × Circle) :=
  ⟨fun z => (z⁻¹, 1), by fun_prop⟩

/-- The meridian run backwards has the image of the meridian. -/
theorem range_reversedMeridian :
    Set.range reversedMeridian = Set.range torusMeridianLongitude.1 := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z⁻¹, by simp [reversedMeridian, torusMeridianLongitude]⟩

/-- The meridian run backwards is not the meridian: it meets the longitude with the sign `-1`. -/
theorem intersectionNumber_reversedMeridian :
    intersectionNumber reversedMeridian torusMeridianLongitude.2 = -1 := by
  have h1 : Circle.degree (ContinuousMap.fst.comp reversedMeridian) = -1 := by
    have h := Circle.degree_zpow (-1)
    simp only [zpow_neg_one] at h
    exact h
  have h2 : Circle.degree (ContinuousMap.snd.comp reversedMeridian) = 0 := Circle.degree_const 1
  simp [intersectionNumber, degree_comp_snd, h1, h2]

end TorusMeridianLongitudeSanity

end
