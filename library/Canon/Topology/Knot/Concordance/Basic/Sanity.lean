/-
Sanity checks for classes of knot diagrams, with the round circle as test case.
-/
import Canon.Topology.Knot.Concordance.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Sanity checks for `Khovanov.KnotClass`

The unit circle in the plane `z = 0` is made into a plane diagram with one component and an empty
set of crossings, and so gives a knot class.  Two general facts follow: every knot class has a
one-component representative, and diagrams isotopic in the whole plane share their class.
-/

open Set Real

namespace Khovanov
namespace ConcordanceSanity

open PlaneDiagram

/-- The angle `2πu` grows at the constant rate `2π`. -/
lemma hasDerivAt_angle (u : ℝ) :
    HasDerivAt (fun v => 2 * π * v) (2 * π) u := by
  simpa using (hasDerivAt_id' u).const_mul (2 * π)

/-- A unit step of the parameter is a full turn of the angle. -/
lemma angle_add_one (u : ℝ) :
    2 * π * (u + 1) = 2 * π * u + 2 * π := by
  ring

/-- Parameters whose angles share both sine and cosine are an integer apart. -/
lemma exists_int_of_sin_cos
    {a b : ℝ}
    (hsin : sin (2 * π * a) = sin (2 * π * b))
    (hcos : cos (2 * π * a) = cos (2 * π * b)) :
    ∃ k : ℤ, b = a + k := by
  have hone : cos (2 * π * b - 2 * π * a) = 1 := by
    calc cos (2 * π * b - 2 * π * a)
        = cos (2 * π * b) * cos (2 * π * a) + sin (2 * π * b) * sin (2 * π * a) :=
          Real.cos_sub _ _
      _ = cos (2 * π * b) ^ 2 + sin (2 * π * b) ^ 2 := by
          rw [hsin, hcos]
          ring
      _ = 1 := Real.cos_sq_add_sin_sq _
  -- Hence the angles differ by `k` full turns; divide by `2π`.
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hone
  have hprod : 2 * π * (b - (a + k)) = 0 := by
    linear_combination -hk
  exact ⟨k, sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left Real.two_pi_pos.ne')⟩

/-- The unit circle at height `0`, run through once as the parameter grows by `1`. -/
noncomputable def roundFun (u : ℝ) : (ℝ × ℝ) × ℝ :=
  ((cos (2 * π * u), sin (2 * π * u)), 0)

/-- The velocity of the circle's shadow in the plane. -/
lemma round_velocity (u : ℝ) :
    deriv (fun v => (roundFun v).1) u =
      (-sin (2 * π * u) * (2 * π), cos (2 * π * u) * (2 * π)) :=
  have turn := hasDerivAt_angle u
  (turn.cos.prodMk turn.sin).deriv

/-- Points of the circle with the same shadow in the plane are equal. -/
lemma round_proj_eq {a b : ℝ}
    (hab : (roundFun a).1 = (roundFun b).1) :
    roundFun a = roundFun b :=
  Prod.ext hab rfl

/-- The round circle, as a plane diagram with one component. -/
noncomputable def roundUnknot : PlaneDiagram :=
  { n := 1
    toFun := fun _ => roundFun
    smooth := fun _ => by unfold roundFun; fun_prop
    periodic := fun _ u => by
      simp only [cos_add_two_pi, sin_add_two_pi, angle_add_one, roundFun]
    eq := fun _ _ _ _ h =>
      ⟨Subsingleton.elim _ _, exists_int_of_sin_cos
        (congrArg (fun q => q.1.2) h) (congrArg (fun q => q.1.1) h)⟩
    deriv_ne_zero := fun _ u => by
      intro hu
      have rest : deriv (fun v => (roundFun v).1) u = 0 := hu
      have both := (round_velocity u).symm.trans rest
      have hx : -sin (2 * π * u) * (2 * π) = 0 := congrArg Prod.fst both
      have hy : cos (2 * π * u) * (2 * π) = 0 := congrArg Prod.snd both
      -- Sine and cosine would both vanish at the same angle.
      have hsin : sin (2 * π * u) = 0 :=
        neg_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right Real.two_pi_pos.ne')
      have hcos : cos (2 * π * u) = 0 :=
        (mul_eq_zero.1 hy).resolve_right Real.two_pi_pos.ne'
      have unit := Real.sin_sq_add_cos_sq (2 * π * u)
      rw [hsin, hcos] at unit
      norm_num at unit
    no_triple := fun _ _ _ _ _ _ h _ => Or.inl (round_proj_eq h)
    transverse := fun _ _ _ _ h apart => absurd (round_proj_eq h) apart
    finite := Set.finite_empty.subset fun _ ⟨_, _, _, _, hp, hq, apart⟩ =>
      apart (round_proj_eq (hp.trans hq.symm)) }

/-- The diagram of the round circle has no crossings. -/
lemma roundUnknot_crossings :
    roundUnknot.crossings = ∅ :=
  eq_empty_iff_forall_notMem.2 <| by
    rintro _ ⟨_, _, _, _, hp, hq, apart⟩
    exact apart (round_proj_eq (hp.trans hq.symm))

/-- The class of the unknot, given by the round circle. -/
noncomputable def unknotClass : KnotClass :=
  ⟨Quot.mk _ roundUnknot, ⟨roundUnknot, rfl, rfl⟩⟩

/-- Forgetting that it is a knot, `unknotClass` is the isotopy class of `roundUnknot`. -/
theorem unknotClass_val :
    unknotClass.1 = Quot.mk _ roundUnknot :=
  rfl

/-- Every knot class has a representative with a single component. -/
theorem exists_diagram_of_knotClass
    (κ : KnotClass) :
    ∃ E : PlaneDiagram, Quot.mk _ E = κ.1 ∧ E.n = 1 := by
  rcases κ.2 with ⟨E, hclass, hone⟩
  exact ⟨E, hclass, hone⟩

/-- One-component diagrams that are isotopic in the whole plane have the same knot class. -/
theorem knotClass_eq_of_isotopicIn
    {E F : PlaneDiagram}
    (hE : E.n = 1) (hF : F.n = 1) (iso : E.IsotopicIn univ F) :
    (⟨Quot.mk _ E, ⟨E, rfl, hE⟩⟩ : KnotClass) = ⟨Quot.mk _ F, ⟨F, rfl, hF⟩⟩ := by
  refine Subtype.ext ?_
  exact Quot.sound iso

end ConcordanceSanity
end Khovanov
