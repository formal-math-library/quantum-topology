import Canon.Topology.Knot.FiniteType.Goussarov

open Set Real
open scoped ContDiff

namespace GoussarovFurtherChecks2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Every knot type is the knot type `KnotType.mk k` of a parametrized knot `k`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.2.6, unnumbered.
Catalogue: qt-def-goussarov-group. -/
theorem exists_mk_eq (K : KnotType) : ∃ k : ParametrizedKnot, KnotType.mk k = K := by
  obtain ⟨o, rfl⟩ := Quot.exists_rep (r := OrientedKnot.Isotopic) K
  obtain ⟨k, rfl⟩ := Quot.exists_rep (r := ParametrizedKnot.Reparam 1) o
  exact ⟨k, rfl⟩

/-- Two members of a family of knots depending smoothly on a real parameter have one knot type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.2.6, unnumbered.
Catalogue: qt-def-goussarov-group. -/
theorem mk_eq_of_contDiff {F : ℝ → ParametrizedKnot}
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 (Circle.exp p.2)) (a b : ℝ) :
    KnotType.mk (F a) = KnotType.mk (F b) :=
  Quot.sound ⟨_, _, rfl, rfl, ⟨univ, F, ⟨inferInstance, hF.contDiffOn⟩, a, trivial, rfl⟩, b,
    trivial, rfl⟩

/-- The translate `z ↦ k z + v` of a parametrized knot `k` is a parametrized knot of the same
knot type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.2.6, unnumbered.
Catalogue: qt-def-goussarov-group. -/
theorem exists_mk_eq_add (k : ParametrizedKnot) (v : ℝ³) :
    ∃ k' : ParametrizedKnot, (∀ z, k' z = k z + v) ∧ KnotType.mk k' = KnotType.mk k := by
  let F : ℝ → ParametrizedKnot := fun u =>
    { toFun := fun z => k z + u • v
      injective' := fun _ _ h => k.injective' (add_right_cancel h)
      contDiff' := k.contDiff'.add contDiff_const
      deriv_ne_zero' := fun t => by rw [deriv_add_const]; exact k.deriv_ne_zero' t }
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 (Circle.exp p.2) :=
    (k.contDiff'.comp contDiff_snd).add (contDiff_fst.smul contDiff_const)
  have h0 : F 0 = k := DFunLike.ext _ _ fun z => by
    show k z + (0 : ℝ) • v = k z
    rw [zero_smul, add_zero]
  refine ⟨F 1, fun z => ?_, ?_⟩
  · show k z + (1 : ℝ) • v = k z + v
    rw [one_smul]
  · rw [mk_eq_of_contDiff hF 1 0, h0]

/-- The multiple `z ↦ c • k z`, `0 < c`, of a parametrized knot `k` is a parametrized knot of
the same knot type.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.2.6, unnumbered.
Catalogue: qt-def-goussarov-group. -/
theorem exists_mk_eq_smul (k : ParametrizedKnot) {c : ℝ} (hc : 0 < c) :
    ∃ k' : ParametrizedKnot, (∀ z, k' z = c • k z) ∧ KnotType.mk k' = KnotType.mk k := by
  let F : ℝ → ParametrizedKnot := fun u =>
    { toFun := fun z => Real.exp (u * Real.log c) • k z
      injective' := fun _ _ h => k.injective' (smul_right_injective ℝ³ (exp_pos _).ne' h)
      contDiff' := by
        show ContDiff ℝ ∞ fun t => Real.exp (u * Real.log c) • k (Circle.exp t)
        exact (contDiff_const (c := Real.exp (u * Real.log c))).smul k.contDiff'
      deriv_ne_zero' := fun t => by
        show deriv (Real.exp (u * Real.log c) • fun t => k (Circle.exp t)) t ≠ 0
        rw [deriv_const_smul_field]
        exact smul_ne_zero (exp_pos _).ne' (k.deriv_ne_zero' t) }
  have hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 (Circle.exp p.2) :=
    (Real.contDiff_exp.comp (contDiff_fst.mul (contDiff_const (c := Real.log c)))).smul
      (k.contDiff'.comp contDiff_snd)
  have h0 : F 0 = k := DFunLike.ext _ _ fun z => by
    show Real.exp (0 * Real.log c) • k z = k z
    rw [zero_mul, Real.exp_zero, one_smul]
  refine ⟨F 1, fun z => ?_, ?_⟩
  · show Real.exp (1 * Real.log c) • k z = c • k z
    rw [one_mul, Real.exp_log hc]
  · rw [mk_eq_of_contDiff hF 1 0, h0]

/-- The knot `z ↦ k (e^{iθ} z)`, `k` precomposed with a rotation of the circle (a
reparametrization of degree `1`), is a parametrized knot of the same knot type as `k`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §14.2.6, unnumbered.
Catalogue: qt-def-goussarov-group. -/
theorem exists_mk_eq_comp_mul (k : ParametrizedKnot) (θ : ℝ) :
    ∃ k' : ParametrizedKnot, (∀ z, k' z = k (Circle.exp θ * z)) ∧
      KnotType.mk k' = KnotType.mk k := by
  have he : (fun t => k (Circle.exp θ * Circle.exp t)) = fun t => k (Circle.exp (t + θ)) :=
    funext fun t => by rw [Circle.exp_add, mul_comm]
  let k' : ParametrizedKnot :=
    { toFun := fun z => k (Circle.exp θ * z)
      injective' := k.injective'.comp (mul_right_injective (Circle.exp θ))
      contDiff' := by
        show ContDiff ℝ ∞ fun t => k (Circle.exp θ * Circle.exp t)
        rw [he]
        exact k.contDiff'.comp (contDiff_id.add contDiff_const)
      deriv_ne_zero' := fun t => by
        show deriv (fun t => k (Circle.exp θ * Circle.exp t)) t ≠ 0
        rw [he, show deriv (fun t => k (Circle.exp (t + θ))) t =
          deriv (fun s => k (Circle.exp s)) (t + θ) from
          deriv_comp_add_const (fun s => k (Circle.exp s)) θ t]
        exact k.deriv_ne_zero' (t + θ) }
  have hr : ParametrizedKnot.Reparam 1 k k' :=
    ⟨fun z => Circle.exp θ * z, ⟨fun t => t + θ, contDiff_id.add contDiff_const,
      fun t => by
        simp only [Units.val_one, Int.cast_one, one_mul, deriv_add_const, deriv_id'', zero_lt_one],
      fun t => by
        simp only [Units.val_one, Int.cast_one, one_mul]
        ring,
      fun t => by rw [Circle.exp_add, mul_comm]⟩, rfl⟩
  refine ⟨k', fun z => rfl, ?_⟩
  exact (congrArg (Quot.mk OrientedKnot.Isotopic) (Quot.sound hr)).symm

end GoussarovFurtherChecks2
