import Canon.Topology.Knot.Polynomial.Homfly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod


open Real Khovanov

noncomputable section

namespace QT.Witnesses.Topology.Knot.Polynomial.Homfly

def roundUnknot : PlaneDiagram where
  n := 1
  toFun _ t := ((Real.cos (2 * π * t), Real.sin (2 * π * t)), 0)
  smooth _ := by fun_prop
  periodic _ t := by simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  eq i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hc, hs⟩, -⟩ := h
    have h1 : Real.cos (2 * π * t - 2 * π * s) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]; linear_combination Real.cos_sq_add_sin_sq (2 * π * s)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
    have h2 : (2 * π) * (t - s - k) = 0 := by linear_combination -hk
    have := (mul_eq_zero.1 h2).resolve_left (by positivity)
    exact ⟨k, by linarith⟩
  deriv_ne_zero _ t := by
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    have h := (hasDerivAt_id t).const_mul (2 * π)
    simp only [mul_one, id] at h
    show deriv (fun t : ℝ => (Real.cos (2 * π * t), Real.sin (2 * π * t))) t ≠ 0
    rw [(HasDerivAt.prodMk h.cos h.sin).deriv]
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have hs := neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hπ)
    have hc := (mul_eq_zero.1 h2).resolve_right hπ
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this; norm_num at this
  no_triple _ _ _ _ _ _ h _ := Or.inl (Prod.ext h rfl)
  transverse _ _ _ _ h hne := absurd (Prod.ext h rfl) hne
  finite := Set.Finite.subset Set.finite_empty fun _ ⟨_, _, _, _, h1, h2, hne⟩ =>
    hne (Prod.ext (h1.trans h2.symm) rfl)

theorem roundUnknot_crossings : roundUnknot.crossings = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, h1, h2, hne⟩ =>
    hne (Prod.ext (h1.trans h2.symm) rfl)

theorem roundUnknot_isTrivialKnot : roundUnknot.IsTrivialKnot :=
  ⟨rfl, roundUnknot_crossings⟩

def emptyDiagram : PlaneDiagram where
  n := 0
  toFun := Fin.elim0
  smooth i := i.elim0
  periodic i := i.elim0
  eq i := i.elim0
  deriv_ne_zero i := i.elim0
  no_triple i := i.elim0
  transverse i := i.elim0
  finite := Set.Finite.subset Set.finite_empty fun x hx => by obtain ⟨i, -⟩ := hx; exact i.elim0

def roundUnknotRev : PlaneDiagram where
  n := 1
  toFun _ t := ((Real.cos (2 * π * t), -Real.sin (2 * π * t)), 0)
  smooth _ := by fun_prop
  periodic _ t := by simp only [mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  eq i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    simp only [Prod.mk.injEq, neg_inj] at h
    obtain ⟨⟨hc, hs⟩, -⟩ := h
    have h1 : Real.cos (2 * π * t - 2 * π * s) = 1 := by
      rw [Real.cos_sub, ← hc, ← hs]; linear_combination Real.cos_sq_add_sin_sq (2 * π * s)
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h1
    have h2 : (2 * π) * (t - s - k) = 0 := by linear_combination -hk
    have := (mul_eq_zero.1 h2).resolve_left (by positivity)
    exact ⟨k, by linarith⟩
  deriv_ne_zero _ t := by
    have hπ : (2 : ℝ) * π ≠ 0 := by positivity
    have h := (hasDerivAt_id t).const_mul (2 * π)
    simp only [mul_one, id] at h
    show deriv (fun t : ℝ => (Real.cos (2 * π * t), -Real.sin (2 * π * t))) t ≠ 0
    have hd : HasDerivAt (fun t : ℝ => (Real.cos (2 * π * t), -Real.sin (2 * π * t)))
        (-Real.sin (2 * π * t) * (2 * π), -(Real.cos (2 * π * t) * (2 * π))) t :=
      HasDerivAt.prodMk h.cos h.sin.neg
    rw [hd.deriv]
    intro h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg Prod.snd h0
    simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
    have hs := neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hπ)
    have hc := (mul_eq_zero.1 h2).resolve_right hπ
    have := Real.sin_sq_add_cos_sq (2 * π * t)
    rw [hs, hc] at this; norm_num at this
  no_triple _ _ _ _ _ _ h _ := Or.inl (Prod.ext h rfl)
  transverse _ _ _ _ h hne := absurd (Prod.ext h rfl) hne
  finite := Set.Finite.subset Set.finite_empty fun _ ⟨_, _, _, _, h1, h2, hne⟩ =>
    hne (Prod.ext (h1.trans h2.symm) rfl)

theorem roundUnknotRev_isTrivialKnot : roundUnknotRev.IsTrivialKnot :=
  ⟨rfl, Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, _, h1, h2, hne⟩ =>
    hne (Prod.ext (h1.trans h2.symm) rfl)⟩

theorem range_roundUnknotRev :
    ⋃ i, Set.range (roundUnknotRev.toFun i) = ⋃ i, Set.range (roundUnknot.toFun i) := by
  have key : ∀ (f g : ℝ → (ℝ × ℝ) × ℝ), (∀ t, f t = g (-t)) → Set.range f = Set.range g := by
    intro f g h
    ext y
    exact ⟨fun ⟨t, ht⟩ => ⟨-t, (h t).symm.trans ht⟩,
      fun ⟨t, ht⟩ => ⟨-t, (h (-t)).trans (by rw [neg_neg]; exact ht)⟩⟩
  refine Set.iUnion_congr fun _ => key _ _ fun t => ?_
  show ((Real.cos (2 * π * t), -Real.sin (2 * π * t)), (0 : ℝ)) =
    ((Real.cos (2 * π * -t), Real.sin (2 * π * -t)), 0)
  rw [mul_neg, Real.cos_neg, Real.sin_neg]


open LaurentPolynomial

theorem homfly_normalisations {P : PlaneDiagram → ℤ[T;T⁻¹][T;T⁻¹]}
    (hP : IsHomflyPolynomial P) : P roundUnknot = 1 ∧ P roundUnknotRev = 1 ∧ P emptyDiagram = 1 :=
  ⟨hP.trivialKnot _ roundUnknot_isTrivialKnot, hP.trivialKnot _ roundUnknotRev_isTrivialKnot,
    hP.empty _ rfl⟩

theorem kauffman_normalisations {Λ : PlaneDiagram → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : IsKauffmanRegular Λ) :
    Λ roundUnknot = 1 ∧ Λ roundUnknotRev = 1 ∧ Λ emptyDiagram = 1 ∧
      Λ roundUnknotRev = Λ roundUnknot :=
  ⟨hΛ.trivialKnot _ roundUnknot_isTrivialKnot, hΛ.trivialKnot _ roundUnknotRev_isTrivialKnot,
    hΛ.empty _ rfl, hΛ.unoriented _ _ range_roundUnknotRev⟩

theorem homfly_agree {P Q : PlaneDiagram → ℤ[T;T⁻¹][T;T⁻¹]} (hP : IsHomflyPolynomial P)
    (hQ : IsHomflyPolynomial Q) :
    P roundUnknot = Q roundUnknot ∧ P emptyDiagram = Q emptyDiagram :=
  ⟨(homfly_normalisations hP).1.trans (homfly_normalisations hQ).1.symm,
    (homfly_normalisations hP).2.2.trans (homfly_normalisations hQ).2.2.symm⟩

end QT.Witnesses.Topology.Knot.Polynomial.Homfly
