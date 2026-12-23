/-
Tests for families of complex vector spaces.
-/
import Canon.Lemmas.FurtherNotions.ComplexFamily
import Canon.Lemmas.Supergeometry.Line.ConstantTwist
import Canon.Lemmas.Supergeometry.Line.Untwisted
import Canon.Lemmas.Supergeometry.LineLocalIsometry
import Canon.Lemmas.Supergeometry.SuperLine
import Canon.Lemmas.Supergeometry.TensorFrames
import Canon.Supergeometry.EuclideanLine.FieldTheory.Scalars

/-!
# Tests for families of complex vector spaces

Sections are multiplied by real numbers in exactly one way.  A multiplication by complex numbers is
the same as an even linear operator with square `-1`, and makes the sections a module over the
complex functions.  The real functions have none, nor has a family with one even and one odd
generator.

A family is free on a section over the complex numbers exactly if its sections are the multiples of
that section by complex functions.  The complex functions are free on `1`, but not on a function
with a zero.

Tensor products over the complex functions are unique, and complexifications of tensor products over
the real functions are examples.  So the tensor square of the complex functions has rank one, and
not rank four, as over the real functions.  The complex functions are a unit, and the two families
of a tensor product may be exchanged by the sign rule.
-/

noncomputable section

namespace FurtherNotions.ScalarsSanity

open TopologicalSpace Supermanifold ModuleSheaf

variable {S : Supermanifold.{0}} {V V' W W' : ModuleSheaf S}

/-- There is exactly one multiplication by real numbers. -/
theorem nonempty_unique_real (V : ModuleSheaf S) : Nonempty (Unique (Scalars ℝ V)) :=
  ⟨⟨⟨.real V⟩, fun _ => Subsingleton.elim _ _⟩⟩

theorem imaginary_imaginary (s : Scalars ℂ V) {U : Opens S.space} (x : V.sections U) :
    s.app U Complex.I (s.app U Complex.I x) = -x := by
  rw [← Module.End.mul_apply, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  rfl

/-- The complex structures on a family are the linear operators with square `-1`. -/
theorem bijective_imaginary (V : ModuleSheaf S) : Function.Bijective fun s : Scalars ℂ V =>
    (⟨⟨fun U => s.app U Complex.I, fun U => s.continuous U _, fun h x => s.natural h _ x,
      fun U a x => s.app_smul U _ a x, fun U x => s.app_parity U _ x⟩,
        fun _ x => imaginary_imaginary s x⟩ :
        {J : Operator V V // ∀ U x, J.app U (J.app U x) = -x}) := by
  refine ⟨fun s t h => ?_, fun ⟨J, hJJ⟩ => ?_⟩
  · have h' (U) : s.app U Complex.I = t.app U Complex.I :=
      congrArg (fun J : Operator V V => J.app U) (congrArg Subtype.val h)
    exact Scalars.ext (funext fun U => Complex.algHom_ext (h' U))
  · have key (U) (c : ℂ) (x : V.sections U) :
        Complex.lift ⟨J.app U, LinearMap.ext (hJJ U)⟩ c x = c.re • x + c.im • J.app U x := rfl
    refine ⟨⟨fun U => Complex.lift ⟨J.app U, LinearMap.ext (hJJ U)⟩, fun U c => ?_,
      fun h c x => ?_, fun U c a x => ?_, fun U c x => ?_⟩, Subtype.ext (Operator.ext (funext
        fun U => LinearMap.ext fun x => (key U _ x).trans ?_))⟩
    · exact (continuous_const_smul c.re).add ((J.continuous U).const_smul c.im)
    · simp only [key, map_add, map_smul, J.natural]
    · rw [key, key, J.map_smul, smul_add, smul_comm a, smul_comm a]
    · simp only [key, map_add, map_smul, J.map_parity]
    · rw [Complex.I_re, Complex.I_im, zero_smul, zero_add, one_smul]

/-- Complex functions `a + ib` act on the sections, compatibly with their products. -/
theorem mul_complex_smul (s : Scalars ℂ V) {U : Opens S.space} (a b c d : S.functions U)
    (x : V.sections U) : (a * c - b * d) • x + (a * d + b * c) • s.app U Complex.I x =
      a • (c • x + d • s.app U Complex.I x) +
        b • s.app U Complex.I (c • x + d • s.app U Complex.I x) := by
  simp only [map_add, s.app_smul, imaginary_imaginary, smul_add, smul_neg, mul_smul, sub_smul,
    add_smul]
  abel

theorem mul_self_ne (x : (⊤ : Opens S.space)) (f : S.functions ⊤) :
    S.evalAt x (f * f) ≠ S.evalAt x (-1 : S.functions ⊤) := by
  rw [map_mul, map_neg, map_one]
  nlinarith [mul_self_nonneg (S.evalAt x f)]

/-- The real functions have no complex structure. -/
theorem isEmpty_functions [Nonempty S.space] : IsEmpty (Scalars ℂ (functionsSheaf S)) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty S.space›
  let f : S.functions ⊤ := s.app ⊤ Complex.I (1 : S.functions ⊤)
  have h : f * f = -1 := by
    have h := s.app_smul ⊤ Complex.I f (1 : S.functions ⊤)
    refine h.symm.trans ((congrArg (s.app ⊤ Complex.I) (mul_one f)).trans ?_)
    exact imaginary_imaginary s (1 : S.functions ⊤)
  exact mul_self_ne ⟨x, trivial⟩ f (congrArg (S.evalAt _) h)

/-- A family with one even and one odd generator has no complex structure. -/
theorem isEmpty_of_basis [Nonempty S.space] {e o : V.sections ⊤} (he : V.parity ⊤ e = e)
    (ho : V.parity ⊤ o = -o)
    (h : ∀ x, ∃! a : S.functions ⊤ × S.functions ⊤, a.1 • e + a.2 • o = x) :
    IsEmpty (Scalars ℂ V) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x⟩ := ‹Nonempty S.space›
  let J := s.app ⊤ Complex.I
  obtain ⟨⟨a, b⟩, hJe, hu⟩ := h (J e)
  obtain ⟨⟨c, d⟩, hJo, -⟩ := h (J o)
  have hb : (S.functions ⊤).parity b = -b := by
    have h := hu ((S.functions ⊤).parity a, -(S.functions ⊤).parity b) (by
      refine Eq.trans ?_ ((congrArg (V.parity ⊤) hJe).trans
        ((s.app_parity ⊤ Complex.I e).symm.trans (congrArg J he)))
      rw [map_add, V.parity_smul, V.parity_smul, he, ho, smul_neg, neg_smul])
    exact neg_eq_iff_eq_neg.1 (Prod.ext_iff.1 h).2
  have h₁ : a * a + b * c = -1 := by
    refine (Prod.ext_iff.1 ((h (-e)).unique (y₁ := (a * a + b * c, a * b + b * d))
      (y₂ := (-1, 0)) ?_ ?_)).1
    · refine Eq.trans ?_ (imaginary_imaginary s e)
      refine Eq.trans ?_ (congrArg J hJe)
      refine Eq.trans ?_ (map_add J _ _).symm
      refine Eq.trans ?_ (congrArg₂ (· + ·) (s.app_smul ⊤ _ a e) (s.app_smul ⊤ _ b o)).symm
      refine Eq.trans ?_ (congrArg₂ (a • · + b • ·) hJe hJo)
      simp only [add_smul, mul_smul, smul_add]
      abel
    · change (-1 : S.functions ⊤) • e + (0 : S.functions ⊤) • o = -e
      rw [neg_smul, one_smul, zero_smul, add_zero]
  refine mul_self_ne ⟨x, trivial⟩ a ?_
  rw [← h₁, map_add, map_mul _ b, evalAt_of_odd hb, zero_mul, add_zero]

theorem isFreeOn_one (S : Supermanifold.{0}) : (complexScalars (functionsSheaf S)).IsFreeOn
    (![1, 0] : Fin 2 → S.functions ⊤) := by
  have h : (realSection (functionsSheaf S)).app ⊤ (1 : S.functions ⊤) =
    (![1, 0] : Fin 2 → S.functions ⊤) := funext fun i => by fin_cases i <;> rfl
  exact h ▸ isFreeOn_complexScalars (.of_real (s := .real _) (isFreeOn_functionsSheaf S)
    (map_one (S.functions ⊤).parity))

theorem app_I_functions {U : Opens S.space} (a b : S.functions U) :
    (complexScalars (functionsSheaf S)).app U Complex.I (![a, b] : Fin 2 → S.functions U) =
      (![-b, a] : Fin 2 → S.functions U) :=
  (app_I _).trans (funext fun i => by fin_cases i <;> rfl)

/-- The complex functions, given by their real and their imaginary part, have a complex structure
and are free on the function `1`. -/
theorem exists_complexFunctions (S : Supermanifold.{0}) :
    ∃ s : Scalars ℂ (freeFamily S (Fin 2)), s.IsFreeOn (![1, 0] : Fin 2 → S.functions ⊤) ∧
      ∀ U (a b : S.functions U), s.app U Complex.I (![a, b] : Fin 2 → S.functions U) =
        (![-b, a] : Fin 2 → S.functions U) :=
  ⟨_, isFreeOn_one S, fun _ => app_I_functions⟩

section Linear

variable {𝕜 : Type} [RCLike 𝕜] {s : Scalars 𝕜 V} {s' : Scalars 𝕜 V'} {t : Scalars 𝕜 W}
  {t' : Scalars 𝕜 W'}

theorem comp_isLinear {L : Operator W W'} {K : Operator V W} (hL : t.IsLinear t' L)
    (hK : s.IsLinear t K) : s.IsLinear t' (L.comp K) :=
  fun U c x => (congrArg (L.app U) (hK U c x)).trans (hL U c _)

theorem id_isLinear : s.IsLinear s (.id V) :=
  fun _ _ _ => rfl

/-- Two families that are free on one section are isomorphic. -/
theorem exists_inverse {e : V.sections ⊤} {e' : W.sections ⊤} (he : s.IsFreeOn e)
    (he' : t.IsFreeOn e') {L : Operator V W} (hL : s.IsLinear t L) (hL' : L.app ⊤ e = e') :
    ∃ K : Operator W V, L.comp K = .id W ∧ K.comp L = .id V := by
  obtain ⟨K, ⟨hK, hK'⟩, -⟩ := he'.2 V s e he.1
  exact ⟨K, (he'.2 W t e' he'.1).unique ⟨comp_isLinear hL hK, (congrArg (L.app ⊤) hK').trans hL'⟩
      ⟨id_isLinear, rfl⟩,
    (he.2 V s e he.1).unique ⟨comp_isLinear hK hL, (congrArg (K.app ⊤) hL').trans hK'⟩
      ⟨id_isLinear, rfl⟩⟩

/-- Two tensor products of the same families are isomorphic. -/
theorem bijective_of_isTensor {m : Bilinear V V' W} {m' : Bilinear V V' W'}
    (hm : s.IsTensor s' t m) (hm' : s.IsTensor s' t' m') {L : Operator W W'} (hL : t.IsLinear t' L)
    (h : ∀ U x y, L.app U (m.app U x y) = m'.app U x y) (U : Opens S.space) :
    Function.Bijective (L.app U) := by
  obtain ⟨K, ⟨hK, h'⟩, -⟩ := hm'.2 W t m hm.1
  have h₁ : L.comp K = .id W' := (hm'.2 W' t' m' hm'.1).unique ⟨comp_isLinear hL hK, fun U x y =>
    (congrArg (L.app U) (h' U x y)).trans (h U x y)⟩ ⟨id_isLinear, fun _ _ _ => rfl⟩
  have h₂ : K.comp L = .id W := (hm.2 W t m hm.1).unique ⟨comp_isLinear hK hL, fun U x y =>
    (congrArg (K.app U) (h U x y)).trans (h' U x y)⟩ ⟨id_isLinear, fun _ _ _ => rfl⟩
  exact Function.bijective_iff_has_inverse.2 ⟨K.app U,
    fun x => congrArg (fun L : Operator W W => L.app U x) h₂,
    fun x => congrArg (fun L : Operator W' W' => L.app U x) h₁⟩

end Linear

/-- The multiples of an even section by complex functions. -/
def multiples (s : Scalars ℂ V) {e : V.sections ⊤} (he : V.parity ⊤ e = e) :
    Operator (freeFamily S (Fin 2)) V :=
  complexOperator s (smulOperator V e he)

theorem multiples_one (s : Scalars ℂ V) {e : V.sections ⊤} (he : V.parity ⊤ e = e) :
    (multiples s he).app ⊤ (![1, 0] : Fin 2 → S.functions ⊤) = e := by
  change (1 : S.functions ⊤) • V.restrict le_top e +
    s.app ⊤ Complex.I ((0 : S.functions ⊤) • V.restrict le_top e) = e
  rw [zero_smul, map_zero, add_zero, one_smul, V.restrict_refl]

theorem isLinear_multiples (s : Scalars ℂ V) {e : V.sections ⊤} (he : V.parity ⊤ e = e) :
    (complexScalars _).IsLinear s (multiples s he) :=
  isLinear_complexOperator

/-- **A family is free on an even section over the complex numbers exactly if its sections are the
multiples of that section by complex functions.** -/
theorem isFreeOn_iff {s : Scalars ℂ V} {e : V.sections ⊤} : s.IsFreeOn e ↔ V.parity ⊤ e = e ∧
    ∀ U : Opens S.space, IsHomeomorph fun a : (freeFamily S (Fin 2)).sections U =>
      (show S.functions U from a 0) • V.restrict le_top e +
        s.app U Complex.I ((show S.functions U from a 1) • V.restrict le_top e) := by
  refine and_congr_right fun he => ?_
  let M := multiples s he
  have hM := isLinear_multiples s he
  refine ⟨fun h U => ?_, fun h W t w hw => ?_⟩
  · obtain ⟨K, h, h'⟩ := exists_inverse (isFreeOn_one S) ⟨he, h⟩ hM (multiples_one s he)
    exact (Homeomorph.mk ⟨_, K.app U, fun a => congrArg (fun L : Operator _ _ => L.app U a) h',
      fun x => congrArg (fun L : Operator _ _ => L.app U x) h⟩ (M.continuous U)
        (K.continuous U)).isHomeomorph
  · have hb (U) : Function.Bijective (M.app U) := (h U).bijective
    let E U := LinearEquiv.ofBijective _ (hb U)
    have hE {U} (x : V.sections U) : M.app U ((E U).symm x) = x := (E U).apply_symm_apply x
    let K : Operator V (freeFamily S (Fin 2)) :=
      { app := fun U => (E U).symm
        continuous := fun U => (h U).homeomorph.symm.continuous.congr fun x => (hb U).1
          (((h U).homeomorph.apply_symm_apply x).trans (hE x).symm)
        natural := fun {U U'} h x => (hb U).1
          ((hE _).trans ((M.natural h _).trans (congrArg (V.restrict h) (hE x))).symm)
        map_smul := fun U a x => (hb U).1
          ((hE _).trans ((M.map_smul U a _).trans (congrArg (a • ·) (hE x))).symm)
        map_parity := fun U x => (hb U).1
          ((hE _).trans ((M.map_parity U _).trans (congrArg (V.parity U) (hE x))).symm) }
    have hK : s.IsLinear (complexScalars _) K := fun U c x => (hb U).1
      ((hE _).trans ((hM U c _).trans (congrArg (s.app U c) (hE x))).symm)
    have hK' : K.app ⊤ e = (![1, 0] : Fin 2 → S.functions ⊤) :=
      (hb ⊤).1 ((hE e).trans (multiples_one s he).symm)
    obtain ⟨L, ⟨hL, hL'⟩, hu⟩ := (isFreeOn_one S).2 W t w hw
    refine ⟨L.comp K, ⟨comp_isLinear hL hK, (congrArg (L.app ⊤) hK').trans hL'⟩, fun L' h' => ?_⟩
    have h₁ := hu (L'.comp M) ⟨comp_isLinear h'.1 hM,
      (congrArg (L'.app ⊤) (multiples_one s he)).trans h'.2⟩
    exact Operator.ext (funext fun U => LinearMap.ext fun x =>
      (congrArg (L'.app U) (hE x)).symm.trans
        (congrArg (fun L : Operator _ _ => L.app U ((E U).symm x)) h₁))

/-- The complex functions are not free on a function with a zero. -/
theorem not_isFreeOn_of_zero {x : (⊤ : Opens S.space)} {a b : S.functions ⊤} (ha : S.evalAt x a = 0)
    (hb : S.evalAt x b = 0) :
    ¬ (complexScalars (functionsSheaf S)).IsFreeOn (![a, b] : Fin 2 → S.functions ⊤) := by
  intro h
  obtain ⟨c, hc⟩ := ((isFreeOn_iff.1 h).2 ⊤).surjective (![1, 0] : Fin 2 → S.functions ⊤)
  let p : S.functions ⊤ := c 0
  let q : S.functions ⊤ := c 1
  let v : (freeFamily S (Fin 2)).sections ⊤ := (![a, b] : Fin 2 → S.functions ⊤)
  have hv := congrArg (fun z : (freeFamily S (Fin 2)).sections ⊤ => p • z +
    (complexScalars (functionsSheaf S)).app ⊤ Complex.I (q • z))
      ((freeFamily S (Fin 2)).restrict_refl ⊤ v)
  have h₁ : p * a + -(q * b) = 1 := (congrArg (p * a + ·) (congrFun (app_I (q • v)) 0)).symm.trans
    (congrFun (hv.symm.trans hc) 0)
  have h₂ := congrArg (S.evalAt x) h₁
  rw [map_add, map_neg, map_mul, map_mul, ha, hb, mul_zero, mul_zero, neg_zero, add_zero,
    map_one] at h₂
  exact zero_ne_one h₂

/-- On the line, the complex functions are free on `1` but not on the coordinate. -/
theorem exists_not_isFreeOn : ∃ s : Scalars ℂ (freeFamily (superLine 0) (Fin 2)),
    s.IsFreeOn (![1, 0] : Fin 2 → (superLine 0).functions ⊤) ∧
      ¬ s.IsFreeOn (![evenCoordinate 0, 0] : Fin 2 → (superLine 0).functions ⊤) :=
  ⟨_, isFreeOn_one _, not_isFreeOn_of_zero (evalAt_evenCoordinate
    (⟨⟨0, trivial⟩, trivial⟩ : (⊤ : Opens (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))) 0) (map_zero _)⟩

/-- **The complexification of a tensor product over the real functions is a tensor product over the
complex functions**, with the product `(a + ib)(c + id) = (ac - bd) + i(ad + bc)`. -/
theorem exists_isTensor {m : Bilinear V V' W} (hm : m.IsTensor) :
    ∃ (s : Scalars ℂ (V.power (Fin 2))) (s' : Scalars ℂ (V'.power (Fin 2)))
      (t : Scalars ℂ (W.power (Fin 2)))
      (b : Bilinear (V.power (Fin 2)) (V'.power (Fin 2)) (W.power (Fin 2))), s.IsTensor s' t b ∧
        ∀ U x y, b.app U x y = ![m.app U (x 0) (y 0) - m.app U (x 1) (y 1),
          m.app U (x 0) (y 1) + m.app U (x 1) (y 0)] :=
  ⟨_, _, _, _, isTensor_complexBilinear hm, fun U x y => funext fun i => by
    fin_cases i
    · exact (sub_eq_add_neg _ _).symm
    · rfl⟩

/-- Multiplication of complex functions is their tensor product over the complex functions. -/
theorem exists_isTensor_functions (S : Supermanifold.{0}) :
    ∃ (s : Scalars ℂ (freeFamily S (Fin 2)))
      (m : Bilinear (freeFamily S (Fin 2)) (freeFamily S (Fin 2)) (freeFamily S (Fin 2))),
      s.IsTensor s s m ∧ ∀ U (x y : Fin 2 → S.functions U),
        m.app U x y = (![x 0 * y 0 - x 1 * y 1, x 0 * y 1 + x 1 * y 0] : Fin 2 → S.functions U) :=
  ⟨_, _, isTensor_complexBilinear (isTensor_mulBilinear S), fun U x y => funext fun i => by
    fin_cases i
    · exact (sub_eq_add_neg _ _).symm
    · rfl⟩

/-- The tensor square of the complex functions over the real functions, which has rank four, is no
tensor product over the complex functions. -/
theorem not_isTensor_outer [Nonempty S.space] (s : Scalars ℂ (freeFamily S (Fin 2)))
    (t : Scalars ℂ (freeFamily S (Fin 2 × Fin 2))) : ¬ s.IsTensor s t outer := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty S.space›
  let e : Fin 2 → S.functions ⊤ := ![1, 0]
  let J := s.app ⊤ Complex.I
  let a : S.functions ⊤ := J e 0
  let b : S.functions ⊤ := J e 1
  have h₀ := (h.1 ⊤ Complex.I e e).1.trans (h.1 ⊤ Complex.I e e).2.symm
  have h₁ : b * 1 = 0 * a := congrFun h₀ (1, 0)
  have h₂ : J e = a • e := funext fun i => by
    fin_cases i
    · exact (mul_one a).symm
    · exact (mul_one b).symm.trans (h₁.trans ((zero_mul a).trans (mul_zero a).symm))
  have h₃ : J (J e) = a • a • e :=
    (congrArg J h₂).trans ((s.app_smul ⊤ _ a e).trans (congrArg (a • ·) h₂))
  have h₄ : a * (a * 1) = -1 := congrFun (h₃.symm.trans (imaginary_imaginary s e)) 0
  rw [mul_one] at h₄
  exact mul_self_ne ⟨x, trivial⟩ a (congrArg (S.evalAt _) h₄)

/-- It is enough that a bilinear map is linear for the imaginary unit. -/
theorem isBilinear_of_I {s : Scalars ℂ V} {s' : Scalars ℂ V'} {t : Scalars ℂ W}
    {b : Bilinear V V' W} (h : ∀ U x y, b.app U (s.app U Complex.I x) y =
      t.app U Complex.I (b.app U x y) ∧ b.app U x (s'.app U Complex.I y) =
        t.app U Complex.I (b.app U x y)) : s.IsBilinear s' t b := fun U c x y => by
  rw [app_complex s c, app_complex s' c, app_complex t c]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, (h U x y).1, (h U x y).2,
    and_self]

/-- The complex functions act on a complex family: `a + ib` carries `x` to `a x + b (i x)`. -/
def action (s : Scalars ℂ V) : Bilinear (freeFamily S (Fin 2)) V V :=
  let J : Operator V V :=
    { app := fun U => s.app U Complex.I
      continuous := fun U => s.continuous U _
      natural := fun h x => s.natural h _ x
      map_smul := fun U a x => s.app_smul U _ a x
      map_parity := fun U x => s.app_parity U _ x }
  let part (i : Fin 2) : Operator (freeFamily S (Fin 2)) (functionsSheaf S) :=
    { app := fun _ => LinearMap.proj i
      continuous := fun _ => continuous_apply i
      natural := fun _ _ => rfl
      map_smul := fun _ _ _ => rfl
      map_parity := fun _ _ => rfl }
  .sum fun i => (Operator.smulBilinear (![.id V, J] i)).precomp (part i) (.id V)

theorem action_apply (s : Scalars ℂ V) {U : Opens S.space}
    (a : (freeFamily S (Fin 2)).sections U) (x : V.sections U) : (action s).app U a x =
      (show S.functions U from a 0) • x + (show S.functions U from a 1) • s.app U Complex.I x :=
  (Bilinear.sum_apply _ _ _).trans (Fin.sum_univ_two _)

/-- The complex function `1`. -/
def unit (U : Opens S.space) : (freeFamily S (Fin 2)).sections U :=
  (![1, 0] : Fin 2 → S.functions U)

theorem eq_smul_unit {U : Opens S.space} (a : (freeFamily S (Fin 2)).sections U) :
    (show S.functions U from a 0) • unit U + (complexScalars (functionsSheaf S)).app U Complex.I
      ((show S.functions U from a 1) • unit U) = a := by
  rw [app_I]
  refine funext fun i => ?_
  fin_cases i
  · change (show S.functions U from a 0) * 1 + -((show S.functions U from a 1) * 0) = a 0
    rw [mul_one, mul_zero, neg_zero, add_zero]
  · change (show S.functions U from a 0) * 0 + (show S.functions U from a 1) * 1 = a 1
    rw [mul_zero, mul_one, zero_add]

theorem app_unit {s : Scalars ℂ V} {t : Scalars ℂ W} {b : Bilinear (freeFamily S (Fin 2)) V W}
    (hb : (complexScalars (functionsSheaf S)).IsBilinear s t b) {U : Opens S.space}
    (a : (freeFamily S (Fin 2)).sections U) (x : V.sections U) :
    (show S.functions U from a 0) • b.app U (unit U) x +
      t.app U Complex.I ((show S.functions U from a 1) • b.app U (unit U) x) = b.app U a x := by
  rw [← b.app_smul_left, ← b.app_smul_left, ← (hb U Complex.I _ x).1, ← LinearMap.add_apply,
    ← map_add, eq_smul_unit]

theorem isBilinear_action (s : Scalars ℂ V) :
    (complexScalars (functionsSheaf S)).IsBilinear s s (action s) :=
  isBilinear_of_I fun U a x => by
    have h (f g : S.functions U) : -g • x + f • s.app U Complex.I x =
        s.app U Complex.I (f • x + g • s.app U Complex.I x) := by
      rw [map_add, s.app_smul, s.app_smul, imaginary_imaginary, smul_neg, neg_smul, add_comm]
    have h' (f g : S.functions U) : f • s.app U Complex.I x +
        g • s.app U Complex.I (s.app U Complex.I x) =
          s.app U Complex.I (f • x + g • s.app U Complex.I x) := by
      rw [map_add, s.app_smul, s.app_smul]
    rw [app_I, action_apply, action_apply, action_apply]
    exact ⟨h _ _, h' _ _⟩

theorem isTensor_action (s : Scalars ℂ V) :
    (complexScalars (functionsSheaf S)).IsTensor s s (action s) := by
  refine ⟨isBilinear_action s, fun W t b hb => ?_⟩
  have hp : (freeFamily S (Fin 2)).parity ⊤ (unit ⊤) = unit ⊤ := funext fun i => by
    fin_cases i
    · exact map_one (S.functions ⊤).parity
    · exact map_zero (S.functions ⊤).parity
  have hr (U : Opens S.space) : (freeFamily S (Fin 2)).restrict le_top (unit ⊤) = unit U :=
    funext fun i => by
      fin_cases i
      · exact map_one (S.restrict le_top).toAlgHom
      · exact map_zero (S.restrict le_top).toAlgHom
  have hL (U) (x : V.sections U) : (b.applyLeft hp).app U x = b.app U (unit U) x :=
    congrArg (b.app U · x) (hr U)
  refine ⟨b.applyLeft hp, ⟨fun U c x => ?_, fun U a x => ?_⟩, fun L ⟨_, hL'⟩ => ?_⟩
  · rw [hL, hL, (hb U c _ x).2]
  · rw [action_apply, map_add, (b.applyLeft hp).map_smul, (b.applyLeft hp).map_smul, hL, hL,
      (hb U Complex.I _ x).2, ← t.app_smul, app_unit hb]
  · refine Operator.ext (funext fun U => LinearMap.ext fun x => ?_)
    refine (congrArg (L.app U) ?_).trans ((hL' U (unit U) x).trans (hL U x).symm)
    refine ((action_apply s (unit U) x).trans ?_).symm
    change (1 : S.functions U) • x + (0 : S.functions U) • _ = x
    rw [one_smul, zero_smul, add_zero]

/-- **Unit law**: every complex family is its own tensor product with the complex functions. -/
theorem exists_isTensor_unit (s : Scalars ℂ V) :
    ∃ (u : Scalars ℂ (freeFamily S (Fin 2))) (m : Bilinear (freeFamily S (Fin 2)) V V),
      u.IsTensor s s m ∧ ∀ U (a b : S.functions U) x,
        m.app U (![a, b] : Fin 2 → S.functions U) x = a • x + b • s.app U Complex.I x :=
  ⟨_, _, isTensor_action s, fun _ _ _ => action_apply s _⟩

/-- A bilinear map with its arguments exchanged by the sign rule. -/
def exchange (m : Bilinear V V' W) : Bilinear V' V W where
  app U := (2⁻¹ : ℝ) • ((m.app U).flip + (m.app U).flip ∘ₗ V'.parity U +
    (m.app U).flip.compl₂ (V.parity U) - (m.app U).flip.compl₁₂ (V'.parity U) (V.parity U))
  continuous U := by
    have h {K : V.sections U → V.sections U} {K' : V'.sections U → V'.sections U}
        (hK : Continuous K) (hK' : Continuous K') :
        Continuous fun p : V'.sections U × V.sections U => m.app U (K p.2) (K' p.1) :=
      (m.continuous U).comp ((hK.comp continuous_snd).prodMk (hK'.comp continuous_fst))
    have hV := V.continuous_parity U
    have hV' := V'.continuous_parity U
    exact ((((h continuous_id continuous_id).add (h continuous_id hV')).add
      (h hV continuous_id)).sub (h hV hV')).const_smul (2⁻¹ : ℝ)
  natural {U U'} h y x := by
    change (2⁻¹ : ℝ) • (m.app U _ _ + m.app U _ (V'.parity U _) + m.app U (V.parity U _) _ -
      m.app U (V.parity U _) (V'.parity U _)) = W.restrict h ((2⁻¹ : ℝ) • (m.app U' x y +
        m.app U' x (V'.parity U' y) + m.app U' (V.parity U' x) y -
          m.app U' (V.parity U' x) (V'.parity U' y)))
    simp only [← V.restrict_parity, ← V'.restrict_parity, m.natural, map_smul, map_add, map_sub]
  app_smul_left U a y x := by
    change (2⁻¹ : ℝ) • (m.app U _ _ + m.app U _ (V'.parity U _) + m.app U (V.parity U _) _ -
      m.app U (V.parity U _) (V'.parity U _)) = a • (2⁻¹ : ℝ) • (m.app U x y +
        m.app U x (V'.parity U y) + m.app U (V.parity U x) y -
          m.app U (V.parity U x) (V'.parity U y))
    have h₀ : evenPart ((S.functions U).parity a) = evenPart a := by
      rw [evenPart, (S.functions U).parity_parity, add_comm, evenPart]
    have h₁ : oddComponent ((S.functions U).parity a) = -oddComponent a := by
      rw [oddComponent, (S.functions U).parity_parity, ← neg_sub, smul_neg, oddComponent]
    have h (z : W.sections U) : a • z = evenPart a • z + oddComponent a • z := by
      rw [← add_smul, evenPart_add_oddComponent]
    rw [smul_comm a, h]
    simp only [V'.parity_smul, m.app_smul_right, V.parity_parity, h₀, h₁, neg_smul, smul_neg,
      smul_add, smul_sub]
    abel
  app_smul_right U a y x := by
    change (2⁻¹ : ℝ) • (m.app U _ _ + m.app U _ (V'.parity U _) + m.app U (V.parity U _) _ -
      m.app U (V.parity U _) (V'.parity U _)) = evenPart a • (2⁻¹ : ℝ) • (m.app U x y +
        m.app U x (V'.parity U y) + m.app U (V.parity U x) y -
          m.app U (V.parity U x) (V'.parity U y)) + oddComponent a • (2⁻¹ : ℝ) • (m.app U x _ +
            m.app U x (V'.parity U _) + m.app U (V.parity U x) _ -
              m.app U (V.parity U x) (V'.parity U _))
    have h (z : W.sections U) : a • z = evenPart a • z + oddComponent a • z := by
      rw [← add_smul, evenPart_add_oddComponent]
    have h₀ : (S.functions U).parity a = evenPart a - oddComponent a := by
      simp only [evenPart, oddComponent]
      module
    have h' (z : W.sections U) : (S.functions U).parity a • z =
        evenPart a • z - oddComponent a • z := by rw [h₀, sub_smul]
    rw [smul_comm (evenPart a), smul_comm (oddComponent a)]
    simp only [V.parity_smul, m.app_smul_left, V'.parity_parity, h, h', smul_add, smul_sub]
    abel
  app_parity U y x := by
    change W.parity U ((2⁻¹ : ℝ) • (m.app U x y + m.app U x (V'.parity U y) +
      m.app U (V.parity U x) y - m.app U (V.parity U x) (V'.parity U y))) =
        (2⁻¹ : ℝ) • (m.app U _ _ + m.app U _ (V'.parity U _) + m.app U (V.parity U _) _ -
          m.app U (V.parity U _) (V'.parity U _))
    simp only [map_smul, map_add, map_sub, m.app_parity, V.parity_parity, V'.parity_parity]

theorem exchange_apply (m : Bilinear V V' W) {U : Opens S.space} (y : V'.sections U)
    (x : V.sections U) : (exchange m).app U y x = (2⁻¹ : ℝ) • (m.app U x y +
      m.app U x (V'.parity U y) + m.app U (V.parity U x) y -
        m.app U (V.parity U x) (V'.parity U y)) :=
  rfl

theorem exchange_exchange (m : Bilinear V V' W) : exchange (exchange m) = m := by
  refine Bilinear.ext (funext fun U => LinearMap.ext fun x => LinearMap.ext fun y => ?_)
  simp only [exchange_apply, V.parity_parity, V'.parity_parity]
  module

theorem isBilinear_exchange {s : Scalars ℂ V} {s' : Scalars ℂ V'} {t : Scalars ℂ W}
    {m : Bilinear V V' W} (hm : s.IsBilinear s' t m) : s'.IsBilinear s t (exchange m) :=
  fun U c y x => by
    simp only [exchange_apply, ← s.app_parity, ← s'.app_parity, (hm U c _ _).1, (hm U c _ _).2,
      map_smul, map_add, map_sub, and_self]

theorem isTensor_exchange {s : Scalars ℂ V} {s' : Scalars ℂ V'} {t : Scalars ℂ W}
    {m : Bilinear V V' W} (hm : s.IsTensor s' t m) : s'.IsTensor s t (exchange m) := by
  have h {V V' W' : ModuleSheaf S} {L : Operator W W'} {m : Bilinear V V' W} {b : Bilinear V' V W'}
      (h : ∀ U x y, L.app U (m.app U x y) = (exchange b).app U x y) (U y x) :
      L.app U ((exchange m).app U y x) = b.app U y x := by
    refine Eq.trans ?_ (congrArg (fun b : Bilinear V' V W' => b.app U y x) (exchange_exchange b))
    simp only [exchange_apply m, exchange_apply (exchange b), map_smul, map_add, map_sub, h]
  refine ⟨isBilinear_exchange hm.1, fun W' t' b hb => ?_⟩
  obtain ⟨L, ⟨hL, hL'⟩, hu⟩ := hm.2 W' t' (exchange b) (isBilinear_exchange hb)
  refine ⟨L, ⟨hL, h hL'⟩, fun K hK => hu K ⟨hK.1, fun U x y => ?_⟩⟩
  refine (congrArg (fun m : Bilinear V V' W => K.app U (m.app U x y))
    (exchange_exchange m)).symm.trans (h (fun U y x => ?_) U x y)
  exact (hK.2 U y x).trans
    (congrArg (fun b : Bilinear V' V W' => b.app U y x) (exchange_exchange b).symm)

/-- **Symmetry**: the product `(-1) ^ (p q) x ⊗ y` of `y` and `x`, of degrees `q` and `p`, is a
tensor product of the families in the other order. -/
theorem exists_isTensor_symm {s : Scalars ℂ V} {s' : Scalars ℂ V'} {t : Scalars ℂ W}
    {m : Bilinear V V' W} (hm : s.IsTensor s' t m) : ∃ b : Bilinear V' V W, s'.IsTensor s t b ∧
      ∀ U x y, (V.parity U x = x → b.app U y x = m.app U x y) ∧
        (V'.parity U y = y → b.app U y x = m.app U x y) ∧
          (V.parity U x = -x → V'.parity U y = -y → b.app U y x = -m.app U x y) :=
  ⟨_, isTensor_exchange hm, fun U x y => ⟨fun hx => by rw [exchange_apply, hx]; module,
    fun hy => by rw [exchange_apply, hy]; module, fun hx hy => by
      rw [exchange_apply, hx, hy]
      simp only [map_neg, LinearMap.neg_apply]
      module⟩⟩

/-- Over the real numbers the tensor products are those of families of real vector spaces. -/
theorem isTensor_real {s : Scalars ℝ V} {s' : Scalars ℝ V'} {t : Scalars ℝ W}
    {m : Bilinear V V' W} : s.IsTensor s' t m ↔ m.IsTensor :=
  Scalars.isTensor_real_iff

/-- Over the real numbers the free families are those of real vector spaces. -/
theorem isFreeOn_real {s : Scalars ℝ V} {e : V.sections ⊤} :
    s.IsFreeOn e ↔ V.parity ⊤ e = e ∧ V.IsFreeOn e :=
  Scalars.isFreeOn_real_iff

end FurtherNotions.ScalarsSanity

end
