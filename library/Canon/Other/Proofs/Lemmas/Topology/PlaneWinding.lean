import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Lemmas.Topology.LoopWinding
import Canon.Other.Proofs.Lemmas.Topology.TorusPairing
import Canon.Other.Proofs.Manifold.LoopHomology
import Canon.Other.Proofs.Manifold.RelativeCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Loop.HomologyClass
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Winding of closed curves in the punctured plane

The logarithm of a nowhere vanishing function gives a first cohomology class, whose value on a
closed curve is the increase of a logarithm along the curve, an integral multiple of `2πi`. An odd
map of the circle to the punctured plane winds an odd number of times, and so does a circle round
the only zero of a map of the plane that is injective near that zero.

## Main results

* `Canon.CircleWinding.toHomologyHom_logClass`;
* `Canon.CircleWinding.map_logClass`, `logClass_eq_of_div_mem_slitPlane`;
* `Canon.CircleWinding.exists_odd_increment_of_zero`.
-/

noncomputable section

open Set Metric
open scoped Real unitInterval

namespace Canon.CircleWinding

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A]

/-- The increase of a logarithm along a closed curve in the punctured plane. -/
def increment (g : C(Circle, {z : ℂ // z ≠ 0})) : ℂ :=
  logIncrement (n := 1) g (Hurewicz.pathSimplex circlePath) 0 1

lemma logIncrement_comp {Y : Type} [TopologicalSpace Y] (a : C(Y, {z : ℂ // z ≠ 0}))
    (f : C(X, Y)) (τ : SingularSimplex X 1) :
    logIncrement (a.comp f) τ 0 1 = logIncrement a (f.comp τ) 0 1 :=
  (logIncrement_eq a (f.comp τ) (simplexLog (a.comp f) τ)
    (fun p ↦ exp_simplexLog (a.comp f) τ p) 0 1).symm

variable (a : C(X, {z : ℂ // z ≠ 0})) {s : Set X} (hs : s.Subsingleton) (χ : ℂ →+ A)

variable {χ} in
lemma logCochain_mem (hs : IsTotallyDisconnected s) :
    (fun τ ↦ χ (logIncrement a τ 0 1)) ∈ relativeCocycles X A s := by
  refine AddSubgroup.mem_inf.2 ⟨mem_relativeCochains.2 fun τ hτ ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ : ∃ p, ∀ q, τ q = p :=
      ⟨τ (simplexVertex 0), fun q ↦
        hs _ hτ (isPreconnected_range τ.continuous) ⟨q, rfl⟩ ⟨_, rfl⟩⟩
    show χ (logIncrement a τ 0 1) = 0
    rw [logIncrement_eq a τ (ContinuousMap.const _ (Complex.log (a p : ℂ))) fun q ↦ by
      simp [hp q, Complex.exp_log (a p).2]]
    simp
  · refine AddMonoidHom.mem_ker.2 (funext fun τ ↦ ?_)
    simp [singularCoboundary, Fin.sum_univ_three, logIncrement_face, Fin.succAbove, Fin.lt_def]
    rw [← sub_eq_add_neg, ← map_sub, ← map_add]
    refine (congrArg χ ?_).trans (map_zero χ)
    simp only [logIncrement]
    ring

/-- The cocycle of the logarithm of a function, relative to a totally disconnected set. -/
def logCocycle (hs : IsTotallyDisconnected s) : relativeCocycles X A s :=
  ⟨fun τ ↦ χ (logIncrement a τ 0 1), logCochain_mem a hs⟩

/-- The value of the cocycle of a logarithm on a closed curve. -/
theorem toHomologyHom_mk_logCocycle (hs : IsTotallyDisconnected s) (γ : C(Circle, X)) :
    RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.mk (logCocycle a χ hs))
        (loopHomologyClass γ) =
      χ (increment (a.comp γ)) := by
  rw [increment, logIncrement_comp]
  exact (RelativeCohomologyOne.toHomologyHom_cycleClass _ _).trans (evalChain_toChain _ _)

/-- The class relative to at most one point that the logarithm of a function gives. -/
def logClass : RelativeCohomologyOne X A s :=
  RelativeCohomologyOne.mk (logCocycle a χ fun _ ht _ ↦ hs.anti ht)

/-- The cocycle of a logarithm pulls back, to a set of at most one point, to the class of the
logarithm of the composite. -/
theorem map_mk_logCocycle (hs : IsTotallyDisconnected s) {Y : Type} [TopologicalSpace Y]
    {t : Set Y} (f : C(Y, X)) (h : MapsTo f t s) (ht : t.Subsingleton) :
    RelativeCohomologyOne.map f h (RelativeCohomologyOne.mk (logCocycle a χ hs)) =
      logClass (a.comp f) ht χ :=
  congrArg RelativeCohomologyOne.mk (Subtype.ext (funext fun τ ↦
    congrArg χ (logIncrement_comp a f τ).symm))

/-- The value of the class of a logarithm on a closed curve. -/
theorem toHomologyHom_logClass (γ : C(Circle, X)) :
    RelativeCohomologyOne.toHomologyHom (logClass a hs χ) (loopHomologyClass γ) =
      χ (increment (a.comp γ)) :=
  toHomologyHom_mk_logCocycle a χ _ γ

/-- The class of a logarithm pulls back to the class of the logarithm of the composite. -/
theorem map_logClass {Y : Type} [TopologicalSpace Y] {t : Set Y} (f : C(Y, X)) (h : MapsTo f t s)
    (ht : t.Subsingleton) :
    RelativeCohomologyOne.map f h (logClass a hs χ) = logClass (a.comp f) ht χ :=
  map_mk_logCocycle a χ _ f h ht

/-- Functions whose quotient avoids the negative real axis have the same class. -/
theorem logClass_eq_of_div_mem_slitPlane {b : C(X, {z : ℂ // z ≠ 0})}
    (h : ∀ x, (b x : ℂ) / a x ∈ Complex.slitPlane) : logClass b hs χ = logClass a hs χ := by
  have hq : Continuous fun x ↦ Complex.log ((b x : ℂ) / a x) :=
    ((continuous_subtype_val.comp b.continuous).div (continuous_subtype_val.comp a.continuous)
      fun x ↦ (a x).2).clog h
  set q : X → ℂ := fun x ↦ Complex.log ((b x : ℂ) / a x)
  obtain ⟨c, hc⟩ : ∃ c, ∀ x ∈ s, q x = c := by
    rcases s.eq_empty_or_nonempty with hs' | ⟨x, hx⟩
    · exact ⟨0, fun x hx ↦ by simp [hs'] at hx⟩
    · exact ⟨q x, fun y hy ↦ by rw [hs hy hx]⟩
  rw [← sub_eq_zero, logClass, logClass, ← map_sub, RelativeCohomologyOne.mk_eq_zero]
  refine ⟨fun τ ↦ χ (q (τ (simplexVertex 0)) - c), mem_relativeCochains.2 fun τ hτ ↦ ?_,
    funext fun τ ↦ ?_⟩
  · show χ (q _ - c) = 0
    rw [hc _ (hτ ⟨_, rfl⟩), sub_self, map_zero]
  · have hb := logIncrement_eq b τ
      ⟨fun p ↦ simplexLog a τ p + q (τ p),
        (simplexLog a τ).continuous.add (hq.comp τ.continuous)⟩ (fun p ↦ by
        show Complex.exp (simplexLog a τ p + q (τ p)) = (b (τ p) : ℂ)
        rw [Complex.exp_add, exp_simplexLog, Complex.exp_log (div_ne_zero (b _).2 (a _).2)]
        field_simp [(a (τ p)).2]) 0 1
    simp [singularCoboundary, SingularSimplex.face, Fin.sum_univ_two, stdSimplex.map_vertex,
      simplexVertex, logCocycle, logIncrement]
    simp only [← map_sub]
    refine congrArg χ ?_
    simp only [logIncrement, simplexVertex, ContinuousMap.coe_mk] at hb
    linear_combination -hb

/-- A closed curve winds a whole number of times. -/
theorem exists_increment_eq (g : C(Circle, {z : ℂ // z ≠ 0})) :
    ∃ n : ℤ, increment g = n * (2 * π * Complex.I) := by
  refine Complex.exp_eq_one_iff.1 ?_
  rw [increment, logIncrement, Complex.exp_sub, exp_simplexLog, exp_simplexLog]
  have : Hurewicz.pathSimplex circlePath (simplexVertex (1 : Fin 2)) =
      Hurewicz.pathSimplex circlePath (simplexVertex (0 : Fin 2)) := by
    simp [Hurewicz.pathSimplex, simplexVertex]
  rw [this]
  exact div_self (g _).2

/-- Homotopic closed curves wind equally often. -/
theorem increment_eq_of_homotopic {g h : C(Circle, {z : ℂ // z ≠ 0})} (H : g.Homotopic h) :
    increment g = increment h := by
  have key : ∀ u : C(Circle, {z : ℂ // z ≠ 0}),
      RelativeCohomologyOne.toHomologyHom
        (logClass (ContinuousMap.id _) subsingleton_empty (AddMonoidHom.id ℂ))
        (loopHomologyClass u) = increment u := fun u ↦ by
    rw [toHomologyHom_logClass]
    rfl
  rw [← key g, ← key h, loopHomologyClass_eq_map g, loopHomologyClass_eq_map h,
    Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic H]

/-- A curve times a positive function winds as often as the curve. -/
theorem increment_eq_of_pos_mul {g g' : C(Circle, {z : ℂ // z ≠ 0})} {c : Circle → ℝ}
    (hc : ∀ w, 0 < c w) (hcc : Continuous c) (h : ∀ w, (g' w : ℂ) = (c w : ℂ) * g w) :
    increment g' = increment g :=
  (increment_eq_of_homotopic ⟨{
    toFun := fun p ↦ ⟨(((1 - (p.1 : ℝ)) + p.1 * c p.2 : ℝ) : ℂ) * g p.2,
      mul_ne_zero (Complex.ofReal_ne_zero.2 (by
        rcases p.1.2.1.eq_or_lt with h₀ | h₀
        · simp [← h₀]
        · exact ne_of_gt (by nlinarith [p.1.2.2, mul_pos h₀ (hc p.2)]))) (g p.2).2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun w ↦ Subtype.ext (by simp)
    map_one_left := fun w ↦ Subtype.ext (by simp [h]) }⟩).symm

/-- The increase of a logarithm along a closed curve is read off a logarithm of it. -/
lemma increment_eq_of_hasLogShift (g : C(Circle, {z : ℂ // z ≠ 0})) {k : ℤ}
    (h : HasLogShift (fun t => (g (Circle.exp (2 * π * t)) : ℂ)) k) :
    increment g = k * (2 * π * Complex.I) := by
  obtain ⟨θ, hθ, he, hp⟩ := h
  let L : C(stdSimplex ℝ (Fin 2), ℂ) :=
    ⟨fun p => θ (stdSimplexHomeomorphUnitInterval p : ℝ), by fun_prop⟩
  rw [increment, logIncrement_eq g _ L (fun p => by
    simp [L, he, Hurewicz.pathSimplex, circlePath])]
  have h0 := hp 0
  rw [zero_add] at h0
  simp [L, simplexVertex, h0]

/-- A constant curve does not wind. -/
theorem increment_const (z : {z : ℂ // z ≠ 0}) :
    increment (ContinuousMap.const Circle z) = 0 := by
  rw [increment, logIncrement_eq _ _ (ContinuousMap.const _ (Complex.log (z : ℂ))) fun p ↦ by
    simp [Complex.exp_log z.2]]
  simp

/-- A curve that takes opposite values at opposite points winds an odd number of times. -/
theorem exists_odd_increment (g : C(Circle, {z : ℂ // z ≠ 0}))
    (hg : ∀ z : Circle, (g (Circle.exp π * z) : ℂ) = -g z) :
    ∃ k : ℤ, increment g = (2 * k + 1) * (2 * π * Complex.I) := by
  set e := stdSimplexHomeomorphUnitInterval
  set l : I → ℂ := fun t ↦ simplexLog g (Hurewicz.pathSimplex circlePath) (e.symm t) with hl
  have hlc : Continuous l := (ContinuousMap.continuous _).comp e.symm.continuous
  have hexp : ∀ t : I, Complex.exp (l t) = g (Circle.exp (2 * π * t)) := fun t ↦ by
    rw [hl, exp_simplexLog]
    simp [Hurewicz.pathSimplex, circlePath, e]
  set u : I → I := fun t ↦ ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  set v : I → I := fun t ↦ ⟨(t + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  have key : ∀ t, Complex.exp (l (v t)) = -Complex.exp (l (u t)) := fun t ↦ by
    rw [hexp, hexp, ← hg, ← Circle.exp_add]
    congr 3
    simp [u, v]
    ring
  have h0 : u 0 = 0 := Subtype.ext (by simp [u])
  have h1 : u 1 = v 0 := Subtype.ext (by simp [u, v])
  have h2 : v 1 = 1 := Subtype.ext (by simp [v])
  set d := l (v 0) - l (u 0) with hd
  have hed : Complex.exp d = -1 := by
    rw [hd, Complex.exp_sub, key, neg_div, div_self (Complex.exp_ne_zero _)]
  have hconst := Complex.isCoveringMap_exp.eq_of_comp_eq (hlc.comp (by fun_prop : Continuous v))
    ((hlc.comp (by fun_prop : Continuous u)).add continuous_const :
      Continuous fun t ↦ l (u t) + d)
    (funext fun t ↦ Subtype.ext (by
      show Complex.exp (l (v t)) = Complex.exp (l (u t) + d)
      rw [key, Complex.exp_add, hed, mul_neg_one])) 0 (by simp [hd])
  have hone : l 1 - l 0 = 2 * d := by
    have h := congrFun hconst 1
    simp only [Pi.add_apply, Function.comp_apply, h2, h1] at h
    rw [h, hd, h0]
    ring
  obtain ⟨k, hk⟩ : ∃ k : ℤ, d - π * Complex.I = k * (2 * π * Complex.I) :=
    Complex.exp_eq_one_iff.1 (by rw [Complex.exp_sub, hed, Complex.exp_pi_mul_I, div_self]; simp)
  refine ⟨k, ?_⟩
  have hinc : increment g = l 1 - l 0 := by
    simp only [increment, logIncrement, hl, e]
    congr 2 <;> rw [Homeomorph.eq_symm_apply] <;> exact Subtype.ext (by simp [simplexVertex])
  rw [hinc, hone]
  linear_combination 2 * hk

/-- The unit vector of a point of the circle. -/
def unitVector (z : Circle) : EuclideanSpace ℝ (Fin 2) := !₂[(z : ℂ).re, (z : ℂ).im]

@[continuity, fun_prop]
lemma continuous_unitVector : Continuous unitVector := by unfold unitVector; fun_prop

lemma unitVector_exp_pi_mul (z : Circle) : unitVector (Circle.exp π * z) = -unitVector z := by
  ext i
  fin_cases i <;> simp [unitVector, Circle.coe_exp]

lemma unitVector_ne_zero (z : Circle) : unitVector z ≠ 0 := fun h ↦ by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp [unitVector] at h0 h1
  exact Circle.coe_ne_zero z (Complex.ext h0 h1)

lemma norm_unitVector (z : Circle) : ‖unitVector z‖ = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  simp [unitVector, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  nlinarith

/-- A map of the plane whose only zero is the origin and that is injective near it sends the unit
circle to a curve that winds an odd number of times. -/
theorem exists_odd_increment_of_zero {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hc : Continuous f)
    (h0 : ∀ x, f x = 0 ↔ x = 0) {ε : ℝ} (hε : 0 < ε) (hinj : InjOn f (closedBall 0 ε))
    (g : C(Circle, {z : ℂ // z ≠ 0})) (hg : ∀ z, (g z : ℂ) = f (unitVector z)) :
    ∃ k : ℤ, increment g = (2 * k + 1) * (2 * π * Complex.I) := by
  have hne : ∀ (c : ℝ) (z : Circle), c ≠ 0 → f (c • unitVector z) ≠ 0 := fun c z hc h ↦
    smul_ne_zero hc (unitVector_ne_zero z) ((h0 _).1 h)
  have hs : ∀ t : I, (1 - (t : ℝ)) + t * ε ≠ 0 := fun t ↦ by
    rcases t.2.1.eq_or_lt with h | h
    · simp [← h]
    · exact ne_of_gt (by nlinarith [t.2.2, mul_pos h hε])
  let small : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨f (ε • unitVector z), hne ε z hε.ne'⟩, by fun_prop⟩
  have H₁ : g.Homotopic small := ⟨{
    toFun := fun p ↦ ⟨f (((1 - (p.1 : ℝ)) + p.1 * ε) • unitVector p.2), hne _ _ (hs p.1)⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ Subtype.ext (by simp [hg])
    map_one_left := fun z ↦ Subtype.ext (by simp [small]) }⟩
  have hd : ∀ (t : I) (z : Circle),
      f (ε • unitVector z) - f (-((t : ℝ) * ε) • unitVector z) ≠ 0 := fun t z h ↦ by
    have hmem : ∀ c : ℝ, |c| ≤ ε → c • unitVector z ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε :=
      fun c hc ↦ by simpa [norm_smul, norm_unitVector] using hc
    have e := hinj (hmem ε (abs_of_pos hε).le) (hmem _ (by
      rw [abs_neg, abs_mul, abs_of_pos hε, abs_of_nonneg t.2.1]
      exact mul_le_of_le_one_left hε.le t.2.2)) (sub_eq_zero.1 h)
    have := smul_left_injective ℝ (unitVector_ne_zero z) e
    nlinarith [mul_nonneg t.2.1 hε.le]
  let odd : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun z ↦ ⟨f (ε • unitVector z) - f (-(((1 : I) : ℝ) * ε) • unitVector z), by
      simpa using hd 1 z⟩, by fun_prop⟩
  have H₂ : small.Homotopic odd := ⟨{
    toFun := fun p ↦ ⟨f (ε • unitVector p.2) - f (-((p.1 : ℝ) * ε) • unitVector p.2), hd p.1 p.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z ↦ Subtype.ext (by simp [small, (h0 0).2 rfl])
    map_one_left := fun z ↦ Subtype.ext (by simp [odd]) }⟩
  obtain ⟨k, hk⟩ := exists_odd_increment odd fun z ↦ by
    simp [odd, unitVector_exp_pi_mul]
  exact ⟨k, (increment_eq_of_homotopic H₁).trans ((increment_eq_of_homotopic H₂).trans hk)⟩

end Canon.CircleWinding

end
