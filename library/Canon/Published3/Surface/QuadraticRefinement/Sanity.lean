import Canon.AlgebraicTopology.Spectrum.StableStem
import Canon.Published3.Surface.QuadraticRefinement
import Mathlib.Tactic

/-!
# Tests of the quadratic refinements

For a symplectic basis the function refines the form and has the prescribed values. The functions
that refine the form are exactly these, and the values on the basis determine them. On the torus the
four functions are listed, and only one of them takes the value one on all three nonzero classes.
-/

namespace Published3.QuadraticRefinementSanity

variable {ι H : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup H]
  {ω : LinearMap.BilinMap ℤ H (ZMod 2)} {e f : ι → H} (s t : ι → ZMod 2)

/-- The function has the prescribed values. -/
theorem apply_basis (he : ∀ i j, ω (e i) (e j) = 0) (hf : ∀ i j, ω (f i) (f j) = 0)
    (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0) (i : ι) :
    quadraticRefinement ω e f s t (e i) = s i ∧ quadraticRefinement ω e f s t (f i) = t i := by
  simp [quadraticRefinement, he, hf, hef]

/-- The function refines the form. -/
theorem apply_add (hω : ω.IsAlt) (he : ∀ i j, ω (e i) (e j) = 0) (hf : ∀ i j, ω (f i) (f j) = 0)
    (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0)
    (h : Submodule.span ℤ (Set.range e ∪ Set.range f) = ⊤) (x y : H) :
    quadraticRefinement ω e f s t (x + y) =
      quadraticRefinement ω e f s t x + quadraticRefinement ω e f s t y + ω x y := by
  have hs (x y : H) : ω x y = ω y x := by
    rw [← hω.neg y x, ZMod.neg_eq_self_mod_two]
  have h1 : ω x = ∑ i, (ω x (f i) • ω (e i) + ω (e i) x • ω (f i)) := by
    refine LinearMap.ext_on h ?_
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · simp [he, hs _ (e j), hef]
    · simp [hf, hef]
  rw [h1, quadraticRefinement, quadraticRefinement, quadraticRefinement, LinearMap.sum_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs (f i)]
  ring

/-- A function that refines the form is this function for its values on the basis. -/
theorem eq_quadraticRefinement (hω : ω.IsAlt) (he : ∀ i j, ω (e i) (e j) = 0)
    (hf : ∀ i j, ω (f i) (f j) = 0) (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0)
    (h : Submodule.span ℤ (Set.range e ∪ Set.range f) = ⊤) (q : H → ZMod 2)
    (hq : ∀ x y, q (x + y) = q x + q y + ω x y) :
    q = quadraticRefinement ω e f (fun i => q (e i)) fun i => q (f i) := by
  let d : H →+ ZMod 2 := AddMonoidHom.mk'
    (fun x => q x + quadraticRefinement ω e f (fun i => q (e i)) (fun i => q (f i)) x) fun x y => by
      rw [hq, apply_add _ _ hω he hf hef h]
      linear_combination ω x y * CharTwo.two_eq_zero (R := ZMod 2)
  have hd : d.toIntLinearMap = 0 := by
    refine LinearMap.ext_on h ?_
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
    simp [d, apply_basis _ _ he hf hef i, CharTwo.add_self_eq_zero]
  exact funext fun x => CharTwo.add_eq_zero.1 (LinearMap.congr_fun hd x)

/-- The functions that refine the form are exactly these functions. -/
theorem refines_iff (hω : ω.IsAlt) (he : ∀ i j, ω (e i) (e j) = 0)
    (hf : ∀ i j, ω (f i) (f j) = 0) (hef : ∀ i j, ω (e i) (f j) = if i = j then 1 else 0)
    (h : Submodule.span ℤ (Set.range e ∪ Set.range f) = ⊤) (q : H → ZMod 2) :
    (∀ x y, q (x + y) = q x + q y + ω x y) ↔ ∃ s t, q = quadraticRefinement ω e f s t := by
  refine ⟨fun hq => ⟨_, _, eq_quadraticRefinement hω he hf hef h q hq⟩, ?_⟩
  rintro ⟨s, t, rfl⟩
  exact apply_add s t hω he hf hef h

/-- A quadratic refinement of a form on a space over the field with two elements is this function
for its values on the basis. -/
theorem eq_of_refinement {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {b : LinearMap.BilinForm (ZMod 2) V} (hb : b.IsAlt) {e f : ι → V}
    (he : ∀ i j, b (e i) (e j) = 0) (hf : ∀ i j, b (f i) (f j) = 0)
    (hef : ∀ i j, b (e i) (f j) = if i = j then 1 else 0)
    (h : Submodule.span ℤ (Set.range e ∪ Set.range f) = ⊤) (Q : b.QuadraticRefinement) (x : V) :
    Q.toQuadraticForm x = quadraticRefinement (b.restrictScalars₁₂ ℤ ℤ) e f
      (fun i => Q.toQuadraticForm (e i)) (fun i => Q.toQuadraticForm (f i)) x := by
  refine congrFun (eq_quadraticRefinement (ω := b.restrictScalars₁₂ ℤ ℤ) (fun x => hb x) he hf hef h
    _ fun x y => ?_) x
  have h1 : QuadraticMap.polar Q.toQuadraticForm x y = b x y :=
    congrArg (fun B : LinearMap.BilinForm (ZMod 2) V => B x y) Q.polarBilin_eq
  rw [LinearMap.restrictScalars₁₂_apply_apply, ← h1, QuadraticMap.polar]
  ring

omit [DecidableEq ι] in
/-- On integral classes the value of the function depends only on the class modulo two. -/
theorem apply_add_two_nsmul (x y : H) :
    quadraticRefinement ω e f s t (x + 2 • y) = quadraticRefinement ω e f s t x := by
  simp [quadraticRefinement, CharTwo.two_eq_zero]

/-- The intersection form modulo two of the torus on the classes `(m, n)`. -/
def torusForm : LinearMap.BilinMap ℤ (ZMod 2 × ZMod 2) (ZMod 2) :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.2 - x.2 * y.1) (fun x y z => by simp; ring)
    (fun c x y => by simp; ring) (fun x y z => by simp; ring) (fun c x y => by simp; ring)

/-- On the torus the classes `(1, 0)` and `(0, 1)` are a symplectic basis. -/
theorem torusForm_basis : torusForm.IsAlt ∧ torusForm (1, 0) (0, 1) = 1 ∧
    Submodule.span ℤ {((1, 0) : ZMod 2 × ZMod 2), (0, 1)} = ⊤ := by
  refine ⟨fun x => by simp [torusForm, mul_comm], by simp [torusForm], eq_top_iff.2 fun x _ => ?_⟩
  refine Submodule.mem_span_pair.2 ⟨x.1.val, x.2.val, ?_⟩
  simp

/-- The four quadratic refinements on the torus. -/
theorem torus (a b : ZMod 2) (m n : ZMod 2) :
    quadraticRefinement torusForm (fun _ : Unit => (1, 0)) (fun _ => (0, 1)) (fun _ => a)
      (fun _ => b) (m, n) = m * n + m * a + n * b := by
  simp [quadraticRefinement, torusForm]

/-- Only one of the four refinements takes the value one on all three nonzero classes. -/
theorem torus_eq_one (a b : ZMod 2) :
    (∀ x ≠ 0, quadraticRefinement torusForm (fun _ : Unit => (1, 0)) (fun _ => (0, 1)) (fun _ => a)
      (fun _ => b) x = 1) ↔ a = 1 ∧ b = 1 := by
  simp only [Prod.forall, torus]
  revert a b
  decide

end Published3.QuadraticRefinementSanity
