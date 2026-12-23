/-
Harmonic spinors in dimension 1|1.
-/
import Canon.Supergeometry.EuclideanLine.Bordism.Family
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Harmonic spinors in dimension `1|1`

The spinors on a Euclidean spin manifold of dimension one are the odd functions on the super
Euclidean manifold of dimension `1|1` over the point that belongs to it: in a chart they are `f θ`,
with a real function `f` of the time `t`.  They are harmonic if the Dirac operator `e₁ d/dt` makes
them zero.

## Main definitions

* `Supermanifold.oddFunctions M U`: the odd functions on an open set, which are the spinors if `M`
  is a super Euclidean manifold over the point or the core of an object of the bordism category.
* `Supermanifold.LineFamily.IsDirac a b`: the Dirac operator takes the spinor `a` to `b`.
* `Supermanifold.harmonicSpinors Y U`: the harmonic spinors on an open set of a super Euclidean
  manifold.
-/

open TopologicalSpace Topology

noncomputable section

universe u

namespace Supermanifold

variable {M : Supermanifold.{u}} {U V : Opens M.space}

/-- The odd functions on an open set. -/
def oddFunctions (M : Supermanifold.{u}) (U : Opens M.space) : Submodule ℝ (M.functions U) where
  carrier := {a | (M.functions U).parity a = -a}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, neg_add]
  smul_mem' c a ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [map_smul, ha, smul_neg]

/-- Near the point `x` the function `a` is the multiple `r θ` of the function `θ` by a number. -/
def IsMultipleAt (a : M.functions U) (θ : M.functions V) (x : M.space) (r : ℝ) : Prop :=
  ∃ (W : Opens M.space) (h : W ≤ U) (h' : W ≤ V), x ∈ W ∧ M.restrict h a = r • M.restrict h' θ

theorem IsMultipleAt.add {a b : M.functions U} {θ : M.functions V} {x : M.space} {r s : ℝ}
    (ha : IsMultipleAt a θ x r) (hb : IsMultipleAt b θ x s) : IsMultipleAt (a + b) θ x (r + s) := by
  obtain ⟨W, h, h', hx, e⟩ := ha
  obtain ⟨W', k, k', hx', e'⟩ := hb
  refine ⟨W ⊓ W', inf_le_left.trans h, inf_le_left.trans h', ⟨hx, hx'⟩, ?_⟩
  have e₁ := congrArg (M.restrict (inf_le_left : W ⊓ W' ≤ W)) e
  have e₂ := congrArg (M.restrict (inf_le_right : W ⊓ W' ≤ W')) e'
  rw [map_smul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
  rw [map_add, e₁, e₂, add_smul]

theorem IsMultipleAt.smul {a : M.functions U} {θ : M.functions V} {x : M.space} {r : ℝ}
    (ha : IsMultipleAt a θ x r) (s : ℝ) : IsMultipleAt (s • a) θ x (s * r) := by
  obtain ⟨W, h, h', hx, e⟩ := ha
  exact ⟨W, h, h', hx, by rw [map_smul, e, smul_smul]⟩

/-- Near the point `x` the function `a` is `f θ` in the chart `c`, with a function `f` of the
time. -/
def LineChart.HasCoefficientAt (c : LineChart M) (a : M.functions U) (f : ℝ → ℝ) (x : M.space) :
    Prop :=
  ∃ (W : Opens M.space) (h : W ≤ U) (h' : W ≤ c.domain) (g : M.functions W), x ∈ W ∧
    M.restrict h a = g * M.restrict h' c.coords.odd ∧
      ∀ y : W, M.evalAt y g = f (M.evalAt ⟨y.1, h' y.2⟩ c.coords.time)

theorem LineChart.HasCoefficientAt.add {c : LineChart M} {a b : M.functions U} {f g : ℝ → ℝ}
    {x : M.space} (ha : c.HasCoefficientAt a f x) (hb : c.HasCoefficientAt b g x) :
    c.HasCoefficientAt (a + b) (f + g) x := by
  obtain ⟨W, h, h', k, hx, e, he⟩ := ha
  obtain ⟨W', l, l', k', hx', e', he'⟩ := hb
  refine ⟨W ⊓ W', inf_le_left.trans h, inf_le_left.trans h', M.restrict inf_le_left k +
    M.restrict inf_le_right k', ⟨hx, hx'⟩, ?_, fun y => ?_⟩
  · have e₁ := congrArg (M.restrict (inf_le_left : W ⊓ W' ≤ W)) e
    have e₂ := congrArg (M.restrict (inf_le_right : W ⊓ W' ≤ W')) e'
    rw [map_mul, M.restrict_restrict, M.restrict_restrict] at e₁ e₂
    rw [map_add, e₁, e₂, add_mul]
  · rw [map_add, M.evalAt_restrict, M.evalAt_restrict, he, he']
    rfl

theorem LineChart.HasCoefficientAt.smul {c : LineChart M} {a : M.functions U} {f : ℝ → ℝ}
    {x : M.space} (ha : c.HasCoefficientAt a f x) (r : ℝ) :
    c.HasCoefficientAt (r • a) (r • f) x := by
  obtain ⟨W, h, h', k, hx, e, he⟩ := ha
  exact ⟨W, h, h', r • k, hx, by rw [map_smul, e, smul_mul_assoc], fun y => by
    rw [map_smul, he]
    rfl⟩

section

variable {S : Supermanifold.{u}} (Y : LineFamily S) {U : Opens Y.total.space}

/-- The Dirac operator `e₁ d/dt` takes the spinor `a` on an open set of a super Euclidean manifold
to `e₁ b`: near each point of each chart `a` is `f θ` and `b` is `f' θ`, with a function `f` of the
time and its derivative `f'`. -/
def LineFamily.IsDirac (a b : Y.total.functions U) : Prop :=
  ∀ c ∈ Y.atlas, ∀ x (hx : x ∈ c.domain), x ∈ U → ∃ f f' : ℝ → ℝ, c.HasCoefficientAt a f x ∧
    c.HasCoefficientAt b f' x ∧
      ∀ᶠ t in 𝓝 (Y.total.evalAt ⟨x, hx⟩ c.coords.time), HasDerivAt f (f' t) t

variable {Y} {a a' b b' : Y.total.functions U}

theorem LineFamily.isDirac_zero : Y.IsDirac (0 : Y.total.functions U) 0 := fun c _ x hx hU => by
  have h : c.HasCoefficientAt (0 : Y.total.functions U) 0 x :=
    ⟨U ⊓ c.domain, inf_le_left, inf_le_right, 0, ⟨hU, hx⟩, by rw [map_zero, zero_mul],
      fun _ => map_zero _⟩
  exact ⟨0, 0, h, h, .of_forall fun t => hasDerivAt_const t 0⟩

theorem LineFamily.IsDirac.add (h : Y.IsDirac a b) (h' : Y.IsDirac a' b') :
    Y.IsDirac (a + a') (b + b') := fun c hc x hx hU => by
  obtain ⟨f, f', k, k', hf⟩ := h c hc x hx hU
  obtain ⟨g, g', l, l', hg⟩ := h' c hc x hx hU
  exact ⟨f + g, f' + g', k.add l, k'.add l', (hf.and hg).mono fun t ht => ht.1.add ht.2⟩

theorem LineFamily.IsDirac.smul (h : Y.IsDirac a b) (r : ℝ) : Y.IsDirac (r • a) (r • b) :=
  fun c hc x hx hU => by
    obtain ⟨f, f', k, k', hf⟩ := h c hc x hx hU
    exact ⟨r • f, r • f', k.smul r, k'.smul r, hf.mono fun t ht => ht.const_smul r⟩

end

/-- The harmonic spinors on an open set `U` of a Euclidean spin manifold of dimension one: the
spinors in the kernel of the Dirac operator.  Spinors are the odd functions on the super Euclidean
manifold `Y` over the point that belongs to the spin manifold.

This is only the case of dimension one of the source's notion, which is for Euclidean spin manifolds
of every dimension, with complex spinors.  The source's example, the torus, is no case of it: the
harmonic spinors of surfaces are `FurtherTheory.harmonicSpinors`.

See more: stolz-teichner-supersymmetric-field-theories p.57
See more: stolz-teichner-supersymmetric-field-theories p.58
See more: stolz-teichner-supersymmetric-field-theories p.59
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: dimension one, with real spinors, as p.48 allows.  The source's manifolds are the families over a base `S` that is a point.  For any other `S`, outside the source's domain, only the values of the coefficients count, not their nilpotent parts, and they are constant along `S` too: a mere default. -/
def harmonicSpinors {S : Supermanifold.{u}} (Y : LineFamily S) (U : Opens Y.total.space) :
    Submodule ℝ (Y.total.functions U) where
  carrier := {a | a ∈ Y.total.oddFunctions U ∧ Y.IsDirac a 0}
  zero_mem' := ⟨zero_mem _, LineFamily.isDirac_zero⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_zero (0 : Y.total.functions U) ▸ ha.2.add hb.2⟩
  smul_mem' r _ ha := ⟨Submodule.smul_mem _ r ha.1, smul_zero (A := Y.total.functions U) r ▸
    ha.2.smul r⟩

end Supermanifold

end
