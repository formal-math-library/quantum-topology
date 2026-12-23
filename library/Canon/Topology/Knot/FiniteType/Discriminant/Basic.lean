import Canon.Topology.Knot.LinkingNumber
import Canon.Topology.Knot.StringLink.Monoid.Core
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.QuotSMulTop
import Canon.Topology.CompactOpen.Basic
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

noncomputable section
open Filter Topology ZeroAtInfty
open scoped ContDiff

/-- A *long curve*: a smooth map `f : ℝ → ℝ³` tending at both ends (`cocompact ℝ`) to the
diagonal, `|f(t) - (t, t, t)| → 0` as `t → ±∞`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-long-knot. -/
structure LongCurve where
  /-- The parametrised curve. -/
  toFun : ℝ → ℝ × ℝ × ℝ
  contDiff : ContDiff ℝ ∞ toFun
  tendsto_diagonal : Tendsto (fun t => toFun t - (t, t, t)) (cocompact ℝ) (𝓝 0)

namespace LongCurve

/-- A long curve is its map `ℝ → ℝ³`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-long-knot. -/
instance instFunLike : FunLike LongCurve ℝ (ℝ × ℝ × ℝ) where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The *diagonal* long curve `t ↦ (t, t, t)`, the trivial long knot.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-long-knot. -/
def diagonal : LongCurve where
  toFun t := (t, t, t)
  contDiff := contDiff_id.prodMk (contDiff_id.prodMk contDiff_id)
  tendsto_diagonal := by simp

/-- The map of a long curve built from a function is that function.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-long-knot. -/
@[simp] theorem coe_mk (f : ℝ → ℝ × ℝ × ℝ) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : LongCurve) = f := rfl

/-- The diagonal at `t` is `(t, t, t)`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-long-knot. -/
@[simp] theorem diagonal_apply (t : ℝ) : diagonal t = (t, t, t) := rfl

/-- The difference `f - diagonal`, a continuous map `ℝ → ℝ³` vanishing at infinity.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-space-of-long-curves-v-with-the-c-0-metric. -/
def toZeroAtInfty (f : LongCurve) : C₀(ℝ, ℝ × ℝ × ℝ) where
  toFun t := f t - (t, t, t)
  continuous_toFun :=
    f.contDiff.continuous.sub (continuous_id.prodMk (continuous_id.prodMk continuous_id))
  zero_at_infty' := f.tendsto_diagonal

/-- The space `V` of long curves with the C⁰ metric `d(f, g) = sup_t |f(t) - g(t)|`, induced by
the injection `f ↦ f - diagonal` into `C₀(ℝ, ℝ³)` with its uniform metric.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-space-of-long-curves-v-with-the-c-0-metric. -/
instance instMetricSpace : MetricSpace LongCurve :=
  MetricSpace.induced toZeroAtInfty (fun _ _ h => DFunLike.coe_injective (funext fun t =>
    sub_left_injective (DFunLike.congr_fun h t))) inferInstance

/-- A long curve is *non-singular* (a smooth embedding): injective, with nowhere vanishing
tangent vector. (Properness is automatic from the asymptotics.)
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-space-of-knots. -/
def IsNonsingular (f : LongCurve) : Prop := Function.Injective f ∧ ∀ t, deriv f t ≠ 0

/-- The *discriminant* `Σ ⊂ V`: the long curves that fail to be embeddings, i.e. have a
self-intersection `f(x) = f(y)`, `x ≠ y`, or a singular point `f'(x) = 0`.
See more: cdm-vassiliev-book, §15.2, unnumbered.
Catalogue: qt-def-discriminant. -/
def discriminant : Set LongCurve := {f | ¬ f.IsNonsingular}

/-- `V_n`: the long curves `f(t) = (P_x(t), P_y(t), P_z(t)) / (1 + t²)^n`, each `P` of the form
`t^{2n+1} + a_{2n-1} t^{2n-1} + ⋯ + a_0` (no `t^{2n}` term); `a i ∈ ℝ³` collects the `t^i`
coefficients. `V_0 = {diagonal}`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
def polynomialCurves (n : ℕ) : Set LongCurve :=
  {f | ∃ a : Fin (2 * n) → ℝ × ℝ × ℝ, ∀ t : ℝ,
    f t = ((1 + t ^ 2) ^ n)⁻¹ •
      (t ^ (2 * n + 1) • ((1, 1, 1) : ℝ × ℝ × ℝ) + ∑ i : Fin (2 * n), t ^ (i : ℕ) • a i)}

/-- `K_n = V_n \ Σ`, the smooth embeddings in `V_n` (subspace topology).
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-space-of-knots. -/
def polynomialKnots (n : ℕ) : Set LongCurve := polynomialCurves n \ discriminant

/-- The union `⋃ n, S n` of a sequence of sets of long curves, to carry the weak topology.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
def WeakUnion (S : ℕ → Set LongCurve) : Type := ↥(⋃ n, S n)

/-- The long curve underlying a point of `⋃ n, S n`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
def WeakUnion.val {S : ℕ → Set LongCurve} (x : WeakUnion S) : LongCurve := Subtype.val x

/-- The inclusion `S n → ⋃ n, S n`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
def WeakUnion.incl (S : ℕ → Set LongCurve) (n : ℕ) (x : S n) : WeakUnion S :=
  ⟨x.1, Set.mem_iUnion_of_mem n x.2⟩

/-- The weak (union) topology: a set is closed iff its trace on each `S n` (subspace of `V`) is.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
instance WeakUnion.instTopologicalSpace (S : ℕ → Set LongCurve) :
    TopologicalSpace (WeakUnion S) :=
  ⨆ n, TopologicalSpace.coinduced (WeakUnion.incl S n) inferInstance

/-- The *connected sum* of long curves (the footnote's concatenation): `f` moved into the negative
octant by `(x, y, z) ↦ (-e^{-x}, -e^{-y}, -e^{-z})`, reparametrised by `s = -e^{-t}`; `g` into the
positive octant by `(x, y, z) ↦ (e^x, e^y, e^z)`, `s = e^t`; glued at `0`. A curve `ℝ → ℝ³`; the
source's ⸢well, almost⸣: it is not asserted to be a long curve.
See more: cdm-vassiliev-book, §15.1.1, unnumbered.
Catalogue: qt-con-connected-sum-of-long-knots. -/
def connectedSum (f g : LongCurve) (s : ℝ) : ℝ × ℝ × ℝ :=
  if s < 0 then
    let p := f (-Real.log (-s)); (-Real.exp (-p.1), -Real.exp (-p.2.1), -Real.exp (-p.2.2))
  else if s = 0 then 0
  else let p := g (Real.log s); (Real.exp p.1, Real.exp p.2.1, Real.exp p.2.2)

end LongCurve

/-- The space `K` of long knots: the non-singular long curves, `V \ Σ`, as a subspace of `V`.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-space-of-knots. -/
abbrev LongKnot : Type := ↥(LongCurve.discriminant)ᶜ

/-- `V_∞ = ⋃ n, V_n` with the weak topology, the space of polynomial long curves.
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-con-finite-dimensional-polynomial-approximations-v-n-and-v-infin. -/
abbrev PolynomialLongCurve : Type := LongCurve.WeakUnion LongCurve.polynomialCurves

/-- `K_∞ ⊂ V_∞`, the smooth embeddings among polynomial long curves (subspace of `V_∞`).
See more: cdm-vassiliev-book, §15.1, unnumbered.
Catalogue: qt-def-space-of-knots. -/
abbrev PolynomialLongKnot : Type :=
  {f : PolynomialLongCurve // LongCurve.WeakUnion.val f ∉ LongCurve.discriminant}
