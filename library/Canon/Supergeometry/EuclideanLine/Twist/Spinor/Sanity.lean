/-
Tests for harmonic spinors in dimension 1|1.
-/
import Canon.FurtherTheory.StolzTeichner.HarmonicSpinor.Sanity
import Canon.Lemmas.Supergeometry.Line.CircleSpinors
import Canon.Lemmas.Supergeometry.Line.HarmonicSpinors
import Canon.Supergeometry.EuclideanLine.Twist.Spinor

/-!
# Tests for harmonic spinors in dimension `1|1`

On an open part of the super Euclidean line the spinors are the odd functions `f θ`, and the Dirac
operator takes `f` to its derivative.  The harmonic spinors are the parallel ones.  On closed
manifolds they have finite dimension, which depends on the spin structure: the circles give the
dimensions of the source's example, the torus.
-/

namespace Supermanifold.HarmonicSpinorTests

open TopologicalSpace Set Module LineFamily
open scoped ContDiff

/-- Property.  The harmonic spinors are the parallel ones: near each point of a chart they are a
number times the odd coordinate. -/
theorem mem_iff_parallel {Y : LineFamily (superDomain 0 0 ⊤)} {U : Opens Y.total.space}
    {a : Y.total.functions U} : a ∈ harmonicSpinors Y U ↔
      ∀ c ∈ Y.atlas, ∀ x ∈ c.domain, x ∈ U → ∃ r, IsMultipleAt a c.coords.odd x r :=
  ⟨fun ha _ hc _ hx hU => exists_isMultipleAt rfl ha hc hx hU, mem_harmonicSpinors_of_forall⟩

/-- Property.  Two spinors have the same value under the Dirac operator exactly if they differ by a
harmonic spinor. -/
theorem isDirac_eq_iff {Y : LineFamily (superDomain 0 0 ⊤)} {U : Opens Y.total.space}
    {a a' b b' : Y.total.functions U} (ha : a ∈ Y.total.oddFunctions U)
    (ha' : a' ∈ Y.total.oddFunctions U) (h : Y.IsDirac a b) (h' : Y.IsDirac a' b') :
    b = b' ↔ a - a' ∈ harmonicSpinors Y U :=
  h.eq_iff_sub_mem rfl ha ha' h'

section Line

variable {V : Opens (EuclideanSpace ℝ (Fin 1))}

/-- Value.  On open parts of the line the Dirac operator takes the spinor `f θ` to `f' θ`, with the
derivative `f'` of `f`, and the spinor is harmonic exactly if `f'` is zero. -/
theorem isDirac_timesOdd_iff {U : Opens V} (f g : smoothFunctions (openImage U)) :
    ((partOfLine V).IsDirac (U := U) (timesOdd (W := V) f) (timesOdd (W := V) g) ↔
      partialDeriv 0 f = g) ∧
      (timesOdd (W := V) f ∈ harmonicSpinors (partOfLine V) U ↔ partialDeriv 0 f = 0) :=
  ⟨Supermanifold.isDirac_timesOdd_iff, timesOdd_mem_harmonicSpinors_iff f⟩

/-- Example.  The odd coordinate is a harmonic spinor. -/
theorem oddCoordinate_mem (U : Opens V) :
    oddCoordinate (V := U) 0 ∈ harmonicSpinors (partOfLine V) U :=
  oddCoordinate_mem_harmonicSpinors U

/-- Non-example.  The spinor `t θ` is not harmonic. -/
theorem timesOdd_coordinate_notMem {U : Opens V} (hU : ∃ x, x ∈ U) :
    timesOdd (W := V) (coordinate 0) ∉ harmonicSpinors (partOfLine V) U := by
  obtain ⟨x, hx⟩ := hU
  rw [timesOdd_mem_harmonicSpinors_iff, partialDeriv_coordinate, if_pos rfl]
  exact fun h => one_ne_zero (congrFun (congrArg Subtype.val h) ⟨x.1, x, hx, rfl⟩)

/-- Value.  On an interval the harmonic spinors have dimension one. -/
theorem finrank_of_isConnected {U : Opens V} (hU : IsConnected (U : Set V)) :
    finrank ℝ (harmonicSpinors (partOfLine V) U) = 1 :=
  finrank_harmonicSpinors_of_isConnected hU

/-- Value.  On two disjoint intervals they have dimension two. -/
theorem finrank_of_disjoint {A B : Opens V} (hA : IsConnected (A : Set V))
    (hB : IsConnected (B : Set V)) (h : Disjoint A B) :
    finrank ℝ (harmonicSpinors (partOfLine V) (A ⊔ B)) = 2 := by
  have hA := finrank_of_isConnected hA
  have hB := finrank_of_isConnected hB
  have : FiniteDimensional ℝ (harmonicSpinors (partOfLine V) A) :=
    .of_finrank_pos (hA ▸ one_pos)
  have : FiniteDimensional ℝ (harmonicSpinors (partOfLine V) B) :=
    .of_finrank_pos (hB ▸ one_pos)
  exact (finrank_harmonicSpinors_sup rfl h).trans (congrArg₂ (· + ·) hA hB)

end Line

section Closed

/-- Property.  On a closed manifold the harmonic spinors have finite dimension. -/
theorem finiteDimensional (Y : LineFamily (superDomain 0 0 ⊤)) [CompactSpace Y.total.space] :
    FiniteDimensional ℝ (harmonicSpinors Y ⊤) :=
  finiteDimensional_harmonicSpinors rfl

/-- Value.  On a circle on which the odd coordinate returns to itself they have dimension one. -/
theorem finrank_circle {ℓ : ℝ} (hℓ : 0 < ℓ) :
    finrank ℝ (harmonicSpinors ((productCoords (p := 0) 0 ⊤).spinCircle hℓ 1) ⊤) = 1 :=
  (productCoords (p := 0) 0 ⊤).finrank_harmonicSpinors_spinCircle rfl hℓ

/-- Value.  On a circle on which the odd coordinate changes its sign there are none. -/
theorem eq_bot_circle {ℓ : ℝ} (hℓ : 0 < ℓ) :
    harmonicSpinors ((productCoords (p := 0) 0 ⊤).spinCircle hℓ (-1)) ⊤ = ⊥ :=
  (productCoords (p := 0) 0 ⊤).harmonicSpinors_spinCircle rfl hℓ

/-- Value.  On a torus, which has dimension two, the dimension is the product of those on two circles
with the spin structures of its two directions. -/
theorem rank_torus {τ : EuclideanSpace ℝ (Fin 0) → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
    (h0 : ∀ x : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))), 0 < (τ x).im) (s : ℤˣ × ℤˣ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    Module.rank ℂ (FurtherTheory.harmonicSpinors
      (FurtherTheory.SuperTorus.family (q := 0) hτ h0 s) ⊤) =
        finrank ℝ (harmonicSpinors ((productCoords (p := 0) 0 ⊤).spinCircle hℓ s.1) ⊤) *
          finrank ℝ (harmonicSpinors ((productCoords (p := 0) 0 ⊤).spinCircle hℓ s.2) ⊤) := by
  have h (ε : ℤˣ) : finrank ℝ (harmonicSpinors
      ((productCoords (p := 0) 0 ⊤).spinCircle hℓ ε) ⊤) = if ε = 1 then 1 else 0 := by
    obtain rfl | rfl := Int.units_eq_one_or ε
    · exact finrank_circle hℓ
    · rw [eq_bot_circle hℓ]
      exact finrank_bot ℝ _
  rw [FurtherTheory.HarmonicSpinorTest.rank_torus, h, h]
  obtain ⟨s, t⟩ := s
  obtain rfl | rfl := Int.units_eq_one_or s <;> obtain rfl | rfl := Int.units_eq_one_or t <;> simp

end Closed

/-- Property.  Isometries send harmonic spinors to harmonic spinors. -/
theorem pullback_mem {f : Hom (superDomain 0 0 ⊤) (superDomain 0 0 ⊤)}
    {Y' Y : LineFamily (superDomain 0 0 ⊤)} (φ : Isometry f Y' Y) {U : Opens Y.total.space}
    {a : Y.total.functions U} (ha : a ∈ harmonicSpinors Y U) :
    φ.map.pullback U a ∈ harmonicSpinors Y' (Opens.comap φ.map.toContinuousMap U) := by
  refine mem_harmonicSpinors_of_forall fun c' hc' x hx hU => ?_
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (φ.map x)
  obtain ⟨r, hr⟩ := exists_isMultipleAt rfl ha hc hy hU
  obtain ⟨ε, -, hε⟩ := (φ.isometricAt c' hc' c hc x hx hy).exists_isMultipleAt rfl
  exact ⟨r * ε, (hr.pullback φ.map).trans hε⟩

end Supermanifold.HarmonicSpinorTests
