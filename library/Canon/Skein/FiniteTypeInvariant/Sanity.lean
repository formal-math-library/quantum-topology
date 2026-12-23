/-
Tests for finite type invariants of framed links in a 3-manifold and their order.
-/
import Canon.Skein.FiniteTypeInvariant
import Canon.Skein.VassilievFiltration.Sanity
import Canon.Lemmas.Skein.FiniteTypeInvariant
import Canon.Lemmas.Skein.SingularKinks
import Canon.Lemmas.Skein.FramingOrder

/-!
# Tests for finite type invariants of framed links

A function is a finite type invariant exactly when for some `n` its linear extension vanishes
on the element of every decorated link with `n + 1` double points, and exactly when its order
is finite; the order is then the smallest such `n`, and it is at most `n` exactly when the
linear extension vanishes on `V_{n + 1}(M)`.  The functions of order zero are those that do not
change under a change of crossing: the constant functions are of order zero, and so is the
function that tells the empty link from the other links, which is not constant.  The finite
type invariants form a vector space, on which the order of a sum is at most the larger order.
In `ℝ³` the Kauffman bracket at `A = 2` is not a finite type invariant: on the singular link
of `n` singular kinks side by side its linear extension takes the value `(1071 / 32) ^ n`, so it
vanishes on no term of the filtration, and the order of the bracket is `⊤`.  The total framing
is a finite type invariant of order exactly `1`.  Outside dimension three every function is of
order zero.
-/

namespace Skein

namespace FiniteTypeInvariant

namespace Sanity

open scoped Manifold ContDiff

open KauffmanSphere (E3)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]

/-! ### Finite type and order -/

/-- The linear extension of `f` sends the class of a framed link to the value of `f` on it. -/
theorem linearCombination_single (f : LinkClass I M → ℂ) (L : FramedLink I M) :
    Finsupp.linearCombination ℂ f (Finsupp.single L.isotopyClass 1) = f L.isotopyClass := by
  rw [Finsupp.linearCombination_single, one_smul]

/-- A function is a finite type invariant exactly when, for some `n`, its linear extension
vanishes on the element of every decorated link with `n + 1` double points. -/
theorem isFiniteTypeInvariant_iff_forall (f : LinkClass I M → ℂ) :
    IsFiniteTypeInvariant I M f ↔ ∃ n : ℕ, ∀ K : DecoratedSingularLink I M (n + 1),
      Finsupp.linearCombination ℂ f K.resolutionSum = 0 :=
  exists_congr fun _ => Skein.vassilievFiltration_le_iff

/-- The order of a function is at most `n` exactly when its linear extension vanishes on
`V_{n + 1}(M)`. -/
theorem finiteTypeOrder_le_iff (f : LinkClass I M → ℂ) (n : ℕ) :
    finiteTypeOrder I M f ≤ n ↔
      vassilievFiltration I M (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ f) :=
  Skein.finiteTypeOrder_le_iff

/-- A function is a finite type invariant exactly when its order is finite: the value `⊤` is
taken exactly outside the domain of the source. -/
theorem isFiniteTypeInvariant_iff_ne_top (f : LinkClass I M → ℂ) :
    IsFiniteTypeInvariant I M f ↔ finiteTypeOrder I M f ≠ ⊤ :=
  Skein.isFiniteTypeInvariant_iff

/-- **The order of a finite type invariant** is the smallest integer `n ≥ 0` such that the
linear extension vanishes on `V_{n + 1}(M)`. -/
theorem exists_finiteTypeOrder_eq (f : LinkClass I M → ℂ) (h : IsFiniteTypeInvariant I M f) :
    ∃ n : ℕ, finiteTypeOrder I M f = n ∧
      vassilievFiltration I M (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ f) ∧
      ∀ m : ℕ, vassilievFiltration I M (m + 1) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ f) → n ≤ m :=
  h.exists_finiteTypeOrder_eq

/-! ### Order zero -/

/-- A function is of order zero exactly when it does not change under a change of crossing: it
takes the same value on the two resolutions of every singular link with one double point. -/
theorem finiteTypeOrder_eq_zero_iff (f : LinkClass I M → ℂ) :
    finiteTypeOrder I M f = 0 ↔
      ∀ K : DecoratedSingularLink I M 1, f (K.resolution fun _ => true).isotopyClass =
        f (K.resolution fun _ => false).isotopyClass :=
  Skein.finiteTypeOrder_eq_zero_iff

/-- The constant functions are finite type invariants of order zero. -/
theorem finiteTypeOrder_const (c : ℂ) :
    IsFiniteTypeInvariant I M (fun _ => c) ∧ finiteTypeOrder I M (fun _ => c) = 0 := by
  refine ⟨Skein.isFiniteTypeInvariant_iff.2 ?_, Skein.finiteTypeOrder_const c⟩
  rw [Skein.finiteTypeOrder_const]
  exact ENat.zero_ne_top

open Classical in
/-- The function which is `1` on the empty link and `0` on all other links is a finite type
invariant of order zero: a link with a crossing is not empty. -/
theorem finiteTypeOrder_emptyIndicator :
    finiteTypeOrder I M
      (fun c => if c = (∅ : FramedLink I M).isotopyClass then (1 : ℂ) else 0) = 0 :=
  Skein.finiteTypeOrder_emptyIndicator

/-- Outside dimension three every function is a finite type invariant of order zero. -/
theorem finiteTypeOrder_eq_zero_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (f : LinkClass I M → ℂ) : finiteTypeOrder I M f = 0 :=
  Skein.finiteTypeOrder_eq_zero_of_finrank_ne h f

/-! ### The vector space of finite type invariants -/

/-- The finite type invariants form a vector space of functions, and the order of a sum is at
most the larger of the two orders. -/
theorem isFiniteTypeInvariant_add_smul (f g : LinkClass I M → ℂ) (c : ℂ)
    (hf : IsFiniteTypeInvariant I M f) (hg : IsFiniteTypeInvariant I M g) :
    IsFiniteTypeInvariant I M (f + g) ∧ IsFiniteTypeInvariant I M (c • f) ∧
      finiteTypeOrder I M (f + g) ≤ max (finiteTypeOrder I M f) (finiteTypeOrder I M g) ∧
      finiteTypeOrder I M (c • f) ≤ finiteTypeOrder I M f :=
  ⟨hf.add hg, hf.smul c, finiteTypeOrder_add_le f g, finiteTypeOrder_smul_le c f⟩

end General

/-! ### Examples in `ℝ³` -/

open Classical in
/-- In `ℝ³` the function which is `1` on the empty link and `0` on all other links is a finite
type invariant of order zero which is not constant: it is `0` on the kink. -/
theorem emptyIndicator_kink :
    (if Kink.kink.isotopyClass = (∅ : FramedLink 𝓘(ℝ, E3) E3).isotopyClass
        then (1 : ℂ) else 0) = 0 ∧
      (if (∅ : FramedLink 𝓘(ℝ, E3) E3).isotopyClass = (∅ : FramedLink 𝓘(ℝ, E3) E3).isotopyClass
        then (1 : ℂ) else 0) = 1 := by
  refine ⟨if_neg ?_, if_pos rfl⟩
  rw [← Kink.resolution_singularKink_true]
  exact Kink.singularKink.isotopyClass_resolution_ne_empty _

/-- **The Kauffman bracket at `A = 2` is not a finite type invariant** of the framed links of
`ℝ³`.  It takes the values `34` and `17/32` on the two kinks, which differ by a change of
crossing, and a kink placed beside a framed link multiplies the bracket by the bracket of the
kink.  So there is a function `f` on the isotopy classes, equal to the Kauffman bracket on every
framed link, with this property: for every `n` there is a decorated singular link with `n`
double points, `n` singular kinks side by side, on whose element the linear extension of `f`
takes the value `(34 - 17/32) ^ n = (1071/32) ^ n`.  Hence `f` is not a finite type invariant,
and its order is `⊤`. -/
theorem exists_not_isFiniteTypeInvariant :
    ∃ f : LinkClass 𝓘(ℝ, E3) E3 → ℂ,
      (∀ L : FramedLink 𝓘(ℝ, E3) E3,
        f L.isotopyClass = L.bracket (Units.mk0 (2 : ℂ) two_ne_zero)) ∧
      (∀ n : ℕ, ∃ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 n,
        Finsupp.linearCombination ℂ f K.resolutionSum = (1071 / 32) ^ n) ∧
      ¬ IsFiniteTypeInvariant 𝓘(ℝ, E3) E3 f ∧ finiteTypeOrder 𝓘(ℝ, E3) E3 f = ⊤ :=
  ⟨bracketClass, bracketClass_isotopyClass, exists_linearCombination_bracketClass_eq_pow,
    not_isFiniteTypeInvariant_bracketClass, finiteTypeOrder_bracketClass⟩

/-- **The total framing is a finite type invariant of order exactly `1`** of the framed links
of `ℝ³`.  There is a function `f` on the isotopy classes, the total framing (the number of full
twists of the bands of a framed link), with these properties.  It is `0` on the empty link and
grows by `1` under a positive twist of the framing.  Its values on the kink and on the kink with
the other strand on top, which differ by a change of crossing, are different, so `f` is not of
order zero.  Its linear extension vanishes on the element of every decorated singular link with
two double points: the change of the total framing at a change of crossing does not depend on
the resolution of the other double point.  So `f` is a finite type invariant, and its order is
`1`. -/
theorem exists_finiteTypeOrder_eq_one :
    ∃ f : LinkClass 𝓘(ℝ, E3) E3 → ℂ,
      f (∅ : FramedLink 𝓘(ℝ, E3) E3).isotopyClass = 0 ∧
      (∀ L L' : FramedLink 𝓘(ℝ, E3) E3,
        IsFramingTwist (Manifold.Orientation.euclidean 3) L L' →
          f L'.isotopyClass = f L.isotopyClass + 1) ∧
      f Kink.kink.isotopyClass ≠ f Kink.kinkMirror.isotopyClass ∧
      (∀ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 2,
        Finsupp.linearCombination ℂ f K.resolutionSum = 0) ∧
      IsFiniteTypeInvariant 𝓘(ℝ, E3) E3 f ∧ finiteTypeOrder 𝓘(ℝ, E3) E3 f = 1 :=
  ⟨framingClass, framingClass_empty, fun _ _ h => framingClass_twist h, framingClass_kink_ne,
    linearCombination_framingClass_resolutionSum, isFiniteTypeInvariant_framingClass,
    finiteTypeOrder_framingClass⟩

end Sanity

end FiniteTypeInvariant

end Skein
