/-
Tests for the Vassiliev filtration of the vector space on the framed links of a 3-manifold.
-/
import Canon.Skein.VassilievFiltration
import Canon.Skein.DecoratedSingularLink.Sanity
import Canon.Lemmas.Skein.VassilievFiltration

/-!
# Tests for the Vassiliev filtration `V_n(M)`

The terms form the decreasing chain `CL_M = V_0(M) ⊇ V_1(M) ⊇ V_2(M) ⊇ ⋯` of the source; the
element of every decorated link with `n` double points lies in `V_n(M)`, which is the smallest
subspace with this property, and the span may be taken over one decoration of every singular
link.  The term `V_1(M)` is spanned by the differences of two framed links that differ by a
change of crossing; it contains the difference of the two crossings of every Kauffman
quadruple.  The coefficients of an element of `V_{n + 1}(M)` add up to zero, so that
`V_1(M) ≠ V_0(M)` for every `M`; in `ℝ³` the term `V_1` contains the difference of the two
kinks, which are not isotopic, and no term `V_n` is zero, since `n` singular kinks side by side
do not stand for zero; outside dimension three all terms after `V_0` are zero.
-/

namespace Skein

namespace VassilievFiltration

namespace Sanity

open scoped Manifold ContDiff

open KauffmanSphere (E3)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-! ### The chain -/

/-- The term `V_0(M)` is the whole space `CL_M`: a framed link is a decorated link without
double points. -/
theorem vassilievFiltration_zero [T2Space M] [IsManifold I ∞ M] : vassilievFiltration I M 0 = ⊤ :=
  Skein.vassilievFiltration_zero I M

/-- The terms decrease, `V_{n + 1}(M) ⊆ V_n(M)`: a decorated link with `n + 1` double points
stands for a difference of two decorated links with `n` double points. -/
theorem vassilievFiltration_succ_le [T2Space M] [IsManifold I ∞ M] (n : ℕ) :
    vassilievFiltration I M (n + 1) ≤ vassilievFiltration I M n :=
  Skein.vassilievFiltration_succ_le I M n

/-- The terms form the decreasing chain `CL_M = V_0(M) ⊇ V_1(M) ⊇ V_2(M) ⊇ ⋯`. -/
theorem vassilievFiltration_antitone [IsManifold I ∞ M] [T2Space M] : Antitone
    (vassilievFiltration I M) :=
  Skein.vassilievFiltration_antitone I M

/-! ### The span -/

/-- The element of a decorated link with `n` double points lies in `V_n(M)`, and `V_n(M)` is the
smallest subspace that contains all of them. -/
theorem vassilievFiltration_le_iff [IsManifold I ∞ M] [T2Space M]
    (P : Submodule ℂ (LinkClass I M →₀ ℂ)) :
    (∀ K : DecoratedSingularLink I M n, K.resolutionSum ∈ vassilievFiltration I M n) ∧
      (vassilievFiltration I M n ≤ P ↔
        ∀ K : DecoratedSingularLink I M n, K.resolutionSum ∈ P) :=
  ⟨fun K => K.resolutionSum_mem, Skein.vassilievFiltration_le_iff⟩

/-- **The span does not depend on the decorations.**  The term `V_n(M)` is spanned by the
elements of the decorated links all of whose dots are true: another decoration changes the
element of a singular link by a sign only. -/
theorem vassilievFiltration_eq_span_dot_true [IsManifold I ∞ M] [T2Space M] :
    vassilievFiltration I M n = Submodule.span ℂ
      {x | ∃ K : DecoratedSingularLink I M n, (∀ j, K.dot j = true) ∧ x = K.resolutionSum} :=
  Skein.vassilievFiltration_eq_span_dot_true

/-- The term `V_1(M)` is spanned by the differences of two framed links that differ by a change
of crossing: the two resolutions of a singular link with one double point. -/
theorem vassilievFiltration_one_eq_span [IsManifold I ∞ M] [T2Space M] :
    vassilievFiltration I M 1 = Submodule.span ℂ
      {x | ∃ K : DecoratedSingularLink I M 1,
        x = Finsupp.single (K.resolution fun _ => true).isotopyClass 1 -
          Finsupp.single (K.resolution fun _ => false).isotopyClass 1} :=
  Skein.vassilievFiltration_one_eq_span

/-- The difference of the two crossings of a Kauffman quadruple lies in `V_1(M)`. -/
theorem single_sub_single_mem_one [T2Space M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    Finsupp.single Lp.isotopyClass (1 : ℂ) - Finsupp.single Lm.isotopyClass 1 ∈
      vassilievFiltration I M 1 :=
  h.single_sub_single_mem

/-! ### The terms after `V_0` are proper subspaces -/

/-- The coefficients of an element of `V_{n + 1}(M)` add up to zero, so the class of a framed
link does not lie in `V_{n + 1}(M)`. -/
theorem vassilievFiltration_succ_le_ker [IsManifold I ∞ M] [T2Space M] (n : ℕ) (c : LinkClass I M) :
    vassilievFiltration I M (n + 1) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ fun _ : LinkClass I M => (1 : ℂ)) ∧
      Finsupp.single c (1 : ℂ) ∉ vassilievFiltration I M (n + 1) :=
  ⟨Skein.vassilievFiltration_succ_le_ker I M n, single_notMem_vassilievFiltration_succ n c⟩

/-- The first step of the chain is strict in every manifold: `V_1(M) ≠ V_0(M)`. -/
theorem vassilievFiltration_one_lt_zero [T2Space M] [IsManifold I ∞ M] :
    vassilievFiltration I M 1 < vassilievFiltration I M 0 := by
  refine lt_of_le_of_ne (Skein.vassilievFiltration_succ_le I M 0) fun h => ?_
  have h1 : Finsupp.single (FramedLink.isotopyClass (∅ : FramedLink I M)) (1 : ℂ) ∈
      vassilievFiltration I M 0 := by
    rw [Skein.vassilievFiltration_zero]
    exact Submodule.mem_top
  rw [← h] at h1
  exact single_notMem_vassilievFiltration_succ 0 _ h1

/-- Outside dimension three there are no double points, and all terms after `V_0(M)` are
zero. -/
theorem vassilievFiltration_succ_eq_bot [T2Space M] [IsManifold I ∞ M] (h : Module.finrank ℝ E ≠ 3)
    (n : ℕ) :
    vassilievFiltration I M (n + 1) = ⊥ :=
  Skein.vassilievFiltration_succ_eq_bot I M h n

end General

/-! ### Examples -/

/-- **The term `V_1(ℝ³)` is not zero.**  It contains the difference of the classes of the kink
and of the kink with the other strand on top, which is not zero because the two kinks are not
isotopic. -/
theorem single_kink_sub_single_kinkMirror_mem :
    Finsupp.single Kink.kink.isotopyClass (1 : ℂ) - Finsupp.single Kink.kinkMirror.isotopyClass 1 ∈
        vassilievFiltration 𝓘(ℝ, E3) E3 1 ∧
      Finsupp.single Kink.kink.isotopyClass (1 : ℂ) -
        Finsupp.single Kink.kinkMirror.isotopyClass 1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [← Kink.resolutionSum_singularKink]
    exact Kink.singularKink.resolutionSum_mem
  · rw [← Kink.resolutionSum_singularKink]
    exact Kink.resolutionSum_singularKink_ne_zero

/-- **No term of the filtration of `ℝ³` is zero.**  For every `n` the term `V_n(ℝ³)` contains
the element of the singular link of `n` singular kinks side by side, and this element is not
zero: the linear extension of the Kauffman bracket at `A = 2` takes the value `(1071 / 32) ^ n`
on it, where `1071 / 32 = 34 - 17 / 32` is the difference of the brackets of the two kinks. -/
theorem vassilievFiltration_ne_bot (n : ℕ) : vassilievFiltration 𝓘(ℝ, E3) E3 n ≠ ⊥ :=
  Skein.vassilievFiltration_ne_bot n

/-- In the plane all terms after `V_0` are zero. -/
theorem vassilievFiltration_succ_plane (n : ℕ) :
    vassilievFiltration 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) (n + 1) = ⊥ :=
  Skein.vassilievFiltration_succ_eq_bot _ _ (by rw [finrank_euclideanSpace_fin]; norm_num) n

end Sanity

end VassilievFiltration

end Skein
