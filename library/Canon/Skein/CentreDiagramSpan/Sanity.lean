/-
Tests for `Skein.centreDiagramSpan`.
-/
import Canon.Skein.CentreDiagramSpan
import Canon.Skein.EvenAlgebra
import Canon.Skein.Even.Sanity
import Canon.Lemmas.Skein.CentreParameter
import Canon.Lemmas.Skein.TorusEvenSignCube
import Canon.Lemmas.Surface.TorusEvenMeridians

/-!
# Tests for the span of the diagrams of the centre

The span is compared with the even skein algebra, which it equals when `4` divides the order of
`ζ`, in particular when `ζ` is not a root of unity and `ε = 1`, and with the span of all simple
diagrams, which it equals otherwise; for the fourth roots of
unity this is the source's Proposition 4.2, with `ε = ζ`.  It always contains the unit, the
scalars and the classes of the even diagrams.

Three surfaces.  On the plane the span consists of the scalars, for every `ζ`.  On the torus, at
`ζ = -1`, where `ε = -1`, the class of the longitude `{1} × Circle` lies in the span, and the
span is more than the even skein algebra.  On the torus, for `ζ` of order `8`, where again
`ε = -1`, the class of the longitude does not lie in the span, the class of two parallel
meridians does, and the span is a proper subspace of the skein algebra.
-/

namespace Skein.CentreDiagramSpanSanity

open scoped Manifold ContDiff

open Set Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (ζ : ℂˣ)

/-! ### The two cases -/

/-- When `4` divides the order of `ζ`, the span is the even skein algebra at the parameter
`ε`. -/
theorem centreDiagramSpan_eq_evenSkeinAlgebra [T2Space F] (h : 4 ∣ orderOf ζ) :
    centreDiagramSpan o ζ = evenSkeinAlgebra o (ζ ^ orderOf (ζ ^ 4) ^ 2) := by
  unfold centreDiagramSpan evenSkeinAlgebra
  simp only [if_pos h]

/-- When `4` does not divide the order of `ζ`, the span is that of all simple diagrams. -/
theorem centreDiagramSpan_eq_span_isMulticurve [T2Space F] (h : ¬ 4 ∣ orderOf ζ) :
    centreDiagramSpan o ζ =
      Submodule.span ℂ (curveClass o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) '' {α | IsMulticurve α}) := by
  unfold centreDiagramSpan
  simp only [if_neg h]

/-- **Outside the roots of unity.**  A `ζ` which is not a root of unity has order `0`, which
`4` divides: then `ε = 1`, and the span is the even skein algebra at the parameter `ε`. -/
theorem centreDiagramSpan_of_orderOf_eq_zero [T2Space F] (h : orderOf ζ = 0) :
    ζ ^ orderOf (ζ ^ 4) ^ 2 = 1 ∧
      centreDiagramSpan o ζ = evenSkeinAlgebra o (ζ ^ orderOf (ζ ^ 4) ^ 2) := by
  refine ⟨?_, centreDiagramSpan_eq_evenSkeinAlgebra o ζ (h ▸ dvd_zero 4)⟩
  rw [orderOf_pow' ζ (by norm_num : (4 : ℕ) ≠ 0), h]
  simp

/-- The span contains the even skein algebra at the parameter `ε`, whatever the order of `ζ`. -/
theorem evenSkeinAlgebra_le_centreDiagramSpan [T2Space F] :
    evenSkeinAlgebra o (ζ ^ orderOf (ζ ^ 4) ^ 2) ≤ centreDiagramSpan o ζ := by
  by_cases h : 4 ∣ orderOf ζ
  · rw [centreDiagramSpan_eq_evenSkeinAlgebra o ζ h]
  · rw [centreDiagramSpan_eq_span_isMulticurve o ζ h]
    exact EvenSanity.evenSubmodule_le_span_isMulticurve o ℂ _

/-- Every element of the span is a combination of classes of simple diagrams. -/
theorem centreDiagramSpan_le_span_isMulticurve [T2Space F] :
    centreDiagramSpan o ζ ≤
      Submodule.span ℂ (curveClass o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) '' {α | IsMulticurve α}) := by
  by_cases h : 4 ∣ orderOf ζ
  · rw [centreDiagramSpan_eq_evenSkeinAlgebra o ζ h]
    exact EvenSanity.evenSubmodule_le_span_isMulticurve o ℂ _
  · rw [centreDiagramSpan_eq_span_isMulticurve o ζ h]

/-! ### Membership -/

/-- The class of an even diagram lies in the span, whatever the order of `ζ`. -/
theorem curveClass_mem_centreDiagramSpan_of_isEvenDiagram [T2Space F] {α : Set F}
    (h : IsEvenDiagram α) :
    curveClass o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) α ∈ centreDiagramSpan o ζ :=
  evenSkeinAlgebra_le_centreDiagramSpan o ζ (EvenSanity.curveClass_mem_evenSubmodule o ℂ _ h)

/-- When `4` does not divide the order of `ζ`, the class of every simple diagram lies in the
span. -/
theorem curveClass_mem_centreDiagramSpan_of_isMulticurve [T2Space F] (h4 : ¬ 4 ∣ orderOf ζ)
    {α : Set F}
    (h : IsMulticurve α) :
    curveClass o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) α ∈ centreDiagramSpan o ζ := by
  rw [centreDiagramSpan_eq_span_isMulticurve o ζ h4]
  exact Submodule.subset_span ⟨α, h, rfl⟩

/-- The unit of the skein algebra, the class of the empty diagram, lies in the span. -/
theorem one_mem_centreDiagramSpan [T2Space F] :
    (1 : SkeinAlgebra o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)) ∈ centreDiagramSpan o ζ :=
  evenSkeinAlgebra_le_centreDiagramSpan o ζ (EvenSanity.one_mem_evenSubmodule o ℂ _)

/-- The scalars lie in the span. -/
theorem algebraMap_mem_centreDiagramSpan [T2Space F] (c : ℂ) :
    algebraMap ℂ (SkeinAlgebra o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)) c ∈ centreDiagramSpan o ζ :=
  evenSkeinAlgebra_le_centreDiagramSpan o ζ (EvenSanity.algebraMap_mem_evenSubmodule o ℂ _ c)

/-! ### Fourth roots of unity -/

/-- The source's Proposition 4.2: if `ζ ^ 4 = 1` then `ε = ζ`, and the span is the even skein
algebra at `ζ` when `ζ` has order `4`, that is `ζ = ± i`, and the span of all simple diagrams
when `ζ = ± 1`. -/
theorem centreDiagramSpan_of_pow_four_eq_one [T2Space F] (h : ζ ^ 4 = 1) :
    ζ ^ orderOf (ζ ^ 4) ^ 2 = ζ ∧
      (orderOf ζ = 4 →
        centreDiagramSpan o ζ = evenSkeinAlgebra o (ζ ^ orderOf (ζ ^ 4) ^ 2)) ∧
      (orderOf ζ ≠ 4 → centreDiagramSpan o ζ =
        Submodule.span ℂ (curveClass o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) '' {α | IsMulticurve α})) :=
  ⟨centreParameter_of_pow_four_eq_one h,
    fun h4 => centreDiagramSpan_eq_evenSkeinAlgebra o ζ (h4 ▸ dvd_rfl),
    fun hne => centreDiagramSpan_eq_span_isMulticurve o ζ fun h4 =>
      hne (Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one h) h4)⟩

/-- The span lies in the skein algebra at a fourth root of unity. -/
theorem exists_pow_four_eq_one_and_mem [T2Space F] :
    (ζ ^ orderOf (ζ ^ 4) ^ 2) ^ 4 = 1 ∧
      (1 : SkeinAlgebra o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)) ∈ centreDiagramSpan o ζ :=
  ⟨centreParameter_pow_four ζ, one_mem_centreDiagramSpan o ζ⟩

/-! ### The plane -/

/-- The plane has no simple diagram but the empty one; there the span consists of the scalars,
for every `ζ`. -/
theorem centreDiagramSpan_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    centreDiagramSpan o ζ =
      Submodule.span ℂ {(1 : SkeinAlgebra o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2))} := by
  by_cases h : 4 ∣ orderOf ζ
  · rw [centreDiagramSpan_eq_evenSkeinAlgebra o ζ h]
    exact EvenSanity.evenSubmodule_plane ℂ _ o
  · rw [centreDiagramSpan_eq_span_isMulticurve o ζ h]
    have : {α : Set ℂ | IsMulticurve α} = {∅} := by
      ext α
      exact isMulticurve_complex_iff
    rw [this, image_singleton, EvenSanity.curveClass_empty]

/-! ### The torus -/

/-- On the torus at `ζ = -1`, of order `2`: the parameter is `ε = -1`, the longitude
`{1} × Circle` is a simple diagram, and its class lies in the span. -/
theorem curveClass_torus_longitude_mem_centreDiagramSpan_neg_one :
    (-1 : ℂˣ) ^ orderOf ((-1 : ℂˣ) ^ 4) ^ 2 = -1 ∧
      IsMulticurve {p : Circle × Circle | p.1 = 1} ∧
      curveClass Surface.torusOrientation ℂ ((-1 : ℂˣ) ^ orderOf ((-1 : ℂˣ) ^ 4) ^ 2)
          {p : Circle × Circle | p.1 = 1} ∈
        centreDiagramSpan Surface.torusOrientation (-1) := by
  refine ⟨centreParameter_neg_one, isMulticurve_torus_longitude,
    curveClass_mem_centreDiagramSpan_of_isMulticurve _ _ ?_ isMulticurve_torus_longitude⟩
  rw [orderOf_neg_one_complex_units]
  decide

/-- The class of the longitude of the torus is not an even skein at a parameter equal to
`-1`. -/
theorem curveClass_torus_longitude_notMem_evenSkeinAlgebra {A : ℂˣ} (hA : A = -1) :
    curveClass Surface.torusOrientation ℂ A {p : Circle × Circle | p.1 = 1} ∉
      evenSkeinAlgebra Surface.torusOrientation A := by
  subst hA
  exact TorusEven.curveClass_longitude_notMem_evenSubmodule_neg_one

/-- On the torus at `ζ = -1` the span is more than the even skein algebra at `ε = -1`: it
contains the class of the longitude. -/
theorem centreDiagramSpan_torus_neg_one_ne_evenSkeinAlgebra :
    centreDiagramSpan Surface.torusOrientation (-1) ≠
      evenSkeinAlgebra Surface.torusOrientation ((-1 : ℂˣ) ^ orderOf ((-1 : ℂˣ) ^ 4) ^ 2) :=
  fun h => curveClass_torus_longitude_notMem_evenSkeinAlgebra centreParameter_neg_one
    (h ▸ curveClass_torus_longitude_mem_centreDiagramSpan_neg_one.2.2)

/-- On the torus for `ζ` of order `8`: the parameter is again `ε = -1`, and the class of the
longitude `{1} × Circle`, a simple diagram which is not even, does not lie in the span. -/
theorem curveClass_torus_longitude_notMem_centreDiagramSpan (hζ : orderOf ζ = 8) :
    ζ ^ orderOf (ζ ^ 4) ^ 2 = -1 ∧ IsMulticurve {p : Circle × Circle | p.1 = 1} ∧
      curveClass Surface.torusOrientation ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)
          {p : Circle × Circle | p.1 = 1} ∉
        centreDiagramSpan Surface.torusOrientation ζ := by
  refine ⟨centreParameter_of_orderOf_eq_eight hζ, isMulticurve_torus_longitude, ?_⟩
  rw [centreDiagramSpan_eq_evenSkeinAlgebra _ ζ (hζ ▸ ⟨2, rfl⟩)]
  exact curveClass_torus_longitude_notMem_evenSkeinAlgebra
    (centreParameter_of_orderOf_eq_eight hζ)

/-- On the torus the class of two parallel meridians, an even diagram, lies in the span for
every `ζ`. -/
theorem curveClass_torus_two_meridians_mem_centreDiagramSpan :
    curveClass Surface.torusOrientation ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)
        {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∈
      centreDiagramSpan Surface.torusOrientation ζ :=
  curveClass_mem_centreDiagramSpan_of_isEvenDiagram _ ζ
    Surface.TorusEven.isEvenDiagram_torus_two_meridians

/-- For some `ζ` of order `8` the span is a proper subspace of the skein algebra of the torus,
while it contains the class of two parallel meridians. -/
theorem exists_centreDiagramSpan_torus_ne_top :
    ∃ ζ : ℂˣ, orderOf ζ = 8 ∧ centreDiagramSpan Surface.torusOrientation ζ ≠ ⊤ ∧
      curveClass Surface.torusOrientation ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)
          {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∈
        centreDiagramSpan Surface.torusOrientation ζ := by
  obtain ⟨ζ, hζ⟩ := exists_orderOf_complex_units_eq_eight
  exact ⟨ζ, hζ, fun htop =>
    (curveClass_torus_longitude_notMem_centreDiagramSpan ζ hζ).2.2 (htop ▸ Submodule.mem_top),
    curveClass_torus_two_meridians_mem_centreDiagramSpan ζ⟩

end Skein.CentreDiagramSpanSanity
