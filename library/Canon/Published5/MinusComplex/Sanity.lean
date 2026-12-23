/-
Tests for the minus complex of a doubly pointed diagram.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.Models.FurtherTheory.TrefoilDiagram.KnotComplex
import Canon.Models.FloerAnalysis.FreeFilteredComplex
import Canon.Published5.MinusComplex

/-!
# Tests for the minus complex

* The trefoil.  On its diagram of genus one with three crossings `a`, `b`, `c` the minus complex of
  a generic path has `∂⁻ b = U a + c`, with the Maslov gradings `0`, `-1`, `-2` and the Alexander
  gradings `1`, `0`, `-1`, and no others.
* The unknot.  On the sphere and on the torus its minus complex has one generator, in both gradings
  zero, and no differential.
* In every minus complex `∂⁻` squares to zero, lowers the Maslov grading by one and keeps the
  Alexander levels.
-/

namespace Published5.MinusComplexSanity

open HeegaardFloer Metric

open scoped Manifold

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {M A : ↥(torus a ∩ torus b) → ℤ}
  {δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
    (ZMod 2)] (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {C : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))}

/-- Property.  The differential of a minus complex squares to zero. -/
theorem differential_comp_self (h : IsMinusComplex a b w z J K M A δ C F) : δ ∘ₗ δ = 0 :=
  h.2.d_comp_d

/-- Property.  The differential lowers the Maslov grading by one. -/
theorem differential_mem_piece (h : IsMinusComplex a b w z J K M A δ C F) {e : ℤ} {c}
    (hc : c ∈ C e) : δ c ∈ C (e - 1) :=
  h.2.d_mem_grade e c hc

/-- Property.  The differential keeps the levels of the Alexander filtration. -/
theorem differential_mem_level (h : IsMinusComplex a b w z J K M A δ C F) {s : ℤ} {c}
    (hc : c ∈ F s) : δ c ∈ F s := by
  have key : ∀ c, c ∈ F s ↔ c ∈ alexanderLevel id (fun x (_ : Fin 1) => (A x : ℚ)) fun _ => s := by
    intro c
    rw [h.1.level_eq, KnotFilteredSanity.mem_level_iff, LinkComplexSanity.mem_alexanderLevel_iff]
    refine forall₃_congr fun x m _ => ?_
    rw [Fin.forall_fin_one, Finset.sum_filter]
    simp only [id, Fin.sum_univ_one, if_true]
    exact_mod_cast Iff.rfl
  exact (key _).2 (h.2.d_mem_level _ c ((key c).1 hc))

end General

/-! ### The unknot -/

/-- A knot-filtered complex without differential, on finitely many generators, is a minus
complex. -/
theorem isMinusComplex_of_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {w z : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {M A : ↥(torus a ∩ torus b) → ℤ} {C F} [Finite ↥(torus a ∩ torus b)]
    (h : IsKnotFilteredComplex a b w z J K M A 0 C F) : IsMinusComplex a b w z J K M A 0 C F := by
  refine ⟨h, ?_⟩
  obtain rfl := funext h.piece_eq
  exact FloerAnalysis.FreeComplexModel.isFilteredComplex id 0 (by simp [zero_mem]) (by simp)
    (by simp)

/-- Example and non-example (the unknot).  On the Riemann sphere without curves, with the basepoints
`0` and `∞`, the minus complex has one generator, in both gradings zero, and no differential. -/
theorem isMinusComplex_sphere_iff {a b : Fin 0 → Set (OnePoint ℂ)}
    {J : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x}
    {M A : ↥(torus a ∩ torus b) → ℤ} {δ C F} :
    IsMinusComplex a b ((0 : ℂ) : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) J
      Knot.unknot.toSphere M A δ C F ↔ M = 0 ∧ A = 0 ∧ δ = 0 ∧ (∀ e, C e = maslovPiece M e) ∧
        ∀ s, F s = IsKnotFilteredComplex.level A s := by
  refine ⟨fun h => (KnotFilteredSanity.isKnotFilteredComplex_zero_unknot_iff.1 h.1).2, fun h => ?_⟩
  obtain ⟨_⟩ := PointModel.nonempty_unique_torus_inter a b
  have h' := (KnotFilteredSanity.isKnotFilteredComplex_zero_unknot_iff (J := J)).2
    ⟨KnotFilteredSanity.isDiagramOf_sphere_unknot a b, h⟩
  obtain ⟨-, -, rfl, -⟩ := h
  exact isMinusComplex_of_eq_zero h'

/-- Non-example.  On the diagram of the unknot without curves no data are a minus complex of the
trefoil. -/
theorem not_isMinusComplex_sphere_trefoil (h : Int.gcd 2 3 = 1) {a b : Fin 0 → Set (OnePoint ℂ)}
    {J : ℝ → ∀ x : SymmetricProductSpace (OnePoint ℂ) 0,
      TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 0 → ℂ) x}
    {M A : ↥(torus a ∩ torus b) → ℤ} {δ C F} :
    ¬ IsMinusComplex a b ((0 : ℂ) : OnePoint ℂ) (OnePoint.infty : OnePoint ℂ) J
      (Knot.torusKnot 2 3 h) M A δ C F :=
  fun h' => KnotFilteredSanity.not_isKnotFilteredComplex_zero_trefoil h h'.1

/-- Example (the unknot).  The diagram of genus one with a meridian and a longitude has a minus
complex with one generator, in both gradings zero. -/
theorem exists_isMinusComplex_torus :
    ∃ J, IsMinusComplex (TorusModel.meridian (Circle.exp Real.pi))
      (TorusModel.longitude (Circle.exp Real.pi)) (AngleTorus.mk 1 (Circle.exp (-(Real.pi / 2))))
      (AngleTorus.mk (Circle.exp (Real.pi / 2)) 1) J Knot.cliffordUnknot 0 0 0 (maslovPiece 0)
      (IsKnotFilteredComplex.level 0) := by
  obtain ⟨J, hJ⟩ := KnotFilteredSanity.exists_isKnotFilteredComplex_clifford
  obtain ⟨hU⟩ := LinkComplexSanity.generators_angleTorus_unique (x₀ := Real.pi) (y₀ := Real.pi)
  have : Finite ↥(torus (TorusModel.meridian (Circle.exp Real.pi)) ∩
      torus (TorusModel.longitude (Circle.exp Real.pi))) :=
    @Finite.of_subsingleton _ hU.instSubsingleton
  exact ⟨J, isMinusComplex_of_eq_zero hJ⟩

/-! ### The trefoil -/

section Trefoil

open FurtherTheory.TrefoilDiagram

variable {J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
  TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x}

/-- Example and non-example (the trefoil).  For a path that cuts out the two lenses of its diagram
with three crossings transversally these gradings and the count of disks are the minus complex, and
no other data are. -/
theorem isMinusComplex_trefoil_iff (hJ : IsRegularPath J) {M A : Gen → ℤ}
    {δ : (Gen →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (Gen →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {C : ℤ → AddSubgroup (Gen →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {F : ℤ → Submodule (ZMod 2) (Gen →₀ MvPolynomial (Fin 1) (ZMod 2))} :
    IsMinusComplex (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) wPoint zPoint J
      Manifold3.TrefoilDiagram.knot M A δ C F ↔ M = maslovGrading ∧ A = alexanderGrading ∧
        δ = delta J ∧ (∀ e, C e = maslovPiece M e) ∧
          ∀ s, F s = IsKnotFilteredComplex.level A s := by
  refine ⟨fun h => (isKnotFilteredComplex_iff hJ).1 h.1, fun h => ?_⟩
  refine ⟨(isKnotFilteredComplex_iff hJ).2 h, ?_⟩
  obtain ⟨rfl, rfl, rfl, hC, -⟩ := h
  obtain rfl := funext hC
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) =
      MvPolynomial.monomial (Finsupp.single 0 1) 1 := rfl
  refine FloerAnalysis.FreeComplexModel.isFilteredComplex id _ (fun x => ?_) (fun x => ?_) ?_ <;>
    [skip; skip; refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_] <;>
    obtain ⟨i, rfl⟩ := gen_bijective.2 x
  · rw [delta_single hJ]
    fin_cases i
    · exact zero_mem _
    · refine add_mem ?_ ((LinkComplexSanity.single_monomial_mem_maslovPiece_iff _ _ (gen 2) 0).2 ?_)
      · rw [hX, LinkComplexSanity.single_monomial_mem_maslovPiece_iff]
        simp [maslovGrading]
      · simp [maslovGrading]
    · exact zero_mem _
  · rw [delta_single hJ]
    fin_cases i
    · exact zero_mem _
    · refine add_mem ?_
        ((LinkComplexSanity.single_monomial_mem_alexanderLevel_iff id _ _ (gen 2) 0).2 fun j => ?_)
      · rw [hX, LinkComplexSanity.single_monomial_mem_alexanderLevel_iff]
        intro j
        obtain rfl := Subsingleton.elim j 0
        simp [alexanderGrading, Finset.sum_filter]
      · simp [alexanderGrading]
    · exact zero_mem _
  · have hU : delta J (Finsupp.single (gen 0) (MvPolynomial.X 0)) = 0 := by
      rw [← mul_one (MvPolynomial.X 0), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        delta_single hJ]
      exact smul_zero _
    change delta J (delta J (Finsupp.single (gen i) 1)) = 0
    rw [delta_single hJ]
    fin_cases i
    · exact map_zero _
    · exact (map_add _ _ _).trans (by rw [hU, delta_single hJ]; exact zero_add _)
    · exact map_zero _

/-- Example (the trefoil), written out: `∂⁻ b = U a + c` for its generators `a`, `b`, `c`, which have
the Maslov gradings `0`, `-1`, `-2` and the Alexander gradings `1`, `0`, `-1`. -/
theorem trefoil_values (hJ : IsRegularPath J) {M A : Gen → ℤ} {δ C F}
    (h : IsMinusComplex (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) wPoint zPoint J
      Manifold3.TrefoilDiagram.knot M A δ C F) :
    (M (gen 0) = 0 ∧ M (gen 1) = -1 ∧ M (gen 2) = -2) ∧
      (A (gen 0) = 1 ∧ A (gen 1) = 0 ∧ A (gen 2) = -1) ∧ δ (Finsupp.single (gen 0) 1) = 0 ∧
      δ (Finsupp.single (gen 1) 1) =
        Finsupp.single (gen 0) (MvPolynomial.X 0) + Finsupp.single (gen 2) 1 ∧
      δ (Finsupp.single (gen 2) 1) = 0 := by
  obtain ⟨rfl, rfl, rfl, -⟩ := (isMinusComplex_trefoil_iff hJ).1 h
  exact ⟨by simp [maslovGrading], by simp [alexanderGrading], delta_single hJ 0,
    delta_single hJ 1, delta_single hJ 2⟩

/-- The diagram of the trefoil has a minus complex for the path `J`. -/
def HasMinusComplex (J : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) : Prop :=
  ∃ M A δ C F, IsMinusComplex (Set.range ∘ lowerCurve) (Set.range ∘ upperCurve) wPoint zPoint J
    Manifold3.TrefoilDiagram.knot M A δ C F

/-- Example (the trefoil).  So it has one for a generic path. -/
theorem holdsForGenericPath_hasMinusComplex :
    analyticDiagram.HoldsForGenericPath HasMinusComplex := by
  obtain ⟨U, hU, hU0, G, hG, hGd, h⟩ := holdsForGenericPath_isRegularPath
  exact ⟨U, hU, hU0, G, hG, hGd, fun J hJ => ⟨_, _, _, _, _,
    (isMinusComplex_trefoil_iff (h J hJ)).2 ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩⟩⟩

end Trefoil

end Published5.MinusComplexSanity
