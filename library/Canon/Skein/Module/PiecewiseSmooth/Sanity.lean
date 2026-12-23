import Canon.Lemmas.ComplementaryLemmas.PiecewiseSmoothIsotopy.Interval
import Canon.Skein.Module.PiecewiseSmooth

noncomputable section

open Set LaurentPolynomial Kauffman unitInterval Geometry
open scoped Manifold ContDiff

namespace PiecewiseSmoothSkeinSanity

/-- The polyhedron of the empty complex has no point. -/
lemma bot_space_false (p : (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space) : False :=
  Set.notMem_empty _
    ((Set.ext_iff.1 SimplicialComplex.space_bot (p : EuclideanSpace ℝ (Fin 0))).1 p.2)

/-- The empty complex has no face. -/
lemma bot_faces_false {s : Finset (EuclideanSpace ℝ (Fin 0))}
    (hs : s ∈ (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).faces) : False := by
  rw [SimplicialComplex.faces_bot] at hs
  exact Set.notMem_empty _ hs

section Links

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (IM : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The predicate reads the ribbon as a set: two framed links with the same ribbon are both
piecewise smooth or both not, whatever their parametrisations. -/
theorem isPiecewiseSmooth_congr_ribbon {L L' : FramedLink M} (h : L.ribbon = L'.ribbon) :
    L.IsPiecewiseSmooth IM ↔ L'.IsPiecewiseSmooth IM := by
  unfold FramedLink.IsPiecewiseSmooth
  rw [h]

/-- The ribbon of a piecewise-smooth framed link is the range of a piecewise-differentiable map
of a simplicial complex (a smooth immersion on each closed simplex, not merely continuous). -/
theorem isPiecewiseSmooth_triangulation {L : FramedLink M} (h : L.IsPiecewiseSmooth IM) :
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (φ : K.space → M),
      K.IsPiecewiseDifferentiable IM φ ∧ range φ = L.ribbon := by
  obtain ⟨n, K, φ, -, -, -, hφ, hr⟩ := h
  exact ⟨n, K, φ, hφ, hr⟩

variable (M) in
/-- The empty framed link is piecewise smooth. -/
theorem isPiecewiseSmooth_empty : (FramedLink.empty M).IsPiecewiseSmooth IM :=
  FramedLink.isPiecewiseSmooth_empty IM M

/-- The constant isotopy `(t, x) ↦ x` of any manifold is a piecewise-smooth isotopy: nothing
moves, the compact set is empty and the empty complex triangulates it. -/
theorem isPiecewiseSmoothIsotopy_const :
    IsPiecewiseSmoothIsotopy IM (⟨fun p => p.2, continuous_snd⟩ : C(I × M, M)) := by
  refine ⟨fun _ => rfl, fun _ => ⟨Homeomorph.refl M, fun _ => rfl⟩, 0, ⊥,
    fun p => (bot_space_false p).elim, ?_, fun p => (bot_space_false p).elim,
    fun p => (bot_space_false p).elim, fun s hs => (bot_faces_false hs).elim,
    fun s hs => (bot_faces_false hs).elim, ∅, isCompact_empty, fun _ _ _ => rfl,
    fun _ x hx => (Set.notMem_empty x hx).elim⟩
  rw [SimplicialComplex.faces_bot]
  exact Set.finite_empty

/-- An isotopy that moves points near the boundary: `(t, x) ↦ x + t x (1 - x) / 2` is a piecewise
smooth isotopy of the interval `[0, 1]`. -/
theorem isPiecewiseSmoothIsotopy_push :
    IsPiecewiseSmoothIsotopy (𝓡∂ 1) ComplementaryLemmas.PiecewiseSmoothIsotopy.push := by
  obtain ⟨K, ψ, hK, hψ, h0, h1, h2, h3⟩ :=
    ComplementaryLemmas.PiecewiseSmoothIsotopy.exists_triangulation_push
  exact ⟨ComplementaryLemmas.PiecewiseSmoothIsotopy.push_zero,
    ComplementaryLemmas.PiecewiseSmoothIsotopy.exists_homeomorph_push, 2, K, ψ, hK, hψ, h0, h1, h2,
    Set.univ, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim, fun t x _ => h3 t t.2 x⟩

/-- A piecewise-smooth isotopy has a finite space-time complex on which its track
`(t, x) ↦ (t, Φ(t, x))` is smooth and immersive on each simplex: regular in time and space at once,
not stage by stage. -/
theorem isPiecewiseSmoothIsotopy_track {Φ : C(I × M, M)} (h : IsPiecewiseSmoothIsotopy IM Φ) :
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (ψ : K.space → ℝ × M),
      K.faces.Finite ∧ K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod IM)
        (fun p => ((ψ p).1, Φ (projIcc (0 : ℝ) 1 zero_le_one (ψ p).1, (ψ p).2))) := by
  obtain ⟨-, -, n, K, ψ, hfin, -, -, -, htr, -⟩ := h
  exact ⟨n, K, ψ, hfin, htr⟩

/-- Isotopy of piecewise-smooth framed links is an equivalence relation. -/
theorem piecewiseSmoothIsotopic_equivalence :
    Equivalence (FramedLink.PiecewiseSmoothIsotopic (M := M) IM) :=
  Relation.EqvGen.is_equivalence _

/-- Two piecewise-smooth framed links with the same ribbon are isotopic (by the constant
isotopy): the relation forgets the parametrisation. -/
theorem piecewiseSmoothIsotopic_of_ribbon_eq
    {L L' : {L : FramedLink M // L.IsPiecewiseSmooth IM}} (h : L.1.ribbon = L'.1.ribbon) :
    FramedLink.PiecewiseSmoothIsotopic IM L L' :=
  Relation.EqvGen.rel _ _ ⟨⟨fun p => p.2, continuous_snd⟩, isPiecewiseSmoothIsotopy_const IM,
    (Set.image_id' _).trans h⟩

/-- Two piecewise-smooth framed links have the same class exactly when they are isotopic through
piecewise-smooth isotopies (the classes are not those of `FramedLink.Isotopic`). -/
theorem piecewiseSmoothFramedLinkClass_mk_eq_iff
    {L L' : {L : FramedLink M // L.IsPiecewiseSmooth IM}} :
    (Quot.mk _ L : PiecewiseSmoothFramedLinkClass IM M) = Quot.mk _ L' ↔
      FramedLink.PiecewiseSmoothIsotopic IM L L' := by
  constructor
  · intro h
    exact (piecewiseSmoothIsotopic_equivalence IM).eqvGen_iff.1 (Quot.eqvGen_exact h)
  · exact fun h => Quot.sound h

end Links

section Module

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation IM M)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Every relation is one of the two printed expressions on classes of PIECEWISE-SMOOTH framed
links: `[L] − A [L₀] − A⁻¹ [L_∞]` or `[L ⊔ ○] + (A² + A⁻²) [L]`. -/
theorem piecewiseSmoothSkeinRelations_shape
    {x : PiecewiseSmoothFramedLinkClass IM M →₀ ℤ[T;T⁻¹]}
    (hx : x ∈ piecewiseSmoothSkeinRelations M o) :
    (∃ L L₀ L₁ : {L : FramedLink M // L.IsPiecewiseSmooth IM},
      x = .single (Quot.mk _ L) 1 - .single (Quot.mk _ L₀) (T 1) -
        .single (Quot.mk _ L₁) (T (-1))) ∨
    ∃ L L' : {L : FramedLink M // L.IsPiecewiseSmooth IM},
      x = .single (Quot.mk _ L') 1 + .single (Quot.mk _ L) (T 2 + T (-2)) := by
  rcases hx with ⟨-, -, L, L₀, L₁, -, -, -, -, -, -, rfl⟩ | ⟨-, -, L, L', -, -, rfl⟩
  · exact Or.inl ⟨L, L₀, L₁, rfl⟩
  · exact Or.inr ⟨L, L', rfl⟩

/-- Crossing relation in the module of piecewise-smooth links: `[L] = A [L₀] + A⁻¹ [L_∞]` through
an oriented cube chart `β`, with the coefficients of `Kauffman.skeinModule`. -/
theorem piecewiseSmoothSkeinModule_crossing {β : C(SkeinCube, M)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L₀ L₁ : {L : FramedLink M // L.IsPiecewiseSmooth IM}}
    (h₀ : L₀.1.ribbon \ range β = L.1.ribbon \ range β)
    (h₁ : L₁.1.ribbon \ range β = L.1.ribbon \ range β)
    (hc : β ⁻¹' L.1.ribbon = crossingRibbon) (ha : β ⁻¹' L₀.1.ribbon = aSmoothingRibbon)
    (hb : β ⁻¹' L₁.1.ribbon = bSmoothingRibbon) (hf : IsFibredTriple β L.1 L₀.1 L₁.1) :
    piecewiseSmoothSkeinClass M o R A L =
      (A : R) • piecewiseSmoothSkeinClass M o R A L₀ +
        ((A⁻¹ : Rˣ) : R) • piecewiseSmoothSkeinClass M o R A L₁ := by
  unfold piecewiseSmoothSkeinClass
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.eq, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← sub_sub]
  refine Submodule.subset_span ⟨_, Or.inl ⟨β, hβ, L, L₀, L₁, h₀, h₁, hc, ha, hb, hf, rfl⟩, ?_⟩
  simp only [Finsupp.mapRange_sub', Finsupp.mapRange_single, map_one, eval₂_T, zpow_one,
    zpow_neg_one]

/-- Framing relation in the module of piecewise-smooth links: `[L ⊔ ○] = (-A² - A⁻²) [L]` through
an oriented cube chart `β`. -/
theorem piecewiseSmoothSkeinModule_union_unknot {β : C(SkeinCube, M)}
    (hβ : β ∈ SkeinCube.orientedCharts o)
    {L L' : {L : FramedLink M // L.IsPiecewiseSmooth IM}}
    (hL : Disjoint (range β) L.1.ribbon) (hL' : L'.1.ribbon = L.1.ribbon ∪ β '' unknotRibbon) :
    piecewiseSmoothSkeinClass M o R A L' =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) • piecewiseSmoothSkeinClass M o R A L := by
  unfold piecewiseSmoothSkeinClass
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Finsupp.smul_single, smul_eq_mul,
    mul_one, Finsupp.single_neg, sub_neg_eq_add]
  refine Submodule.subset_span ⟨_, Or.inr ⟨β, hβ, L, L', hL, hL', rfl⟩, ?_⟩
  simp only [Finsupp.mapRange_add', Finsupp.mapRange_single, map_one, map_add, eval₂_T,
    zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val]

/-- The comparison map sends the class of a piecewise-smooth framed link to the class of the same
link in `Kauffman.skeinModule M o R A`. -/
theorem piecewiseSmoothToSkeinModule_class
    (L : {L : FramedLink M // L.IsPiecewiseSmooth IM}) :
    piecewiseSmoothToSkeinModule M o R A (piecewiseSmoothSkeinClass M o R A L) =
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ L.1) 1) : skeinModule M o R A) := by
  unfold piecewiseSmoothToSkeinModule piecewiseSmoothSkeinClass
  rw [Submodule.mapQ_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    PiecewiseSmoothFramedLinkClass.toFramedLinkClass_mk]

/-- The comparison map sends the class of the empty link to the class of the empty link. -/
theorem piecewiseSmoothToSkeinModule_empty :
    piecewiseSmoothToSkeinModule M o R A (piecewiseSmoothSkeinClass M o R A
        ⟨FramedLink.empty M, FramedLink.isPiecewiseSmooth_empty IM M⟩) =
      (Submodule.Quotient.mk (Finsupp.single (Quot.mk _ (FramedLink.empty M)) 1) :
        skeinModule M o R A) :=
  piecewiseSmoothToSkeinModule_class M o R A _

end Module

end PiecewiseSmoothSkeinSanity

end
