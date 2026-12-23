/-
Piecewise smooth framed links, their isotopies and their Kauffman bracket skein module.
-/
import Canon.Skein.Module.Basic
import Canon.Topology.PiecewiseLinear.PiecewiseDifferentiable

/-!
# Piecewise smooth framed links

J. Przytycki takes the links of skein modules and their isotopies piecewise linear.  In a smooth
manifold their place is taken by piecewise smooth ones: there is a finite triangulation on whose
closed simplices the maps are smooth and immersive, as in the piecewise differentiable
homeomorphisms of C. Douglas and D. Reutter.  Smooth links are too few here: in the pictures of the
Kauffman relations the bands of the crossing are creased.

The piecewise smooth framed links have a Kauffman bracket skein module of their own, with a map to
the skein module of all framed links.  Whether this map is injective or surjective is left open.

## Main definitions

* `FramedLink.IsPiecewiseSmooth`: framed links whose ribbon is piecewise smooth.
* `IsPiecewiseSmoothIsotopy`: isotopies that are piecewise smooth in space and time.
* `PiecewiseSmoothFramedLinkClass`: the links up to these isotopies.
* `Kauffman.piecewiseSmoothSkeinModule`: their skein module.
* `Kauffman.piecewiseSmoothToSkeinModule`: the map to the skein module of all framed links.

## See more

* J. Przytycki, *Fundamentals of Kauffman bracket skein modules*
* C. Douglas, D. Reutter, *Fusion 2-categories and a state-sum invariant for 4-manifolds*
-/

noncomputable section

open Set LaurentPolynomial unitInterval Geometry
open scoped Manifold ContDiff

section PiecewiseSmoothLinks

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (IM : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A framed link is piecewise smooth: its ribbon is the injective image of a finite simplicial
complex of dimension at most two, under a map that is smooth and immersive on each closed simplex.
Only the ribbon matters, not its parametrisation by annuli. -/
def FramedLink.IsPiecewiseSmooth (L : FramedLink M) : Prop :=
  ∃ (n : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (φ : K.space → M),
    K.faces.Finite ∧ (∀ s ∈ K.faces, s.card ≤ 3) ∧ Function.Injective φ ∧
      K.IsPiecewiseDifferentiable IM φ ∧ range φ = L.ribbon

variable (M) in
/-- The empty framed link is piecewise smooth. -/
theorem FramedLink.isPiecewiseSmooth_empty : (FramedLink.empty M).IsPiecewiseSmooth IM := by
  have hK : ∀ _ : (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space, False := fun p =>
    Set.notMem_empty _
      ((Set.ext_iff.1 SimplicialComplex.space_bot (p : EuclideanSpace ℝ (Fin 0))).1 p.2)
  refine ⟨0, ⊥, fun p => (hK p).elim, ?_, ?_, fun p => (hK p).elim, ?_, ?_⟩
  · rw [SimplicialComplex.faces_bot]; exact Set.finite_empty
  · intro s hs; rw [SimplicialComplex.faces_bot] at hs; exact (Set.notMem_empty _ hs).elim
  · intro s hs; rw [SimplicialComplex.faces_bot] at hs; exact absurd hs (Set.notMem_empty s)
  · refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨p, -⟩; exact (hK p).elim
    · rintro ⟨k, -⟩; exact Empty.elim k

/-- A piecewise smooth isotopy of `M`: a continuous map `Φ` from `[0, 1] × M` to `M` whose first
stage is the identity, whose stages are homeomorphisms which move nothing outside one compact set
`C`, and which is piecewise smooth in time and space together.  That is, a finite simplicial complex
triangulates a part of `[0, 1] × M` that contains `[0, 1] × C`, and both the triangulation and the
map `(t, x) ↦ (t, Φ (t, x))` on it are smooth and immersive on each closed simplex.

Smoothness is meant in charts of `M` and up to the boundary of `M`, so an isotopy may move points
near the boundary and on it.  Compact support is no condition in a compact manifold. -/
def IsPiecewiseSmoothIsotopy (Φ : C(I × M, M)) : Prop :=
  (∀ x, Φ (0, x) = x) ∧ (∀ t : I, ∃ e : M ≃ₜ M, ∀ x, e x = Φ (t, x)) ∧
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))) (ψ : K.space → ℝ × M),
      K.faces.Finite ∧ Function.Injective ψ ∧ (∀ p, (ψ p).1 ∈ Icc (0 : ℝ) 1) ∧
        K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod IM) ψ ∧
        K.IsPiecewiseSmoothImmersion (𝓘(ℝ, ℝ).prod IM)
          (fun p => ((ψ p).1, Φ (projIcc (0 : ℝ) 1 zero_le_one (ψ p).1, (ψ p).2))) ∧
        ∃ C : Set M, IsCompact C ∧ (∀ t : I, ∀ x ∉ C, Φ (t, x) = x) ∧
          ∀ t : I, ∀ x ∈ C, ((t : ℝ), x) ∈ range ψ

variable {IM} in
/-- Framed links carried to each other by a piecewise smooth isotopy are isotopic. -/
theorem FramedLink.isotopic_of_isPiecewiseSmoothIsotopy {Φ : C(I × M, M)}
    (hΦ : IsPiecewiseSmoothIsotopy IM Φ) {L L' : FramedLink M}
    (h : (fun x => Φ (1, x)) '' L.ribbon = L'.ribbon) : L.Isotopic L' := by
  obtain ⟨h0, hhom, -⟩ := hΦ
  have hc : Continuous fun x : M => Φ (1, x) :=
    Φ.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨fun x => Φ (1, x), hc⟩, Nonempty.intro
    (ContinuousMap.HomotopyWith.mk (ContinuousMap.Homotopy.mk Φ h0 fun _ => rfl) fun t => ?_), h⟩
  obtain ⟨e, he⟩ := hhom t
  exact ⟨e, funext he⟩

/-- Isotopy of piecewise smooth framed links: a finite chain of piecewise smooth isotopies, run
forwards or backwards, leads from the one to the other through piecewise smooth framed links.
Chains are needed because piecewise smooth maps need not compose to piecewise smooth maps. -/
def FramedLink.PiecewiseSmoothIsotopic :
    {L : FramedLink M // L.IsPiecewiseSmooth IM} → {L : FramedLink M // L.IsPiecewiseSmooth IM} →
      Prop :=
  Relation.EqvGen fun L L' => ∃ Φ : C(I × M, M), IsPiecewiseSmoothIsotopy IM Φ ∧
    (fun x => Φ (1, x)) '' L.1.ribbon = L'.1.ribbon

variable {IM} in
/-- Piecewise smooth framed links which are isotopic as such are isotopic framed links. -/
theorem FramedLink.quot_mk_eq_of_piecewiseSmoothIsotopic
    {L L' : {L : FramedLink M // L.IsPiecewiseSmooth IM}}
    (h : FramedLink.PiecewiseSmoothIsotopic IM L L') :
    (Quot.mk _ L.1 : FramedLinkClass M) = Quot.mk _ L'.1 := by
  induction h with
  | rel _ _ h =>
    obtain ⟨Φ, hΦ, hr⟩ := h
    exact Quot.sound (FramedLink.isotopic_of_isPiecewiseSmoothIsotopy hΦ hr)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (M) in
/-- The piecewise smooth framed links of `M` up to piecewise smooth isotopy. -/
abbrev PiecewiseSmoothFramedLinkClass : Type _ :=
  Quot (FramedLink.PiecewiseSmoothIsotopic (M := M) IM)

variable (M) in
/-- The isotopy class of a piecewise smooth framed link among all framed links. -/
def PiecewiseSmoothFramedLinkClass.toFramedLinkClass :
    PiecewiseSmoothFramedLinkClass IM M → FramedLinkClass M :=
  Quot.lift (fun L => Quot.mk _ L.1)
    fun _ _ h => FramedLink.quot_mk_eq_of_piecewiseSmoothIsotopic h

variable (M) in
/-- The value of `PiecewiseSmoothFramedLinkClass.toFramedLinkClass` at the class of a link. -/
theorem PiecewiseSmoothFramedLinkClass.toFramedLinkClass_mk
    (L : {L : FramedLink M // L.IsPiecewiseSmooth IM}) :
    PiecewiseSmoothFramedLinkClass.toFramedLinkClass IM M (Quot.mk _ L) = Quot.mk _ L.1 :=
  rfl

end PiecewiseSmoothLinks

namespace Kauffman

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H}
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation IM M)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The Kauffman relations between piecewise smooth framed links: those of `Kauffman.skeinRelations`
all of whose links are piecewise smooth. -/
def piecewiseSmoothSkeinRelations : Set (PiecewiseSmoothFramedLinkClass IM M →₀ ℤ[T;T⁻¹]) :=
  {x | ∃ β ∈ SkeinCube.orientedCharts o,
    ∃ Lc La Lb : {L : FramedLink M // L.IsPiecewiseSmooth IM},
    La.1.ribbon \ range β = Lc.1.ribbon \ range β ∧
    Lb.1.ribbon \ range β = Lc.1.ribbon \ range β ∧
    β ⁻¹' Lc.1.ribbon = crossingRibbon ∧
    β ⁻¹' La.1.ribbon = aSmoothingRibbon ∧
    β ⁻¹' Lb.1.ribbon = bSmoothingRibbon ∧
    IsFibredTriple β Lc.1 La.1 Lb.1 ∧
    x = .single (Quot.mk _ Lc) 1 - .single (Quot.mk _ La) (T 1) -
      .single (Quot.mk _ Lb) (T (-1))} ∪
  {x | ∃ β ∈ SkeinCube.orientedCharts o,
    ∃ Ld Lu : {L : FramedLink M // L.IsPiecewiseSmooth IM},
    Disjoint (range β) Ld.1.ribbon ∧
    Lu.1.ribbon = Ld.1.ribbon ∪ β '' unknotRibbon ∧
    x = .single (Quot.mk _ Lu) 1 + .single (Quot.mk _ Ld) (T 2 + T (-2))}

/-- The relations between piecewise smooth framed links hold between their classes as framed links.
-/
theorem mapDomain_mem_skeinRelations {x : PiecewiseSmoothFramedLinkClass IM M →₀ ℤ[T;T⁻¹]}
    (hx : x ∈ piecewiseSmoothSkeinRelations M o) :
    Finsupp.mapDomain (PiecewiseSmoothFramedLinkClass.toFramedLinkClass IM M) x ∈
      skeinRelations M o := by
  rcases hx with ⟨β, hβ, L, L₀, L₁, h₀, h₁, hc, ha, hb, hf, rfl⟩ | ⟨β, hβ, L, L', hd, hr, rfl⟩
  · refine Or.inl ⟨β, hβ, L.1, L₀.1, L₁.1, h₀, h₁, hc, ha, hb, hf, ?_⟩
    simp only [Finsupp.mapDomain_sub, Finsupp.mapDomain_single,
      PiecewiseSmoothFramedLinkClass.toFramedLinkClass_mk]
  · refine Or.inr ⟨β, hβ, L.1, L'.1, hd, hr, ?_⟩
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      PiecewiseSmoothFramedLinkClass.toFramedLinkClass_mk]

/-- The Kauffman bracket skein module of piecewise smooth framed links, over a ring `R` with a unit
`A`: linear combinations of their classes modulo `Kauffman.piecewiseSmoothSkeinRelations`. -/
abbrev piecewiseSmoothSkeinModule : Type _ :=
  (PiecewiseSmoothFramedLinkClass IM M →₀ R) ⧸ Submodule.span R
    (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
      piecewiseSmoothSkeinRelations M o)

/-- The class of a piecewise smooth framed link in `Kauffman.piecewiseSmoothSkeinModule`. -/
def piecewiseSmoothSkeinClass (L : {L : FramedLink M // L.IsPiecewiseSmooth IM}) :
    piecewiseSmoothSkeinModule M o R A :=
  Submodule.Quotient.mk <| Finsupp.single (Quot.mk _ L) 1

/-- The map on linear combinations of links respects the relations of both skein modules. -/
theorem span_piecewiseSmoothSkeinRelations_le :
    Submodule.span R (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
        piecewiseSmoothSkeinRelations M o) ≤
      (Submodule.span R (Finsupp.mapRange (eval₂ (Int.castRingHom R) A) (map_zero _) ''
        skeinRelations M o)).comap
        (Finsupp.lmapDomain R R (PiecewiseSmoothFramedLinkClass.toFramedLinkClass IM M)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.mem_comap.2 (Submodule.subset_span ⟨_, mapDomain_mem_skeinRelations M o hx, ?_⟩)
  exact (Finsupp.mapDomain_mapRange (PiecewiseSmoothFramedLinkClass.toFramedLinkClass IM M) x
    (eval₂ (Int.castRingHom R) A) (map_zero _) (map_add _)).symm

/-- The linear map from the skein module of piecewise smooth framed links to that of all framed
links which sends the class of a link to its class. -/
def piecewiseSmoothToSkeinModule :
    piecewiseSmoothSkeinModule M o R A →ₗ[R] skeinModule M o R A :=
  Submodule.mapQ _ _
    (Finsupp.lmapDomain R R (PiecewiseSmoothFramedLinkClass.toFramedLinkClass IM M))
    (span_piecewiseSmoothSkeinRelations_le M o R A)

end Kauffman
