/-
The integral homology of a union of structures determines the homology modulo two.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.Sutured.Decomposition.Outer.OuterSummands
import Canon.Sutured.Floer.Proofs.DetectionModTwo

/-!
# Unions of structures modulo two

The generators whose `Spin^c` structure has a given property span a summand of the complex.  Where
the signed counts reduce to the counts modulo two and the differential squares to zero, the
integral homology of this summand determines the one modulo two.

## Main results

* `FarFloer.Sutured.nonempty_homologyModTwo_equiv_directSum`: a diagram whose integral homology is
  the sum of some summands of another diagram has the sum of the same summands modulo two.
-/

open scoped Manifold ContDiff DirectSum
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

/-- An integral matrix reduces to that modulo two. -/
private theorem mapRange_linearCombination {ι : Type*} [Finite ι] (n : ι → ι → ℤ)
    (m : ι → ι → ZMod 2) (h : ∀ x y, (n x y : ZMod 2) = m x y) (v : ι →₀ ℤ) :
    Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))
        (Finsupp.linearCombination ℤ (fun x => ∑ᶠ y, Finsupp.single y (n x y)) v) =
      Finsupp.linearCombination (ZMod 2) (fun x => ∑ᶠ y, Finsupp.single y (m x y))
        (Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2)) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x a =>
    have := Fintype.ofFinite ι
    ext z
    simp [Finsupp.linearCombination_single, finsum_single_apply, ← h]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The signed differential of a union of structures squares to zero when that of all generators
does. -/
theorem signedDifferential_signedDifferential_of_union (J : T.Path) (or : T.Orientations)
    (hd : ∀ v, or.signedDifferential J.1 D.IsCounted univ
      (or.signedDifferential J.1 D.IsCounted univ v) = 0)
    {G : Set D.Generator} {P : γ.Spinc → Prop}
    (hG : ∀ x s, D.IsGeneratorSpinc x s → (x ∈ G ↔ P s)) (v : ↥G →₀ ℤ) :
    or.signedDifferential J.1 D.IsCounted G (or.signedDifferential J.1 D.IsCounted G v) = 0 := by
  have := finite_generator (D := D)
  have : Fintype D.Generator := Fintype.ofFinite _
  have : Fintype ↥G := Fintype.ofFinite _
  obtain ⟨-, hδ⟩ := nonempty_homology_univ_equiv_counts J or hd
  set δ := Finsupp.linearCombination ℤ fun x : D.Generator =>
    ∑ᶠ y, Finsupp.single y (or.signedCount J.1 x y (D.IsCounted x y))
  let i := Finsupp.lmapDomain ℤ ℤ ((↑) : ↥G → D.Generator)
  have hi : Function.Injective i := Finsupp.mapDomain_injective Subtype.val_injective
  have h : ∀ v : ↥G →₀ ℤ, i (or.signedDifferential J.1 D.IsCounted G v) = δ (i v) := by
    refine LinearMap.congr_fun (f := i ∘ₗ or.signedDifferential J.1 D.IsCounted G) (g := δ ∘ₗ i) <|
      Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [LinearMap.comp_apply, δ, i, CoherentOrientation.signedDifferential,
      Finsupp.linearCombination_single, map_smul, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, Finsupp.smul_apply, finsum_single_apply]
    by_cases hz : z ∈ G
    · rw [show z = ((⟨z, hz⟩ : ↥G) : D.Generator) from rfl,
        Finsupp.mapDomain_apply Subtype.val_injective, finsum_single_apply]
    · obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc (x : D.Generator)
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simpa using hz),
        signedCount_eq_zero_of_not_isGeneratorSpinc J or hs fun h =>
          hz ((hG _ _ h).2 ((hG _ _ hs).1 x.2))]
  exact hi (by rw [h, h, hδ, map_zero])

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'} {D' : BalancedDiagram γ'} [Nonempty D'.Surface]
  {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}

/-- **Summands modulo two from integral ones.**  If the integral homology of `D'` is the sum of the
summands of `D` for the structures with the property `P`, then so is the homology modulo two. -/
theorem nonempty_homologyModTwo_equiv_directSum {J : T.Path} {or : T.Orientations}
    {J' : T'.Path} {or' : T'.Orientations}
    (h : (∀ x y : D.Generator, (or.signedCount J.1 x y (D.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
          (x : D.SymProduct) (y : D.SymProduct) (D.IsCounted x y)) ∧
      ∀ v, or.signedDifferential J.1 D.IsCounted univ
        (or.signedDifferential J.1 D.IsCounted univ v) = 0)
    (h' : (∀ x y : D'.Generator, (or'.signedCount J'.1 x y (D'.IsCounted x y) : ZMod 2) =
        diskCount SymmetricProductSpace.mk (range ∘ D'.lower) (range ∘ D'.upper) J'.1
          (x : D'.SymProduct) (y : D'.SymProduct) (D'.IsCounted x y)) ∧
      ∀ v, or'.signedDifferential J'.1 D'.IsCounted univ
        (or'.signedDifferential J'.1 D'.IsCounted univ v) = 0)
    (P : γ.Spinc → Prop)
    (e : T'.homology J' or' univ ≃+ ⨁ s : {s : γ.Spinc // P s}, T.spincHomology J or s.1) :
    Nonempty (D'.homologyModTwo T' J' ≃ₗ[ZMod 2]
      ⨁ s : {s : γ.Spinc // P s}, D.spincHomologyModTwo T J s.1) := by
  have := finite_generator (D := D)
  have := finite_generator (D := D')
  let G : Set D.Generator := {x | ∃ s, D.IsGeneratorSpinc x s ∧ P s}
  have hG : ∀ x s, D.IsGeneratorSpinc x s → (x ∈ G ↔ P s) := fun x s hs =>
    ⟨fun ⟨_, ht, hP⟩ => (D.existsUnique_isGeneratorSpinc x).unique ht hs ▸ hP, fun hP => ⟨s, hs, hP⟩⟩
  obtain ⟨f⟩ := nonempty_homology_equiv_directSum_spincHomology J or G P hG
  obtain ⟨g⟩ := BalancedDiagram.nonempty_homologyModTwoOn_equiv_directSum T J
    (fun _ _ _ s hφ => hφ.isGeneratorSpinc_iff s) G P hG
  obtain ⟨⟨f'⟩, hd'⟩ := nonempty_homology_univ_equiv_counts J' or' h'.2
  obtain ⟨k⟩ := nonempty_equiv_cyclesModBoundaries_modTwo hd'
    (mapRange_linearCombination _ _ h'.1)
    (signedDifferential_signedDifferential_of_union J or h.2 hG)
    (mapRange_linearCombination _ (fun x y : ↥G =>
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        ((x : D.Generator) : D.SymProduct) ((y : D.Generator) : D.SymProduct) (D.IsCounted x y))
      fun x y => h.1 x y) (f'.symm.trans (e.trans f.symm))
  exact ⟨k.trans g⟩

end FarFloer.Sutured

end
