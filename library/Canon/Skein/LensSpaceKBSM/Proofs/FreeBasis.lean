/-
The Kauffman bracket skein module of a lens space: proof.
-/
import Canon.Skein.LensSpaceKBSM.Statements
import Canon.Lemmas.Skein.LensSpace.Conclusion
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting

/-!
# The Kauffman bracket skein module of a lens space: proof

The lens space `L(p, q)` is the union of the solid tori `|w| ≤ |z|` and `|z| ≤ |w|`, glued along
a torus.  The complement of the two core circles is a thickened torus, and the complement of
either core is an open solid torus.

* Every framed link can be moved off the two cores; an isotopy between two links off the cores
  can be cut into isotopies each missing one core; skein triples and unions with a trivial knot
  can be moved off the cores.  So the skein module of the lens space is the skein algebra of the
  torus modulo the kernels of the two pushes into the solid tori.
* By the theorem of Frohman and Gelca on the solid torus each kernel is a one-sided ideal with
  two generators, and the quotient is their tensor product presentation of the skein module of
  the lens space.
* Over `ℤ[A, A⁻¹]` this module is free on the classes of `0, 1, …, ⌊p / 2⌋` parallel copies of
  the core: they span by the recursion of Frohman and Gelca, and they are separated by linear
  functionals given by pairings of the Laurent models of the two solid tori.
* The parallel copies of an arbitrary framing of the core differ from these by a triangular
  change of basis with units on the diagonal.
-/

open scoped Manifold ContDiff

-- The statement is elaborated where `ℂ` is a normed ring as a normed field; keep that path here.
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace Skein

/-- **The Kauffman bracket skein module of a lens space** (Hoste and Przytycki; Theorem 2.3(c)
of Przytycki's *Fundamentals of Kauffman bracket skein modules*, Theorem IX.6.4(c) of his
*Skein modules*): over `ℤ[A, A⁻¹]` the skein module of `L(p, q)` is free of rank `⌊p / 2⌋ + 1`,
with basis the classes of `0, 1, …, ⌊p / 2⌋` parallel copies of any framing of the core of either
solid torus of the standard Heegaard splitting of genus one.

Route: the sources state the theorem without proof and cite for it only the paper of Hoste and
Przytycki.  That paper divides the skein module of one solid torus, which is free on the powers of
its core (`Skein.solidTorusBasis`), by the slides over a 2-handle.  Departure: the second solid
torus takes the place of the handle, through the presentation of Frohman and Gelca.
The projection is turned into an orientation-preserving presentation on the sphere of `ℝ⁴`
(`Skein.Lens.exists_isCover_of_isLensSpaceProjection`), whose torus chart carries the thickened
torus onto the complement of the two cores and whose tube charts carry the open solid torus onto
the complement of one core each (`Skein.Lens.IsCover.range_torusChart`,
`Skein.Lens.IsCover.range_tubeChart`, `Skein.Lens.IsCover.torusChart_swap`).
Framed links are moved off the two cores, isotopies are cut into pieces missing one core, and
skein triples and unions with a trivial knot are moved off the cores
(`Skein.FramedLink.exists_isotopicB_map_val_compl_circles`,
`Skein.FramedLink.reflTransGen_of_isotopicB_map_val`,
`Skein.CoreComplement.exists_isSkeinTriple_opens_of_push`,
`Skein.CoreComplement.exists_isTrivialUnion_opens_of_push`); so the skein module of the
complement of the cores maps onto the skein module of the lens space, with kernel the sum of the
kernels of the maps to the complements of one core
(`Skein.SkeinModule.surjective_and_ker_map_val_compl_circles`, read in the charts by
`Skein.SkeinModule.surjective_and_ker_map_of_charts` and
`Skein.Lens.IsCover.surjective_and_ker_map_torusChart`).
The kernel of the push into a solid torus is the left ideal of Frohman and Gelca
(`Skein.Lens.map_shell_eq_zero_iff`), and the gluing map acts on the skein algebra of the torus
through the gluing matrix (`Skein.Lens.map_gluing_torusThreaded`); hence the skein module is the
tensor product of Frohman and Gelca (`Skein.ker_lensClass`,
`Skein.exists_lensSkein_linearEquiv_of_torus`, `Skein.Lens.exists_linearEquiv_lensSkein`).
Over `ℤ[A, A⁻¹]` that module is free on the classes `1 ⊗ αᵏ`, `0 ≤ k ≤ p / 2`: they span
(`Skein.lens_span_corePow`) and are linearly independent
(`Skein.linearIndependent_lens_corePow_of_isDomain`, `Skein.exists_basis_lens_corePow_laurent`),
which gives the basis of the images of the powers of the longitude
(`Skein.Lens.exists_basis_map_torusChart_pow`).
The class of `k` parallel copies of a framing of the core is a unit multiple of the `k`-th power
of the longitude plus a combination of lower powers
(`Skein.Lens.exists_mk_cable_eq_sum`), so these classes form a basis
(`Skein.Lens.IsCover.exists_basis_mk_cable_of_isFramingOf_coreA`,
`Skein.Lens.free_and_basis_of_isLensSpaceProjection`).
The second core is the first core of the projection with the coordinates exchanged
(`Manifold3.IsLensSpaceProjection.exists_comp_swap`); the splitting and the cores are
`Manifold3.IsLensSpaceProjection.isHeegaardSplitting` and
`Manifold3.IsLensSpaceProjection.isSolidTorusCore`. -/
theorem skeinModule_lensSpace_free_basis_proved
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M)
    (p : ℕ) (q : ℤ) (hp : 1 ≤ p) (hpq : IsCoprime (p : ℤ) q)
    (π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M)
    (hπ : Manifold3.IsLensSpaceProjection I p q π)
    (A : (LaurentPolynomial ℤ)ˣ) (hA : (A : LaurentPolynomial ℤ) = LaurentPolynomial.T 1) :
    Module.Free (LaurentPolynomial ℤ) (SkeinModule o (LaurentPolynomial ℤ) A) ∧
      Module.finrank (LaurentPolynomial ℤ) (SkeinModule o (LaurentPolynomial ℤ) A) = p / 2 + 1 ∧
      ∀ V₁ V₂ c₁ c₂ : Set M,
        V₁ = π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖} →
        V₂ = π '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} →
        c₁ = π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 1 = 0} →
        c₂ = π '' {x | (x : EuclideanSpace ℂ (Fin 2)) 0 = 0} →
        Manifold3.IsHeegaardSplitting 1 V₁ V₂ ∧ Manifold3.IsSolidTorusCore V₁ c₁ ∧
          Manifold3.IsSolidTorusCore V₂ c₂ ∧
          ∀ c : Set M, c = c₁ ∨ c = c₂ →
            (∃ (K : FramedLink I M) (L : Fin (p / 2 + 1) → FramedLink I M),
              K.IsFramingOf c ∧ ∀ k, (L k).IsCableOf (k : ℕ) K) ∧
            ∀ (K : FramedLink I M) (L : Fin (p / 2 + 1) → FramedLink I M),
              K.IsFramingOf c → (∀ k, (L k).IsCableOf (k : ℕ) K) →
              ∃ b : Module.Basis (Fin (p / 2 + 1)) (LaurentPolynomial ℤ)
                  (SkeinModule o (LaurentPolynomial ℤ) A),
                ∀ k, b k = SkeinModule.mk o (LaurentPolynomial ℤ) A (L k) := by
  have hp0 : 0 < p := hp
  -- the first core, and the second core as the first core of the exchanged projection
  obtain ⟨hfree, hrank, hex₁, hall₁⟩ :=
    Lens.free_and_basis_of_isLensSpaceProjection A o hp0 hπ hA
  obtain ⟨q', -, hπ', hV, -, hc⟩ := hπ.exists_comp_swap hpq
  obtain ⟨-, -, hex₂, hall₂⟩ := Lens.free_and_basis_of_isLensSpaceProjection A o hp0 hπ' hA
  rw [hc] at hex₂ hall₂
  refine ⟨hfree, hrank, ?_⟩
  rintro V₁ V₂ c₁ c₂ rfl rfl rfl rfl
  refine ⟨hπ.isHeegaardSplitting hp0, hπ.isSolidTorusCore hp0, ?_, ?_⟩
  · have h := hπ'.isSolidTorusCore hp0
    rwa [hV, hc] at h
  · rintro c (rfl | rfl)
    · exact ⟨hex₁, hall₁⟩
    · exact ⟨hex₂, hall₂⟩

end Skein
