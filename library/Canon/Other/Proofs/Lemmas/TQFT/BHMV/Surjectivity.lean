import Canon.Other.Proofs.Lemmas.Algebra.CyclicRankOne
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Cyclic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudePairing

/-!
# Surjectivity from a projection to the vacuum line

If the product of a polynomial in the meridians of all holes carries a finite-dimensional state
space into the line of the vector of the empty link, and the polynomial threaded along the core and
a meridian of the solid torus is a nonzero multiple of the empty link, the skein algebra of the
surface acts onto all endomorphisms of the state space.

## Main results

* `Canon.BHMVPlanar.surjective_of_meridians_vacuum`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- An algebra map carries a product of values of a polynomial to the product of its values at
the images. -/
lemma map_prod_map_aeval {R A B ι : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (y : ι → A) (P : Polynomial R) (m : List ι) :
    f (m.map fun i => Polynomial.aeval (y i) P).prod =
      (m.map fun i => Polynomial.aeval (f (y i)) P).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod
    (List.map_congr_left fun i _ => (Polynomial.aeval_algHom_apply f (y i) P).symm)

variable {genera : List ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [CompactSpace F] {o : ManifoldOrientation I F} {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] {A : 𝕜ˣ}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}

omit [IsAlgClosed 𝕜] [CompactSpace F] in
/-- Skeins of a collar act as the meridians and the longitudes of all holes. -/
lemma exists_adds_meridians_longitudes
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : SkeinAlgebra o 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o 𝕜 A L))) :
    ∃ x z : ((k : Fin genera.length) × Fin genera[k]) → SkeinAlgebra o 𝕜 A,
      (∀ q, (meridianKind q.1 q.2).Adds (Φ (x q))) ∧
        ∀ q, (longitudeKind q.1 q.2).Adds (Φ (z q)) :=
  ⟨fun q => ((meridianKind q.1 q.2).exists_apply_vector hΦ).choose,
    fun q => ((longitudeKind q.1 q.2).exists_apply_vector hΦ).choose,
    fun q => ((meridianKind q.1 q.2).exists_apply_vector hΦ).choose_spec,
    fun q => ((longitudeKind q.1 q.2).exists_apply_vector hΦ).choose_spec⟩

/-- If a polynomial in the meridians projects onto the vacuum line and has a nonzero value on the
core and a meridian, the operators of skeins of a collar are all endomorphisms. -/
theorem surjective_of_meridians_vacuum [Module.Finite 𝕜 (bhmvStateSpace 𝕜 A genera)]
    (hspan : SpanSpace 𝕜 A)
    {hc : IsBoundaryCollar (Skein.thickeningOrientation o)
      (standardHandlebodyOrientation genera) c}
    {Φ : SkeinAlgebra o 𝕜 A →ₐ[𝕜] Module.End 𝕜 (bhmvStateSpace 𝕜 A genera)}
    (hΦ : ∀ L, IsTQFTOperator hc L (Φ (SkeinAlgebra.mk o 𝕜 A L))) {P : Polynomial 𝕜} {t : 𝕜}
    (ht : t ≠ 0) (hP : SkeinModule.threadEach SolidTorus.orientation A
      (SolidTorus.coreMeridian 1 one_pos) (fun _ => P) =
        t • SkeinModule.mk _ 𝕜 A (FramedLink.emptyLink _ _))
    {l : List ((k : Fin genera.length) × Fin genera[k])} (hl : l.Nodup)
    (hvac : ∀ T : (q : (k : Fin genera.length) × Fin genera[k]) →
        Module.End 𝕜 (bhmvStateSpace 𝕜 A genera),
      (∀ q, (meridianKind q.1 q.2).Adds (T q)) → ∀ v,
        (l.map fun q => Polynomial.aeval (T q) P).prod v ∈
          𝕜 ∙ bhmvStateSpace.vector 𝕜 A (FramedLink.emptyLink (𝓡 3) _)) :
    Function.Surjective Φ := by
  obtain ⟨x, z, hx, hz⟩ := exists_adds_meridians_longitudes hΦ
  refine surjective_of_cyclic_rankOne
    (v₀ := bhmvStateSpace.vector 𝕜 A (FramedLink.emptyLink (𝓡 3) _))
    (π := (l.map fun q => Polynomial.aeval (x q) P).prod) (exists_apply_vector_empty_eq hΦ)
    (fun v => by rw [map_prod_map_aeval]; exact hvac _ hx v) fun v hv => ?_
  by_contra! h
  refine hv (eq_zero_of_forall_emptyPairing_eq_zero hspan hΦ fun b => ?_)
  have h' := h ((l.reverse.map fun q => Polynomial.aeval (z q) P).prod * b)
  rw [map_mul, map_prod_map_aeval, map_prod_map_aeval, Module.End.mul_apply] at h'
  have e := emptyPairing_prod_meridians_longitudes hx hz hP hl (Φ b v)
  rw [h', map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ ht)

end Canon.BHMVPlanar
