import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Basic
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Quantum representations of diffeomorphic surfaces

An orientation preserving diffeomorphism of surfaces carries null skeins to null skeins, so
induces an isomorphism of the operator algebras, and conjugation by it carries the image of one
quantum representation onto that of the other. So finiteness of the image depends on the
diffeomorphism type alone, for a closed connected surface on the genus alone.

## Main results

* `Canon.QuantumRep.finite_range_quantumRepresentation_iff`: the transport;
* `Canon.QuantumRep.infinite_range_quantumRepresentation_of_standardSurface`: reduction to the
  standard surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [T2Space F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  [Fact (Module.finrank ℝ E = 2)] [Fact (Module.finrank ℝ E' = 2)]
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'}
  (R : Type*) [CommRing R] (A : Rˣ)

/-- An orientation preserving embedding carries null skeins to null skeins. -/
lemma nullSkeinIdeal_le_comap_map {f : F → F'} (hf : ContMDiff I J ∞ f)
    (hi : Function.Injective f) (ho : IsOrientationPreserving o o' f) :
    nullSkeinIdeal o R A ≤ (nullSkeinIdeal o' R A).comap (SkeinAlgebra.inducedMap R A hf hi ho) :=
  fun x hx => (mem_nullSkeinIdeal o' R A).2 fun G genera c hc e he hei heo => by
    rw [← SkeinAlgebra.map_map he hei heo hf hi ho x]
    exact (mem_nullSkeinIdeal o R A).1 hx G genera c hc _ _ _ _

variable (e : F ≃ₘ⟮I, J⟯ F') (he : IsOrientationPreserving o o' e)

/-- The map of operator algebras of an orientation preserving embedding. -/
def operatorMap {f : F → F'} (hf : ContMDiff I J ∞ f) (hi : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) : OperatorAlgebra o R A →ₐ[R] OperatorAlgebra o' R A :=
  Ideal.quotientMapₐ _ _ (nullSkeinIdeal_le_comap_map R A hf hi ho)

/-- An orientation preserving diffeomorphism identifies the operator algebras. -/
def operatorEquiv : OperatorAlgebra o R A ≃ₐ[R] OperatorAlgebra o' R A :=
  AlgEquiv.ofAlgHom (operatorMap R A e.contMDiff e.injective he)
    (operatorMap R A e.symm.contMDiff e.symm.injective
      (he.of_inverse e.contMDiff e.symm.contMDiff e.apply_symm_apply))
    (Ideal.Quotient.algHom_ext R (AlgHom.ext fun y => congrArg (Ideal.Quotient.mk _)
      (SkeinAlgebra.map_map_of_leftInverse R A e.symm.contMDiff e.symm.injective
        (he.of_inverse e.contMDiff e.symm.contMDiff e.apply_symm_apply)
        e.contMDiff e.injective he e.apply_symm_apply y)))
    (Ideal.Quotient.algHom_ext R (AlgHom.ext fun x => congrArg (Ideal.Quotient.mk _)
      (SkeinAlgebra.map_map_of_leftInverse R A e.contMDiff e.injective he
        e.symm.contMDiff e.symm.injective
        (he.of_inverse e.contMDiff e.symm.contMDiff e.apply_symm_apply) e.symm_apply_apply x)))

include he in
/-- Each operator automorphism of a mapping class of `F` is, through the isomorphism, that of its
conjugate. -/
theorem exists_quantumRepresentation_conj (φ : MappingClassGroup o (∅ : Set F)) :
    ∃ ψ : MappingClassGroup o' (∅ : Set F'), ∀ x,
      quantumRepresentation o' R A ψ (operatorEquiv R A e he x) =
        operatorEquiv R A e he (quantumRepresentation o R A φ x) := by
  obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective o (∅ : Set F) φ
  have hs := he.of_inverse e.contMDiff e.symm.contMDiff e.apply_symm_apply
  have hf : ContMDiff J J ∞ (e ∘ (f : F ≃ₜ F) ∘ e.symm) :=
    e.contMDiff.comp (f.2.1.1.comp e.symm.contMDiff)
  have ho : IsOrientationPreserving o' o' (e ∘ (f : F ≃ₜ F) ∘ e.symm) :=
    he.comp (f.2.2.1.comp hs (f.2.1.1.mdifferentiable (by simp))
      (e.symm.mdifferentiable (by simp))) (e.mdifferentiable (by simp))
      ((f.2.1.1.comp e.symm.contMDiff).mdifferentiable (by simp))
  let k : markedDiffeomorphismGroup o' (∅ : Set F') :=
    ⟨(e.symm.toHomeomorph.trans (f : F ≃ₜ F)).trans e.toHomeomorph,
      ⟨hf, e.contMDiff.comp (f.2.1.2.comp e.symm.contMDiff)⟩, ho, Set.image_empty _⟩
  refine ⟨MappingClassGroup.mk o' _ k, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  show quantumRepresentation o' R A _
    (Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap R A e.contMDiff e.injective he x)) = _
  rw [quantumRepresentation_mk_apply, quantumRepresentation_mk_apply]
  refine congrArg (Ideal.Quotient.mk _) ?_
  refine (SkeinAlgebra.map_map _ _ _ e.contMDiff e.injective he x).symm.trans (Eq.trans ?_
    (SkeinAlgebra.map_map e.contMDiff e.injective he f.2.1.1 (f : F ≃ₜ F).injective f.2.2.1 x))
  congr 2
  funext p
  exact congrArg (fun q => e ((f : F ≃ₜ F) q)) (e.symm_apply_apply p)

include e he in
/-- A finite image of the quantum representation passes to diffeomorphic surfaces. -/
theorem finite_range_quantumRepresentation_of_diffeomorph
    (h : (range (quantumRepresentation o' R A)).Finite) :
    (range (quantumRepresentation o R A)).Finite := by
  set Φ := operatorEquiv R A e he
  refine Finite.of_finite_image (f := fun a => (Φ.symm.trans a).trans Φ) (h.subset ?_)
    fun a _ b _ hab => AlgEquiv.ext fun x => ?_
  · rintro _ ⟨_, ⟨φ, rfl⟩, rfl⟩
    obtain ⟨ψ, hψ⟩ := exists_quantumRepresentation_conj R A e he φ
    exact ⟨ψ, AlgEquiv.ext fun y => by
      have := hψ (Φ.symm y)
      rwa [AlgEquiv.apply_symm_apply] at this⟩
  · have := DFunLike.congr_fun hab (Φ x)
    simpa using this

include e he in
/-- Finiteness of the image of the quantum representation is invariant under orientation
preserving diffeomorphisms. -/
theorem finite_range_quantumRepresentation_iff :
    (range (quantumRepresentation o R A)).Finite ↔ (range (quantumRepresentation o' R A)).Finite :=
  ⟨finite_range_quantumRepresentation_of_diffeomorph R A e.symm
      (he.of_inverse e.contMDiff e.symm.contMDiff e.apply_symm_apply),
    finite_range_quantumRepresentation_of_diffeomorph R A e he⟩

omit [Fact (Module.finrank ℝ E' = 2)] in
/-- A closed surface of genus `g` is the standard surface of genus `g`, with its orientation. -/
theorem exists_diffeomorph_standardSurface_of_isSurfaceOfType {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {g : ℕ} (hM : IsSurfaceOfType g 0 M) :
    ∃ e : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ HandlebodyProfile.Surface g,
      IsOrientationPreserving o (StandardCollar.orientation g) e := by
  have := hM.compactSpace
  obtain ⟨n, i, -, hi, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := M)
  let Θ : M ≃ₜ range i := hi.isEmbedding.toHomeomorph
  obtain ⟨e, hl, hb, ho⟩ := exists_bijective_standardSurface o (hM.of_homeomorph Θ) Θ
  exact ⟨hl.diffeomorphOfBijective hb, ho⟩

/-- It is enough to prove that the image is infinite on the standard surface. -/
theorem infinite_range_quantumRepresentation_of_standardSurface {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (o : ManifoldOrientation (𝓡 2) M) {g : ℕ} (hM : IsSurfaceOfType g 0 M)
    (h : (range (quantumRepresentation (StandardCollar.orientation g) R A)).Infinite) :
    (range (quantumRepresentation o R A)).Infinite := by
  obtain ⟨e, he⟩ := exists_diffeomorph_standardSurface_of_isSurfaceOfType o hM
  exact fun hf => h ((finite_range_quantumRepresentation_iff R A e he).1 hf)

end Canon.QuantumRep

end
