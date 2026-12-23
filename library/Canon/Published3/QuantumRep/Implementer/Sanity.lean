/-
Tests for the automorphisms that implement a diffeomorphism.
-/
import Canon.Published3.QuantumRep.Implementer
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.Links3.QuantumRep.TwistAutomorphism
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Published2.SkeinAlgebraMap
import Canon.WRT.QuantumRepresentation

/-!
# Tests for `Published3.QuantumRep.Implements`

Links with the quantum representation, whose lifts are the implementers, and with the action of the
mapping class group on the skein algebra. Composites, scalar multiples and uniqueness. Example: the
Dehn twist on the state space of the torus at a primitive twelfth root of unity, with an explicit
implementer, which implements neither the identity nor the inverse twist.
-/

namespace Published3.QuantumRep

open scoped Manifold ContDiff
open Published2.SkeinAlgebra (mappingClassAction)
open Skein _root_.QuantumRep _root_.WRT _root_.WRT.HeegaardSplitting

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {A : ℂˣ}

/-- The condition without inverses: `T ∘ op(L) = op(f(L)) ∘ T`. -/
theorem implements_iff_comp (f : Surface.diffeoGroup oF (∅ : Set F))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :
    Implements s A f T ↔ ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
        T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
          skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
            T.toLinearMap :=
  forall₃_congr fun _ _ _ => conj_eq_iff T _ _

/-- **The quantum representation** is the one homomorphism to the projective automorphisms all of
whose values are classes of implementers. -/
theorem isQuantumRepresentation_iff {p : ℕ}
    (ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) :
    IsQuantumRepresentation s p A ρ ↔ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧
      ∀ ρ' : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
          Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        (∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
          QuotientGroup.mk T = ρ' (QuotientGroup.mk f) → Implements s A f T) ↔ ρ' = ρ := by
  simp only [implements_iff_comp]
  rfl

/-- The implementers of `f` conjugate the operator of every skein `x` to that of `f · x`, for the
action of the mapping class group on the skein algebra. -/
theorem implements_iff_mappingClassAction [T2Space F] (f : Surface.diffeoGroup oF (∅ : Set F))
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) :
    Implements s A f T ↔ ∀ x : SkeinAlgebra oF ℂ A, T.conj (skeinOperator s ℂ A x) =
      skeinOperator s ℂ A
        (mappingClassAction oF ℂ A (QuotientGroup.mk f) x) := by
  have hmk : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
        mappingClassAction oF ℂ A (QuotientGroup.mk f)
            (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
          SkeinModule.mk (thickenedOrientation oF) ℂ A L' := fun L L' h =>
    SkeinModule.map_prodMap_id_mk_of_coe_eq (Surface.contMDiff_of_mem_diffeoGroup f.2)
      (f : F ≃ₜ F).injective f.2.1.1.2.2 h
  obtain ⟨op, hop⟩ := s.exists_algHom_skeinOperator (R := ℂ) (A := A)
  refine ⟨fun h x => ?_, fun h L L' hL => (h _).trans (congrArg _ (hmk L L' hL))⟩
  let act : SkeinAlgebra oF ℂ A →ₗ[ℂ] SkeinAlgebra oF ℂ A :=
    (mappingClassAction oF ℂ A (QuotientGroup.mk f)).toLinearMap
  have e : T.conj.toLinearMap ∘ₗ op.toLinearMap = op.toLinearMap ∘ₗ act := by
    refine SkeinModule.hom_ext _ ℂ A fun L => ?_
    have hL := FramedLink.coe_map_prodMap_id (Surface.contMDiff_of_mem_diffeoGroup f.2)
      (f : F ≃ₜ F).injective f.2.1.1.2.2 L
    change T.conj (op _) = op (act _)
    rw [hop, hop]
    exact (h L _ hL).trans (congrArg _ (hmk L _ hL).symm)
  have e' := LinearMap.congr_fun e x
  change T.conj (op x) = op (act x) at e'
  rwa [hop, hop] at e'

/-- Isotopic diffeomorphisms have the same implementers. -/
theorem implements_iff_of_mk_eq [T2Space F] {f f' : Surface.diffeoGroup oF (∅ : Set F)}
    (h : (QuotientGroup.mk f : Surface.Mod oF (∅ : Set F)) = QuotientGroup.mk f')
    (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) : Implements s A f T ↔ Implements s A f' T := by
  rw [implements_iff_mappingClassAction, implements_iff_mappingClassAction, h]

/-- The identity implements the identity. -/
theorem implements_one : Implements s A (1 : Surface.diffeoGroup oF (∅ : Set F))
    (LinearEquiv.refl ℂ (BHMVSpace s ℂ A)) := fun L L' h => by
  have e : L' = L := SetLike.coe_injective (h.trans (Set.image_id' _))
  rw [e]
  rfl

/-- The composite of implementers implements the composite, in the same order. -/
theorem implements_mul [T2Space F] {f f' : Surface.diffeoGroup oF (∅ : Set F)}
    {T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} (h : Implements s A f T)
    (h' : Implements s A f' T') : Implements s A (f * f') (T * T') := by
  rw [implements_iff_mappingClassAction] at h h' ⊢
  intro x
  rw [QuotientGroup.mk_mul, map_mul]
  exact (congrArg T.conj (h' x)).trans (h _)

/-- The inverse of an implementer implements the inverse. -/
theorem implements_inv [T2Space F] {f : Surface.diffeoGroup oF (∅ : Set F)}
    {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} (h : Implements s A f T) :
    Implements s A f⁻¹ T⁻¹ := by
  rw [implements_iff_mappingClassAction] at h ⊢
  intro x
  have h1 := h (mappingClassAction oF ℂ A (QuotientGroup.mk f⁻¹) x)
  have h2 : mappingClassAction oF ℂ A (QuotientGroup.mk f)
      (mappingClassAction oF ℂ A (QuotientGroup.mk f⁻¹) x) = x := by
    rw [QuotientGroup.mk_inv, map_inv]
    exact AlgEquiv.apply_symm_apply _ _
  rw [h2] at h1
  rw [← h1]
  ext v
  change T.symm (T (skeinOperator s ℂ A _ (T.symm (T v)))) = _
  rw [T.symm_apply_apply, T.symm_apply_apply]

/-- The scalar multiples of an implementer are implementers. -/
theorem implements_smul {f : Surface.diffeoGroup oF (∅ : Set F)}
    {T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A} {c : ℂ} (hc : ∀ v, T' v = c • T v)
    (h : Implements s A f T) : Implements s A f T' := by
  rw [implements_iff_comp] at h ⊢
  intro L L' hL
  ext v
  have h1 := LinearMap.congr_fun (h L L' hL) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 ⊢
  rw [hc, hc, h1, map_smul]

/-- Where the operators of links span all endomorphisms, the implementers of a diffeomorphism are
the multiples of one of them. -/
theorem exists_eq_smul_of_implements
    (hspan : Submodule.span ℂ (Set.range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤) [T2Space F]
    {f : Surface.diffeoGroup oF (∅ : Set F)} {T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (h : Implements s A f T) (h' : Implements s A f T') : ∃ c : ℂ, ∀ v, T' v = c • T v := by
  refine LinearEquiv.conjAlgAut_eq_iff.1 (AlgEquiv.toLinearMap_injective
    (LinearMap.ext_on_range hspan fun L => ?_))
  have hL := FramedLink.coe_map_prodMap_id (Surface.contMDiff_of_mem_diffeoGroup f.2)
    (f : F ≃ₜ F).injective f.2.1.1.2.2 L
  exact (h' L _ hL).trans (h L _ hL).symm

end General

section Torus

/-- **The Dehn twist of the torus.** At a primitive twelfth root of unity the twist
`(z, w) ↦ (z w, w)` is implemented by `a + b c`, with `a = (1 - A³) / 2`, `b = -(1 + A³) / 2` and
`c` the operator of the curve of slope `(1, 0)`. This automorphism implements neither the inverse
twist nor the identity. -/
theorem exists_implements_twist (s : HeegaardSplitting Surface.torusOrientation 1) {A : ℂˣ}
    (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    ∃ T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A,
      T.toLinearMap = ((1 - (A : ℂ) ^ 3) / 2) • (1 : Module.End ℂ (BHMVSpace s ℂ A)) +
        (-(1 + (A : ℂ) ^ 3) / 2) • skeinOperator s ℂ A
          (puncturedAlgHom A (puncturedSlopeClass A 1 0)) ∧
      Implements s A (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix) T ∧
      ¬ Implements s A (Torus.slDiffeo Surface.torusOrientation Torus.twistMatrix)⁻¹ T ∧
      ¬ Implements s A 1 T := by
  obtain ⟨T, hT, h, L, hL⟩ := exists_twist_automorphism s hA
  have h1 : ¬ Implements s A 1 T := fun h1 => by
    have e := h1 L L (Set.image_id' _).symm
    rw [e, e] at hL
    exact hL rfl
  refine ⟨T, hT, h, fun h2 => ?_, h1⟩
  have h3 := implements_mul s h2 h
  rw [inv_mul_cancel] at h3
  exact hL (h3 L L (Set.image_id' _).symm)

end Torus

end Published3.QuantumRep
