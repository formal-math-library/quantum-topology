/-
Barrett's isomorphism between the Kauffman bracket skein modules with parameters `A` and `-A`.
-/
import Canon.Lemmas.Links2.SkeinSign.Barrett
import Canon.Lemmas.Skein.SignHom

/-!
# Barrett's isomorphism

A spin structure of an oriented 3-manifold gives a sign `s(L)` for each framed link `L`, and an
isomorphism from the Kauffman bracket skein module with parameter `A` to the one with parameter
`-A`: the class of `L` goes to `s(L)` times the class of `L`. For a thickened surface it is an
isomorphism of skein algebras.

## Main definitions

* `Published2.SkeinSign.moduleEquiv`: the isomorphism of skein modules.
* `Published2.SkeinSign.algebraEquiv`: the isomorphism of skein algebras.
-/

open scoped Manifold ContDiff
open Skein

noncomputable section

namespace Published2.SkeinSign

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}

/-- **Barrett's isomorphism** `φ` from the Kauffman bracket skein module of the oriented 3-manifold
`M` with parameter `A` to the one with parameter `-A`, over any commutative ring, for a spin
structure `σ` of `M`: the linear map that sends the class of a framed link `L` to `(-1) ^ ∑ Spin(K)`
times the class of `L`, with the sum over the components `K` of `L`.

The factor is the sign of `L` for `σ` (`Manifold.RigidSpinStructure.sign`), the product of the signs
`(-1) ^ Spin(K)` of its components. The sign of a framed knot is `-1` if the closed curve of frames
given by its velocity and its framing lifts to a closed curve in the double covering of the frame
bundle that `σ` is, and `1` otherwise.

See more: przytycki-sikora p.5 -/
def moduleEquiv (hE : Module.finrank ℝ E = 3) (σ : Manifold.RigidSpinStructure o) (R : Type*)
    [CommRing R] (A : Rˣ) : SkeinModule o R A ≃ₗ[R] SkeinModule o R (-A) :=
  have h := σ.isSignFunction_sign hE.symm
  have hneg : A = - -A := (neg_neg A).symm
  let φ := SkeinModule.signMap o R A σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing
    h.eq_of_trivialUnion (-A) rfl
  let ψ := SkeinModule.signMap o R (-A) σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing
    h.eq_of_trivialUnion A hneg
  LinearEquiv.ofLinearMap φ ψ
    (LinearMap.ext (SkeinModule.signMap_signMap o R (-A) σ.sign _ _ _ A hneg rfl))
    (LinearMap.ext (SkeinModule.signMap_signMap o R A σ.sign _ _ _ (-A) rfl hneg))

private theorem moduleEquiv_mk (hE : Module.finrank ℝ E = 3) (σ : Manifold.RigidSpinStructure o)
    (R : Type*) [CommRing R] (A : Rˣ) (L : FramedLink I M) :
    moduleEquiv hE σ R A (SkeinModule.mk o R A L) =
      ((σ.sign L : ℤ) : R) • SkeinModule.mk o R (-A) L :=
  have h := σ.isSignFunction_sign hE.symm
  SkeinModule.signMap_mk o R A σ.sign h.eq_of_isotopic h.eq_neg_of_smoothing h.eq_of_trivialUnion
    (-A) rfl L

end Module

section Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F}

private theorem finrank_prod (hE : Module.finrank ℝ E = 2) : Module.finrank ℝ (E × ℝ) = 3 := by
  rw [Module.finrank_prod, hE, Module.finrank_self]

/-- The sign of a stack is the product of the signs of its two links. -/
private theorem sign_stack {s : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → ℤˣ}
    (h : IsSignFunction (thickenedOrientation o) s)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : s (L₁.stack L₂) = s L₁ * s L₂ := by
  rw [← h.eq_of_isotopic _ _ (FramedLink.stack_empty_isotopic L₁),
    ← h.eq_of_isotopic _ _ (FramedLink.empty_stack_isotopic L₂)]
  refine h.eq_mul_of_union _ _ _ (Set.disjoint_left.2 ?_) (by simp [FramedLink.coe_stack])
  rintro _ (⟨p, -, rfl⟩ | ⟨p, hp, -⟩) (⟨q, hq, -⟩ | ⟨q, -, h⟩)
  exacts [hq, ((Height.down_neg q.2).trans (Height.up_pos p.2)).ne (congrArg Prod.snd h), hp, hp]

/-- **Barrett's isomorphism of skein algebras** from the Kauffman bracket skein algebra of the
oriented surface `F` with parameter `A` to the one with parameter `-A`, for a spin structure `σ` of
the thickened surface: the isomorphism of algebras that sends the class of a framed link `L` to
`(-1) ^ (k + σ(L))` times the class of `L`, where `k` is the number of components of `L`.

Here `σ(L)` is the monodromy of the framing of `L` with respect to `σ`, the number modulo `2` of the
components for which the closed curve of frames given by the velocity and the framing does not lift
to a closed curve in the double covering of the frame bundle that `σ` is. The factor is the sign of
`L` for `σ` (`Manifold.RigidSpinStructure.sign`).

See more: bonahon-wong-representations-II p.17
Convention: the spin structure is one of the thickened surface. -/
def algebraEquiv (hE : Module.finrank ℝ E = 2)
    (σ : Manifold.RigidSpinStructure (thickenedOrientation o)) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R (-A) :=
  have h := σ.isSignFunction_sign (finrank_prod hE).symm
  AlgEquiv.ofLinearEquiv (moduleEquiv (finrank_prod hE) σ R A)
    (by
      rw [SkeinAlgebra.one_def, moduleEquiv_mk,
        left_eq_mul.1 (h.eq_mul_of_union ∅ ∅ ∅ (by simp) (by simp)), Units.val_one, Int.cast_one,
        one_smul]
      rfl)
    (SkeinAlgebra.map_mul_of_forall_mk_mul _ fun L₁ L₂ => by
      rw [SkeinAlgebra.mk_mul_mk, LinearEquiv.coe_coe, moduleEquiv_mk, moduleEquiv_mk,
        moduleEquiv_mk, sign_stack h, smul_mul_smul_comm, SkeinAlgebra.mk_mul_mk, Units.val_mul,
        Int.cast_mul])

end Algebra

end Published2.SkeinSign
