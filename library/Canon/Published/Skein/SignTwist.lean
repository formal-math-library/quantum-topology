import Canon.Lemmas.Skein.AlgebraHomOfLinear
import Canon.Lemmas.Skein.LinkingSign.Class

/-!
# The sign twists of a skein algebra

The first cohomology group modulo two of a surface acts on its Kauffman bracket skein algebra: a
class `ε` multiplies a framed link by `-1` for every component on which `ε` is not trivial.

## Main definitions

* `Published.Skein.linkSign x ε L`: the sign of a framed link of the thickened surface.
* `Published.Skein.signTwist x ε o R A`: the automorphism of the skein algebra given by `ε`.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  [ConnectedSpace F] (x : F) (ε : FundamentalGroup F x →* ℤˣ)

/-- The sign `(-1) ^ ε(L)` of a framed link `L` of the thickened surface `F × ℝ` for a class `ε` in
the first cohomology group of `F` modulo two: the product of the values of `ε` on the components of
`L`. -/
def linkSign (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : ℤˣ :=
  L.characterValue (x, 0) (ε.comp (FundamentalGroup.map ContinuousMap.fst (x, 0)))

/-- The sign of a stack of framed links is the product of their signs. -/
theorem linkSign_stack [FiniteDimensional ℝ E] [IsManifold I ∞ F]
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    linkSign x ε (L₁.stack L₂) = linkSign x ε L₁ * linkSign x ε L₂ := by
  have hd : Disjoint ((L₁.stack ∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ))
      ((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack L₂) := by
    rw [Set.disjoint_left]
    rintro _ hp hq
    simp only [FramedLink.coe_stack, FramedLink.coe_empty, Set.image_empty, Set.union_empty,
      Set.empty_union] at hp hq
    obtain ⟨p, -, rfl⟩ := hp
    obtain ⟨q, -, hq⟩ := hq
    exact ((Height.down_neg q.2).trans (Height.up_pos p.2)).ne (congrArg Prod.snd hq)
  have hu : (L₁.stack L₂ : Set (F × ℝ)) =
      ((L₁.stack ∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) ∪
        ((∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)).stack L₂ : Set (F × ℝ)) := by
    simp [FramedLink.coe_stack]
  rw [linkSign, FramedLink.characterValue_union hd hu,
    FramedLink.characterValue_eq_of_isotopic (FramedLink.stack_empty_isotopic L₁),
    FramedLink.characterValue_eq_of_isotopic (FramedLink.empty_stack_isotopic L₂)]
  rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] (o : Manifold.Orientation I F) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- The linear map of the skein algebra that multiplies the class of a framed link by its sign. -/
def signTwistLinear : SkeinAlgebra o R A →ₗ[R] SkeinAlgebra o R A :=
  SkeinModule.lift (thickenedOrientation o) R A
    (fun L => linkSign x ε L • SkeinModule.mk (thickenedOrientation o) R A L)
    (fun L L' h => by
      rw [SkeinModule.mk_eq_of_isotopic _ R A h, linkSign, linkSign,
        FramedLink.characterValue_eq_of_isotopic h])
    (fun Lp L0 Li h => by
      rw [SkeinModule.mk_skeinTriple _ R A h, linkSign, linkSign, linkSign,
        (FramedLink.characterValue_skeinTriple h _ _).1,
        (FramedLink.characterValue_skeinTriple h _ _).2, smul_add, smul_comm _ (A : R),
        smul_comm _ ((A⁻¹ : Rˣ) : R)])
    (fun L L' h => by
      rw [SkeinModule.mk_trivialUnion _ R A h, linkSign, linkSign,
        FramedLink.characterValue_trivialUnion h, smul_neg, smul_comm])

/-- The value of the linear map on the class of a framed link. -/
theorem signTwistLinear_mk (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    signTwistLinear x ε o R A (SkeinModule.mk (thickenedOrientation o) R A L) =
      linkSign x ε L • SkeinModule.mk (thickenedOrientation o) R A L := by
  rw [signTwistLinear, SkeinModule.lift_mk]

/-- The linear map is its own inverse. -/
theorem signTwistLinear_involutive : Function.Involutive (signTwistLinear x ε o R A) := by
  refine LinearMap.congr_fun (f := signTwistLinear x ε o R A ∘ₗ signTwistLinear x ε o R A)
    (g := LinearMap.id) (SkeinModule.hom_ext _ R A fun L => ?_)
  rw [LinearMap.comp_apply, signTwistLinear_mk, Units.smul_def, map_zsmul, signTwistLinear_mk,
    ← Units.smul_def, smul_smul, Int.units_mul_self, one_smul, LinearMap.id_apply]

/-- The *sign twist* of the Kauffman bracket skein algebra of the connected oriented surface `F` by
a class `ε` in the first cohomology group of `F` modulo two: the automorphism of algebras that sends
the class of a framed link `L` to `(-1) ^ ε(L)` times the class of `L`, where `ε(L)` is the number
of components of `L` on which `ε` is not trivial.

See more: bonahon-wong-representations-III p.6
See more: standard textbooks
Convention: a class in the first cohomology group modulo two is given as a homomorphism from the fundamental group at a base point to `{1, -1}`. -/
def signTwist : SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R A :=
  AlgEquiv.ofLinearEquiv
    (LinearEquiv.ofInvolutive (signTwistLinear x ε o R A) (signTwistLinear_involutive x ε o R A))
    (by
      rw [LinearEquiv.coe_ofInvolutive, SkeinAlgebra.one_def, signTwistLinear_mk, linkSign,
        FramedLink.characterValue_empty, one_smul])
    (SkeinAlgebra.map_mul_of_forall_mk_mul (signTwistLinear x ε o R A) fun L₁ L₂ => by
      rw [SkeinAlgebra.mk_mul_mk, signTwistLinear_mk, signTwistLinear_mk, signTwistLinear_mk,
        linkSign_stack, smul_mul_smul_comm, SkeinAlgebra.mk_mul_mk])

end Published.Skein
