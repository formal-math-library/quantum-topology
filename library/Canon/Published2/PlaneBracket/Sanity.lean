/-
Tests of the Kauffman bracket on the skein algebra of a planar surface.
-/
import Canon.Lemmas.Links2.PlaneBracket.Multiplicative
import Canon.Published2.PlaneBracket

/-!
# Tests of the Kauffman bracket on the skein algebra of a planar surface

* The value on a framed link is the Kauffman bracket of its image in `ℝ³`; the empty link has the
  value `1`, and a trivial component gives the factor `-A ^ 2 - A⁻¹ ^ 2`.
* It is a homomorphism of algebras, and the skein algebra acts on the ring of coefficients, a framed
  link by multiplication with its bracket.
* For the plane itself it is bijective, and the only homomorphism of algebras to the ring of
  coefficients.
* For a map that is not injective it is zero.
-/

namespace Published2.PlaneBracketSanity

open scoped Manifold ContDiff
open Function Skein PlaneBracket

variable {R : Type*} [CommRing R] (A : Rˣ)

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F} {f : F → EuclideanSpace ℝ (Fin 2)} (hf : ContMDiff I (𝓡 2) ∞ f)
  (hinj : Injective f) (ho : o.Preserves (Manifold.Orientation.euclidean 2) f)

include hf hinj ho

/-- The value on the class of a framed link `L` over the surface: the Kauffman bracket of every
framed link `L'` of `ℝ³` whose underlying set is the image of `L`. -/
theorem bracket_mk {L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : (L' : Set (EuclideanSpace ℝ (Fin 3))) =
      (fun p : F × ℝ => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3))) '' L) :
    bracket o A f (SkeinModule.mk (thickenedOrientation o) R A L) =
      KauffmanBracket.linkValue A L' := by
  refine congrArg (KauffmanBracket.spaceBracket A) ((map_over_apply A hf hinj ho _).trans ?_)
  refine (congrArg _ (SkeinModule.map_prodMap_id_mk hf hinj ho L)).trans
    (SkeinModule.map_mk_of_coe_eq contMDiff_joinEuclidean injective_joinEuclidean
      preserves_joinEuclidean ?_)
  rw [h, FramedLink.coe_map_prodMap_id hf hinj ho, Set.image_image]
  rfl

/-- The Kauffman bracket is a homomorphism of algebras. -/
theorem exists_algHom : ∃ β : SkeinAlgebra o R A →ₐ[R] R, β.toLinearMap = bracket o A f :=
  ⟨AlgHom.ofLinearMap (bracket o A f) (spaceBracket_map_one A hf hinj ho)
    (spaceBracket_map_mul A hf hinj ho), rfl⟩

/-- The class of the empty link has the value `1`. -/
theorem bracket_mk_empty :
    bracket o A f (SkeinModule.mk (thickenedOrientation o) R A ∅) = 1 := by
  rw [← SkeinAlgebra.one_def]
  exact spaceBracket_map_one A hf hinj ho

omit hf hinj ho in
/-- The union with a trivial framed knot has `-A ^ 2 - A⁻¹ ^ 2` times the value of the link. -/
theorem bracket_mk_trivialUnion {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation o) L L') :
    bracket o A f (SkeinModule.mk (thickenedOrientation o) R A L') =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) *
        bracket o A f (SkeinModule.mk (thickenedOrientation o) R A L) := by
  rw [SkeinModule.mk_trivialUnion (thickenedOrientation o) R A h, map_neg, map_smul, smul_eq_mul]
  ring

/-- The one-dimensional representation: the skein algebra of the surface acts on `R`, a framed link
by multiplication with its Kauffman bracket. -/
theorem exists_representation :
    ∃ ρ : SkeinAlgebra o R A →ₐ[R] Module.End R R, ∀ x r, ρ x r = bracket o A f x * r := by
  obtain ⟨β, hβ⟩ := exists_algHom A hf hinj ho
  exact ⟨(Algebra.lmul R R).comp β, fun x r => congrArg (· * r) (DFunLike.congr_fun hβ x)⟩

omit hf hinj ho in
/-- For a map that is not injective the value is zero. -/
theorem bracket_of_not_injective (h : ¬ Injective f) : bracket o A f = 0 := by
  have h0 : ¬ Injective fun p : F × ℝ => (!₂[f p.1 0, f p.1 1, p.2] : EuclideanSpace ℝ (Fin 3)) := by
    intro h'
    refine h fun x y e => congrArg Prod.fst (@h' (x, 0) (y, 0) ?_)
    simp only [e]
  rw [bracket, SkeinModule.map, dif_neg fun h' => h0 h'.2.1, LinearMap.comp_zero]

end Surface

section Plane

/-- **The plane.**  The Kauffman bracket is an isomorphism from the skein algebra of the plane to
the ring of coefficients. -/
theorem bijective_bracket_plane :
    Bijective (bracket (I := 𝓡 2) (Manifold.Orientation.euclidean 2) A id) := by
  refine ⟨(injective_spaceBracket A).comp (injective_map_joinEuclidean A), fun r => ⟨r • 1, ?_⟩⟩
  rw [map_smul]
  exact (congrArg (r • ·) (spaceBracket_map_joinEuclidean_one A)).trans (mul_one r)

/-- Every homomorphism of algebras from the skein algebra of the plane to the ring of coefficients
is the Kauffman bracket. -/
theorem eq_bracket_plane (β : SkeinAlgebra (Manifold.Orientation.euclidean 2) R A →ₐ[R] R) :
    β.toLinearMap = bracket (I := 𝓡 2) (Manifold.Orientation.euclidean 2) A id := by
  refine LinearMap.ext fun x => ?_
  conv_lhs => rw [eq_smul_one A x]
  rw [AlgHom.toLinearMap_apply, map_smul, map_one, smul_eq_mul, mul_one]
  rfl

/-- Over the integers, at `A = 1`, the class of the empty link of the thickened plane has the value
`1`. -/
theorem bracket_plane_empty :
    bracket (I := 𝓡 2) (Manifold.Orientation.euclidean 2) (1 : ℤˣ) id
      (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) ℤ 1 ∅) = 1 :=
  bracket_mk_empty 1 contMDiff_id injective_id fun x => Manifold.Orientation.preservesAt_id _ x

end Plane

end Published2.PlaneBracketSanity
