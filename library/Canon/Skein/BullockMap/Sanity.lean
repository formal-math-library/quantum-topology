/-
Tests of the Bullock map.
-/
import Canon.Lemmas.CharacterVariety.GroupSkeinCharacters
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.CharacterRing.Assembly
import Canon.Lemmas.Skein.CharacterRing.Isomorphism
import Canon.Lemmas.Skein.TraceHom
import Canon.Lemmas.Skein.UnionProduct
import Canon.Skein.BullockMap
import Canon.Skein.TraceHom
import Canon.Skein.TraceHom.Sanity
import Canon.Skein.UnionAlgebra
import Canon.Surface.Torus

/-!
# Tests of the Bullock map

* The values on framed links and on framed knots, and the uniqueness of a linear map with these
  values; the value of the image of a link at the character of a representation.
* The Bullock map respects disjoint union: the empty link goes to `1` and the union of two
  disjoint framed links to the product of their images.
* For a 3-manifold: the Bullock map is the homomorphism `[g] ↦ tr_g` on the skein algebra of
  the fundamental group; it is surjective; for every algebra under disjoint union on the skein
  module it is a surjective homomorphism of algebras, and when the fundamental group is finitely
  generated its kernel is the set of nilpotent elements.
* For a thickened surface, the value of the Bullock map at the character of a representation
  `r` of the fundamental group of the surface is the trace homomorphism of `r`.
* The open solid torus `(Circle × ℝ) × ℝ`: the core knot goes to `-tr_a` for the class `a` of
  the core, the ring of regular functions is the ring of polynomials in `tr_a`, and at the
  representation sending `a` to the matrix with rows `(2, 1)` and `(1, 1)` the image of the core
  takes the value `-3`.
-/

namespace Skein.BullockMapSanity

open scoped Manifold ContDiff
open CharacterVariety

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [ConnectedSpace M] (o : Manifold.Orientation I M) (x : M)

/-- The value on a framed link: the product over its components of the functions `-tr_γ` of
elements represented by its core curves. -/
theorem bullockMap_mk_link {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    (SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) L) :
        characterSet (FundamentalGroup M x) → ℂ) = ∏ i, -traceFunction (γ i) :=
  Classical.choose_spec
    (SkeinModule.existsUnique_linearMap_characterCoordinateRing o x).exists k L c hL γ hγ

/-- The value on a framed link with `k` components is `(-1) ^ k` times the product of the trace
functions of its components. -/
theorem bullockMap_mk_link_eq_neg_one_pow_mul {k : ℕ} {L : FramedLink I M}
    {c : Fin k → C(Circle, M)} (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    (SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) L) :
        characterSet (FundamentalGroup M x) → ℂ) =
      (-1) ^ k * ∏ i, traceFunction (γ i) := by
  rw [bullockMap_mk_link o x hL hγ, Finset.prod_neg]
  simp

/-- Uniqueness: a linear map from the skein module at `A = -1` to the ring of regular functions
on the set of characters which sends every framed link to the product of the functions `-tr_γ`
of its components is the Bullock map. -/
theorem eq_bullockMap_of_forall_link
    (Θ : SkeinModule o ℂ (-1) →ₗ[ℂ] characterCoordinateRing (FundamentalGroup M x))
    (hΘ : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        (Θ (SkeinModule.mk o ℂ (-1) L) : characterSet (FundamentalGroup M x) → ℂ) =
          ∏ i, -traceFunction (γ i)) :
    Θ = SkeinModule.bullockMap o x :=
  (SkeinModule.existsUnique_linearMap_characterCoordinateRing o x).unique hΘ
    fun _ _ _ hL _ hγ => bullockMap_mk_link o x hL hγ

/-- The value on a framed knot: minus the trace function of an element represented by its core
curve. -/
theorem bullockMap_mk_knot {K : FramedLink I M} {c : C(Circle, M)} {γ : FundamentalGroup M x}
    (hK : K.HasCores fun _ : Fin 1 => c) (hγ : FundamentalGroup.RepresentsLoop γ c) :
    (SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) K) :
        characterSet (FundamentalGroup M x) → ℂ) = -traceFunction γ := by
  rw [bullockMap_mk_link o x hK (γ := fun _ => γ) fun _ => hγ, Fin.prod_univ_one]

/-- The image of a framed link with `k` components, at the character of a representation `ρ`:
the product of the numbers `-tr ρ(γ)` over its components. -/
theorem bullockMap_mk_link_apply_characterMap {k : ℕ} {L : FramedLink I M}
    {c : Fin k → C(Circle, M)} (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) L) :
        characterSet (FundamentalGroup M x) → ℂ) (characterMapB ρ) =
      ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [bullockMap_mk_link o x hL hγ, Finset.prod_apply]
  rfl

/-- The Bullock map respects disjoint union: it sends the class of the empty link to `1` and
the union of two disjoint framed links to the product of their images. -/
theorem isUnionHom_bullockMap : SkeinModule.IsUnionHom (SkeinModule.bullockMap o x) :=
  SkeinModule.isUnionHom_of_forall_eq_prod x
    (fun g => -(⟨traceFunction g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ :
      characterCoordinateRing (FundamentalGroup M x)))
    fun k L c hc γ hγ => Subtype.ext <| by
      rw [bullockMap_mk_link o x hc hγ]
      show _ = (characterCoordinateRing (FundamentalGroup M x)).val (∏ i, -_)
      rw [map_prod]
      rfl

/-- The class of the empty link goes to the constant function `1`. -/
theorem bullockMap_mk_empty :
    SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) ∅) = 1 :=
  (isUnionHom_bullockMap o x).1

/-- **The Bullock map on the skein algebra of the fundamental group.**  For every linear
isomorphism `e` of the skein module at `A = -1` onto the skein algebra of the group `π₁(M, x)`
sending a framed link to the product of the classes `-[γ]` of its components, the Bullock map is
`e` followed by the homomorphism of algebras `[g] ↦ tr_g`. -/
theorem bullockMap_eq_toCharacterCoordinateRing
    (e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x))
    (he : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        e (SkeinModule.mk o ℂ (-1) L) = ∏ i, -GroupSkeinAlgebra.of ℂ (γ i))
    (a : SkeinModule o ℂ (-1)) :
    SkeinModule.bullockMap o x a =
      GroupSkeinAlgebra.toCharacterCoordinateRing (FundamentalGroup M x) (e a) := by
  have h : (GroupSkeinAlgebra.toCharacterCoordinateRing (FundamentalGroup M x)).toLinearMap ∘ₗ
      (e : SkeinModule o ℂ (-1) →ₗ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x)) =
        SkeinModule.bullockMap o x :=
    eq_bullockMap_of_forall_link o x _ fun k L c hc γ hγ => by
      show (GroupSkeinAlgebra.toCharacterCoordinateRing (FundamentalGroup M x)
        (e (SkeinModule.mk o ℂ (-1) L)) : characterSet (FundamentalGroup M x) → ℂ) = _
      rw [GroupSkeinAlgebra.coe_toCharacterCoordinateRing, he k L c hc γ hγ, map_prod]
      simp
  exact (DFunLike.congr_fun h a).symm

section ThreeManifold

variable (hE : Module.finrank ℝ E = 3)

include hE in
/-- For a 3-manifold the Bullock map is surjective: every regular function on the set of
characters is the image of a skein. -/
theorem bullockMap_surjective : Function.Surjective (SkeinModule.bullockMap o x) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  intro f
  obtain ⟨y, rfl⟩ := GroupSkeinAlgebra.toCharacterCoordinateRing_surjective f
  exact ⟨e.symm y, by rw [bullockMap_eq_toCharacterCoordinateRing o x e he, e.apply_symm_apply]⟩

include hE in
/-- **The Bullock map is a surjective homomorphism of algebras.**  For a 3-manifold and every
isomorphism `e` making the skein module at `A = -1` an algebra `V` under disjoint union, the
Bullock map carried to `V` is a surjective homomorphism of algebras onto the ring of regular
functions on the set of characters. -/
theorem exists_algHom_eq_bullockMap {V : Type*} [CommRing V] [Algebra ℂ V]
    {e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V} (he : SkeinModule.IsUnionAlgebra e) :
    ∃ φ : V →ₐ[ℂ] characterCoordinateRing (FundamentalGroup M x),
      Function.Surjective φ ∧ ∀ a, φ (e a) = SkeinModule.bullockMap o x a := by
  have hΘ := isUnionHom_bullockMap o x
  have he1 : e (SkeinModule.mk o ℂ (-1) ∅) = 1 := he.1
  refine ⟨AlgHom.ofLinearMap
    (SkeinModule.bullockMap o x ∘ₗ (e.symm : V →ₗ[ℂ] SkeinModule o ℂ (-1))) ?_ ?_, ?_,
    fun a => ?_⟩
  · show SkeinModule.bullockMap o x (e.symm 1) = 1
    rw [← he1, e.symm_apply_apply]
    exact hΘ.1
  · intro u v
    show SkeinModule.bullockMap o x (e.symm (u * v)) =
      SkeinModule.bullockMap o x (e.symm u) * SkeinModule.bullockMap o x (e.symm v)
    have h := SkeinModule.map_symm_mul_of_isUnionHom hE he hΘ (e.symm u) (e.symm v)
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h
  · intro f
    obtain ⟨a, rfl⟩ := bullockMap_surjective o x hE f
    refine ⟨e a, ?_⟩
    show SkeinModule.bullockMap o x (e.symm (e a)) = _
    rw [e.symm_apply_apply]
  · show SkeinModule.bullockMap o x (e.symm (e a)) = _
    rw [e.symm_apply_apply]

/-- On the skein algebra of a finitely generated group, the homomorphism `[g] ↦ tr_g` to the
ring of regular functions on the set of characters vanishes exactly on the nilpotent
elements. -/
theorem toCharacterCoordinateRing_eq_zero_iff {G : Type*} [Group G] [Group.FG G]
    (y : GroupSkeinAlgebra ℂ G) :
    GroupSkeinAlgebra.toCharacterCoordinateRing G y = 0 ↔ IsNilpotent y := by
  rw [GroupSkeinAlgebra.isNilpotent_iff_forall_traceHom_eq_zero]
  have heval : ∀ ρ : G →* Matrix.SpecialLinearGroup (Fin 2) ℂ,
      GroupSkeinAlgebra.traceHom (R := ℂ) ρ y =
        GroupSkeinAlgebra.toFunctions G y (characterMapB ρ) := by
    intro ρ
    have h : GroupSkeinAlgebra.evalCharacter (characterMapB ρ) =
        GroupSkeinAlgebra.traceHom (R := ℂ) ρ :=
      GroupSkeinAlgebra.algHom_ext fun g => by
        rw [GroupSkeinAlgebra.evalCharacter_of, GroupSkeinAlgebra.traceHom_of]
        rfl
    rw [← h, GroupSkeinAlgebra.evalCharacter_apply]
  constructor
  · intro h ρ
    rw [heval, ← GroupSkeinAlgebra.coe_toCharacterCoordinateRing, h]
    rfl
  · intro h
    refine Subtype.ext (funext fun χ => ?_)
    obtain ⟨ρ, hρ⟩ := χ.2
    have hχ : χ = characterMapB ρ := Subtype.ext hρ.symm
    rw [GroupSkeinAlgebra.coe_toCharacterCoordinateRing, hχ, ← heval]
    exact h ρ

include hE in
/-- **The kernel of the Bullock map is the nilradical.**  Let `M` be a 3-manifold with finitely
generated fundamental group and `e` an isomorphism making its skein module at `A = -1` an
algebra `V` under disjoint union.  A skein is sent to zero by the Bullock map exactly when it
is nilpotent in `V`. -/
theorem bullockMap_eq_zero_iff_isNilpotent [Group.FG (FundamentalGroup M x)]
    {V : Type*} [CommRing V] [Algebra ℂ V] {e : SkeinModule o ℂ (-1) ≃ₗ[ℂ] V}
    (he : SkeinModule.IsUnionAlgebra e) (a : SkeinModule o ℂ (-1)) :
    SkeinModule.bullockMap o x a = 0 ↔ IsNilpotent (e a) := by
  obtain ⟨e₀, he₀⟩ := exists_linearEquiv_groupSkeinAlgebra o hE x
  have hu₀ : SkeinModule.IsUnionHom (e₀ : SkeinModule o ℂ (-1) →ₗ[ℂ]
      GroupSkeinAlgebra ℂ (FundamentalGroup M x)) :=
    SkeinModule.isUnionHom_of_forall_eq_prod x (fun g => -GroupSkeinAlgebra.of ℂ g) he₀
  have he1 : e (SkeinModule.mk o ℂ (-1) ∅) = 1 := he.1
  -- the isomorphism of algebras from `V` onto the skein algebra of the group
  let ψ : V ≃ₐ[ℂ] GroupSkeinAlgebra ℂ (FundamentalGroup M x) :=
    AlgEquiv.ofLinearEquiv (e.symm.trans e₀)
      (by
        show e₀ (e.symm 1) = 1
        rw [← he1, e.symm_apply_apply]
        exact hu₀.1)
      (fun u v => by
        show e₀ (e.symm (u * v)) = e₀ (e.symm u) * e₀ (e.symm v)
        have h := SkeinModule.map_symm_mul_of_isUnionHom hE he hu₀ (e.symm u) (e.symm v)
        rwa [e.apply_symm_apply, e.apply_symm_apply] at h)
  have hψ : ψ (e a) = e₀ a := by
    show e₀ (e.symm (e a)) = e₀ a
    rw [e.symm_apply_apply]
  rw [bullockMap_eq_toCharacterCoordinateRing o x e₀ he₀,
    toCharacterCoordinateRing_eq_zero_iff, ← hψ]
  exact IsNilpotent.map_iff ψ.injective

end ThreeManifold

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 2)
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  [T2Space F] [ConnectedSpace F]
  (o : Manifold.Orientation J F) (x : F)
  (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)

/-- **The Bullock map and the trace homomorphisms.**  For a thickened surface `F × ℝ`, the
value of the image of a skein under the Bullock map at the character of the representation
`r` of `π₁(F, x)`, carried to the fundamental group of `F × ℝ` by the projection, is the value
on the skein of the trace homomorphism of `r`. -/
theorem bullockMap_apply_characterMap_eq_traceHom
    (a : SkeinModule (thickenedOrientation o) ℂ (-1)) :
    (SkeinModule.bullockMap (thickenedOrientation o) (x, (0 : ℝ)) a :
        characterSet (FundamentalGroup (F × ℝ) (x, (0 : ℝ))) → ℂ)
      (characterMapB (r.comp (FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ))))) =
      SkeinAlgebra.traceHom hE o x r a := by
  have : PathConnectedSpace (F × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)
  have h : ((LinearMap.proj
        (characterMapB (r.comp (FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ))))) :
        (characterSet (FundamentalGroup (F × ℝ) (x, (0 : ℝ))) → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      (characterCoordinateRing (FundamentalGroup (F × ℝ) (x, (0 : ℝ)))).val.toLinearMap) ∘ₗ
      SkeinModule.bullockMap (thickenedOrientation o) (x, (0 : ℝ)) =
        (SkeinAlgebra.traceHom hE o x r).toLinearMap :=
    SkeinModule.hom_ext (thickenedOrientation o) ℂ (-1) fun L => by
      obtain ⟨k, c, hc⟩ := FramedLink.exists_hasCores L
      choose g hg using fun i => FundamentalGroup.exists_representsLoop (x, (0 : ℝ)) (c i)
      show (SkeinModule.bullockMap (thickenedOrientation o) (x, (0 : ℝ))
          (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) :
          characterSet (FundamentalGroup (F × ℝ) (x, (0 : ℝ))) → ℂ)
        (characterMapB (r.comp (FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ))))) =
        SkeinAlgebra.traceHom hE o x r (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L)
      rw [bullockMap_mk_link_apply_characterMap (thickenedOrientation o) (x, (0 : ℝ)) hc hg,
        TraceHomSanity.traceHom_mk_link hE o x r hc
          (γ := fun i => FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ)) (g i))
          (fun i => (hg i).map ContinuousMap.fst), Finset.prod_neg, Finset.card_univ,
        Fintype.card_fin]
      rfl
  exact DFunLike.congr_fun h a

end Surface

section SolidTorus

attribute [local instance] connectedSpace_annulus

/-- The solid torus: the core knot goes to `-tr_a`, where `a` is the class of the core. -/
theorem bullockMap_annulusCore
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    (SkeinModule.bullockMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        characterSet (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))) →
          ℂ) = -traceFunction a :=
  bullockMap_mk_knot _ _ hasCores_annulusCore ha

/-- The solid torus: at the character of the representation which sends the class of the core
to `A`, the image of the core knot takes the value `-tr A`. -/
theorem bullockMap_annulusCore_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (SkeinModule.bullockMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        characterSet (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))) →
          ℂ) (characterMapB (solidTorusRep A)) =
      -Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace ((Circle × ℝ) × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop
    (((1 : Circle), (0 : ℝ)), (0 : ℝ)) annulusCoreLoop
  rw [bullockMap_annulusCore ha]
  show -Matrix.trace (solidTorusRep A a : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [solidTorusRep_apply_of_representsLoop A ha]

/-- The example of the solid torus: at the representation sending the class of the core to the
matrix with rows `(2, 1)` and `(1, 1)`, the image of the core knot takes the value `-3`. -/
theorem bullockMap_annulusCore_apply_coreMatrix :
    (SkeinModule.bullockMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        characterSet (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))) →
          ℂ) (characterMapB (solidTorusRep TraceHomSanity.coreMatrix)) = -3 := by
  rw [bullockMap_annulusCore_apply, TraceHomSanity.coreMatrix, Matrix.trace_fin_two_of]
  norm_num

/-- The solid torus: the ring of regular functions on the set of characters is generated by
the trace function of the class of the core. -/
theorem characterCoordinateRing_eq_adjoin_traceFunction
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    characterCoordinateRing
        (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))) =
      Algebra.adjoin ℂ {traceFunction a} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ ⟨g, rfl⟩
    obtain ⟨n, rfl⟩ := exists_zpow_eq_of_representsLoop_annulusCoreLoop ha g
    have h := congrArg (GroupSkeinAlgebra.toFunctions _)
      (GroupSkeinAlgebra.of_zpow (R := ℂ) a n)
    rw [GroupSkeinAlgebra.toFunctions_of, ← Polynomial.aeval_algHom_apply,
      GroupSkeinAlgebra.toFunctions_of] at h
    rw [h]
    exact Polynomial.aeval_mem_adjoin_singleton ℂ _
  · rintro _ rfl
    exact ⟨a, rfl⟩

/-- The matrix with rows `(t, -1)` and `(1, 0)`, of determinant `1` and trace `t`. -/
def traceMatrix (t : ℂ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![t, -1; 1, 0], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The solid torus: the trace function of the class of the core satisfies no polynomial
relation, so that the ring of regular functions is the ring of polynomials `ℂ[tr_a]`. -/
theorem aeval_traceFunction_injective
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    Function.Injective (Polynomial.aeval (R := ℂ) (traceFunction a)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine Polynomial.funext fun t => ?_
  have h := congrFun hp (characterMapB (solidTorusRep (traceMatrix t)))
  rw [Polynomial.aeval_fn_apply] at h
  have ht : traceFunction a (characterMapB (solidTorusRep (traceMatrix t))) = t := by
    show Matrix.trace (solidTorusRep (traceMatrix t) a : Matrix (Fin 2) (Fin 2) ℂ) = t
    rw [solidTorusRep_apply_of_representsLoop _ ha, traceMatrix, Matrix.trace_fin_two_of,
      add_zero]
  rw [ht] at h
  rw [Polynomial.eval_zero, ← Polynomial.coe_aeval_eq_eval]
  exact h

/-- The fundamental group of the solid torus is finitely generated, so that the kernel of its
Bullock map is the nilradical. -/
theorem fg_fundamentalGroup_solidTorus :
    Group.FG (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))) := by
  have : PathConnectedSpace ((Circle × ℝ) × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop
    (((1 : Circle), (0 : ℝ)), (0 : ℝ)) annulusCoreLoop
  rw [Group.fg_iff]
  refine ⟨{a}, ?_, Set.finite_singleton a⟩
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨n, hn⟩ := exists_zpow_eq_of_representsLoop_annulusCoreLoop ha g
  rw [hn]
  exact Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton a)) n

end SolidTorus

end Skein.BullockMapSanity
