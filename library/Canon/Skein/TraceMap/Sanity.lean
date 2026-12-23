/-
Tests of the trace map.
-/
import Canon.Lemmas.CharacterVariety.TraceAlgebra
import Canon.Lemmas.CharacterVariety.UnitaryDensity
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Skein.AnnulusCore
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.TraceAlgebraMap
import Canon.Lemmas.Skein.TraceHom
import Canon.Lemmas.Skein.TraceMap
import Canon.Skein.BullockMap
import Canon.Skein.BullockMap.Sanity
import Canon.Skein.Kauffman
import Canon.Skein.TraceHom
import Canon.Skein.TraceHom.Sanity
import Canon.Skein.TraceMap
import Canon.Skein.UnionAlgebra
import Canon.Surface.Torus

/-!
# Tests of the trace map

* For a connected Hausdorff manifold and matrices of determinant one: the values on framed links
  and on framed knots, the uniqueness of a linear map with these values, and the value of the
  image of a link at a representation.  Without these hypotheses the trace map is zero: so it
  is for the group of all invertible matrices.
* The trace map respects disjoint union: the empty link goes to `1` and the union of two
  disjoint framed links to the product of their images; in particular it is not zero.
* For `SL₂(ℂ)` the trace map is the Bullock map: the value of the image of a skein at a
  representation is the value of its image under the Bullock map at the character of the
  representation.  For `SU(2)` it is the trace map of `SL₂(ℂ)` followed by the restriction of
  functions to the unitary representations, with the same values on framed links.
* The relations of the skein module: the union of a framed link with a trivial framed knot goes
  to `-2` times the image of the link, and a trivial framed knot to the constant `-2`.  The
  links of the source carry no framing: a twist of the framing changes neither the class of a
  framed link at `A = -1` nor its image.
* For a 3-manifold the trace map is surjective.
* For a thickened surface, the value of the trace map at a representation `r` of the
  fundamental group of the surface is the trace homomorphism of `r`; the image of a framed
  link takes at `r` the product of the numbers `-tr r(γ)` for elements `γ` of the fundamental
  group of the surface represented by the projections of the core curves.
* The open solid torus `(Circle × ℝ) × ℝ`: the core knot goes to `-tr_a` for the class `a` of
  the core and not to `tr_a`, at the representation sending `a` to the matrix with rows
  `(2, 1)` and `(1, 1)` its image takes the value `-3`, and so the zero map is not the trace
  map.
-/

namespace Skein.TraceMapSanity

open scoped Manifold ContDiff
open CharacterVariety

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (x : M)
  {G : Type*} [Group G] (ι : G →* Matrix (Fin 2) (Fin 2) ℂ)

/-- The default: unless the manifold is Hausdorff and connected and the matrices have determinant
one, the trace map is zero. -/
theorem traceMap_eq_zero_of_not
    (h : ¬(T2Space M ∧ ConnectedSpace M ∧ ∀ g, (ι g).det = 1)) :
    SkeinModule.traceMap o x ι = 0 :=
  (Classical.choose_spec (SkeinModule.exists_traceMap o x ι)).2 h

/-- The default is taken for the group of all invertible two-by-two matrices, which has elements
of determinant two: its trace map is zero. -/
theorem traceMap_generalLinearGroup :
    SkeinModule.traceMap o x (Units.coeHom (Matrix (Fin 2) (Fin 2) ℂ)) = 0 :=
  traceMap_eq_zero_of_not o x _ fun h => by
    have h2 := h.2.2 (Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 1]
      (by rw [Matrix.det_fin_two_of]; norm_num))
    rw [Units.coeHom_apply, Matrix.GeneralLinearGroup.mkOfDetNeZero] at h2
    simp [Matrix.det_fin_two_of] at h2

/-- The trivial component relation: the union of a framed link with a trivial framed knot goes
to `-2` times the image of the link. -/
theorem traceMap_mk_trivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L') =
      (-2 : ℂ) • SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L) := by
  rw [SkeinModule.mk_trivialUnion o ℂ (-1) h, map_neg, map_smul, ← neg_smul]
  norm_num

/-- The links of the source carry no framing: at `A = -1` a twist of the framing does not change
the class of a framed link in the skein module. -/
theorem mk_neg_one_eq_of_isFramingTwist [T2Space M] {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') :
    SkeinModule.mk o ℂ (-1) L' = SkeinModule.mk o ℂ (-1) L := by
  rw [SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o ℂ (-1) h, ← neg_smul]
  norm_num

/-- The image of a framed link under the trace map does not change under a twist of the
framing. -/
theorem traceMap_mk_eq_of_isFramingTwist [T2Space M] {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') :
    SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L') =
      SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L) := by
  rw [mk_neg_one_eq_of_isFramingTwist o h]

variable [T2Space M] [ConnectedSpace M] (hι : ∀ g, (ι g).det = 1)

include hι in
/-- The value on a framed link: the product over its components of the functions `-tr_γ` of
elements represented by its core curves. -/
theorem traceMap_mk_link {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    (SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L) :
        (FundamentalGroup M x →* G) → ℂ) = ∏ i, -traceFun ι (γ i) :=
  SkeinModule.traceMap_mk_link o x ι hι hL hγ

include hι in
/-- The value on a framed link with `k` components is `(-1) ^ k` times the product of the trace
functions of its components. -/
theorem traceMap_mk_link_eq_neg_one_pow_mul {k : ℕ} {L : FramedLink I M}
    {c : Fin k → C(Circle, M)} (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) :
    (SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L) :
        (FundamentalGroup M x →* G) → ℂ) = (-1) ^ k * ∏ i, traceFun ι (γ i) := by
  rw [traceMap_mk_link o x ι hι hL hγ, Finset.prod_neg]
  simp

include hι in
/-- Uniqueness: a linear map from the skein module at `A = -1` to the algebra of trace functions
which sends every framed link to the product of the functions `-tr_γ` of its components is the
trace map. -/
theorem eq_traceMap_of_forall_link
    (Φ : SkeinModule o ℂ (-1) →ₗ[ℂ] traceAlgebra ι (FundamentalGroup M x))
    (hΦ : ∀ (k : ℕ) (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c →
      ∀ γ : Fin k → FundamentalGroup M x,
        (∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) →
        (Φ (SkeinModule.mk o ℂ (-1) L) : (FundamentalGroup M x →* G) → ℂ) =
          ∏ i, -traceFun ι (γ i)) :
    Φ = SkeinModule.traceMap o x ι :=
  (SkeinModule.existsUnique_linearMap_traceAlgebra o x ι hι).unique hΦ
    fun _ _ _ hL _ hγ => traceMap_mk_link o x ι hι hL hγ

include hι in
/-- The trace map has the values of the trace map. -/
theorem isTraceMap_traceMap : SkeinModule.IsTraceMap o x ι (SkeinModule.traceMap o x ι) :=
  fun _ _ _ hL _ hγ => traceMap_mk_link o x ι hι hL hγ

include hι in
/-- The value on a framed knot: minus the trace function of an element represented by its core
curve. -/
theorem traceMap_mk_knot {K : FramedLink I M} {c : C(Circle, M)} {γ : FundamentalGroup M x}
    (hK : K.HasCores fun _ : Fin 1 => c) (hγ : FundamentalGroup.RepresentsLoop γ c) :
    (SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) K) :
        (FundamentalGroup M x →* G) → ℂ) = -traceFun ι γ := by
  rw [traceMap_mk_link o x ι hι hK (γ := fun _ => γ) fun _ => hγ, Fin.prod_univ_one]

include hι in
/-- The image of a framed link with `k` components, at a representation `ρ`: the product of the
numbers `-tr ρ(γ)` over its components. -/
theorem traceMap_mk_link_apply {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i)) (ρ : FundamentalGroup M x →* G) :
    (SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) L) :
        (FundamentalGroup M x →* G) → ℂ) ρ = ∏ i, -Matrix.trace (ι (ρ (γ i))) := by
  rw [traceMap_mk_link o x ι hι hL hγ, Finset.prod_apply]
  rfl

include hι in
/-- The trace map respects disjoint union: it sends the class of the empty link to `1` and the
union of two disjoint framed links to the product of their images. -/
theorem isUnionHom_traceMap : SkeinModule.IsUnionHom (SkeinModule.traceMap o x ι) :=
  SkeinModule.isUnionHom_of_forall_eq_prod x
    (fun g => -(⟨traceFun ι g, traceFun_mem_traceAlgebra ι g⟩ :
      traceAlgebra ι (FundamentalGroup M x)))
    fun k L c hc γ hγ => Subtype.ext <| by
      rw [traceMap_mk_link o x ι hι hc hγ]
      show _ = (traceAlgebra ι (FundamentalGroup M x)).val (∏ i, -_)
      rw [map_prod]
      rfl

include hι in
/-- The class of the empty link goes to the constant function `1`. -/
theorem traceMap_mk_empty : SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) ∅) = 1 :=
  (isUnionHom_traceMap o x ι hι).1

include hι in
/-- A trivial framed knot goes to the constant function `-2`, minus the trace of the identity
matrix. -/
theorem traceMap_mk_trivialKnot {T : FramedLink I M} (hT : IsTrivialUnion o ∅ T)
    (ρ : FundamentalGroup M x →* G) :
    (SkeinModule.traceMap o x ι (SkeinModule.mk o ℂ (-1) T) :
        (FundamentalGroup M x →* G) → ℂ) ρ = -2 := by
  rw [traceMap_mk_trivialUnion o x ι hT, traceMap_mk_empty o x ι hι]
  simp

include hι in
/-- The trace map is not the zero map: the class of the empty link goes to the constant `1`. -/
theorem traceMap_ne_zero : SkeinModule.traceMap o x ι ≠ 0 := by
  intro h
  have h1 := traceMap_mk_empty o x ι hι
  rw [h, LinearMap.zero_apply] at h1
  have h2 := congrFun (congrArg Subtype.val h1) 1
  exact zero_ne_one h2

include hι in
/-- The zero map does not have the values of the trace map. -/
theorem not_isTraceMap_zero : ¬SkeinModule.IsTraceMap o x ι 0 := fun h =>
  traceMap_ne_zero o x ι hι (eq_traceMap_of_forall_link o x ι hι 0 h).symm

/-- **The trace map of `SL₂(ℂ)` is the Bullock map.**  The value of the image of a skein under
the trace map at a representation `ρ` is the value of its image under the Bullock map at the
character of `ρ`. -/
theorem traceMap_sl2_apply_eq_bullockMap (a : SkeinModule o ℂ (-1))
    (ρ : FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (SkeinModule.traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a :
        (FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
      (SkeinModule.bullockMap o x a : characterSet (FundamentalGroup M x) → ℂ)
        (characterMapB ρ) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have h : ((LinearMap.proj ρ :
        ((FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      (traceAlgebra (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (FundamentalGroup M x)).val.toLinearMap) ∘ₗ
      SkeinModule.traceMap o x (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) =
      ((LinearMap.proj (characterMapB ρ) :
        (characterSet (FundamentalGroup M x) → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      (characterCoordinateRing (FundamentalGroup M x)).val.toLinearMap) ∘ₗ
      SkeinModule.bullockMap o x :=
    SkeinModule.hom_ext o ℂ (-1) fun L => by
      obtain ⟨k, c, hc⟩ := FramedLink.exists_hasCores L
      choose g hg using fun i => FundamentalGroup.exists_representsLoop x (c i)
      show (SkeinModule.traceMap o x
          (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
          (SkeinModule.mk o ℂ (-1) L) :
          (FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ρ =
        (SkeinModule.bullockMap o x (SkeinModule.mk o ℂ (-1) L) :
          characterSet (FundamentalGroup M x) → ℂ) (characterMapB ρ)
      rw [traceMap_mk_link_apply o x _ (fun g => g.det_coe) hc hg,
        BullockMapSanity.bullockMap_mk_link_apply_characterMap o x hc hg]
      rfl
  exact DFunLike.congr_fun h a

/-- **The trace map of `SU(2)`** is the trace map of `SL₂(ℂ)` followed by the restriction of
functions to the unitary representations. -/
theorem traceMap_su2_eq_unitaryRestriction (a : SkeinModule o ℂ (-1)) :
    (SkeinModule.traceMap o x (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype a :
        (FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℂ) =
      unitaryRestriction (FundamentalGroup M x)
        (SkeinModule.traceMap o x
          (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a :
          (FundamentalGroup M x →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) :=
  SkeinModule.traceMap_su2_eq_unitaryRestriction o x a

/-- The value on a framed link for `SU(2)`: at a unitary representation `ρ`, the product of
the numbers `-tr ρ(γ)` over its components. -/
theorem traceMap_su2_mk_link_apply {k : ℕ} {L : FramedLink I M} {c : Fin k → C(Circle, M)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup M x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (SkeinModule.traceMap o x (Matrix.specialUnitaryGroup (Fin 2) ℂ).subtype
        (SkeinModule.mk o ℂ (-1) L) :
        (FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ) → ℂ) ρ =
      ∏ i, -Matrix.trace (ρ (γ i) : Matrix (Fin 2) (Fin 2) ℂ) :=
  traceMap_mk_link_apply o x _ (fun g => (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2) hL hγ ρ

include hι in
/-- For a 3-manifold the trace map is surjective: every element of the algebra of trace
functions is the image of a skein. -/
theorem traceMap_surjective (hE : Module.finrank ℝ E = 3) :
    Function.Surjective (SkeinModule.traceMap o x ι) :=
  SkeinModule.traceMap_surjective o x ι hι hE

end Manifold

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 2)
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  [T2Space F] [ConnectedSpace F]
  (o : Manifold.Orientation J F) (x : F)
  (r : FundamentalGroup F x →* Matrix.SpecialLinearGroup (Fin 2) ℂ)

/-- **The trace map and the trace homomorphisms.**  For a thickened surface `F × ℝ`, the value
of the image of a skein under the trace map at the representation `r` of `π₁(F, x)`, carried to
the fundamental group of `F × ℝ` by the projection, is the value on the skein of the trace
homomorphism of `r`. -/
theorem traceMap_apply_eq_traceHom (a : SkeinModule (thickenedOrientation o) ℂ (-1)) :
    (SkeinModule.traceMap (thickenedOrientation o) (x, (0 : ℝ))
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a :
        (FundamentalGroup (F × ℝ) (x, (0 : ℝ)) →* Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ)
      (r.comp (FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ)))) =
      SkeinAlgebra.traceHom hE o x r a := by
  rw [traceMap_sl2_apply_eq_bullockMap,
    BullockMapSanity.bullockMap_apply_characterMap_eq_traceHom hE o x r a]

/-- **The thickened surface and the fundamental group of the surface.**  For a thickened
surface `F × ℝ` the projection identifies the fundamental group with that of `F`: at the
representation `r` of `π₁(F, x)`, carried to the fundamental group of `F × ℝ` by the projection,
the image of a framed link is the product of the numbers `-tr r(γ)` over its components, where
`γ` is an element of `π₁(F, x)` represented by the projection to `F` of the core curve of the
component. -/
theorem traceMap_thickened_mk_link_apply {G : Type*} [Group G]
    (ι : G →* Matrix (Fin 2) (Fin 2) ℂ) (hι : ∀ g, (ι g).det = 1) {k : ℕ}
    {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {c : Fin k → C(Circle, F × ℝ)}
    (hL : L.HasCores c) {γ : Fin k → FundamentalGroup F x}
    (hγ : ∀ i, FundamentalGroup.RepresentsLoop (γ i) (ContinuousMap.fst.comp (c i)))
    (s : FundamentalGroup F x →* G) :
    (SkeinModule.traceMap (thickenedOrientation o) (x, (0 : ℝ)) ι
        (SkeinModule.mk (thickenedOrientation o) ℂ (-1) L) :
        (FundamentalGroup (F × ℝ) (x, (0 : ℝ)) →* G) → ℂ)
      (s.comp (FundamentalGroup.map ContinuousMap.fst (x, (0 : ℝ)))) =
      ∏ i, -Matrix.trace (ι (s (γ i))) := by
  have : PathConnectedSpace (F × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)
  choose g hg using fun i => FundamentalGroup.exists_representsLoop (x, (0 : ℝ)) (c i)
  rw [traceMap_mk_link_apply (thickenedOrientation o) (x, (0 : ℝ)) ι hι hL hg]
  have key : ∀ {u v : FundamentalGroup F x}, IsConj u v →
      Matrix.trace (ι (s u)) = Matrix.trace (ι (s v)) := by
    intro u v h
    obtain ⟨a, rfl⟩ := isConj_iff.1 h
    exact (congrFun (traceFun_conj ι a u) s).symm
  exact Finset.prod_congr rfl fun i _ =>
    congrArg Neg.neg (key (((hg i).map ContinuousMap.fst).isConj (hγ i)))

end Surface

section SolidTorus

attribute [local instance] connectedSpace_annulus

/-- The solid torus: the core knot goes to `-tr_a`, where `a` is the class of the core. -/
theorem traceMap_annulusCore {G : Type*} [Group G] (ι : G →* Matrix (Fin 2) (Fin 2) ℂ)
    (hι : ∀ g, (ι g).det = 1)
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    (SkeinModule.traceMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ)) ι
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ)) →* G) → ℂ) =
      -traceFun ι a :=
  traceMap_mk_knot _ _ ι hι hasCores_annulusCore ha

/-- The solid torus: at the representation in `SL₂(ℂ)` which sends the class of the core to
`A`, the image of the core knot takes the value `-tr A`. -/
theorem traceMap_annulusCore_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (SkeinModule.traceMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ)) →*
          Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) (solidTorusRep A) =
      -Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℂ) := by
  have : PathConnectedSpace ((Circle × ℝ) × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners
      (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((Circle × ℝ) × ℝ)
  obtain ⟨a, ha⟩ := FundamentalGroup.exists_representsLoop
    (((1 : Circle), (0 : ℝ)), (0 : ℝ)) annulusCoreLoop
  rw [traceMap_annulusCore _ (fun g => g.det_coe) ha]
  show -Matrix.trace (solidTorusRep A a : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [solidTorusRep_apply_of_representsLoop A ha]

/-- The example of the solid torus: at the representation sending the class of the core to the
matrix with rows `(2, 1)` and `(1, 1)`, the image of the core knot takes the value `-3`. -/
theorem traceMap_annulusCore_apply_coreMatrix :
    (SkeinModule.traceMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ)) →*
          Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ)
      (solidTorusRep TraceHomSanity.coreMatrix) = -3 := by
  rw [traceMap_annulusCore_apply, TraceHomSanity.coreMatrix, Matrix.trace_fin_two_of]
  norm_num

/-- The solid torus: the zero map is not the trace map, since the image of the core knot is
not zero. -/
theorem traceMap_annulusCore_ne_zero :
    SkeinModule.traceMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) ≠ 0 := by
  intro h
  have h1 := traceMap_annulusCore_apply_coreMatrix
  rw [h] at h1
  norm_num at h1

/-- The solid torus: the sign matters, since the image of the core knot is not the trace
function of the class of the core. -/
theorem traceMap_annulusCore_ne_traceFun
    {a : FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ))}
    (ha : FundamentalGroup.RepresentsLoop a annulusCoreLoop) :
    (SkeinModule.traceMap
        (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
        (((1 : Circle), (0 : ℝ)), (0 : ℝ))
        (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ))
        (SkeinModule.mk (thickenedOrientation (thickenedOrientation Surface.circleOrientation))
          ℂ (-1) annulusCore) :
        (FundamentalGroup ((Circle × ℝ) × ℝ) (((1 : Circle), (0 : ℝ)), (0 : ℝ)) →*
          Matrix.SpecialLinearGroup (Fin 2) ℂ) → ℂ) ≠
      traceFun (Matrix.SpecialLinearGroup.coeMonoidHom (ι := Fin 2) (R := ℂ)) a := by
  intro h
  have h1 := congrFun h (solidTorusRep TraceHomSanity.coreMatrix)
  rw [traceMap_annulusCore_apply_coreMatrix, traceFun_apply,
    solidTorusRep_apply_of_representsLoop _ ha] at h1
  have h2 : Matrix.trace (TraceHomSanity.coreMatrix : Matrix (Fin 2) (Fin 2) ℂ) = 3 := by
    rw [TraceHomSanity.coreMatrix, Matrix.trace_fin_two_of]
    norm_num
  have h3 : (-3 : ℂ) = 3 := h1.trans h2
  norm_num at h3

end SolidTorus

end Skein.TraceMapSanity
