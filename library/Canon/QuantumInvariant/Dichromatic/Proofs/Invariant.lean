/-
The dichromatic invariant of a pivotal functor: proof.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Presentation
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Lemmas.Kirby.DottedBasic
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Closure
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Every
import Canon.QuantumInvariant.Dichromatic.Statements

/-!
# The dichromatic invariant of a pivotal functor: proof

For a pivotal functor from a spherical fusion category to a premodular category with trivial
transparent twists the three dimensions do not vanish, every closed oriented four-manifold has one
value of the invariant, and diffeomorphic manifolds have the same.

## Main results

* `Dichromatic.existsUnique_isInvariant_proved`
-/

noncomputable section

namespace Dichromatic

universe w v v' u u'

open CategoryTheory MonoidalCategory CategoryTheory.Limits TensorCat HandleCalculus
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

/-- **The dichromatic invariant of a pivotal functor** exists and is unique, proved.

Route: for the handle moves of Gompf and Stipsicz (Theorem 4.2.12, Section 5.1) and of de Sá, which
the source cites, Cerf theory for nodes (`Cerf.areNodesJoined`; a node is a cut above the zeros of
index at most one with the attaching tubes of those of index two in its level).  A link with dots
presenting the manifold gives a node with its value (`exists_node_of_isDottedPresentation`,
`hasNodeValue_of_spatialModel`), and the manifold has one (`Kirby.exists_isDottedPresentation`), a
closed braid by Alexander's theorem (`exists_isFramedClosure`).  The slides over dotted circles, by
the sliding property in the source, become invariance of the value of a pair under change of its
surgery link (`pairValue_eq_of_isPairPresentation`); the slide of two 2-handles, by the generalised
sliding lemmas, is `HasNodeValue.of_isSlide` with `absorbs_imageKirbyColour`; the cancellation of a
1- and a 2-handle, by the killing property and multiplicativity, is
`exists_hasNodeValue_of_isBirthOneTwo` (`sum_qdim_mul_loopScalar`, `pairValue_join_meridian`); that
of a 2- and a 3-handle is `exists_hasNodeValue_of_isBirthTwoThree`.  Ambient moves, tube isotopies
and reparametrisations are added (`HasNodeValue.of_isAmbient`, `of_isTubeIsotopy`, `of_isReparam`).
The dimensions do not vanish by `kirbyDim_ne_zero`, `premodularDim_ne_zero` and
`transparentDim_ne_zero`. -/
theorem existsUnique_isInvariant_proved {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] (θ : 𝟭 D ≅ 𝟭 D) (hD : IsPremodular k θ)
    (hθ : ∀ Y : D, Simple Y → TensorCat.mugerCenter D Y → θ.hom.app Y = 𝟙 Y)
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (hF : letI : PivotalCategoryB D := twistPivotal θ hD.2.1; IsPivotalFunctor F) :
    kirbyDim k C ≠ 0 ∧
      premodularDim k θ ≠ 0 ∧ transparentDim k θ F ≠ 0 ∧
      ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
        [ConnectedSpace W] (o : Manifold.Orientation (𝓡 4) W),
        (∃! z : k, IsInvariant k θ F W o z) ∧
          ∀ (W' : Type) [TopologicalSpace W'] [T2Space W'] [SecondCountableTopology W']
            [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W'] [IsManifold (𝓡 4) ∞ W'] [CompactSpace W']
            [ConnectedSpace W'] (o' : Manifold.Orientation (𝓡 4) W'),
            o.Diffeomorphic o' → ∀ z : k, IsInvariant k θ F W o z ↔ IsInvariant k θ F W' o' z := by
  classical
  -- the setting in the ribbon category of the twist
  have := hD.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k D
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hc0 : kirbyDim k C ≠ 0 := kirbyDim_ne_zero k C
  have hd0 : premodularDim k θ ≠ 0 := premodularDim_ne_zero k hD
  have ht0 : transparentDim k θ F ≠ 0 := transparentDim_ne_zero hD hF
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  obtain ⟨R'⟩ := IsMultitensor.rigid (k := k) (C := D)
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  let R : RightRigidCategory D := inferInstance
  let _ : RigidCategory D :=
    { toRightRigidCategory := R, toLeftRigidCategory := R'.toLeftRigidCategory }
  let _ := toOtherRibbonCategory θ hD.2
  have : Canon.IsFusionCategory k D := IsFusion.toOtherFusionCategory k D
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := k) (C := D)
  have := Abelian.hasFiniteBiproducts (C := D)
  have : ∀ s : Canon.SimpleClass D, Canon.HasScalarEnd_o k s.rep := fun s =>
    hasScalarEnd_other k (isSimpleObject_of_isFusion k s.rep)
  let _ : Fintype (Canon.SimpleClass D) := Fintype.ofFinite _
  refine ⟨hc0, hd0, ht0, fun W _ _ _ _ _ _ _ o => ?_⟩
  have hmain : ∀ z z', IsInvariant k θ F W o z → IsInvariant k θ F W o z' → z = z' := by
    intro z z' h h'
    obtain ⟨f, N, hf, hN, hz⟩ := HandleCalculus.exists_node_hasNodeValue_of_isInvariant hD h
    obtain ⟨hp, hq⟩ := gaussSum_ne_zero_of_transparent hD hθ
    exact hz.eq hp hq (Cerf.IsNodeOf.isRegular hN) (HandleCalculus.hasNodeValue_of_isInvariant hD
        h' hf hN)
  refine ⟨?_, fun W' _ _ _ _ _ _ _ o' hd z => ?_⟩
  · obtain ⟨m, L, d, hP⟩ := Kirby.exists_isDottedPresentation o
    obtain ⟨n, w, e, hw⟩ := HandleCalculus.exists_isFramedClosure L
    have : HasBiproduct (colour F) := inferInstance
    have hz : IsInvariant k θ F W o (linkInvariant k θ F w (e '' d)) :=
      ⟨inferInstance, inferInstance, inferInstance, ⟨hD, hF⟩,
        fun Y hY => hom_app_eq_id_of_mugerCenter k θ hθ Y hY,
        fun X _ => isSimpleObject_of_isFusion k X, fun X _ => isSimpleObject_of_isFusion k X,
        hc0, hd0, ht0, ModelWithCorners.Boundaryless.boundary_eq_empty, n, w, m, L, e, d, hw, hP,
        inferInstance, inferInstance, this, rfl⟩
    exact ⟨_, hz, fun z' hz' => hmain _ _ hz' hz⟩
  · constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, n, w, m, L, e, d, hw, hP, rest⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        ModelWithCorners.Boundaryless.boundary_eq_empty, n, w, m, L, e, d, hw,
        hP.of_diffeomorphic hd, rest⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, n, w, m, L, e, d, hw, hP, rest⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
        ModelWithCorners.Boundaryless.boundary_eq_empty, n, w, m, L, e, d, hw,
        hP.of_diffeomorphic ⟨hd.choose.symm, hd.choose_spec.diffeomorph_symm⟩, rest⟩

end Dichromatic

end
