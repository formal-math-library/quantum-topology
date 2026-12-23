/-
Tests for the action of mapping classes and framed links on the spaces of the theory.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumRepresentation.CurveOperator
import Canon.Lemmas.Links2.ExtendedSurface.Lagrangian
import Canon.Lemmas.FurtherNotions.OperatorAgreement
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkConjugation
import Canon.Lemmas.FurtherNotions.SurgeryHQFT.SolidTorus
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.QuantumRep.BHMVRep
import Canon.QuantumRep.CurveOperator
import Canon.WRT.MappingClassOperator.Sanity
import Canon.WRT.QuantumRepresentation.MappingCylinder.Sanity
import Canon.WRT.QuantumRepresentation.TheoryAction

/-!
# Tests for the projective representation, the curve operators and the vectors of handlebodies

* In the theory of flat connections, where all operators are known, the mapping class group acts by
  moving the connections and not trivially, and the skein algebra by the coefficient of the empty
  link.
* The representation is unique.  It exists for every surface where the closed 3-manifolds have one
  value, in particular at the index three.  It is the linear representation of the extended mapping
  class group modulo scalars, and at an odd index it is `FurtherNotions.IsBHMVRepresentation` on the
  skein space of a splitting.
* The Dehn twist of the torus does not act as a scalar from the index five on, so the trivial
  homomorphism is not the representation there.
* A diffeomorphism of surfaces carries one representation to the other; so the choice of the
  Lagrangian subspace is harmless.
* The curve operator of a skein is unique, and the operators form a representation of the skein
  algebra.  That of a framed link pushes the link into every 3-manifold from the collar of the
  boundary, and the representation of the mapping class group carries it to that of the image of the
  link.  On the surface of a splitting the operators are those by the collar of the first
  handlebody, for `SU(2)` those of `QuantumRep.curveOperator`, and the lifts of the representation
  conjugate them as `QuantumRep.bhmvRep` moves them.
-/

namespace ComparisonTheorems.QuantumRepresentationSanity

open scoped Manifold ContDiff LaurentPolynomial
open BordismB Skein WRT Set FurtherNotions FurtherNotions.QuantumAction ComparisonTheorems.QuantumRepresentation
open FurtherNotions.IsBHMVRepresentation
open BordismB.ClosedOrientedManifold (OrientedDiffeo IsotopyClass)

noncomputable section

section Flat

/-- The identity of a surface moves no connections. -/
private theorem transport_refl {X : Type} [TopologicalSpace X] (φ : FlatTheory.Space X) :
    FlatTheory.transport (Homeomorph.refl X) φ = φ :=
  funext fun a => congrArg φ (FlatTheory.pullback_refl a)

/-- **The theory of flat connections**: the mapping class group acts by moving the connections. -/
theorem isMappingClassAction_flat (S : ExtendedSurface) :
    IsMappingClassAction FlatTheory.filling S (FlatTheory.action S.surface.orientation) :=
  fun f f' hf' hff' => ⟨FlatTheory.transport (f : S.surface.carrier ≃ₜ S.surface.carrier), rfl, by
    rw [← show f'.toHomeomorph = f from Homeomorph.ext hff']
    exact fun _ _ _ _ _ _ hg hK => FlatTheory.transport_vector_of_isGluing (hf := hf') hg.1 hK⟩

/-- On the torus this action is not trivial. -/
theorem not_isMappingClassAction_flat_one :
    ¬ IsMappingClassAction FlatTheory.filling flatTorusExtended 1 := by
  intro h
  have hf := Manifold.FlatTorus.preserves_matrixDiffeo (ModularGroup.S * ModularGroup.T)
  obtain ⟨T, hT, hop⟩ := h (Surface.flatSL _) _ hf (FlatTheory.matrixDiffeo_eq_flatSL _)
  obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.1 ((QuotientGroup.eq_one_iff T).1 hT.symm)
  let H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended :=
    ⟨SurgeryHQFT.solidTorusBordism, 0⟩
  obtain ⟨X, K, j₁, j₂, hg, hK⟩ := MappingCylinder.exists_isGluing_mappingCylinder
    (S := flatTorusExtended) H ∅ _ hf
  have h1 : FlatTheory.transport _ (FlatTheory.vector H.toBordismB.outEnd _) =
      c • FlatTheory.vector H.toBordismB.outEnd _ :=
    (FlatTheory.transport_vector_of_isGluing (hf := hf) hg.1 hK).trans
      ((hop H X ∅ K j₁ j₂ hg hK).symm.trans (hc _))
  rw [FramedLink.coe_empty] at h1
  exact FlatTheory.transport_ne_smul (by decide) H.toBordismB c h1

/-- **A bordism without a link** has the operator `FurtherNotions.IsBordismOperator`. -/
theorem isLinkedOperator_empty_iff {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)]
    [∀ S, Module ℂ (V S)] {v : ∀ {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
      (M : ExtendedBordismB E S), FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier → V S}
    {S S' : ExtendedSurface} {C : ExtendedBordismB S S'} {U : V S →ₗ[ℂ] V S'} :
    IsLinkedOperator v C ∅ U ↔ IsBordismOperator v C U := by
  simp only [IsLinkedOperator, IsBordismOperator, Set.image_empty, Set.union_empty]

/-- In the theory of flat connections every bordism with a link which is not empty acts as zero. -/
theorem isLinkedOperator_flat_zero {S S' : ExtendedSurface} {C : ExtendedBordismB S S'}
    {N : Set C.toBordismB.carrier} (hN : N.Nonempty) :
    IsLinkedOperator FlatTheory.filling C N 0 :=
  fun _ _ _ _ _ _ _ _ _ hJ => (FlatTheory.vector_of_nonempty _ (hJ ▸ (hN.image _).inr)).symm

/-- **The skein algebra acts in the theory of flat connections** at a primitive eighth root of
unity, where the trivial knot has the value zero: the empty link acts by the identity and every
other framed link by zero. -/
theorem isSkeinOperator_flat {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1) (S : ExtendedSurface)
    (f : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A) :
    IsSkeinOperator FlatTheory.filling S f
      (algebraMap ℂ _ (SkeinAlgebra.emptyCoeff S.surface.orientation ℂ A hA f)) := by
  have key : ∀ N : Set (ExtendedBordismB.cylinder S.surface S.isLagrangian
      S.isLagrangian).toBordismB.carrier, N = ∅ → IsLinkedOperator FlatTheory.filling _ N 1 := by
    rintro _ rfl
    exact isLinkedOperator_empty_iff.2 fun M X K J j₁ j₂ hg hJ => (transport_refl _).symm.trans
      (FlatTheory.transport_vector_of_isGluing
        (hf := S.surface.orientation.preserves_diffeomorph_refl) hg.1 hJ)
  refine ⟨(Algebra.ofId ℂ _).comp (SkeinAlgebra.emptyCoeff S.surface.orientation ℂ A hA),
    fun L => ?_, rfl⟩
  obtain hL | hL := (L : Set (S.surface.carrier × ℝ)).eq_empty_or_nonempty
  · obtain rfl := (FramedLink.eq_empty_iff L).2 hL
    rw [show SkeinModule.mk _ ℂ A ∅ = (1 : SkeinAlgebra S.surface.orientation ℂ A) from rfl,
      map_one]
    exact key _ ((congrArg _ hL).trans (image_empty _))
  · rw [AlgHom.comp_apply, SkeinAlgebra.emptyCoeff_mk_of_nonempty _ ℂ A hA hL, map_zero]
    exact isLinkedOperator_flat_zero (hL.image _)

/-- In this theory a framed link which is not empty kills the vectors of all 3-manifolds. -/
theorem apply_eq_zero_of_isSkeinOperator_flat {A : ℂˣ} {S E : ExtendedSurface}
    [hE : IsEmpty E.surface.carrier]
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    (hL : (L : Set (S.surface.carrier × ℝ)).Nonempty)
    {U : Module.End ℂ (FlatTheory.Space S.surface.carrier)}
    (h : IsSkeinOperator FlatTheory.filling S (SkeinModule.mk _ ℂ A L) U) (M : ExtendedBordismB E S)
    (K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : U (FlatTheory.filling M K) = 0 := by
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨X, J, j₁, j₂, hg, hJ⟩ := exists_framedLink_isGluing ⟨⟨E, hE⟩, M, K,
    (PointStateSpace.isTangle_empty_outCollar_iff M K).2 ⟨K, rfl⟩⟩ (cylinder S)
      (L.map (squeeze S.surface))
  have hs : (J : Set X.toBordismB.carrier) = j₁ '' (K : Set M.toBordismB.carrier) ∪
      j₂ '' (squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) :=
    hJ.trans (congrArg (j₁ '' (K : Set M.toBordismB.carrier) ∪ j₂ '' ·)
      (FramedLink.coe_map (contMDiff_squeeze _) (injective_squeeze _) (preserves_squeeze _) L))
  exact (hR L M X K J j₁ j₂ hg hs).trans
    (FlatTheory.vector_of_nonempty _ (hs ▸ ((hL.image _).image _).inr))

/-- The closed first handlebody with a framed link exists. -/
theorem exists_firstHandlebody_link {S : ExtendedSurface} {g : ℕ}
    (s : HeegaardSplitting S.surface.orientation g) (L : FramedLink (𝓡 3) s.lower) :
    ∃ (H : BordismB (ClosedOrientedManifold.empty 2) S.surface)
      (j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : FramedLink (𝓡∂ (2 + 1)) H.carrier),
      IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j ∧
        j '' (K : Set H.carrier) = Subtype.val '' (L : Set s.lower) := by
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := QuantumAction.exists_handlebody s S.surface
    (e := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (Manifold.Orientation.preserves_diffeomorph_refl _)
  have h : IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j :=
    ⟨Manifold.Orientation.preserves_diffeomorph_refl _, hj, hji, hjo, hjr, hjb⟩
  obtain ⟨K, hK⟩ := MappingCylinderSanity.exists_framedLink (H := ⟨H, 0⟩) h L
  exact ⟨H, j, K, h, hK⟩

/-- In the theory of flat connections the first handlebody with a link has one vector: `1` on the
connections which extend over the handlebody if the link is empty, and zero otherwise. -/
theorem isFirstHandlebodyVector_flat_iff {S : ExtendedSurface} {g : ℕ}
    {s : HeegaardSplitting S.surface.orientation g} {L : FramedLink (𝓡 3) s.lower}
    {x : FlatTheory.Space S.surface.carrier} :
    IsFirstHandlebodyVector FlatTheory.filling s L x ↔ x = FlatTheory.handlebody s L := by
  have key : ∀ {H : BordismB (ClosedOrientedManifold.empty 2) S.surface}
      {j : H.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
      {K : FramedLink (𝓡∂ (2 + 1)) H.carrier},
      IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j →
        j '' (K : Set H.carrier) = Subtype.val '' (L : Set s.lower) →
          FlatTheory.handlebody s L = FlatTheory.vector H.outEnd (K : Set H.carrier) :=
    fun hj hK => (transport_refl _).symm.trans (FlatTheory.transport_vector_side s
      (e := Diffeomorph.refl (𝓡 2) _ ∞) hj.2.1.continuous hj.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2 hK)
  refine ⟨fun ⟨_, _, _, hj, hK, hx⟩ => hx.trans (key hj hK).symm, ?_⟩
  rintro rfl
  obtain ⟨H, j, K, hj, hK⟩ := exists_firstHandlebody_link s L
  exact ⟨H, j, K, hj, hK, key hj hK⟩

/-- The closed first handlebody has the weight zero: in the theory where every 3-manifold of weight
`n` has the vector `2 ^ n`, its vector is `1`. -/
theorem isFirstHandlebodyVector_weight_iff {S : ExtendedSurface} {g : ℕ}
    {s : HeegaardSplitting S.surface.orientation g} {L : FramedLink (𝓡 3) s.lower} {x : ℂ} :
    IsFirstHandlebodyVector (V := fun _ => ℂ) (fun M _ => 2 ^ M.weight) s L x ↔ x = 1 := by
  refine ⟨fun ⟨_, _, _, _, _, hx⟩ => hx.trans (zpow_zero 2), ?_⟩
  rintro rfl
  obtain ⟨H, j, K, hj, hK⟩ := exists_firstHandlebody_link s L
  exact ⟨H, j, K, hj, hK, (zpow_zero 2).symm⟩

end Flat

section Representation

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}
  {ρ ρ' : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
    (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
      Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)}

/-- Two linear automorphisms have one class modulo the centre exactly when they are proportional. -/
theorem mk_eq_mk_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {T T' : V ≃ₗ[ℂ] V} :
    (QuotientGroup.mk T : (V ≃ₗ[ℂ] V) ⧸ Subgroup.center (V ≃ₗ[ℂ] V)) = QuotientGroup.mk T' ↔
      ∃ c : ℂ, ∀ v, T v = c • T' v := by
  rw [← (LinearEquiv.quotientCenterEquivAlgAut ℂ V).injective.eq_iff,
    LinearEquiv.quotientCenterEquivAlgAut_mk, LinearEquiv.quotientCenterEquivAlgAut_mk,
    LinearEquiv.conjAlgAut_eq_iff]

/-- **At most one representation**, for every surface, index and root of unity. -/
theorem eq_of_isTheoryRepresentation (h : IsTheoryRepresentation p A S ρ)
    (h' : IsTheoryRepresentation p A S ρ') : ρ = ρ' :=
  monoidHom_eq_of_isBordismOperator h.2.2 h'.2.2

/-- The constants `η` and `κ` of the theory are not zero. -/
theorem constants_ne_zero (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p)) :
    eta p A ≠ 0 ∧ kappa p A ≠ 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 hA
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have h := PairSanity.eta_sq_mul_colouredStabilizer k A (by omega)
      (by rwa [show 4 * k = 2 * (2 * k) by ring])
    exact ⟨h.1, h.2.1⟩
  · exact eta_ne_zero_and_kappa_ne_zero ⟨k, rfl⟩ hp A (Or.inl hA')

/-- The value `η` of the 3-sphere is not zero in the theory. -/
theorem eta_ne_zero (h : IsTheoryRepresentation p A S ρ) : eta p A ≠ 0 :=
  (constants_ne_zero h.1 h.2.1).1

/-- **Existence**, for every surface, where closed 3-manifolds with framed links have one value in
the theory. -/
theorem exists_isTheoryRepresentation (hu : HasUniqueValues p A) (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot A (2 * p)) (S : ExtendedSurface) :
    ∃ ρ, IsTheoryRepresentation p A S ρ :=
  (exists_monoidHom_isBordismOperator hu (constants_ne_zero hp hA).2 S).imp fun _ h => ⟨hp, hA, h⟩

/-- **Existence at the index three**, for every surface, connected or not. -/
theorem exists_isTheoryRepresentation_three
    (hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / 3)) (S : ExtendedSurface) :
    ∃ ρ, IsTheoryRepresentation 3 A S ρ := by
  refine exists_isTheoryRepresentation (MappingClassOperatorSanity.hasUniqueValues_three A hA)
    le_rfl (IsPrimitiveRoot.coe_units_iff.1 ?_) S
  rw [hA, show Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I / (2 * 3 : ℕ) by push_cast; ring]
  exact Complex.isPrimitiveRoot_exp _ (by norm_num)

/-- Every closed oriented surface has a Lagrangian subspace, so the theory has a space for it. -/
theorem exists_extendedSurface (M : BordismB.ClosedOrientedManifold 2) :
    ∃ S : ExtendedSurface, S.surface = M :=
  have ⟨L, hL⟩ := Published2.ExtendedSurface.exists_isLagrangianB M
  ⟨⟨M, L, hL⟩, rfl⟩

/-- **Modulo scalars**: the automorphisms in the class of `f` are those proportional to the operator
of its mapping cylinder. -/
theorem apply_eq_mk_iff (h : IsTheoryRepresentation p A S ρ)
    {f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)}
    {f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf' : S.surface.orientation.Preserves S.surface.orientation f'}
    (hff' : ∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x)
    (T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) :
    ρ (QuotientGroup.mk f) = QuotientGroup.mk T ↔ ∃ c : ℂ, IsBordismOperator (StateSpace.mk p A)
      (ExtendedBordismB.mappingCylinder f' hf') (c • T.toLinearMap) := by
  obtain ⟨T', hT', hop⟩ := h.2.2 f f' hf' hff'
  rw [hT', mk_eq_mk_iff]
  refine exists_congr fun c => ⟨fun hc => ?_, fun hc v => ?_⟩
  · rwa [← show T'.toLinearMap = c • T.toLinearMap from LinearMap.ext hc]
  · exact LinearMap.congr_fun (MappingCylinder.operator_unique hop hc) v

/-- **The linear representation.**  The extended mapping class group acts linearly on the space of
the surface, by `WRT.PointStateSpace.IsQuantumRepresentation`, and the projective representation
sends a mapping class to the class of this action. -/
theorem exists_forall_isTheoryRepresentation_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot A (2 * p))
    (S : ExtendedSurface) :
    ∃ Ψ : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S),
      ∀ R, PointStateSpace.IsQuantumRepresentation p A S R →
        ∀ ρ, IsTheoryRepresentation p A S ρ ↔
          ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
            (g : OrientedDiffeo S.surface S.surface),
            (∀ x, g.toFun x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
              ρ (QuotientGroup.mk f) =
                QuotientGroup.mk ((Ψ.trans (R (IsotopyClass.mk g, 0))).trans Ψ.symm) := by
  obtain ⟨Ψ, hΨ⟩ := MappingCylinderSanity.exists_forall_isBordismOperator_iff p A S
  refine ⟨Ψ, fun R hR ρ => ?_⟩
  have hop : ∀ g : OrientedDiffeo S.surface S.surface, IsBordismOperator (StateSpace.mk p A)
      (ExtendedBordismB.mappingCylinder g.1 g.2)
        ((Ψ.trans (R (IsotopyClass.mk g, 0))).trans Ψ.symm).toLinearMap := fun g => by
    rw [hΨ]
    convert hR g 0
    ext v
    simp [LinearEquiv.conj_apply]
  constructor
  · intro h f g hfg
    obtain ⟨T, hT, hop'⟩ := h.2.2 f g.1 g.2 hfg
    rw [hT, LinearEquiv.toLinearMap_injective (MappingCylinder.operator_unique hop' (hop g))]
  · exact fun h => ⟨hp, hA, fun f f' hf' hff' => ⟨_, h f ⟨f', hf'⟩ hff', hop ⟨f', hf'⟩⟩⟩

end Representation

section Torus

open Manifold.FlatTorus FurtherTheory.TwistEigenvalue

/-- **The Dehn twist of the torus.**  The torus bounds a solid torus `H` with bands `core k` around
its core, turning `k` times, such that in every theory the twist fixes the vector of `H` and carries
that of `core k` to that of `core (k + 1)`.  The gluing with the other solid torus of the 3-sphere
has the values `η` at `H` and `η (-A³) ^ k (-A² - A⁻²)` at `core k`. -/
theorem exists_apply_core :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (core : ℤ → FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier), ∀ (p : ℕ) (A : ℂˣ),
      (∀ ρ, IsTheoryRepresentation p A flatTorusExtended ρ →
        ∃ T, ρ (QuotientGroup.mk (Surface.flatSL dehnTwistMatrix)) = QuotientGroup.mk T ∧
          T (StateSpace.mk p A H ∅) = StateSpace.mk p A H ∅ ∧
          ∀ k, T (StateSpace.mk p A H (core k)) = StateSpace.mk p A H (core (k + 1))) ∧
      ∃ ℓ : StateSpace p A flatTorusExtended →ₗ[ℂ] ℂ, ℓ (StateSpace.mk p A H ∅) = eta p A ∧
        ∀ k : ℤ, ℓ (StateSpace.mk p A H (core k)) =
          eta p A * ((-(A : ℂ) ^ 3) ^ k * (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2)) := by
  obtain ⟨H, core, h⟩ := exists_apply_mk_core
  refine ⟨⟨H, 0⟩, core, fun p A => ?_⟩
  obtain ⟨h, -, ℓ, hℓ, hℓ'⟩ := h p A
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace flatTorusExtended p A
  have hΨ' : ∀ L : FramedLink (𝓡∂ (2 + 1)) H.carrier,
      Ψ (StateSpace.mk p A (E := ExtendedSurface.empty) ⟨H, 0⟩ L) =
        PointStateSpace.mk p A (torusFilling H 0 L) :=
    hΨ ExtendedSurface.empty ExtendedSurface.isEmpty_surface_empty ⟨H, 0⟩
  refine ⟨fun ρ hρ => ?_, ℓ ∘ₗ Ψ.toLinearMap, ?_, fun k => ?_⟩
  · obtain ⟨T, hT, hop⟩ := hρ.2.2 (Surface.flatSL dehnTwistMatrix) dehnTwist preserves_dehnTwist
      (IsBHMVRepresentation.FlatTheory.matrixDiffeo_eq_flatSL _)
    have hT' := h 0 _ (QuantumAction.isMappingClassOperator_conj hΨ hop) 0
    have key : ∀ L L' : FramedLink (𝓡∂ (2 + 1)) H.carrier,
        Ψ.conj T.toLinearMap (PointStateSpace.mk p A (torusFilling H 0 L)) =
          PointStateSpace.mk p A (torusFilling H (0 + 0) L') →
        T (StateSpace.mk p A (S := flatTorusExtended) (E := ExtendedSurface.empty) ⟨H, 0⟩ L) =
          StateSpace.mk p A (S := flatTorusExtended) (E := ExtendedSurface.empty) ⟨H, 0⟩ L' :=
        fun L L' e => by
      rw [← hΨ', LinearEquiv.conj_apply_apply, Ψ.symm_apply_apply, add_zero, ← hΨ'] at e
      exact Ψ.injective e
    exact ⟨T, hT, key _ _ hT'.1, fun k => key _ _ (hT'.2 k)⟩
  · exact (congrArg ℓ (hΨ' ∅)).trans ((hℓ' 0).trans (by simp))
  · refine (congrArg ℓ (hΨ' (core k))).trans ((hℓ 0 k).trans ?_)
    rw [Units.val_zpow_eq_zpow_val, WRT.coe_twistFactor_one, Units.val_inv_eq_inv_val, zpow_zero,
      one_mul]

/-- **The Dehn twist of the torus does not act as a scalar** from the index five on. -/
theorem apply_twist_ne_one {p : ℕ} {A : ℂˣ} (hp : 5 ≤ p)
    {ρ : Surface.Mod flatTorusExtended.surface.orientation
        (∅ : Set flatTorusExtended.surface.carrier) →*
      (StateSpace p A flatTorusExtended ≃ₗ[ℂ] StateSpace p A flatTorusExtended) ⧸
        Subgroup.center (StateSpace p A flatTorusExtended ≃ₗ[ℂ] StateSpace p A flatTorusExtended)}
    (h : IsTheoryRepresentation p A flatTorusExtended ρ) :
    ρ (QuotientGroup.mk (Surface.flatSL dehnTwistMatrix)) ≠ 1 := by
  intro h1
  obtain ⟨H, core, hH⟩ := exists_apply_core
  obtain ⟨hH, ℓ, hℓ0, hℓ⟩ := hH p A
  obtain ⟨T, hT, hT0, hTc⟩ := hH ρ h
  obtain ⟨c, hc⟩ := LinearEquiv.mem_center_iff.1 ((QuotientGroup.eq_one_iff T).1 (hT.symm.trans h1))
  have hη := eta_ne_zero h
  have hne : ∀ k, 0 < k → k < 2 * p → (A : ℂ) ^ k ≠ 1 := fun k h0 h2 =>
    (IsPrimitiveRoot.coe_units_iff.2 h.2.1).pow_ne_one_of_pos_of_lt h0.ne' h2
  have h0 := congrArg ℓ ((hc _).symm.trans hT0)
  have h1 := congrArg ℓ ((hc _).symm.trans (hTc 0))
  rw [map_smul, hℓ0, smul_eq_mul] at h0
  rw [map_smul, hℓ, hℓ, smul_eq_mul, mul_right_cancel₀ hη (h0.trans (one_mul _).symm), one_mul,
    zero_add, zpow_zero, zpow_one, one_mul] at h1
  have hδ : -(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2 ≠ 0 := fun hδ => hne 8 (by norm_num) (by omega) (by
    have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    field_simp at hδ
    linear_combination -((A : ℂ) ^ 4 - 1) * hδ)
  have h3 := mul_right_cancel₀ hδ ((one_mul _).trans (mul_left_cancel₀ hη h1))
  exact hne 6 (by norm_num) (by omega) (by linear_combination ((A : ℂ) ^ 3 - 1) * h3)

/-- **The trivial homomorphism** is not the representation of the torus from the index five on, for
`SU(2)` and for `SO(3)`. -/
theorem not_isTheoryRepresentation_one {p : ℕ} {A : ℂˣ} (hp : 5 ≤ p) :
    ¬ IsTheoryRepresentation p A flatTorusExtended 1 := fun h => apply_twist_ne_one hp h rfl

end Torus

section Splitting

variable {p g : ℕ} {A : ℂˣ} {S : ExtendedSurface} {s : HeegaardSplitting S.surface.orientation g}

/-- **The representation on the skein space.**  The identification of the skein space of a splitting
with the space of its surface, by the vectors of links in the first handlebody, carries the quantum
representation of `SO(3)` on the skein space to that on the space of the surface. -/
theorem isTheoryRepresentation_of_isBHMVRepresentation
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
        Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)}
    {ρV : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
        Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)}
    (h : IsBHMVRepresentation s p A ρV) {Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ L x, IsHandlebodyVector p A s L x → x = Θ (BHMVSpace.ofLink s ℂ A L))
    (hρ : ∀ φ T, ρV φ = QuotientGroup.mk T → ρ φ = QuotientGroup.mk (Θ.symm.trans (T.trans Θ))) :
    IsTheoryRepresentation p A S ρ := by
  have he := Manifold.Orientation.preserves_diffeomorph_refl S.surface.orientation
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := QuantumAction.exists_handlebody s S.surface he
  have hH : IsFirstHandlebody s (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) H j :=
    ⟨he, hj, hji, hjo, hjr, hjb⟩
  obtain ⟨Θ', hΘ', h'⟩ := h.2.2 S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ⟨H, 0⟩ j hH
  obtain rfl : Θ = Θ' := LinearEquiv.toLinearMap_injective <|
    QuantumAction.hom_ext_ofLink s fun L => by
      obtain ⟨K, hK⟩ := MappingCylinderSanity.exists_framedLink (H := ⟨H, 0⟩) hH L
      exact (hΘ L _ ⟨H, j, K, hH, hK, rfl⟩).symm.trans (hΘ' L K hK).symm
  refine ⟨(MappingCylinderSanity.three_le_and_orderOf h).1, h.2.1, fun f f' hf' hff' => ?_⟩
  obtain ⟨T, hT, hop⟩ := h' f f' hf' hff'
  exact ⟨_, hρ _ T hT, hop⟩

end Splitting

section Naturality

variable {p : ℕ} {A : ℂˣ} {S S' S'' : ExtendedSurface}

/-- Two gluings of a 3-manifold and a bordism have one vector. -/
theorem mk_eq_mk_of_isGluing (hu : HasUniqueValues p A) {E : ExtendedSurface}
    [IsEmpty E.surface.carrier] {M : ExtendedBordismB E S} {C : ExtendedBordismB S S'}
    {X X' : ExtendedBordismB E S'} {j₁ : M.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : C.toBordismB.carrier → X.toBordismB.carrier}
    {i₁ : M.toBordismB.carrier → X'.toBordismB.carrier}
    {i₂ : C.toBordismB.carrier → X'.toBordismB.carrier} (h : M.IsGluing C X j₁ j₂)
    (h' : M.IsGluing C X' i₁ i₂) {L : Set M.toBordismB.carrier}
    {K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    {K' : FramedLink (𝓡∂ (2 + 1)) X'.toBordismB.carrier}
    (hK : (K : Set X.toBordismB.carrier) = j₁ '' L)
    (hK' : (K' : Set X'.toBordismB.carrier) = i₁ '' L) :
    StateSpace.mk p A X K = StateSpace.mk p A X' K' := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  obtain ⟨hg', β', hβ', hw'⟩ := h'
  obtain ⟨ψ, hψ, hψ₁, -⟩ := hg.exists_isBordismEquiv hg'
  refine hu.hasInvariantVectors hψ (by rw [hw, hw', hβ.eq (k := 1) hβ']) K K' ?_
  rw [hK, hK', Set.image_image]
  exact Set.image_congr fun y _ => (hψ₁ y).symm

/-- A 3-manifold with a framed link has a gluing with every bordism. -/
theorem exists_isGluing {E : ExtendedSurface} [hE : IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier)
    (C : ExtendedBordismB S S') :
    ∃ (X : ExtendedBordismB E S') (K : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
      (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : C.toBordismB.carrier → X.toBordismB.carrier), M.IsGluing C X j₁ j₂ ∧
        (K : Set X.toBordismB.carrier) = j₁ '' (L : Set M.toBordismB.carrier) := by
  obtain ⟨X, K, j₁, j₂, hg, hK⟩ := QuantumAction.exists_framedLink_isGluing
    ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M _).2 ⟨L, rfl⟩⟩ C ∅
  exact ⟨X, K, j₁, j₂, hg, by simpa using hK⟩

/-- Every bordism has an operator. -/
theorem exists_isBordismOperator (hu : HasUniqueValues p A) (C : ExtendedBordismB S S') :
    ∃ U, IsBordismOperator (StateSpace.mk p A) C U := by
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  obtain ⟨Ψ', hΨ'⟩ := PointStateSpace.exists_linearEquiv_stateSpace S' p A
  obtain ⟨T, hT⟩ := QuantumAction.exists_isLinkOperator (p := p) (A := A)
    hu.hasInvariantVectors C ∅
  refine ⟨Ψ'.symm.toLinearMap ∘ₗ T ∘ₗ Ψ.toLinearMap, fun {E} hE M X L K j₁ j₂ hg hK => ?_⟩
  show Ψ'.symm (T (Ψ _)) = _
  rw [hΨ, LinearEquiv.symm_apply_eq, hΨ']
  exact hT ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M _).2 ⟨L, rfl⟩⟩ X K _ j₁
    j₂ hg (by simpa using hK)

/-- The operators of two bordisms compose to that of every gluing. -/
theorem isBordismOperator_comp (hu : HasUniqueValues p A) {C₁ : ExtendedBordismB S S'}
    {C₂ : ExtendedBordismB S' S''} {C : ExtendedBordismB S S''}
    {i₁ : C₁.toBordismB.carrier → C.toBordismB.carrier}
    {i₂ : C₂.toBordismB.carrier → C.toBordismB.carrier} (hC : C₁.IsGluing C₂ C i₁ i₂)
    {U₁ : StateSpace p A S →ₗ[ℂ] StateSpace p A S'}
    {U₂ : StateSpace p A S' →ₗ[ℂ] StateSpace p A S''}
    (h₁ : IsBordismOperator (StateSpace.mk p A) C₁ U₁)
    (h₂ : IsBordismOperator (StateSpace.mk p A) C₂ U₂) :
    IsBordismOperator (StateSpace.mk p A) C (U₂ ∘ₗ U₁) := by
  intro E _ M X L K j₁ j₂ hg hK
  obtain ⟨X₁, K₁, k₁, k₂, hX₁, hK₁⟩ := exists_isGluing M L C₁
  obtain ⟨X₂, K₂, l₁, l₂, hX₂, hK₂⟩ := exists_isGluing X₁ K₁ C₂
  rw [LinearMap.comp_apply, h₁ M X₁ L K₁ k₁ k₂ hX₁ hK₁, h₂ X₁ X₂ K₁ K₂ l₁ l₂ hX₂ hK₂]
  exact mk_eq_mk_of_isGluing hu (hX₁.assoc hC hX₂) hg (by rw [hK₂, hK₁, Set.image_comp]) hK

/-- A change of the weight multiplies the vector by a power of `κ`. -/
theorem mk_weight_add (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0) {E : ExtendedSurface}
    [hE : IsEmpty E.surface.carrier] (M : BordismB E.surface S.surface)
    (L : FramedLink (𝓡∂ (2 + 1)) M.carrier) (m n : ℤ) :
    StateSpace.mk p A (E := E) (S := S) ⟨M, m + n⟩ L =
      kappa p A ^ n • StateSpace.mk p A (E := E) (S := S) ⟨M, m⟩ L := by
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  refine Ψ.injective ?_
  rw [map_smul, hΨ E hE, hΨ E hE]
  exact hu.mk_weight_add hκ ⟨⟨E, hE⟩, ⟨M, m⟩, L, _⟩ n

/-- Equivalent bordisms have proportional operators, by a power of `κ` for the weights. -/
theorem isBordismOperator_smul (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {C C' : ExtendedBordismB S S'} (h : C.toBordismB.Equiv C'.toBordismB)
    {U : StateSpace p A S →ₗ[ℂ] StateSpace p A S'}
    (hU : IsBordismOperator (StateSpace.mk p A) C U) :
    IsBordismOperator (StateSpace.mk p A) C' (kappa p A ^ (C'.weight - C.weight) • U) := by
  intro E hE M X L K j₁ j₂ hg hK
  obtain ⟨hg, β, hβ, hw⟩ := hg
  obtain ⟨φ, hφ, hin, hout⟩ := h.symm
  have hpull : C'.toBordismB.pullLagrangian S'.lagrangian =
      C.toBordismB.pullLagrangian S'.lagrangian :=
    CGP.IsBordismEquiv.pullLagrangian_eq ⟨hφ, hin, hout⟩ _
  have hX := hU M ⟨X.toBordismB, X.weight - (C'.weight - C.weight)⟩ L K
    (j₁ ∘ (Diffeomorph.refl _ _ _).symm) (j₂ ∘ φ.symm)
    ⟨hg.of_equiv_source (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ φ hφ hin hout, β, hβ, ?_⟩ hK
  · have h := mk_weight_add hu hκ X.toBordismB K (X.weight - (C'.weight - C.weight))
      (C'.weight - C.weight)
    rw [sub_add_cancel] at h
    rw [LinearMap.smul_apply, hX]
    exact h.symm
  · rw [← hpull]
    show X.weight - _ = _
    rw [hw]
    ring

/-- The operators of two mapping cylinders compose to that of the composite, up to a power of
`κ`. -/
theorem exists_isBordismOperator_trans (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {hf : S.surface.orientation.Preserves S'.surface.orientation f}
    {g : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S''.surface.carrier}
    {hg : S'.surface.orientation.Preserves S''.surface.orientation g}
    (hfg : S.surface.orientation.Preserves S''.surface.orientation (f.trans g))
    {U₁ : StateSpace p A S →ₗ[ℂ] StateSpace p A S'}
    {U₂ : StateSpace p A S' →ₗ[ℂ] StateSpace p A S''}
    (h₁ : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U₁)
    (h₂ : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder g hg) U₂) :
    ∃ k : ℤ, IsBordismOperator (StateSpace.mk p A)
      (ExtendedBordismB.mappingCylinder (f.trans g) hfg) (kappa p A ^ k • (U₂ ∘ₗ U₁)) := by
  obtain ⟨C, i₁, i₂, hC⟩ := ExtendedBordismB.exists_extendedGluing
    (ExtendedBordismB.mappingCylinder f hf) (ExtendedBordismB.mappingCylinder g hg)
  have hC' : C.toBordismB.Equiv (ExtendedBordismB.mappingCylinder (S := S) (S' := S'') (f.trans g)
      hfg).toBordismB := Hom.mk_eq_mk_iff.1 <| by
    rw [ExtendedTQFTB.mk_mappingCylinder_toBordismB hfg, ← Hom.mk_comp_mk_eq_of_isGluing hC.1,
      ExtendedTQFTB.mk_mappingCylinder_toBordismB hf,
      ExtendedTQFTB.mk_mappingCylinder_toBordismB hg]
    exact Hom.ofDiffeo_comp_ofDiffeo f hf g hg
  exact ⟨_, isBordismOperator_smul hu hκ hC' (isBordismOperator_comp hu hC h₁ h₂)⟩

/-- The mapping cylinder of the identity acts as the identity. -/
theorem isBordismOperator_refl (hu : HasUniqueValues p A) (S : ExtendedSurface) :
    IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder (S := S) (S' := S)
      (Diffeomorph.refl _ _ _) (preserves_refl S.surface))
        LinearMap.id := by
  intro E _ M X L K j₁ j₂ hg hK
  obtain ⟨-, δ, hδ, hoff⟩ := (PointStateSpace.isTangle_empty_outCollar_iff M _).2 ⟨L, rfl⟩
  have hlag : S.lagrangian.map (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1
      ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, (Diffeomorph.refl _ _ _).continuous⟩) =
        S.lagrangian :=
    (congrArg (S.lagrangian.map ·) (AlgebraicTopology.singularCohomologyB.map_id ℝ ℝ 1)).trans
      (Submodule.map_id _)
  have hoff' : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, q.1.1 0 < δ →
      M.toBordismB.outCollar q ∉ (L : Set M.toBordismB.carrier) := fun q hq hq' => by
    have h := (hoff q hq).1 hq'
    rwa [BandedPoints.cableSet_empty] at h
  obtain ⟨i₁, i₂, hi, hi'⟩ := FurtherTheory.TwistEigenvalue.exists_isGluing_mappingCylinder
    (preserves_refl S.surface) hlag (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id M.toBordismB.orientation) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨δ, hδ, hoff'⟩ M.weight 0
  rw [add_zero] at hi
  exact mk_eq_mk_of_isGluing hu hi hg (hi'.trans (Set.image_id _)).symm hK

/-- A bordism has at most one operator. -/
theorem operator_unique {C : ExtendedBordismB S S'}
    {U U' : StateSpace p A S →ₗ[ℂ] StateSpace p A S'}
    (h : IsBordismOperator (StateSpace.mk p A) C U)
    (h' : IsBordismOperator (StateSpace.mk p A) C U') : U = U' :=
  stateSpace_hom_ext fun M L => by
    obtain ⟨X, K, j₁, j₂, hg, hK⟩ := exists_isGluing M L C
    exact (h M X L K j₁ j₂ hg hK).trans (h' M X L K j₁ j₂ hg hK).symm

/-- The mapping cylinder of a diffeomorphism of surfaces acts by an isomorphism. -/
theorem exists_linearEquiv_isBordismOperator (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hg : S.surface.orientation.Preserves S'.surface.orientation g) :
    ∃ Φ : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S',
      IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder g hg)
        Φ.toLinearMap := by
  have key : ∀ {S S' : ExtendedSurface} {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
      {hg : S.surface.orientation.Preserves S'.surface.orientation g}
      {g' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
      {hg' : S'.surface.orientation.Preserves S.surface.orientation g'}
      {U : StateSpace p A S →ₗ[ℂ] StateSpace p A S'}
      {U' : StateSpace p A S' →ₗ[ℂ] StateSpace p A S},
      IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder g hg) U →
      IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder g' hg') U' →
      g.trans g' = Diffeomorph.refl _ _ _ → ∃ c : ℂ, ∀ x, c • U' (U x) = x := by
    intro S S' g hg g' hg' U U' hU hU' e
    obtain ⟨k, hk⟩ := exists_isBordismOperator_trans hu hκ (e ▸ preserves_refl S.surface) hU hU'
    simp only [e] at hk
    exact ⟨_, LinearMap.congr_fun (operator_unique hk (isBordismOperator_refl hu S))⟩
  obtain ⟨U, hU⟩ := exists_isBordismOperator hu (ExtendedBordismB.mappingCylinder g hg)
  obtain ⟨U', hU'⟩ := exists_isBordismOperator hu
    (ExtendedBordismB.mappingCylinder g.symm hg.diffeomorph_symm)
  obtain ⟨c, hc⟩ := key hU hU' g.self_trans_symm
  obtain ⟨c', hc'⟩ := key hU' hU g.symm_trans_self
  refine ⟨LinearEquiv.ofBijective U ⟨fun x y h => ?_, fun y => ⟨c' • U' y, ?_⟩⟩, hU⟩
  · rw [← hc x, h, hc]
  · rw [map_smul, hc']

/-- **Naturality, and independence of the Lagrangian subspace.**  A diffeomorphism `g` from `S` to
`S'`, for instance the identity of one surface with two Lagrangian subspaces, gives an isomorphism
of the spaces which carries one representation to the other. -/
theorem exists_linearEquiv_forall_apply_eq (hu : HasUniqueValues p A) (hκ : kappa p A ≠ 0)
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    (hg : S.surface.orientation.Preserves S'.surface.orientation g) :
    ∃ Φ : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S',
      ∀ ρ ρ', IsTheoryRepresentation p A S ρ → IsTheoryRepresentation p A S' ρ' →
        ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
          (f' : Surface.diffeoGroup S'.surface.orientation (∅ : Set S'.surface.carrier)),
          (∀ x, (f' : S'.surface.carrier ≃ₜ S'.surface.carrier) (g x) =
            g ((f : S.surface.carrier ≃ₜ S.surface.carrier) x)) →
            ∀ T, ρ (QuotientGroup.mk f) = QuotientGroup.mk T →
              ρ' (QuotientGroup.mk f') = QuotientGroup.mk ((Φ.symm.trans T).trans Φ) := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_isBordismOperator hu hκ hg
  refine ⟨Φ, fun ρ ρ' hρ hρ' f f' hff' T hT => ?_⟩
  obtain ⟨T₀, hT₀, h₀⟩ := hρ.2.2 f (orientedDiffeo f).1 (orientedDiffeo f).2 fun _ => rfl
  obtain ⟨T₁, hT₁, h₁⟩ := hρ'.2.2 f' (orientedDiffeo f').1 (orientedDiffeo f').2 fun _ => rfl
  have e : (orientedDiffeo f).1.trans g = g.trans (orientedDiffeo f').1 :=
    Diffeomorph.ext fun x => (hff' x).symm
  have hfg := (orientedDiffeo f).2.diffeomorph_trans hg
  obtain ⟨k, hk⟩ := exists_isBordismOperator_trans hu hκ hfg h₀ hΦ
  obtain ⟨k', hk'⟩ := exists_isBordismOperator_trans hu hκ (e ▸ hfg) hΦ h₁
  simp only [e] at hk
  have h := LinearMap.congr_fun (operator_unique hk' hk)
  obtain ⟨c, hc⟩ := mk_eq_mk_iff.1 (hT₀.symm.trans hT)
  rw [hT₁, mk_eq_mk_iff]
  refine ⟨(kappa p A ^ k')⁻¹ * (kappa p A ^ k * c), fun y => ?_⟩
  have hy : kappa p A ^ k' • T₁ y = kappa p A ^ k • c • Φ (T (Φ.symm y)) := by
    simpa [hc] using h (Φ.symm y)
  rw [mul_smul, mul_smul, eq_inv_smul_iff₀ (zpow_ne_zero _ hκ), hy]
  rfl

end Naturality

section Curve

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface}
  {f f' : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A}
  {L L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
  {U U' : Module.End ℂ (StateSpace p A S)}

/-- **At most one operator** for every skein. -/
theorem eq_of_isCurveOperator (h : IsCurveOperator p A S f U) (h' : IsCurveOperator p A S f U') :
    U = U' := by
  obtain ⟨hp, hA, R, hR, rfl⟩ := h'
  exact (isCurveOperator_iff hp hA hR).1 h

/-- A theory with curve operators is one whose constant `η` does not vanish. -/
theorem eta_ne_zero_of_isCurveOperator (h : IsCurveOperator p A S f U) : eta p A ≠ 0 :=
  (constants_ne_zero h.1 h.2.1).1

/-- **All operators at once**: if one skein has a curve operator, then every skein has exactly one,
and these operators form a representation of the skein algebra.  So sums of skeins go to sums, and
framed links that are stacked over each other to the composite, where the lower one acts first. -/
theorem exists_algHom_isCurveOperator_iff (h : IsCurveOperator p A S f U) :
    ∃ R : SkeinAlgebra S.surface.orientation ℂ A →ₐ[ℂ] Module.End ℂ (StateSpace p A S),
      ∀ f U, IsCurveOperator p A S f U ↔ U = R f :=
  let ⟨hp, hA, R, hR, _⟩ := h
  ⟨R, fun _ _ => isCurveOperator_iff hp hA hR⟩

/-- The operator of the empty link is the identity. -/
theorem eq_one_of_isCurveOperator_empty
    (h : IsCurveOperator p A S (SkeinModule.mk _ ℂ A ∅) U) : U = 1 := by
  obtain ⟨-, -, R, -, rfl⟩ := h
  exact map_one R

/-- **The skein relation** for the operators of framed links. -/
theorem eq_add_of_isSkeinTriple {Lp L0 Li : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)}
    (hL : IsSkeinTriple (thickenedOrientation S.surface.orientation) Lp L0 Li)
    {Up U0 Ui : Module.End ℂ (StateSpace p A S)}
    (hp : IsCurveOperator p A S (SkeinModule.mk _ ℂ A Lp) Up)
    (h0 : IsCurveOperator p A S (SkeinModule.mk _ ℂ A L0) U0)
    (hi : IsCurveOperator p A S (SkeinModule.mk _ ℂ A Li) Ui) :
    Up = (A : ℂ) • U0 + ((A⁻¹ : ℂˣ) : ℂ) • Ui := by
  obtain ⟨R, hR⟩ := exists_algHom_isCurveOperator_iff hp
  rw [(hR _ _).1 hp, (hR _ _).1 h0, (hR _ _).1 hi, SkeinModule.mk_skeinTriple _ ℂ A hL, map_add,
    map_smul, map_smul]

/-- **The map of a bordism with a framed link**: the operator of a framed link is the map of the
cylinder with the image of the link, on the space of the surface without banded points. -/
theorem isLinkedOperator_iff
    {Ψ : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
    (hΨ : ∀ (E : ExtendedSurface) (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
      (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      Ψ (StateSpace.mk p A M L) = PointStateSpace.mk p A
        ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩)
    {K : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier}
    (hK : (K : Set (BordismB.cylinder S.surface).carrier) =
      squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) :
    IsLinkedOperator (StateSpace.mk p A) (cylinder S)
      (squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) U ↔
        IsLinkOperator (cylinder S) K (Ψ.conj U) := by
  refine ⟨?_, fun h E hE M X N J j₁ j₂ hg hJ => ?_⟩
  · rintro h ⟨⟨E, hE⟩, M, N, hN⟩ X LX hLX j₁ j₂ hg hset
    obtain ⟨N, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff M N).1 hN
    obtain ⟨J, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff X LX).1 hLX
    refine (congrArg (Ψ ∘ U) ((congrArg Ψ.symm (hΨ E hE M N)).symm.trans
      (Ψ.symm_apply_apply _))).trans ?_
    exact (congrArg Ψ (h M X N J j₁ j₂ hg (hK ▸ hset))).trans (hΨ E hE X J)
  · have h1 := h ⟨⟨E, hE⟩, M, N, (PointStateSpace.isTangle_empty_outCollar_iff M N).2 ⟨N, rfl⟩⟩ X J
      ((PointStateSpace.isTangle_empty_outCollar_iff X J).2 ⟨J, rfl⟩) j₁ j₂ hg (hK ▸ hJ)
    rw [← hΨ, ← hΨ, LinearEquiv.conj_apply_apply, Ψ.symm_apply_apply] at h1
    exact Ψ.injective h1

/-- Every framed link of the thickened surface is one of the cylinder. -/
theorem exists_coe_eq_squeeze (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)) :
    ∃ K : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier,
      (K : Set (BordismB.cylinder S.surface).carrier) =
        squeeze S.surface '' (L : Set (S.surface.carrier × ℝ)) :=
  ⟨L.map (squeeze S.surface), FramedLink.coe_map (contMDiff_squeeze _) (injective_squeeze _)
    (preserves_squeeze _) _⟩

/-- The curve operator of the class of a framed link is the map of the cylinder with this link. -/
theorem isLinkedOperator_of_isCurveOperator (h : IsCurveOperator p A S (SkeinModule.mk _ ℂ A L) U) :
    IsLinkedOperator (StateSpace.mk p A) (cylinder S)
      (squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) U :=
  let ⟨_, _, _, hR, hU⟩ := h
  hU ▸ hR L

variable {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
  (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
    Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)}

/-- Every class of a diffeomorphism has a lift which is the operator of a mapping cylinder. -/
theorem exists_lift (h : IsTheoryRepresentation p A S ρ)
    (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)) :
    ∃ (f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf' : S.surface.orientation.Preserves S.surface.orientation f')
      (T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S),
      (∀ x, f' x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
        ρ (QuotientGroup.mk f) = QuotientGroup.mk T ∧
        IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
          T.toLinearMap := by
  obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq
    (e := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    S.surface.orientation.preserves_diffeomorph_refl f
  obtain ⟨T, hT, hop⟩ := h.2.2 f f' hf' hff'
  exact ⟨f', hf', T, hff', hT, hop⟩

/-- Where mapping cylinders act, diffeomorphic 3-manifolds have one vector. -/
theorem hasInvariantVectors (h : IsTheoryRepresentation p A S ρ) : HasInvariantVectors p A S := by
  obtain ⟨f', hf', T, -, -, hT⟩ := exists_lift h 1
  exact hasInvariantVectors_of_isBordismOperator T.injective hT

/-- **The representation carries curve operators to curve operators**: every lift of the class of
`f` carries the operator of a framed link to that of its image under `f × id`. -/
theorem comp_eq_comp (h : IsTheoryRepresentation p A S ρ)
    {f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)}
    {T : StateSpace p A S ≃ₗ[ℂ] StateSpace p A S}
    (hT : QuotientGroup.mk T = ρ (QuotientGroup.mk f))
    (hL : (L' : Set (S.surface.carrier × ℝ)) =
      Prod.map (f : S.surface.carrier ≃ₜ S.surface.carrier) id '' (L : Set (S.surface.carrier × ℝ)))
    (hU : IsCurveOperator p A S (SkeinModule.mk _ ℂ A L) U)
    (hU' : IsCurveOperator p A S (SkeinModule.mk _ ℂ A L') U') :
    T.toLinearMap ∘ₗ U = U' ∘ₗ T.toLinearMap := by
  obtain ⟨f', hf', T', hff', hT', hop⟩ := exists_lift h f
  have hc := congrArg (LinearEquiv.quotientCenterEquivAlgAut ℂ _) (hT.trans hT')
  rw [LinearEquiv.quotientCenterEquivAlgAut_mk, LinearEquiv.quotientCenterEquivAlgAut_mk] at hc
  rw [comp_eq_comp_iff, hc, ← comp_eq_comp_iff]
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  obtain ⟨K, hK⟩ := exists_coe_eq_squeeze L
  obtain ⟨K', hK'⟩ := exists_coe_eq_squeeze L'
  have h1 := comp_linkOperator (isMappingClassOperator_conj hΨ hop)
    ((isLinkedOperator_iff hΨ hK).1 (isLinkedOperator_of_isCurveOperator hU))
    ((isLinkedOperator_iff hΨ hK').1 (isLinkedOperator_of_isCurveOperator hU')) (by
      rw [hK, hK', hL, image_image, image_image]
      refine image_congr fun q _ => ?_
      rw [PointAction.cylinderMap_squeeze]
      exact congrArg (fun y => squeeze S.surface (y, q.2)) (hff' q.1).symm)
  refine Ψ.conj.injective ?_
  rw [LinearEquiv.conj_comp, LinearEquiv.conj_comp]
  exact h1

/-- **The operator pushes links into 3-manifolds.**  For every 3-manifold `M` with boundary `S` and
framed link `K` there is a decreasing height `h > 0` such that the operator of every framed link `L`
adds to `K` the copy of `L` in the collar of the boundary of `M` at these heights: the upper parts
of `L` lie nearer to the boundary. -/
theorem exists_apply_mk_eq (p : ℕ) (A : ℂˣ) {E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (M : ExtendedBordismB E S) (K : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) :
    ∃ h : ℝ → ℝ, StrictAnti h ∧ (∀ t, 0 < h t) ∧
      ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ))
        (U : Module.End ℂ (StateSpace p A S)) (J : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
        IsCurveOperator p A S (SkeinModule.mk _ ℂ A L) U →
        (J : Set M.toBordismB.carrier) = (K : Set M.toBordismB.carrier) ∪
          (fun q : S.surface.carrier × ℝ => M.toBordismB.outCollar
            (Manifold.halfLineMk (h q.2), q.1)) '' (L : Set (S.surface.carrier × ℝ)) →
        U (StateSpace.mk p A M K) = StateSpace.mk p A M J := by
  obtain ⟨-, ε, hε, hK⟩ := (PointStateSpace.isTangle_empty_outCollar_iff M _).2 ⟨K, rfl⟩
  obtain ⟨σ, β, hβ, hg⟩ := exists_isGluing_cylinder_outCollar M hε
  have hβm : StrictMono β := strictMono_of_deriv_pos hβ.deriv_pos
  have hm := SmoothReparam.strictMono_shrink hε
  have hlt : ∀ t, 0 < 1 - β (Real.sigmoid t) := fun t =>
    sub_pos.2 (hβ.lt_one (Real.sigmoid_lt_one t))
  refine ⟨fun t => SmoothReparam.shrink ε (1 - β (Real.sigmoid t)), fun t t' htt' =>
    hm (sub_lt_sub_left (hβm (Real.sigmoid_strictMono htt')) 1), fun t =>
      (SmoothReparam.shrink_zero hε).symm.trans_lt (hm (hlt t)), fun L U J hU hJ =>
        isLinkedOperator_of_isCurveOperator hU M M K J _ _ hg ?_⟩
  have hfix : Manifold.collarTwist (Manifold.shrunkCollar M.toBordismB.outCollar ε) σ ''
      (K : Set M.toBordismB.carrier) = K := by
    refine (image_congr fun w hw => ?_).trans (image_id _)
    refine Manifold.collarTwist_of_notMem_range (fun ⟨q, hq⟩ => ?_) _
    obtain ⟨q', hq', h⟩ := Manifold.shrunkCollar_mem_image M.toBordismB.outCollar hε q
    exact BandedPoints.cableSet_empty.le ((hK q' hq').1 (h.trans hq ▸ hw))
  rw [hJ, hfix]
  refine congrArg _ ((image_congr fun q _ => ?_).trans (image_image _ (squeeze S.surface) _).symm)
  have h : cylinderDiffeomorph S.surface (squeeze S.surface q) =
      (projIcc 0 1 zero_le_one (Real.sigmoid q.2), q.1) :=
    (cylinderDiffeomorph S.surface).apply_symm_apply _
  show M.toBordismB.outCollar _ = M.toBordismB.outCollar (Manifold.halfLineMap _
    (Manifold.halfLineMk (1 - β (cylinderDiffeomorph S.surface (squeeze S.surface q)).1)),
      (cylinderDiffeomorph S.surface (squeeze S.surface q)).2)
  rw [h, projIcc_of_mem _ (Ioo_subset_Icc_self (sigmoid_mem_Ioo _)), Manifold.halfLineMap,
    Manifold.halfLineCoord_mk_of_nonneg (hlt _).le]

end Curve

section Handlebody

variable {p : ℕ} {A : ℂˣ} {S : ExtendedSurface} {g : ℕ}
  {s : HeegaardSplitting S.surface.orientation g}
  {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
    (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S) ⧸
      Subgroup.center (StateSpace p A S ≃ₗ[ℂ] StateSpace p A S)}

/-- **The vector of the handlebody with a link** exists, and there is only one where mapping
cylinders act. -/
theorem existsUnique_isHandlebodyVector (h : IsTheoryRepresentation p A S ρ)
    (s : HeegaardSplitting S.surface.orientation g) (L : FramedLink (𝓡 3) s.lower) :
    ∃! x, IsHandlebodyVector p A s L x := by
  obtain ⟨H, j, K, hj, hK⟩ := exists_firstHandlebody_link s L
  refine ⟨_, ⟨H, j, K, hj, hK, rfl⟩, ?_⟩
  rintro _ ⟨H', j', K', hj', hK', rfl⟩
  let W : ExtendedBordismB ExtendedSurface.empty S := ⟨H, 0⟩
  let W' : ExtendedBordismB ExtendedSurface.empty S := ⟨H', 0⟩
  exact mk_eq_mk_of_image_eq (H := W') (H' := W) (hasInvariantVectors h) rfl hj'.2.1
    hj'.2.2.1 hj'.2.2.2.1 hj.2.1 hj.2.2.1 hj.2.2.2.1 (hj'.2.2.2.2.1.trans hj.2.2.2.2.1.symm)
    (fun y => (hj'.2.2.2.2.2 y).trans (hj.2.2.2.2.2 y).symm) (hK'.trans hK.symm)

/-- **The skein space**: at most one linear map sends the class of every framed link of the first
handlebody to the vector of the handlebody with this link. -/
theorem eq_of_isHandlebodyVector (h : IsTheoryRepresentation p A S ρ)
    {Θ Θ' : BHMVSpace s ℂ A →ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ L, IsHandlebodyVector p A s L (Θ (BHMVSpace.ofLink s ℂ A L)))
    (hΘ' : ∀ L, IsHandlebodyVector p A s L (Θ' (BHMVSpace.ofLink s ℂ A L))) : Θ = Θ' :=
  hom_ext_ofLink s fun L => (existsUnique_isHandlebodyVector h s L).unique (hΘ L) (hΘ' L)

/-- On the skein space the operator of a framed link pushes the link into the first handlebody. -/
theorem isLinkedOperator_conj (h : IsTheoryRepresentation p A S ρ)
    {Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ L, IsHandlebodyVector p A s L (Θ (BHMVSpace.ofLink s ℂ A L)))
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)) :
    IsLinkedOperator (StateSpace.mk p A) (cylinder S)
      (squeeze S.surface '' (L : Set (S.surface.carrier × ℝ))) (Θ.conj (skeinOperator s ℂ A
        (SkeinModule.mk (thickenedOrientation S.surface.orientation) ℂ A L))) := by
  obtain ⟨H, j, ι, ε, hj, hji, hjo, hjr, hjb, hjι, hι, hε, hcol⟩ :=
    exists_handlebody_isInside s S.surface S.surface.orientation.preserves_diffeomorph_refl
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  obtain ⟨K, hK⟩ := exists_coe_eq_squeeze L
  obtain ⟨B, hB⟩ := exists_isLinkOperator (hasInvariantVectors h) (cylinder S) K
  let W : ExtendedBordismB ExtendedSurface.empty S := ⟨H, 0⟩
  have hΘ' : ∀ L : FramedLink (𝓡 3) s.lower, (Θ.trans Ψ).toLinearMap (BHMVSpace.ofLink s ℂ A L) =
      PointStateSpace.mk p A ⟨⟨ExtendedSurface.empty, inferInstance⟩, W,
        (L.map ι : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
        (PointStateSpace.isTangle_empty_outCollar_iff W _).2 ⟨_, rfl⟩⟩ := fun L => by
    refine (congrArg Ψ ((existsUnique_isHandlebodyVector h s L).unique (hΘ L) ⟨H, j, L.map ι,
      ⟨S.surface.orientation.preserves_diffeomorph_refl, hj, hji, hjo, hjr, hjb⟩, ?_, rfl⟩)).trans
        (hΨ _ _ W _)
    rw [FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves, image_image]
    exact image_congr fun y _ => hjι y
  have h1 := comp_skeinOperator_of_isLinkOperator s
    (e := Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) hε (H := W) hι hcol hΘ' (K := L) (by
      rw [hK]
      exact congrArg _ (image_id _).symm) hB
  have h2 : Ψ.conj (Θ.conj (skeinOperator s ℂ A
      (SkeinModule.mk (thickenedOrientation S.surface.orientation) ℂ A L))) = B := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨w, rfl⟩ := (Θ.trans Ψ).surjective x
    refine Eq.trans ?_ (LinearMap.congr_fun h1 w)
    simp [LinearEquiv.conj_apply]
  rw [isLinkedOperator_iff hΨ hK, h2]
  exact hB

/-- **The curve operators on the skein space**: a skein acts by pushing it into the first handlebody
from the collar of the boundary. -/
theorem isCurveOperator_iff_eq_conj (h : IsTheoryRepresentation p A S ρ)
    {Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ L, IsHandlebodyVector p A s L (Θ (BHMVSpace.ofLink s ℂ A L)))
    {f : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A}
    {U : Module.End ℂ (StateSpace p A S)} :
    IsCurveOperator p A S f U ↔ U = Θ.conj (skeinOperator s ℂ A f) := by
  obtain ⟨R, hR⟩ := s.exists_algHom_skeinOperator ℂ A
  have hR' : ∀ f, ((Θ.conjAlgEquiv ℂ).toAlgHom.comp R) f = Θ.conj (skeinOperator s ℂ A f) :=
    fun f => congrArg Θ.conj (hR f)
  exact hR' f ▸ isCurveOperator_iff h.1 h.2.1 fun L => hR' _ ▸ isLinkedOperator_conj h hΘ L

/-- **The operators of `SU(2)` in skein form**: at the root of unity `-exp(iπ/(2k))` the operator of
a skein with Laurent polynomial coefficients is `QuantumRep.curveOperator`. -/
theorem isCurveOperator_curveOperator {k : ℕ}
    {ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (StateSpace p (levelRoot k) S ≃ₗ[ℂ] StateSpace p (levelRoot k) S) ⧸
        Subgroup.center (StateSpace p (levelRoot k) S ≃ₗ[ℂ] StateSpace p (levelRoot k) S)}
    (h : IsTheoryRepresentation p (levelRoot k) S ρ)
    {Θ : BHMVSpace s ℂ (levelRoot k) ≃ₗ[ℂ] StateSpace p (levelRoot k) S}
    (hΘ : ∀ L, IsHandlebodyVector p (levelRoot k) s L (Θ (BHMVSpace.ofLink s ℂ (levelRoot k) L)))
    (f : SkeinModule (thickenedOrientation S.surface.orientation) ℂ[T;T⁻¹] laurentVariable) :
    IsCurveOperator p (levelRoot k) S
      (SkeinModule.specialize (thickenedOrientation S.surface.orientation) (levelRoot k) f)
      (Θ.conj (QuantumRep.curveOperator s k f)) :=
  (isCurveOperator_iff_eq_conj h hΘ).2 rfl

open QuantumRep in
/-- **The representation on the space of operators.**  The elements of `QuantumRep.OperatorSpace`
act on `V_p(S)`, the class of a framed link by its curve operator.  For `SU(2)` the lifts of the
representation conjugate the action of an element to that of its image under the representation
`QuantumRep.bhmvRep` on this space. -/
theorem exists_linearMap_bhmvRep {k : ℕ} (hA : IsPrimitiveRoot A (4 * k))
    (h : IsTheoryRepresentation p A S ρ) {Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ L, IsHandlebodyVector p A s L (Θ (BHMVSpace.ofLink s ℂ A L))) :
    ∃ Φ : OperatorSpace S.surface.orientation ∅ A 0 0 →ₗ[ℂ] Module.End ℂ (StateSpace p A S),
      (∀ K (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)),
        (L : Set (S.surface.carrier × ℝ)) = shadow K →
          IsCurveOperator p A S (SkeinModule.mk _ ℂ A L)
            (Φ (OperatorSpace.mk S.surface.orientation ∅ A 0 0 K))) ∧
      ∀ φ T, QuotientGroup.mk T = ρ φ → ∀ x, T.toLinearMap ∘ₗ Φ x =
        Φ (bhmvRep S.surface.orientation k ⟨A, hA⟩ φ x) ∘ₗ T.toLinearMap := by
  obtain ⟨Φ, hΦ⟩ := s.exists_linearMap_operatorSpace A 0 0
  have hΦ' : ∀ K (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)),
      (L : Set (S.surface.carrier × ℝ)) = shadow K →
        IsCurveOperator p A S (SkeinModule.mk _ ℂ A L)
          (Θ.conj (Φ (OperatorSpace.mk S.surface.orientation ∅ A 0 0 K))) :=
    fun K L hL => hΦ K L hL ▸ (isCurveOperator_iff_eq_conj h hΘ).2 rfl
  refine ⟨Θ.conj.toLinearMap ∘ₗ Φ, hΦ', fun φ T hT x => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  have hs := span_range_operatorSpace_mk S.surface.orientation ∅ A 0 0
  induction hs ▸ Submodule.mem_top (x := x) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, rfl⟩ := hx
    obtain ⟨K', hK'⟩ := exists_shadow_eq_image f.2 K
    obtain ⟨L, hL⟩ := exists_coe_eq_shadow (o := S.surface.orientation) K
    obtain ⟨L', hL'⟩ := exists_coe_eq_shadow (o := S.surface.orientation) K'
    rw [show bhmvRep S.surface.orientation k ⟨A, hA⟩ (QuotientGroup.mk f) _ = _ from
      rep_mk_of_shadow (preservesColours_empty 0 _) f rfl hK']
    exact comp_eq_comp h hT (by rw [hL', hK', hL]) (hΦ' K L hL) (hΦ' K' L' hL')
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, hx]

end Handlebody

end

end ComparisonTheorems.QuantumRepresentationSanity
