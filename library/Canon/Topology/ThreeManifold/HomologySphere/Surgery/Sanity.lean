import Canon.Topology.ThreeManifold.HomologySphere.Surgery
import Canon.Lemmas.Knot.UnknotLinkingMatrix
import Canon.Models.FramedUnlink
import Canon.Models.FramedUnlinkSigned
import Canon.Models.RoundSphereHomology
import Canon.Manifold3.HomologySphere.Sanity
import Canon.HomologySphere.HomeoClass.Sanity
import Canon.Lemmas.Topology.ManifoldGraph.OrientationAgreement

/-!
# Tests for integral homology spheres and admissible framed links

The round three-sphere is an integral homology sphere, the underlying space of each one is an
integral homology sphere in the sense of `Manifold3`, and so none is a three-torus.  With its
orientation each gives an element of the set `HomologySphere.HomeoClass` of integral homology
spheres up to orientation-preserving homeomorphism, every element arises, and two give the same
one exactly when such a homeomorphism exists between them.  The opposite orientations give one
element at the round sphere, and the Poincaré sphere gives another.

The empty link, the round unknots of framings `+1` and `-1`, and the split unlinks with framings
`(+1, +1)` and `(+1, -1)` are admissible; the flat unknot, of framing `0`, is not. A linking matrix that witnesses admissibility
is diagonal with entries `±1`, so it is its own inverse and its determinant is a unit.
-/

namespace HomologySphereSurgerySanity

open scoped Manifold in
/-- The underlying manifold of an integral homology sphere is an integral homology sphere in the
sense of `Manifold3`: closed, connected, of dimension three, with trivial first homology. -/
theorem isIntegralHomologySphere_carrier (X : IntegralHomologySphere) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) X.carrier := by
  refine ⟨finrank_euclideanSpace_fin, X.t2Space, X.compactSpace, inferInstance, X.connectedSpace,
    ?_⟩
  exact ModuleCat.subsingleton_of_isZero
    ((((SmallChains.cyclesBound_iff_isZero X.carrier 0).1 X.h₁)).of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
        ULift.moduleEquiv.toModuleIso).app (TopCat.of X.carrier)))

open scoped Manifold in
/-- An integral homology sphere as a closed oriented manifold: the same manifold, with the same
orientation of every tangent space. -/
noncomputable def toClosedOriented (X : IntegralHomologySphere) :
    BordismB.ClosedOrientedManifold 3 :=
  { carrier := X.carrier
    orientation := ((ManifoldOrientation.exists_toFun_eq_iff (I := 𝓡 3) X.orientation.toFun).1
      ⟨X.orientation, rfl⟩).choose }

open scoped Manifold in
theorem toClosedOriented_toFun (X : IntegralHomologySphere) :
    (toClosedOriented X).orientation.toFun = X.orientation.toFun :=
  ((ManifoldOrientation.exists_toFun_eq_iff (I := 𝓡 3) X.orientation.toFun).1
    ⟨X.orientation, rfl⟩).choose_spec

open scoped Manifold in
/-- The element of the set of integral homology spheres that `X` gives. -/
noncomputable def classOf (X : IntegralHomologySphere) : HomologySphere.HomeoClass :=
  .mk (toClosedOriented X) (isIntegralHomologySphere_carrier X)

/-- Two integral homology spheres give the same element exactly when an orientation-preserving
homeomorphism carries one onto the other. -/
theorem classOf_eq_iff (X Y : IntegralHomologySphere) : classOf X = classOf Y ↔
    ∃ f : X.carrier ≃ₜ Y.carrier, (toClosedOriented X).orientation.HomeomorphPreserves
      (toClosedOriented Y).orientation f :=
  HomologySphere.HomeoClassSanity.mk_eq_mk_iff (toClosedOriented X) (toClosedOriented Y) _ _

open scoped Manifold in
/-- A closed oriented 3-manifold that is an integral homology sphere in the sense of `Manifold3`
is one here, with its own orientation. -/
theorem exists_toClosedOriented_eq (M : BordismB.ClosedOrientedManifold 3)
    (h : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier) :
    ∃ X : IntegralHomologySphere, toClosedOriented X = M := by
  obtain ⟨o, ho⟩ := (ManifoldOrientation.exists_toFun_eq_iff (I := 𝓡 3) M.orientation.toFun).2
    ⟨M.orientation, rfl⟩
  have := h.2.2.2.2.1
  have : Subsingleton (AlgebraicTopology.singularHomology ℤ 1 M.carrier) := h.2.2.2.2.2
  have h₁ : SmallChains.CyclesBound M.carrier 0 := (SmallChains.cyclesBound_iff_isZero M.carrier 0).2
    ((ModuleCat.isZero_of_subsingleton (AlgebraicTopology.singularHomology ℤ 1 M.carrier)).of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
        ULift.moduleEquiv.toModuleIso.symm).app (TopCat.of M.carrier)))
  refine ⟨{ carrier := M.carrier, orientation := o, h₁ := h₁ }, ?_⟩
  obtain ⟨C, ⟨f, hf⟩⟩ := M
  unfold toClosedOriented
  congr 1
  exact Manifold.Orientation.ext fun x => congrFun ((Classical.choose_spec ((ManifoldOrientation.exists_toFun_eq_iff (I := 𝓡 3) o.toFun).1 ⟨o, rfl⟩)).trans ho) x

/-- Every element of the set of integral homology spheres is the class of one. -/
theorem classOf_surjective : Function.Surjective classOf := by
  intro x
  obtain ⟨M, h, rfl⟩ := HomologySphere.HomeoClassSanity.exists_mk_eq x
  obtain ⟨X, rfl⟩ := exists_toClosedOriented_eq M h
  exact ⟨X, rfl⟩

open scoped Manifold in
/-- The set has at least two elements that come from integral homology spheres here: the round
sphere, whichever its orientation, and the Poincaré sphere. -/
theorem exists_classOf_ne :
    ∃ X Y : IntegralHomologySphere, X.carrier = Manifold3.PoincareSphere ∧
      Y.carrier = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ classOf X ≠ classOf Y := by
  obtain ⟨⟨o⟩, hne⟩ := HomologySphere.HomeoClassSanity.mk_poincareSphere_ne_mk_sphere
  obtain ⟨X, hX⟩ := exists_toClosedOriented_eq { carrier := Manifold3.PoincareSphere, orientation := o }
    HomologySphere.HomeoClassSanity.isIntegralHomologySphere_poincareSphere
  obtain ⟨Y, hY⟩ := exists_toClosedOriented_eq HomologySphere.HomeoClassSanity.sphere
    HomologySphere.HomeoClassSanity.isIntegralHomologySphere_sphere
  refine ⟨X, Y, congrArg BordismB.ClosedOrientedManifold.carrier hX,
    congrArg BordismB.ClosedOrientedManifold.carrier hY, fun e => hne o ?_⟩
  unfold classOf at e
  simp only [hX, hY] at e
  exact e

/-- The round three-sphere, with its orientation, is an integral homology sphere. -/
theorem exists_threeSphere : ∃ X : IntegralHomologySphere, X.carrier = ThreeSphere.S3 :=
  ⟨RoundSphereHomology.threeSphere, rfl⟩

/-- The three-torus is no integral homology sphere: its first homology is not trivial. -/
theorem isEmpty_homeomorph_torus (X : IntegralHomologySphere) :
    IsEmpty (X.carrier ≃ₜ Circle × Circle × Circle) :=
  ⟨fun e => FundamentalGroup.not_subsingleton_abelianization_circle_prod 1
    ((1, 1) : Circle × Circle) (by
    have h := (FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph e
      (e.symm (1, (1, 1)))).1 ((isIntegralHomologySphere_carrier X).subsingleton_abelianization _)
    rwa [e.apply_symm_apply] at h)⟩

/-- The empty framed link is admissible: its linking matrix has no entries. -/
theorem isAdmissible_empty : (FramedLink.empty (ℝ × ℝ × ℝ)).IsAdmissible :=
  ⟨0, ⟨fun k => k.elim, fun j => j.elim⟩, fun j => j.elim, fun k => k.elim⟩

open scoped Classical in
/-- An admissible link has a linking matrix that squares to the identity, so that the surgery
gives a homology sphere: its determinant is `±1`. -/
theorem exists_isLinkingMatrix_mul_self {L : FramedLink (ℝ × ℝ × ℝ)} (h : L.IsAdmissible) :
    ∃ Λ : Matrix L.ι L.ι ℤ, L.IsLinkingMatrix Λ ∧ Λ * Λ = 1 ∧ IsUnit Λ.det := by
  obtain ⟨Λ, h1, h2, h3⟩ := h
  have hΛ : Λ = Matrix.diagonal fun k => Λ k k := by
    ext j k
    by_cases e : j = k
    · subst e; simp
    · simp [e, h2 j k e]
  have h4 : Λ * Λ = 1 := by
    rw [hΛ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k => by rcases h3 k with e | e <;> simp [e])
  exact ⟨Λ, h1, h4, (Λ.isUnit_iff_isUnit_det).1 ⟨⟨Λ, Λ, h4, h4⟩, rfl⟩⟩

/-- The `+1`-framed unknot, a link of one component, is admissible. -/
theorem isAdmissible_liftedUnknot : SlabUnknotModel.liftedUnknot.IsAdmissible :=
  ⟨fun _ _ => 1, ⟨FramedUnlink.isFramingNumber_liftedUnknot,
      fun j k hjk => (hjk (Subsingleton.elim (α := Unit) j k)).elim⟩,
    fun j k hjk => (hjk (Subsingleton.elim (α := Unit) j k)).elim, fun _ => Or.inl rfl⟩

/-- The split unlink of two `+1`-framed unknots is admissible. -/
theorem isAdmissible_splitPair : FramedUnlink.splitPair.IsAdmissible := by
  classical
  exact ⟨1, FramedUnlink.isLinkingMatrix_splitPair, fun _ _ h => Matrix.one_apply_ne h,
    fun k => Or.inl (Matrix.one_apply_eq k)⟩

/-- The `-1`-framed unknot is admissible. -/
theorem isAdmissible_negativeUnknot : FramedUnlink.negativeUnknot.IsAdmissible :=
  ⟨fun _ _ => -1, ⟨FramedUnlink.isFramingNumber_negativeUnknot,
      fun j k hjk => (hjk (Subsingleton.elim (α := Unit) j k)).elim⟩,
    fun j k hjk => (hjk (Subsingleton.elim (α := Unit) j k)).elim, fun _ => Or.inr rfl⟩

open scoped Classical in
/-- A link with framings of both signs is admissible: the split unlink of framings `1` and
`-1`. -/
theorem isAdmissible_mixedPair : FramedUnlink.mixedPair.IsAdmissible :=
  ⟨_, FramedUnlink.isLinkingMatrix_mixedPair, fun _ _ h => Matrix.diagonal_apply_ne _ h, fun k => by
    rw [Matrix.diagonal_apply_eq]
    cases k
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- An admissible link may have several components, all of whose linking numbers vanish: the split
unlink of two `+1`-framed unknots. -/
theorem exists_isAdmissible_linking_zero :
    ∃ L : FramedLink (ℝ × ℝ × ℝ), L.IsAdmissible ∧ (∃ j k : L.ι, j ≠ k) ∧
      ∀ Λ, L.IsLinkingMatrix Λ → ∀ j k, j ≠ k → Λ j k = 0 :=
  ⟨_, isAdmissible_splitPair, ⟨false, true, Bool.false_ne_true⟩,
    fun _ hΛ _ _ h => FramedUnlink.isLinkingMatrix_splitPair_apply hΛ h⟩

/-- The flat round unknot has framing number `0` alone, so it is not admissible. -/
theorem not_isAdmissible_unknot : ¬ FramedLink.unknot.IsAdmissible := by
  rintro ⟨Λ, hΛ, -, h⟩
  have h0 := FramedUnlink.isFramingNumber_eq_zero_of_planar (L := FramedLink.unknot) (k := ())
    (fun p => by
      change (FramedLink.unknot.toFun () (_, FramedLink.band p.2, _)).2.2 = 0
      simp [FramedLink.unknot, SolidTorus.toEuclidean, SolidTorus.core]) (hΛ.1 ())
  rcases h () with h1 | h1 <;> omega

end HomologySphereSurgerySanity
