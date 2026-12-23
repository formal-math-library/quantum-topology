import Canon.Published3.Hennings.FullTwistInvariant
import Canon.Published3.Tangle.SignFramedClosure.Sanity
import Canon.Hennings.BottomTangle
import Canon.Lemmas.Export.FiniteType.PureClosureSurgery
import Canon.Lemmas.FundamentalGroup.Abelianization
import Canon.Lemmas.Hennings.TwistFormValue
import Canon.Lemmas.Hopf.UniversalInvariantMoves
import Canon.Lemmas.Hopf.UniversalInvariantOne
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Lemmas.Kirby.SurgeryUnique
import Canon.Lemmas.Links3.Diagram.ClosureLinkingMatrix

/-!
# Tests for the invariant of integral homology spheres given by full twist forms

* A manifold with a value is an integral homology sphere, so `S¹ × S²` has none; and manifolds
  related by an orientation-preserving diffeomorphism have the same values.
* The 3-sphere has the value `1`.
* On a factorizable ribbon Hopf algebra of finite dimension over a field every value is one of the
  Hennings invariant for a left integral.
* For `R = 1 ⊗ 1` and `v = 1` every value is `1`.
* No manifold has a value when one of the forms does not send `1` to `1`.
-/

namespace Published3.FullTwistInvariantSanity

open TensorProduct Diagram Diagram.Sliced BottomWord Metric
open scoped Manifold ContDiff

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {R : A ⊗[k] A} {v : A} {Tp Tm : A →ₗ[k] k} {x : k}

/-- The 3-sphere has the value `1`. -/
theorem sphere_one (h : Hopf.IsFullTwistForms k R v Tp Tm) :
    IsFullTwistInvariant k R v Tp Tm (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) 1 := by
  have hK : IsSignFramedClosure (trivial 1) 1 ⟨Knot.unknot.toSphere, fun _ => 1⟩ :=
    (SignFramedClosureSanity.isSignFramedClosure_trivial_one_iff 1 _).2
      ⟨Knot.Link.IsotopicB.refl _, rfl⟩
  exact ⟨h, 1, trivial 1, 1, _, hK, SignFramedClosureSanity.isSurgery_sphere_trivial_one hK,
    h.twistFormInvariant_trivial_one _⟩

/-- The linking matrix of the framed link of a bottom tangle and of signs has the signs on the
diagonal and `0` elsewhere. -/
private theorem linkingMatrix_eq {n : ℕ} {w : List (List Elementary)} {ε : Fin n → ℤˣ}
    {K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsSignFramedClosure w ε K) :
    K.toLink.linkingMatrix K.framing = Matrix.diagonal fun i => (ε i : ℤ) := by
  obtain ⟨h0, L, hL, rfl⟩ := h
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Knot.Link.linkingMatrix_apply_self, Matrix.diagonal_apply_eq]
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij, Matrix.diagonal_apply_ne _ hij,
      ← Knot.Link.linkingMatrix_apply_of_ne _ L.framing hij, hL.linkingMatrix_eq]
    exact congrFun (congrFun h0 i) j

/-- A manifold with a value is an integral homology sphere. -/
theorem isIntegralHomologySphere [BoundarylessManifold I M]
    (h : IsFullTwistInvariant k R v Tp Tm M o x) : Manifold3.IsIntegralHomologySphere I M := by
  obtain ⟨-, n, w, ε, K, hK, hs, -⟩ := h
  obtain ⟨N, hN, hs'⟩ := Export.exists_homologySphere_isSurgery_of_isUnit_det K (by
    rw [linkingMatrix_eq hK, Matrix.det_diagonal]
    exact_mod_cast (∏ i, ε i).isUnit)
  obtain ⟨e⟩ := hs.nonempty_homeomorph hs'
  have h1 : ConnectedSpace N.carrier := hN.2.2.2.2.1
  have h2 : PathConnectedSpace N.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N.carrier
  have h3 : PathConnectedSpace M := e.symm.surjective.pathConnectedSpace e.symm.continuous
  obtain ⟨y⟩ := hs.nonempty
  exact ⟨hs.finrank_eq, e.symm.t2Space, hs.compactSpace, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv y).2
      ((FundamentalGroup.subsingleton_abelianization_iff_of_homeomorph e y).2
        ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv (e y)).1 hN.2.2.2.2.2))⟩

/-- The product `S¹ × S²` has no value. -/
theorem not_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsFullTwistInvariant k R v Tp Tm (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o x := by
  intro h
  have h1 := isIntegralHomologySphere h
  have h2 : ConnectedSpace (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := h1.2.2.2.2.1
  have h3 := ChartedSpace.pathConnectedSpace_of_modelWithCorners ((𝓡 1).prod (𝓡 2))
    (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨z⟩ := h2.toNonempty
  exact FundamentalGroup.not_subsingleton_abelianization_circle_prod z.1 z.2
    ((Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv z).1 h1.2.2.2.2.2)

/-- Manifolds related by an orientation-preserving diffeomorphism have the same values. -/
theorem of_diffeomorphic {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' ∞ N] {o' : Manifold.Orientation I' N}
    (h : IsFullTwistInvariant k R v Tp Tm M o x) (hd : o.Diffeomorphic o') :
    IsFullTwistInvariant k R v Tp Tm N o' x := by
  obtain ⟨hT, n, w, ε, K, hK, hs, hx⟩ := h
  exact ⟨hT, n, w, ε, K, hK, hs.of_diffeomorphic hd, hx⟩

/-- On a factorizable ribbon Hopf algebra of finite dimension over a field, every value is a value
of the Hennings invariant for any left integral other than `0`. -/
theorem isBottomTangleInvariant {F B : Type*} [Field F] [Ring B] [HopfAlgebra F B]
    [Module.Finite F B] {R : B ⊗[F] B} {v : B} {Tp Tm : B →ₗ[F] F} {x : F}
    (hR : Hopf.IsFactorizable F R) {χ : B →ₗ[F] F} (hχ : Hopf.IsLeftIntegralOn F χ) (h0 : χ ≠ 0)
    (h : IsFullTwistInvariant F R v Tp Tm M o x) :
    Hennings.IsBottomTangleInvariant F R v χ M o x := by
  obtain ⟨hT, n, w, ε, K, ⟨hw, L, hL, rfl⟩, hs, hx⟩ := h
  have hv := hT.isRibbonElement
  obtain ⟨h1, h2, -, T, -, -, -, h3, h4⟩ :=
    Hennings.exists_claspForm_twistFormInvariant_eq_surgeryValue F B R v hv hR χ hχ h0
  obtain ⟨rfl, rfl⟩ := h3 Tp Tm hT
  exact ⟨⟨hv, hv.isAdInvariant_of_isLeftIntegralOn hR hχ, hχ, h1.isUnit, h2.isUnit⟩, n, w, _,
    ⟨fun i => congrFun (congrFun hw i) i, L, hL, hs⟩, (h4 n w ε hw).symm.trans hx⟩

/-- For `R = 1 ⊗ 1` and `v = 1` every value is `1`. -/
theorem eq_one (h : IsFullTwistInvariant k 1 1 Tp Tm M o x) : x = 1 := by
  obtain ⟨hT, n, w, ε, K, ⟨-, L, hL, -⟩, -, rfl⟩ := h
  rw [Hopf.twistFormInvariant, Hopf.universalInvariant_one_one hL.1, Hopf.piTensorForm_one]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs
  exacts [hT.apply_one.1, hT.apply_one.2]

/-- If some manifold has a value, both forms send `1` to `1`. -/
theorem apply_one (h : IsFullTwistInvariant k R v Tp Tm M o x) : Tp 1 = 1 ∧ Tm 1 = 1 :=
  h.1.apply_one

end Published3.FullTwistInvariantSanity
