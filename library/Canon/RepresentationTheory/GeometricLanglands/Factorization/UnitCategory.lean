import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.LaxUnital
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularEdges
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

universe w u

open CategoryTheory Simplicial

namespace ComplementaryLemmas

open InfinityCat SSet

/-- The finite families of nonempty sets, with the morphisms that join disjoint sets and forget
members. -/
def PointFamily.disjointUnions (P : Type u) : (nerve (PointFamily P)).Subcomplex :=
  edgeSubcomplex _ {e | IsUnionEdge e ∧ ∀ i, ((ComposableArrows.left e).set i).Nonempty}

end ComplementaryLemmas

namespace SSet

open ComplementaryLemmas InfinityCat

variable {P : Type u} {V : PresentableBase.{w, u}}

variable (P V) in
/-- A (non-unital) *factorization category* over `V`, on the discrete Ran space of the set `P`: an
infinity-category `C_S` over `V` for each nonempty finite subset `S` of `P`, with equivalences
`C_S ⊗ C_T ≃ C_{S ∪ T}` for disjoint `S` and `T` that are commutative and associative in all
degrees.  It is a map of the finite families of such subsets to the operad of presentable
infinity-categories over `V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §17.1, unnumbered, prose.
Catalogue: rt-def-factorization-category-2. -/
structure FactorizationCategory where
  /-- The map of the families. -/
  toMap : SSet.uliftFunctor.{u + 1, u}.obj (PointFamily.disjointUnions P : SSet.{u}) ⟶
    (commutativeModulesOver PrLTensor.proj V : SSet.{u + 1})
  /-- A family goes to a family with the same indices. -/
  toMap_proj : toMap ≫ commutativeModulesOver.proj PrLTensor.proj V =
    SSet.uliftFunctor.{u + 1, u}.map ((PointFamily.disjointUnions P).ι ≫ PointFamily.toNFin P) ≫
      NFin.ofULift
  /-- The value at a union of disjoint sets is the tensor product of the values at the sets, and the
  members of the value at a family are the values at its members. -/
  isCoCartesianEdge (e : (PointFamily.disjointUnions P : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj V) (toMap.app _ ⟨e⟩)

/-- The factorization category that underlies a unital one.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §17.1, unnumbered, prose.
Catalogue: rt-def-factorization-category-2. -/
noncomputable def UnitalFactorizationCategory.toFactorizationCategory
    (C : UnitalFactorizationCategory P V) : FactorizationCategory P V where
  toMap := SSet.uliftFunctor.{u + 1, u}.map (PointFamily.disjointUnions P).ι ≫ C.toMap
  toMap_proj := by rw [Category.assoc, C.toMap_proj, Functor.map_comp, Category.assoc]
  isCoCartesianEdge e := C.isCoCartesianEdge_of_isUnionEdge e.1
    (edge_mem_of_mem_edgeSubcomplex (X := nerve (PointFamily P)) e.2).1

/-- The *unit factorization category* `Vect` (the unit `QCoh(Ran)` of `FactCat(X)`): the constant
family at `V`.  That it is one, and not only a lax one, needs the tensor product over `V`, which is
assumed to exist.
See more: GLC II (Kac–Moody localization and the FLE), §B.11.2.
Catalogue: rt-def-unit-factorization-category-vect. -/
noncomputable def UnitalFactorizationCategory.vect (P : Type u)
    [IsSymmetricMonoidal PrLTensor.proj.{w, u}]
    (h : IsCoCartesianFibration (commutativeModulesOver.proj PrLTensor.proj V)) :
    UnitalFactorizationCategory P V where
  toLaxFactorizationCategory := .vect P V
  isCoCartesianEdge_of_isUnionEdge _ _ :=
    commutativeModulesOver.isCoCartesianEdge_regularAlgebra V h _

/-- The *vacuum functor* `Vac_C : Vect → C` of a unital factorization category `C`: a strictly
unital functor.  It is the identity of `V` at the empty set, and so carries the unit `k` of `V` to
the unit of `C`, and `v` to `v · 1` for every set.
See more: GLC II (Kac–Moody localization and the FLE), §C.11.8.
Catalogue: rt-con-canonical-strictly-unital-functor-vac-vect. -/
structure VacuumFunctor (C : LaxFactorizationCategory P V) extends
    LaxUnitalFunctor (.vect P V) C where
  isStrictlyUnital : toLaxUnitalFunctor.IsStrictlyUnital

/-- `x` is *eventually coconnective*: `x ∈ C^{≥ -n}` for some `n` (cohomological).
See more: GLC II (Kac–Moody localization and the FLE), §J.3.3.
Catalogue: rt-def-category-renormalizations-factorization-category. -/
def TStructure.IsEventuallyCoconnective {X : SSet.{u}} (t : X.TStructure) (x : X _⦋0⦌) : Prop :=
  ∃ n : ℤ, t.ge (-n) x

variable (P V) in
/-- An object of `A''`, a *renormalization* `Φ : C^ren → C` in `A'` (left t-exact lax unital):
each `Φ_S` restricts to an equivalence `(C^ren_S)^+ ≃ C_S^+` of eventually coconnective parts
(a homotopy inverse), and each `C^ren_S` is compactly generated with compacts in `(C^ren_S)^+`.
See more: GLC II (Kac–Moody localization and the FLE), §J.3.3.
Catalogue: rt-def-category-renormalizations-factorization-category. -/
structure RenormalizationPair [DecidableEq P] where
  ren : TStructuredFactorizationCategory P V
  base : TStructuredFactorizationCategory P V
  functor : LaxUnitalFunctor ren.toLaxFactorizationCategory base.toLaxFactorizationCategory
  isLeftTExact : functor.IsLeftTExact
  equiv (S : Finset P) :
    ∃ (F : (fullSubcomplex _ (ren.tStructure S).IsEventuallyCoconnective : SSet.{u}) ⟶
        fullSubcomplex _ (base.tStructure S).IsEventuallyCoconnective)
      (G : (fullSubcomplex _ (base.tStructure S).IsEventuallyCoconnective : SSet.{u}) ⟶
        fullSubcomplex _ (ren.tStructure S).IsEventuallyCoconnective),
      F ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (functor.app S).hom ∧
      (∃ H : Homotopy (F ≫ G) (𝟙 _), H.ComponentwiseInvertible) ∧
      ∃ H : Homotopy (G ≫ F) (𝟙 _), H.ComponentwiseInvertible
  compactlyGenerated (S : Finset P) : SSet.IsCompactlyGenerated.{w} (ren.obj S).obj
  compact_eventuallyCoconnective (S : Finset P) (c : (ren.obj S).obj _⦋0⦌) :
    IsCompactObject.{w} c → (ren.tStructure S).IsEventuallyCoconnective c

/-- The properties of pushforward along an open embedding, for arbitrary unital
factorization categories `C₁`, `C₂`: a strictly unital functor `ι_* : C₁ → C₂` that has a
factorization left adjoint `ι^*` and is fully faithful, so that the counit `ι^* ι_* → id` is an
equivalence.
See more: GLC III (compatibility with parabolic induction), §A.3.4, formula (A.6).
Catalogue: rt-con-factorization-functor-indcoh-arc-version-loop-version-indcoh. -/
structure ArcToLoopPushforward (C₁ C₂ : LaxFactorizationCategory P V) extends
    LaxUnitalFunctor C₁ C₂ where
  isStrictlyUnital : toLaxUnitalFunctor.IsStrictlyUnital
  exists_leftAdjoint : ∃ Φ : FactorizationFunctor C₂ C₁, IsRelativeLeftAdjoint
    (C := ⟨C₂.unions, inferInstance⟩) (D := ⟨C₁.unions, inferInstance⟩)
    (C₂.unions.ι ≫ C₂.proj) (C₁.unions.ι ≫ C₁.proj)
    (ObjectProperty.homMk toLaxUnitalFunctor.toFactorizationFunctor.toMap)
    (ObjectProperty.homMk Φ.toMap)
  isFullyFaithful (S : Finset P) : IsFullyFaithful (toLaxUnitalFunctor.app S).hom

/-- A factorization functor `C₁ → C₂` intertwining two arc-to-loop pushforwards
`ι₁ : C₀ → C₁`, `ι₂ : C₀ → C₂` (`ι₁ ≫ Φ ≃ ι₂`), the characterising property of the comparison
functor (A.7) `'IndCoh_*(L_∇(Ǧ/Ň_P^-)) → IndCoh_*(L_∇(Ǧ/Ň_P^-))`.
See more: GLC III (compatibility with parabolic induction), §A.3.5, formula (A.7).
Catalogue: rt-con-comparison-functor-between-two-constructions-indcoh. -/
structure IndCohComparison {C₀ C₁ C₂ : LaxFactorizationCategory P V}
    (ι₁ : ArcToLoopPushforward C₀ C₁) (ι₂ : ArcToLoopPushforward C₀ C₂) extends
    FactorizationFunctor C₁ C₂ where
  compat : AreNaturallyEquivalentOver (C₂.unions.ι ≫ C₂.proj)
    (ι₁.toFactorizationFunctor.toMap ≫ toMap) ι₂.toFactorizationFunctor.toMap

end SSet

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- A *linear hyperkähler structure* on `V` (the flat model of the Hitchin space): a
positive symmetric `g` and `g`-orthogonal `I`, `J`, `K = IJ` with `I² = J² = -1`, `JI = -IJ`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.3, unnumbered.
Catalogue: rt-def-canonical-coisotropic-brane. -/
structure LinearHyperkahler (V : Type u) [AddCommGroup V] [Module ℝ V] where
  metric : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  metric_symm (u v : V) : metric u v = metric v u
  metric_pos (u : V) : u ≠ 0 → 0 < metric u u
  I : V →ₗ[ℝ] V
  J : V →ₗ[ℝ] V
  I_sq : I ∘ₗ I = -LinearMap.id
  J_sq : J ∘ₗ J = -LinearMap.id
  anticomm : J ∘ₗ I = -(I ∘ₗ J)
  isometry_I (u v : V) : metric (I u) (I v) = metric u v
  isometry_J (u v : V) : metric (J u) (J v) = metric u v

/-- A *space-filling coisotropic A-brane* on the symplectic `(V, ω)` (`ω` alternating and
nondegenerate): the line bundle `V × ℂ` with connection `d + iA`, `A(v)(u)` linear in the point
`v`, curvature `F(u, v) = A(u)(v) - A(v)(u)`, and `ω⁻¹F` a complex structure (Kapustin–Orlov).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.3, unnumbered.
Catalogue: rt-def-canonical-coisotropic-brane. -/
structure SpaceFillingCoisotropicBrane (ω : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) where
  isAlt : ω.IsAlt
  separatingLeft : ω.SeparatingLeft
  connection : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  coisotropic : ∃ I : V →ₗ[ℝ] V, (∀ u v, ω (I u) v = connection u v - connection v u) ∧
    I ∘ₗ I = -LinearMap.id

/-- The *canonical coisotropic brane* `B_cc` of the A-model for `ω_K = g(K·, ·)`, `K = IJ`: the
connection `A = ½ ω_J` of curvature `ω_J = g(J·, ·)`, so `ω_K⁻¹ ω_J = I`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §1.3, unnumbered.
Catalogue: rt-def-canonical-coisotropic-brane. -/
noncomputable def LinearHyperkahler.canonicalCoisotropicBrane (H : LinearHyperkahler V) :
    SpaceFillingCoisotropicBrane (H.metric ∘ₗ (H.I ∘ₗ H.J)) where
  isAlt u := by
    have hI : H.I (H.I u) = -u := by
      rw [← LinearMap.comp_apply, H.I_sq, LinearMap.neg_apply, LinearMap.id_apply]
    have hJ : H.J (H.J u) = -u := by
      rw [← LinearMap.comp_apply, H.J_sq, LinearMap.neg_apply, LinearMap.id_apply]
    have hJI : H.J (H.I u) = -H.I (H.J u) := by
      rw [← LinearMap.comp_apply, H.anticomm, LinearMap.neg_apply, LinearMap.comp_apply]
    have e1 := H.isometry_I (H.J u) (H.I u)
    have e2 := H.isometry_J (H.J u) (H.I u)
    rw [hI, map_neg] at e1
    rw [hJ, hJI, map_neg, map_neg, LinearMap.neg_apply, neg_neg] at e2
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    linarith [H.metric_symm u (H.I (H.J u))]
  separatingLeft u hu := by
    have h0 : H.I (H.J u) = 0 := by
      by_contra hne
      have hpos := H.metric_pos _ hne
      have hz := hu (H.I (H.J u))
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hz
      linarith
    have h1 := congrArg H.I h0
    rw [← LinearMap.comp_apply H.I, H.I_sq, LinearMap.neg_apply, LinearMap.id_apply, map_zero,
      neg_eq_zero] at h1
    have h2 := congrArg H.J h1
    rw [← LinearMap.comp_apply H.J, H.J_sq, LinearMap.neg_apply, LinearMap.id_apply, map_zero,
      neg_eq_zero] at h2
    exact h2
  connection := (1 / 2 : ℝ) • (H.metric ∘ₗ H.J)
  coisotropic := ⟨H.I, fun u v => by
    have hJ : H.J (H.J v) = -v := by
      rw [← LinearMap.comp_apply, H.J_sq, LinearMap.neg_apply, LinearMap.id_apply]
    have hs := H.isometry_J (H.J v) u
    rw [hJ, map_neg, LinearMap.neg_apply, H.metric_symm v] at hs
    have hK : H.I (H.J (H.I u)) = H.J u := by
      have h1 : H.J (H.I u) = -H.I (H.J u) := by
        rw [← LinearMap.comp_apply, H.anticomm, LinearMap.neg_apply, LinearMap.comp_apply]
      have h2 : H.I (H.I (H.J u)) = -H.J u := by
        rw [← LinearMap.comp_apply, H.I_sq, LinearMap.neg_apply, LinearMap.id_apply]
      rw [h1, map_neg, h2, neg_neg]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hK, ← hs, smul_eq_mul]
    ring, H.I_sq⟩
