import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.NullSystems
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.TorsionSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.IntegerRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EquivariantComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ZeroStalks
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf.Sanity

/-!
# Tests of the constructible complexes of `ℓ`-adic sheaves

* The constructible complexes on the quotient of a variety `X` by a group `G` are the bounded
  equivariant derived category of `X`: the complexes on the simplicial scheme `(G ^ n × X)_n` with
  constructible equivariant cohomology sheaves.
* The constant `ℓ`-adic sheaves of rank one on closed substacks are constructible complexes, for
  every action of the Frobenius automorphism, and so are their shifts.
* The cone of a map between constructible complexes is constructible. So the cohomology of such a
  complex may have torsion: the multiplication by `ℓ` on the constant sheaf `O` stands for `O / ℓ`.
* A constructible complex is bounded. The stalks of its cohomology sheaves are finite, and these
  sheaves are compatible with inverse images. So the constant `ℓ`-adic sheaf of infinite rank is no
  constructible complex.
* A constructible complex has no maps to the systems that are zero in the sense of Artin and Rees.
  The constructible complexes are a full subcategory of the `ℓ`-adic derived category, where these
  systems are inverted.
* A constructible complex of `ℓ`-adic sheaves is a constructible complex of Weil systems.
-/

namespace WebsterWilliamson.Adic.ConstructibleComplex.Sanity

open CategoryTheory DerivedCategory Limits Opposite QuotientStack
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

variable (S F E) in
/-- **The bounded equivariant derived category.** Let an algebraic group `G` act on a variety `X`
over a finite field `k`. The constructible complexes on the quotient of `X` by `G` are, as a
triangulated category, the bounded complexes of modules over the rings `O / ℓ ^ m` on the simplicial
scheme `(G ^ n × X)_n` over `k`, such that the members of the cohomology are constructible
equivariant sheaves and each member of the complex is the derived tensor product of the next one. -/
theorem exists_equivalence_equivariantComplex :
    ∃ (e : (constructibleComplex S F E).FullSubcategory ≌ (equivariantComplex S E).FullSubcategory)
      (_ : e.functor.CommShift ℤ), e.functor.IsTriangulated :=
  ⟨equivariantEquivalence S E F, inferInstance, inferInstance⟩

/-- The constant `ℓ`-adic sheaf of rank one on the closed substack where the functions in `Z`
vanish, on which the Frobenius automorphism acts by a unit, is a constructible complex, and so are
its shifts. -/
theorem exists_constructibleComplex_shift (u : (IntegerRing E)ˣ) (Z : Set (SemiInvariant S))
    (a : ℤ) : ∃ V : ModuleSystem S F E,
      Nonempty (V.obj ≅ (toSystem S F _).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z)) ∧
      constructibleComplex S F E (((Plus.singleFunctor _ 0).obj V)⟦a⟧) :=
  ⟨closedConstant F u Z, ⟨Iso.refl _⟩,
    ObjectProperty.le_shift _ a _ (constructibleComplex_constant u Z)⟩

/-- The cone of a map between constructible complexes is a constructible complex. -/
theorem constructibleComplex_cone {T : Pretriangulated.Triangle (Plus (ModuleSystem S F E))}
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (h₁ : constructibleComplex S F E T.obj₁)
    (h₂ : constructibleComplex S F E T.obj₂) : constructibleComplex S F E T.obj₃ :=
  ObjectProperty.ext_of_isTriangulatedClosed₃ _ T hT h₁ h₂

/-- The cone of the multiplication by `ℓ` on the constant sheaf is a constructible complex, and its
cohomology sheaf has torsion. -/
theorem exists_not_isTorsionFree (P : GeometricPoint S F) : ∃ K : Plus (ModuleSystem S F E),
    constructibleComplex S F E K ∧ ¬ IsTorsionFree ((Plus.homologyFunctor _ 0).obj K) := by
  have hX := constructibleComplex_constantSheaf S F E
  obtain ⟨K, g, δ, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    ((Plus.singleFunctor _ 0).map (ℓ • 𝟙 (constantSheaf S F E)))
  obtain ⟨π, _, _, hπ⟩ := exists_exact_homology hT
  exact ⟨K, constructibleComplex_cone hT hX hX, not_isTorsionFree_of_exact P hπ⟩

/-- A constructible complex of `ℓ`-adic sheaves is a constructible complex of Weil systems. -/
theorem constructibleComplex_mapDerivedPlus {K : Plus (ModuleSystem S F E)}
    (hK : constructibleComplex S F E K) : Weil.constructibleComplex S F E
      ((AdicComplex.of S F _).obj ((adicι S F E).mapDerivedPlus.obj K)) :=
  ((toWeilComplex S F E).obj ⟨K, hK⟩).property

/-- A constructible complex is bounded, and the stalks of its cohomology sheaves are finite. -/
theorem isBounded_and_finite_stalk {K : Plus (ModuleSystem S F E)}
    (hK : constructibleComplex S F E K) (P : GeometricPoint S F) (m : ℕ) :
    (∃ n : ℤ, ∀ j > n, IsZero ((Plus.homologyFunctor _ j).obj K)) ∧
      ∀ j : ℤ, Finite (P.toPoint.sheafFiber.obj
        (((Plus.homologyFunctor _ j).obj K).obj.obj.a.obj (op m)) : ModuleCat (IntegerRing E)) := by
  have hK' := latticeComplex_mapDerivedPlus S F E ⟨K, hK⟩
  obtain ⟨n, hn⟩ := exists_isLE hK'
  let e (j : ℤ) := ((adicι S F E).mapDerivedPlusHomologyIso j).app K
  refine ⟨⟨n, fun j hj ↦ (IsZero.iff_id_eq_zero _).2 ((adicι S F E).map_injective
    (((Plus.isZero_homology_of_isLE _ n j hj).of_iso (e j).symm).eq_of_src _ _))⟩, fun j ↦ ?_⟩
  exact (ObjectProperty.prop_of_iso (IsNearlyAdic _) ((stalkSystem P.toPoint).mapIso (e j))
    (isNearlyAdic_homology hK' j P)).finite_obj (op m)

/-- The cohomology sheaves of a constructible complex are compatible with inverse images. -/
theorem isInverseImage_homology {K : Plus (ModuleSystem S F E)} (hK : constructibleComplex S F E K)
    (j : ℤ) (m : ℕ) {p q : LisseEtale S F} (f : p ⟶ q) :
    Weil.IsInverseImage (((Plus.homologyFunctor _ j).obj K).obj.obj.a.obj (op m)) f :=
  prop_homologyFunctor_obj (P := (IsCartesian S F _).inverseImage (adicι S F E ⋙ member (op m)))
    (fun _ hV _ _ f ↦ (hV.1 m).2.1 f) hK j f

/-- The sum of infinitely many copies of a module. -/
def infiniteSum (R : Type) [CommRing R] : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := .of R (ℕ →₀ M)
  map f := ModuleCat.ofHom (Finsupp.mapRange.linearMap f.hom)

/-- The constant `ℓ`-adic sheaf of infinite rank is no constructible complex. -/
theorem exists_not_constructibleComplex (P : GeometricPoint S F) : ∃ V : ModuleSystem S F E,
    Nonempty (V.obj ≅ Weil.constantSystem S F
      (1 : Aut (adicQuotients ℓ (IntegerRing E) ⋙ infiniteSum (IntegerRing E)))) ∧
      ¬ constructibleComplex S F E ((Plus.singleFunctor _ 0).obj V) := by
  let O := IntegerRing E
  have : (infiniteSum O).Additive :=
    ⟨ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Finsupp.ext fun _ ↦ rfl)⟩
  let V : ModuleSystem S F E := ⟨Weil.constantSystem S F (1 : Aut (adicQuotients ℓ O ⋙
    infiniteSum O)), fun m ↦ (infiniteSum O ⋙ Weil.constantSheaf S F O).nsmul_id_obj_eq_zero
      (smul_id_ringModIdeals ℓ m)⟩
  refine ⟨V, ⟨Iso.refl _⟩, fun h ↦ ?_⟩
  let G := adicι S F E ⋙ memberStalk P.toPoint (op 1)
  let M := (Plus.homologyFunctor _ 0).obj ((Plus.singleFunctor _ 0).obj V)
  have h₁ : Finite (G.obj M) := (isBounded_and_finite_stalk h P 1).2 0
  let e : ModuleCat.of O (ℕ →₀ O ⧸ Ideal.span {(ℓ : O)} ^ 1) ≅ G.obj M :=
    (constantStalk P.toPoint).app _ ≪≫
      G.mapIso ((singleFunctorCompHomologyFunctorIso _ 0).app V).symm
  have : Nontrivial (O ⧸ Ideal.span {(ℓ : O)} ^ 1) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [pow_one, Ne, Ideal.span_singleton_eq_top]
    exact not_isUnit_natCast ℓ O)
  have := Finite.of_equiv (h := (isBounded_and_finite_stalk h P 1).2 0) _
    e.toLinearEquiv.symm.toEquiv
  exact not_finite (ℕ →₀ O ⧸ Ideal.span {(ℓ : O)} ^ 1)

/-- A constructible complex has no maps to the systems that are zero in the sense of Artin and Rees:
the transition maps between members of some distance `r` are zero. -/
theorem eq_zero_of_transition_eq_zero {K : Plus (ModuleSystem S F E)}
    (hK : constructibleComplex S F E K) {N : ModuleSystem S F E} {r : ℕ}
    (hN : ∀ m : ℕ, N.obj.obj.a.map (homOfLE (m.le_add_right r)).op = 0) (a : ℤ)
    (f : K ⟶ ((Plus.singleFunctor _ 0).obj N)⟦a⟧) : f = 0 :=
  leftOrthogonal_of_constructibleComplex hK f ((nullComplex S F E).le_shift a _ fun j ↦
    prop_homologyFunctor_obj le_rfl (ObjectProperty.le_triangEnvelope _ _
      (ObjectProperty.prop_map_obj _ _ ⟨r, hN⟩)) j)

/-- The constructible complexes are a full subcategory of the `ℓ`-adic derived category, where the
complexes whose cohomology is zero in the sense of Artin and Rees are inverted. -/
theorem bijective_map_of_isLocalization {K L : Plus (ModuleSystem S F E)}
    (hK : constructibleComplex S F E K) {D : Type*} [Category* D]
    (Q : Plus (ModuleSystem S F E) ⥤ D) [Q.IsLocalization (cohomologyProperty
      ((nullSystem S F (IntegerRing E)).inverseImage (IsModule ℓ).ι)).trW] :
    Function.Bijective (Q.map : (K ⟶ L) → _) :=
  (leftOrthogonal_of_constructibleComplex hK).map_bijective_of_isTriangulated Q L

end

end WebsterWilliamson.Adic.ConstructibleComplex.Sanity
