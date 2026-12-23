import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosureStalks
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PerverseMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.TorusSummands

/-!
# Tests of complexes that are constructible along the orbits of a closed braid

* The constant sheaves with finitely generated stalks on the closures of the orbits, and the sheaves
  of closed braids.
* A constant sheaf at a point of an orbit is not constructible along the orbits.
* They form a triangulated subcategory, and their support is a union of orbits.
* Over a finite ring, the stalks are finite.
-/

namespace WebsterWilliamson.Weil.IsConstructibleAlongStrata.Sanity

open CategoryTheory Limits DerivedCategory Pretriangulated StatementNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : Plus (WeilSystem (braidStack w k) F (IntegerRing E))}

/-- Over a finite ring, a sheaf is locally constant of finite type if and only if it is locally
constant with finite stalks. -/
theorem isLocallyConstantOfFiniteType_iff {S : QuotientStack k} {R : Type} [CommRing R] [Finite R]
    {K : Sheaf (QuotientStack.lisseEtaleTopology S F) (ModuleCat.{0} R)}
    {p : QuotientStack.LisseEtale S F} {Z : Set (PrimeSpectrum p.ring)} :
    IsLocallyConstantOfFiniteType K Z ↔ IsLocallyConstantOn K Z := by
  refine ⟨fun h P hP ↦ ?_, (·.isLocallyConstantOfFiniteType)⟩
  obtain ⟨q, f, hf, hP, V, hV, h⟩ := h P hP
  have := Module.Finite.iff_fg.2 hV
  exact ⟨q, f, hf, hP, V, Module.finite_of_finite R, h⟩

/-- A constant sheaf on the closure of an orbit is constructible along the orbits, up to a shift, if
and only if its stalks are finitely generated. -/
theorem isConstructibleAlongStrata_closureComplex_iff {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) (S : Finset (Fin w.length)) (a : ℤ) :
    IsConstructibleAlongStrata ((closureComplex (k := k) F θ S)⟦a⟧) ↔
      ∀ m, Module.Finite R (M.obj m) :=
  ⟨finite_of_isConstructibleAlongStrata_closureComplex θ,
    fun _ ↦ isConstructibleAlongStrata_closureComplex θ S a⟩

/-- If a complex is constructible along the orbits and vanishes on an open part that meets every
orbit, then it is zero. -/
theorem isZero_of_isZero_restriction (hK : IsConstructibleAlongStrata K)
    (h : latticeComplex _ F E K) {U : QuotientStack.OpenPart (braidStack w k)}
    (hU : ∀ J : Finset (Fin w.length), ∃ x ∈ U.1 F, ∀ a, braidStack.entry a x = 0 ↔ a ∈ J)
    (hKU : IsZero ((restriction F U _).mapDerivedPlus.obj K)) : IsZero K :=
  braidStack.isZero_of_strata h (hK.isLocallyConstantOn h) hU hKU

/-- The cone of a map between complexes that are constructible along the orbits is constructible
along the orbits. -/
theorem isConstructibleAlongStrata_cone
    {T : Triangle (Plus (WeilSystem (braidStack w k) F (IntegerRing E)))} (hT : T ∈ distTriang _)
    (h₁ : latticeComplex _ F E T.obj₁) (h₂ : latticeComplex _ F E T.obj₂)
    (h₁' : IsConstructibleAlongStrata T.obj₁) (h₂' : IsConstructibleAlongStrata T.obj₂) :
    IsConstructibleAlongStrata T.obj₃ := by
  have key {K} (h : latticeComplex (braidStack w k) F E K) (h' : IsConstructibleAlongStrata K) :
      cohomologyProperty (strataSystem w k F (IntegerRing E)) K := fun j m p J ↦
    (h'.isLocallyConstantOn h j m p J).isConstantOver fun f ↦
      cohomologyProperty_cartesianSystem h j m f
  exact isConstructibleAlongStrata_of_strataSystem
    (ObjectProperty.ext_of_isTriangulatedClosed₃ _ T hT (key h₁ h₁') (key h₂ h₂'))

/-- The sheaf of a closed braid is constructible along the orbits. -/
theorem hasLattice_braidSheaf [NeZero (ℓ : k)] (r : SquareRoot E k) :
    HasLattice IsConstructibleAlongStrata (braidSheaf w F r) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have (m : ℕᵒᵖ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj m) :=
    QuotientStack.finite_quotient_span_pow ℓ (IntegerRing E) m.unop
  obtain ⟨L, ⟨i⟩, ⟨e⟩⟩ := exists_lattice_toSystem_iso (k := k) w F r
  obtain ⟨e'⟩ := nonempty_foldr_twistShift_iso (k := k) (w := w) (F := F) r
  have h : strataComplex w k F (IntegerRing E) _ := prop_extension_integralBraidSheaf (ℓ := ℓ)
    (r.1 ^ (-w.length : ℤ)) fun _ _ ↦ strataComplex_constant _ _
  exact hasLattice_iff.2 ⟨L, isConstructibleAlongStrata_of_strataSystem
    ((cohomologyProperty (strataSystem w k F _)).prop_of_iso e
      ((strataComplex w k F _).prop_of_iso e'.symm h)), ⟨.ofIso i⟩⟩

/-- The space of the closure of one strand without crossings is a torus of dimension one, and it is
one orbit. The constant sheaf at the point `1` is not locally constant on it. -/
theorem not_isConstructibleAlongStrata_pointComplex (a : ℤ) :
    ¬ IsConstructibleAlongStrata ((pointComplex k F E)⟦a⟧) :=
  Weil.not_isConstructibleAlongStrata_pointComplex a

end WebsterWilliamson.Weil.IsConstructibleAlongStrata.Sanity
