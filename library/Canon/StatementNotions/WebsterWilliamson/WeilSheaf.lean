import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.Generated
import Canon.StatementNotions.WebsterWilliamson.AlgebraicQuotient
import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.CategoryTheory.Localization.Triangulated
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Constructible `ℓ`-adic sheaves on a quotient stack

A constructible `ℓ`-adic sheaf is a projective system of constructible sheaves with finite stalks,
where the `m`-th sheaf is the quotient by `ℓ ^ m` of the next one. On a quotient stack it is
cartesian: it is compatible with inverse images. A Weil sheaf is a constructible `ℓ`-adic sheaf over
the algebraic closure of a finite field with an isomorphism with its inverse image under the
Frobenius automorphism.

A system is zero in the sense of Artin and Rees, if the transition maps between members of some
distance are zero. In the derived category of `ℓ`-adic sheaves, the complexes with such cohomology
are zero.

## Main definitions

* `WebsterWilliamson.nullSystem S F R`: the systems that are zero in the sense of Artin and Rees.
* `WebsterWilliamson.AdicComplex S F R`: the derived category of `ℓ`-adic Weil sheaves.
* `WebsterWilliamson.Weil.IsConstructible ℓ`: the constructible `ℓ`-adic sheaves on a quotient
  stack.
* `WebsterWilliamson.Weil.constructibleComplex S F E`: the constructible complexes, the objects of
  the bounded equivariant derived category.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

instance : Abelian (WeilSystem S F R) where

instance : HasDerivedCategory (WeilSystem S F R) := .standard _

/-- The projective systems that are zero in the sense of Artin and Rees: the transition maps between
members of some distance `r` are zero. -/
def nullSystem : ObjectProperty (WeilSystem S F R) := fun V ↦
  ∃ r : ℕ, ∀ m : ℕ, V.obj.a.map (homOfLE (m.le_add_right r)).op = 0

instance : (nullSystem S F R).ContainsZero where
  exists_zero := ⟨_, isZero_zero _, 0, fun m ↦
    ((forgetSystem S F R ⋙ (evaluation _ _).obj (op m)).map_isZero (isZero_zero _)).eq_of_tgt _ _⟩

instance : IsClosedUnderExact (nullSystem S F R) where
  prop_of_exact {_ V₂ V₃ V₄ _ _ f₂ f₃ _ _ _ _} _ h _ _ h₂ h₄ _ := by
    obtain ⟨r, hr⟩ := h₂
    obtain ⟨s, hs⟩ := h₄
    have key {m l : ℕ} (h' : m ≤ l) (e : m + r + s = l) : V₃.obj.a.map (homOfLE h').op = 0 := by
      subst e
      refine (V₃.obj.a.map_comp (homOfLE ((m + r).le_add_right s)).op
        (homOfLE (m.le_add_right r)).op).trans ?_
      refine (h.map (forgetSystem S F R ⋙ (evaluation _ _).obj (op (m + r)))).comp_eq_zero ?_ ?_
      · exact (f₃.hom.f.naturality _).trans ((congrArg (_ ≫ ·) (hs (m + r))).trans comp_zero)
      · exact (f₂.hom.f.naturality _).symm.trans ((congrArg (· ≫ _) (hr m)).trans zero_comp)
    exact ⟨r + s, fun m ↦ key _ (add_assoc m r s)⟩

/-- The derived category of `ℓ`-adic Weil sheaves, with complexes that are bounded below: the
localisation of the derived category of projective systems, where the complexes are zero whose
cohomology sheaves are zero in the sense of Artin and Rees. -/
abbrev AdicComplex : Type 1 :=
  (cohomologyProperty (nullSystem S F R)).trW.Localization

/-- The complex of `ℓ`-adic Weil sheaves of a complex of projective systems. -/
abbrev AdicComplex.of : DerivedCategory.Plus (WeilSystem S F R) ⥤ AdicComplex S F R :=
  (cohomologyProperty (nullSystem S F R)).trW.Q

end WebsterWilliamson

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

section Constructible

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R]

section Sheaf

variable (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) {p q : LisseEtale S F}

/-- A section of a sheaf vanishes near a point, if it vanishes on an étale neighbourhood of the
point. -/
def VanishesAt (s : K.obj.obj (op p)) (P : PrimeSpectrum p.ring) : Prop :=
  ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ K.obj.map f.op s = 0

/-- On a subset `Z` of a scheme, a sheaf is locally constant with finite stalks: every point of `Z`
has an étale neighbourhood with a finite module `V` of sections, such that near every point over `Z`
every section is equal to exactly one section in `V`. -/
def IsLocallyConstantOn (Z : Set (PrimeSpectrum p.ring)) : Prop :=
  ∀ P ∈ Z, ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
    P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
    ∃ V : Submodule R (K.obj.obj (op q)), Finite V ∧ ∀ (r : LisseEtale S F) (g : r ⟶ q),
      IsEtale g → ∀ (t : K.obj.obj (op r)) (T : PrimeSpectrum r.ring),
        T.comap (g ≫ f).algHom.toRingHom ∈ Z → ∃! v : V, VanishesAt K (t - K.obj.map g.op v) T

/-- For a map `f` from `p` to `q`, the sheaf on the étale site of `p` is the inverse image of the
sheaf on the étale site of `q`. This is a condition on all maps `h` over `f` from an étale scheme
`p₀` over `p` to an étale scheme `q₀` over `q`: near every point, a section on `p₀` is the inverse
image of a section on an étale neighbourhood in `q₀`, and the inverse image of a section on `q₀`
vanishes only where the section vanishes.

Over a finite field, by `WebsterWilliamson.Weil.exists_isInverseImage_iff_isIso_adjoint` it says
that the natural map from the inverse image of the sheaf on the étale site of `q` to the sheaf on
the étale site of `p` is an isomorphism, where the inverse image is the left adjoint of the direct
image.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.60.
See more: Stacks Project, Tag 03Q0; Anschütz, Lecture notes on étale cohomology; Colliot-Thélène and
Skorobogatov, The Brauer–Grothendieck group -/
def IsInverseImage (f : p ⟶ q) : Prop :=
  ∀ ⦃p₀ q₀ : LisseEtale S F⦄ (c : p₀ ⟶ p) (d : q₀ ⟶ q) (h : p₀ ⟶ q₀), IsEtale c → IsEtale d →
    c ≫ f = h ≫ d → ∀ T : PrimeSpectrum p₀.ring,
      (∀ t : K.obj.obj (op p₀), ∃ (p' q' : LisseEtale S F) (a : p' ⟶ p₀) (b : q' ⟶ q₀)
        (g : p' ⟶ q') (s : K.obj.obj (op q')), IsEtale a ∧ IsEtale b ∧
          T ∈ Set.range (PrimeSpectrum.comap a.algHom.toRingHom) ∧ a ≫ h = g ≫ b ∧
            K.obj.map a.op t = K.obj.map g.op s) ∧
      ∀ s : K.obj.obj (op q₀), VanishesAt K (K.obj.map h.op s) T →
        VanishesAt K s (T.comap h.algHom.toRingHom)

end Sheaf

/-- A projective system of sheaves on a quotient stack is a constructible `ℓ`-adic sheaf, if each
member `K` satisfies three conditions. Every irreducible closed subset of a scheme over the quotient
stack has a nonempty open subset on which `K` is locally constant with finite stalks. For every map
of schemes over the quotient stack, the sheaf `K` on the first scheme is the inverse image of `K` on
the second. If `K` is the `m`-th member, it is the quotient by `ℓ ^ m` of the next one.

Over a finite field, if the rings `R/ℓ ^ m` are finite, then by `SmallSite.isConstructible_iff` the
constructible `ℓ`-adic sheaves are the systems that are compatible with inverse images and that are
`ℓ`-adic sheaves on the étale site of every scheme over the quotient stack. If the stack is a
separated scheme of finite type, regarded as its quotient by the trivial group, and `R` is the ring
of `ℓ`-adic integers, then the restriction to the étale site of the base change of this scheme to
`F` is an equivalence between the constructible `ℓ`-adic sheaves and the `ℓ`-adic sheaves on this
site, by `SmallSite.constructibleRestriction_full_faithful_essImage`.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.124.
See more: Sun, L-series of Artin stacks over finite fields, arXiv:1008.3689, Definition 2.2; Stacks
Project, Tag 03RY
Original citation: Milne (2013), Lectures on Étale Cohomology, p.115.
See more: Stacks Project, Tag 03RW
Original citation: Milne (2013), Lectures on Étale Cohomology, p.116.
See more: Stacks Project, Tag 03RW
See more: ben-zvi-sakellaridis-venkatesh-relative p.157
Convention: a quotient stack has no étale site of its own, so these are sheaves for the lisse-étale topology: families of sheaves on the étale sites of the schemes over the stack, which have to be compatible with inverse images. They are sheaves of modules over a ring `R`, in the source the `ℓ`-adic integers; as `ℓ ^ m` kills the `m`-th one, it is a sheaf of modules over `R/ℓ ^ m`. The numbering begins with 0, where the sheaf is zero. -/
def IsConstructible (ℓ : ℕ) :
    ObjectProperty (ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) := fun K ↦ ∀ m : ℕ,
  (∀ (p : LisseEtale S F) (Z : Set (PrimeSpectrum p.ring)), IsClosed Z → IsIrreducible Z →
    ∃ U, IsOpen U ∧ (Z ∩ U).Nonempty ∧ IsLocallyConstantOn (K.obj (op m)) (Z ∩ U)) ∧
  (∀ {p q : LisseEtale S F} (f : p ⟶ q), IsInverseImage (K.obj (op m)) f) ∧
  ∃ h : (ℓ ^ m • 𝟙 (K.obj (op (m + 1)))) ≫ K.map (homOfLE m.le_succ).op = 0,
    Nonempty (IsColimit (CokernelCofork.ofπ _ h))

/-- A zero system is constructible. -/
theorem isConstructible_of_isZero {ℓ : ℕ}
    {K : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hK : IsZero K) :
    IsConstructible ℓ K := fun m ↦ by
  have h₀ (m : ℕ) : IsZero (K.obj (op m)) := hK.obj _
  have h (p : LisseEtale S F) : Subsingleton ((K.obj (op m)).obj.obj (op p)) :=
    ModuleCat.subsingleton_of_isZero (((sheafToPresheaf _ _).map_isZero (h₀ m)).obj _)
  have h' {p : LisseEtale S F} (s : (K.obj (op m)).obj.obj (op p)) (P : PrimeSpectrum p.ring) :
      VanishesAt (K.obj (op m)) s P :=
    ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, Subsingleton.elim _ _⟩
  refine ⟨fun p Z _ hZ ↦ ⟨Set.univ, isOpen_univ, by simpa using hZ.1, fun P _ ↦ ⟨p, 𝟙 p, .id,
    ⟨P, rfl⟩, ⊥, inferInstance, fun r g _ t T _ ↦ ⟨0, h' _ T, fun v _ ↦ Subsingleton.elim v 0⟩⟩⟩,
    fun {_ _} _ p q _ _ f _ _ _ T ↦ ⟨fun t ↦ ⟨p, q, 𝟙 p, 𝟙 q, f, 0, .id, .id, ⟨T, rfl⟩, by simp,
      Subsingleton.elim _ _⟩, fun s _ ↦ h' _ _⟩, (h₀ m).eq_of_tgt _ _,
    ⟨CokernelCofork.IsColimit.ofπ _ _ (fun _ _ ↦ 0) (fun _ _ ↦ (h₀ _).eq_of_src _ _)
      fun _ _ _ _ ↦ (h₀ m).eq_of_src _ _⟩⟩

end Constructible

variable {k : Type} [Field k] [Fintype k]

/-- The constructible complexes on the quotient of a variety by an affine algebraic group, with
coefficients in the ring of integers of a finite extension `E` of the `ℓ`-adic numbers: the objects
of the bounded equivariant derived category. They are the complexes in the triangulated category
that the Weil sheaves on the quotient stack generate. A Weil sheaf is a constructible `ℓ`-adic sheaf
over the algebraic closure of the finite field, with an isomorphism with its inverse image under the
Frobenius automorphism.

See more: bbd-faisceaux-pervers p.75
See more: webster-williamson-geometric-construction-colored p.14
See more: zhu-intro-affine-grassmannians p.85
See more: webster-williamson-geometric-construction-colored p.10
See more: webster-williamson-geometric-construction-colored p.15
Convention: bounded complexes with constructible cohomology are those generated by constructible sheaves; Weil sheaves replace sheaves over the finite field, the same as sections are finite; equivariant means on the quotient stack, lisse-étale; coefficients: the integers of `E` (the field: `RationalComplex`). In full: the bounded complexes with constructible cohomology are those that constructible sheaves generate; Weil sheaves take the place of the sheaves over the finite field, which are the same, as the sections are finite. The coefficients are the integers of a finite extension of the `ℓ`-adic numbers; `RationalComplex` has those in the field. The equivariant complexes are the complexes of sheaves on the quotient stack for the lisse-étale topology. -/
@[nolint unusedArguments]
def constructibleComplex (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] :
    ObjectProperty (AdicComplex S F (IntegerRing E)) :=
  (ObjectProperty.map (fun V : WeilSystem S F (IntegerRing E) ↦ IsConstructible ℓ V.obj.a)
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ AdicComplex.of S F _)).triangEnvelope

/-- The lattices of constructible complexes: the complexes of projective systems that the Weil
sheaves on the quotient stack generate. -/
@[nolint unusedArguments]
def latticeComplex (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F]
    [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] :
    ObjectProperty (DerivedCategory.Plus (WeilSystem S F (IntegerRing E))) :=
  (ObjectProperty.map (fun V : WeilSystem S F (IntegerRing E) ↦ IsConstructible ℓ V.obj.a)
    (DerivedCategory.Plus.singleFunctor _ 0)).triangEnvelope

variable (S : QuotientStack k) [S.IsAlgebraic] (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]
  {ℓ : ℕ} [Fact ℓ.Prime] (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
  [FiniteDimensional ℚ_[ℓ] E]

omit [S.IsAlgebraic] [FiniteDimensional ℚ_[ℓ] E] in
theorem nonempty_isConstructible {A : Type*} [Category* A]
    (G : WeilSystem S F (IntegerRing E) ⥤ A) : (ObjectProperty.map
      (fun V : WeilSystem S F (IntegerRing E) ↦ IsConstructible ℓ V.obj.a) G).Nonempty :=
  ⟨_, ObjectProperty.prop_map_obj _ _ (isConstructible_of_isZero ((IsZero.iff_id_eq_zero _).2
    congr(($((isZero_zero (WeilSystem S F (IntegerRing E))).eq_of_src (𝟙 _) 0)).hom.f)))⟩

instance : (latticeComplex S F E).IsTriangulated :=
  have := nonempty_isConstructible S F E (DerivedCategory.Plus.singleFunctor _ 0)
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsTriangulated

instance : (latticeComplex S F E).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsStableUnderRetracts

variable [NeZero (ℓ : k)]

instance : (constructibleComplex S F E).IsTriangulated :=
  have := nonempty_isConstructible S F E
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ AdicComplex.of ..)
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsTriangulated

instance : (constructibleComplex S F E).IsStableUnderRetracts :=
  inferInstanceAs (ObjectProperty.triangEnvelope _).IsStableUnderRetracts

variable {S F E} in
/-- A lattice gives a constructible complex. -/
theorem constructibleComplex_of (L : (latticeComplex S F E).FullSubcategory) :
    constructibleComplex S F E (((latticeComplex S F E).ι ⋙ AdicComplex.of S F _).obj L) := by
  have : ((constructibleComplex S F E).inverseImage (AdicComplex.of S F _)).IsStableUnderRetracts :=
    ⟨fun r h ↦ (constructibleComplex S F E).prop_of_retract (r.map _) h⟩
  suffices h : latticeComplex S F E ≤
      (constructibleComplex S F E).inverseImage (AdicComplex.of S F _) from h _ L.property
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨V, hV, ⟨e⟩⟩
  exact ObjectProperty.le_triangEnvelope _ _ ⟨V, hV, ⟨(AdicComplex.of S F _).mapIso e⟩⟩

end WebsterWilliamson.Weil
