/-
Tests and examples for the Witten–Reshetikhin–Turaev representation.
-/
import Canon.WRT.Representation
import Canon.WRT.BHMVSpace.Sanity
import Canon.Lemmas.WRT.CliffordNoncommutative
import Canon.Lemmas.WRT.ConjugateRepresentation
import Canon.Lemmas.WRT.Representation

/-!
# Tests for the Witten–Reshetikhin–Turaev representation

The tests are about `WRT.IsRepresentation s R A ρ`: the homomorphism of algebras `ρ` is the
Witten–Reshetikhin–Turaev representation of the skein algebra of the surface on the space of
the Heegaard splitting `s`.

* For every splitting, every ring and every unit there is exactly one representation; its
  values are the operators `WRT.skeinOperator s R A α`; it is given by `ρ(α)[x] = [α · x]` for
  the action through the collar, and the module product of the definition is that action,
  whichever bilinear map with the stated values on framed links is taken; the operator of a
  framed link of the thickened surface sends the vector of a framed link of the first
  handlebody off the collar to the vector of the union of the two; the kernel of the Hopf
  pairing is a submodule for the action; the scalars act faithfully.
* At a fourth root of `-1` the space is a line and the non-empty framed links act by zero.
* For the splitting of genus one along the Clifford torus: the eigenvalues of the meridian, the
  operators of the curves which run once along the core, the relation `T_N(ρ(γ)) = -2` at a root
  of unity of odd order `N`, the meridian and the longitude, which do not commute on the vector
  of the empty link, and a homomorphism of algebras which is not the representation.
* The source's setting: genus zero and genus one over `ℂ` at a root of unity of odd order.
-/

namespace WRT

namespace RepresentationSanity

open scoped Manifold ContDiff
open Skein Set HeegaardSplittingSanity
open BHMVSpace (collarAction)

noncomputable section

/-! ### Every Heegaard splitting -/

section Splitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {R : Type*} [CommRing R]

/-- **The values of the representation are the operators of the skeins**: a homomorphism of
algebras from the skein algebra of the surface to the endomorphisms of the space of a Heegaard
splitting is the Witten–Reshetikhin–Turaev representation exactly when it sends every skein `α`
of the surface to the operator `WRT.skeinOperator s R A α`. -/
theorem isRepresentation_iff [T2Space F] (s : HeegaardSplitting oF g) (A : Rˣ)
    (ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)) :
    IsRepresentation s R A ρ ↔ ∀ α, ρ α = skeinOperator s R A α :=
  s.isRepresentation_iff R A

/-- **Existence and uniqueness**: for every Heegaard splitting of the 3-sphere along a surface,
over every ring of coefficients and at every unit, exactly one homomorphism of algebras from
the skein algebra of the surface to the endomorphisms of the space of the splitting is the
Witten–Reshetikhin–Turaev representation.  So the action of the skein algebra on the skein
module of the first handlebody does pass to the quotient, and the map it induces is a
homomorphism of algebras. -/
theorem existsUnique_isRepresentation [T2Space F] (s : HeegaardSplitting oF g) (R : Type*)
    [CommRing R]
    (A : Rˣ) :
    ∃! ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A),
      IsRepresentation s R A ρ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator R A
  refine ⟨ρ, (isRepresentation_iff s A ρ).2 hρ, fun ρ' h' => AlgHom.ext fun α => ?_⟩
  rw [(isRepresentation_iff s A ρ').1 h' α, hρ]

/-- **The formula of the source**: a homomorphism of algebras `ρ` is the
Witten–Reshetikhin–Turaev representation exactly when `ρ(α)[x] = [α · x]` for every skein `α` of
the surface and every skein `x` of the first handlebody, where `α · x` is the action through
the collar from which the operators of the space are built. -/
theorem isRepresentation_iff_forall_apply_mk [T2Space F] (s : HeegaardSplitting oF g) (A : Rˣ)
    (ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)) :
    IsRepresentation s R A ρ ↔
      ∀ (α : SkeinAlgebra oF R A) (x : SkeinModule s.lowerOrientation R A),
        ρ α (BHMVSpace.mk s R A x) = BHMVSpace.mk s R A (collarAction s R A α x) := by
  rw [isRepresentation_iff s A ρ]
  constructor
  · intro h α x
    rw [h α]
    exact s.skeinOperator_mk R A α x
  · intro h α
    refine LinearMap.ext fun q => ?_
    obtain ⟨x, rfl⟩ := BHMVSpaceSanity.mk_surjective q
    exact h α x

/-- **The module product is determined by its values on framed links**: let `ρ` be the
representation.  Every bilinear map `act` which sends the classes of a framed link `L` of the
thickened surface and of a framed link `L'` of the first handlebody off the collar to the class
of the framed link formed by `L'` and the copy of `L` in the collar is the action through the
collar, and `ρ(α)[x] = [act α x]`.  So the representation does not depend on which module
product with these values is taken. -/
theorem apply_mk_eq_of_forall_mk [T2Space F] {s : HeegaardSplitting oF g} {A : Rˣ}
    {ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ)
    (act : SkeinAlgebra oF R A →ₗ[R]
      SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.lowerOrientation R A)
    (hact : ∀ (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L' K : FramedLink (𝓡 3) s.lower),
      Disjoint (Set.range s.collar) (L' : Set s.lower) →
        (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower) →
          act (SkeinModule.mk (thickenedOrientation oF) R A L)
              (SkeinModule.mk s.lowerOrientation R A L') =
            SkeinModule.mk s.lowerOrientation R A K) :
    act = collarAction s R A ∧
      ∀ (α : SkeinAlgebra oF R A) (x : SkeinModule s.lowerOrientation R A),
        ρ α (BHMVSpace.mk s R A x) = BHMVSpace.mk s R A (act α x) := by
  have e := BHMVSpaceSanity.collarAction_unique s hact
  exact ⟨e.symm, fun α x => e ▸ (isRepresentation_iff_forall_apply_mk s A ρ).1 h α x⟩

/-- **The representation on framed links**: the operator of a framed link `L` of the thickened
surface sends the vector of a framed link `L'` of the first handlebody off the collar to the
vector of the framed link formed by `L'` and the copy of `L` in the collar. -/
theorem apply_mk_ofLink [T2Space F] {s : HeegaardSplitting oF g} {A : Rˣ}
    {ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (L' K : FramedLink (𝓡 3) s.lower) (hoff : Disjoint (Set.range s.collar) (L' : Set s.lower))
    (hK : (K : Set s.lower) = s.collar '' (L : Set (F × ℝ)) ∪ (L' : Set s.lower)) :
    ρ (SkeinModule.mk (thickenedOrientation oF) R A L) (BHMVSpace.ofLink s R A L') =
      BHMVSpace.ofLink s R A K := by
  rw [(isRepresentation_iff s A ρ).1 h]
  exact (BHMVSpaceSanity.skeinOperator_mk s A).2 L L' K hoff hK

/-- **A skein of the surface pushed into the handlebody**: the operator of a framed link `L` of
the thickened surface sends the vector of the empty link to the vector of the copy of `L` in
the collar of the first handlebody. -/
theorem apply_mk_ofLink_empty [T2Space F] {s : HeegaardSplitting oF g} {A : Rˣ}
    {ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (K : FramedLink (𝓡 3) s.lower) (hK : (K : Set s.lower) = s.collar '' (L : Set (F × ℝ))) :
    ρ (SkeinModule.mk (thickenedOrientation oF) R A L) (BHMVSpace.ofLink s R A ∅) =
      BHMVSpace.ofLink s R A K :=
  apply_mk_ofLink h L ∅ K (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
    (by rw [hK, FramedLink.coe_empty, union_empty])

/-- **The kernel of the Hopf pairing is a submodule for the action of the skein algebra**: if a
skein `x` of the first handlebody gives the zero vector, so does `α · x` for every skein `α` of
the surface.  This is what lets the action pass to the quotient. -/
theorem mk_collarAction_eq_zero [T2Space F] (s : HeegaardSplitting oF g) (A : Rˣ)
    (α : SkeinAlgebra oF R A)
    {x : SkeinModule s.lowerOrientation R A} (hx : BHMVSpace.mk s R A x = 0) :
    BHMVSpace.mk s R A (collarAction s R A α x) = 0 := by
  obtain ⟨ρ, hρ, -⟩ := existsUnique_isRepresentation s R A
  rw [← (isRepresentation_iff_forall_apply_mk s A ρ).1 hρ α x, hx, map_zero]

/-- **The scalars act faithfully**: the representation sends the multiple `c • 1` of the unit of
the skein algebra to the multiplication by `c`, which is zero only when `c = 0`.  In particular
the representation is not zero over a nontrivial ring. -/
theorem apply_smul_one_eq_zero_iff [T2Space F] {s : HeegaardSplitting oF g} {A : Rˣ}
    {ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (_h : IsRepresentation s R A ρ) (c : R) : ρ (c • 1) = 0 ↔ c = 0 := by
  rw [map_smul, map_one]
  refine ⟨fun h0 => (s.smul_mk_mk_empty_eq_zero_iff R A c).1 ?_, fun h0 => by rw [h0, zero_smul]⟩
  have h1 := LinearMap.congr_fun h0 (BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A ∅))
  rwa [LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply] at h1

/-- **The first level**: at a fourth root of `-1` in a field, for instance at
`A = -exp(iπ/4)`, the space of every Heegaard splitting has dimension one and the
representation sends every non-empty framed link of the thickened surface to zero, whereas it
sends the empty link to the identity, which is not zero. -/
theorem apply_mk_eq_zero_of_pow_four [T2Space F] {k : Type*} [Field k] {s : HeegaardSplitting oF g}
    {A : kˣ} (hA : (A : k) ^ 4 = -1)
    {ρ : SkeinAlgebra oF k A →ₐ[k] Module.End k (BHMVSpace s k A)}
    (h : IsRepresentation s k A ρ) :
    Module.finrank k (BHMVSpace s k A) = 1 ∧
    (∀ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)).Nonempty →
      ρ (SkeinModule.mk (thickenedOrientation oF) k A L) = 0) ∧
    ρ (SkeinModule.mk (thickenedOrientation oF) k A ∅) ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := BHMVSpaceSanity.finrank_eq_one_heegaard s hA
  refine ⟨h1, fun L hL => ?_, fun h0 => ?_⟩
  · rw [(isRepresentation_iff s A ρ).1 h]
    exact h3 L hL
  · have h4 : ρ ((1 : k) • 1) = 0 := by
      rw [one_smul]
      exact h0
    exact one_ne_zero ((apply_smul_one_eq_zero_iff h 1).1 h4)

end Splitting

/-! ### The splitting of genus one along the Clifford torus -/

section Clifford

variable {R : Type*} [CommRing R]

/-- **The eigenvalues of the meridian**: for a Heegaard splitting whose handlebodies are the two
solid tori bounded by the Clifford torus, with the two-sided collar of the torus, the
representation sends the meridian `(0, 1)` of the first solid torus to an operator with the
eigenvector `[∅]`, the vector of the empty link, for the eigenvalue `-(A² + A⁻²)`, and with the
eigenvector `ρ(1, 0)[∅]`, the vector of the core of the solid torus, for the eigenvalue
`-(A⁴ + A⁻⁴)`. -/
theorem apply_meridian (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) {A : Rˣ}
    {ρ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ) :
    ρ (curveClass Surface.torusOrientation R A (torusCurve 0 1)) (BHMVSpace.ofLink s R A ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • BHMVSpace.ofLink s R A ∅) ∧
    ρ (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (ρ (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅)) =
      -(((A : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 4) •
        ρ (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅)) := by
  rw [(isRepresentation_iff s A ρ).1 h, (isRepresentation_iff s A ρ).1 h]
  exact ⟨(BHMVSpaceSanity.skeinOperator_meridian s hl hu hb A).1,
    (BHMVSpaceSanity.skeinOperator_meridian s hl hu hb A).2.1⟩

/-- **The curves which run once along the core**: for a Heegaard splitting whose handlebodies
are the two solid tori bounded by the Clifford torus, the representation sends the curve of
slope `(1, q)` to an operator which maps the vector of the empty link to `(-A³)^(-q)` times the
vector of the core of the first solid torus: the `q` turns around the meridian are `q` twists of
the framing. -/
theorem apply_torusCurve_one (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) {A : Rˣ}
    {ρ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ) (q : ℤ) :
    ρ (curveClass Surface.torusOrientation R A (torusCurve 1 q)) (BHMVSpace.ofLink s R A ∅) =
      (((-(A ^ 3)) ^ (-q) : Rˣ) : R) •
        ρ (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅) := by
  rw [(isRepresentation_iff s A ρ).1 h, (isRepresentation_iff s A ρ).1 h]
  exact (BHMVSpaceSanity.skeinOperator_torusCurve s hl hu hb A).2 q

/-- **At a root of unity of odd order**, the setting of the source: for a Heegaard splitting
whose handlebodies are the two solid tori bounded by the Clifford torus, when `N` is odd and
`A ^ (2 N) = 1`, as for a root of unity `A` of odd order `N`, the Chebyshev polynomial `T_N` of
the operator of the meridian sends the vector of the empty link and the vector of the core of
the first solid torus to `-2` times themselves. -/
theorem aeval_chebyshev_apply_meridian (s : HeegaardSplitting Surface.torusOrientation 1)
    (hl : s.lower = Clifford.lower) (hu : s.upper = Clifford.upper)
    (hb : s.bicollar = Clifford.bicollar) {A : Rˣ} {N : ℕ} (hN : Odd N)
    (hA : (A : R) ^ (2 * N) = 1)
    {ρ : SkeinAlgebra Surface.torusOrientation R A →ₐ[R] Module.End R (BHMVSpace s R A)}
    (h : IsRepresentation s R A ρ) :
    Polynomial.aeval (ρ (curveClass Surface.torusOrientation R A (torusCurve 0 1)))
        (Polynomial.Chebyshev.C R N) (BHMVSpace.ofLink s R A ∅) =
      (-2 : R) • BHMVSpace.ofLink s R A ∅ ∧
    Polynomial.aeval (ρ (curveClass Surface.torusOrientation R A (torusCurve 0 1)))
        (Polynomial.Chebyshev.C R N)
        (ρ (curveClass Surface.torusOrientation R A (torusCurve 1 0))
          (BHMVSpace.ofLink s R A ∅)) =
      (-2 : R) • ρ (curveClass Surface.torusOrientation R A (torusCurve 1 0))
        (BHMVSpace.ofLink s R A ∅) := by
  rw [(isRepresentation_iff s A ρ).1 h, (isRepresentation_iff s A ρ).1 h]
  exact BHMVSpaceSanity.aeval_chebyshev_skeinOperator_meridian s hl hu hb A hN hA

/-- **The order of stacking matters**: for a Heegaard splitting whose handlebodies are the two
solid tori bounded by the Clifford torus, over a field, when `A² + A⁻² ≠ 0` and
`A⁴ + A⁻⁴ ≠ A² + A⁻²`, the representation sends the meridian `(0, 1)` and the longitude `(1, 0)`
to operators which do not commute on the vector of the empty link: applied to the vector of the
core of the first solid torus, the meridian multiplies it by `-(A⁴ + A⁻⁴)`, whereas the
longitude applied after the meridian gives `-(A² + A⁻²)` times this vector.  So the skein module
of the handlebody is a left module and not a right one, and a link of the handlebody may not
stay above a link of the collar. -/
theorem apply_meridian_apply_longitude_ne {k : Type*} [Field k]
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hb : s.bicollar = Clifford.bicollar) {A : kˣ}
    (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
      (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k))
    {ρ : SkeinAlgebra Surface.torusOrientation k A →ₐ[k] Module.End k (BHMVSpace s k A)}
    (h : IsRepresentation s k A ρ) :
    ρ (curveClass Surface.torusOrientation k A (torusCurve 0 1))
        (ρ (curveClass Surface.torusOrientation k A (torusCurve 1 0))
          (BHMVSpace.ofLink s k A ∅)) ≠
      ρ (curveClass Surface.torusOrientation k A (torusCurve 1 0))
        (ρ (curveClass Surface.torusOrientation k A (torusCurve 0 1))
          (BHMVSpace.ofLink s k A ∅)) := by
  rw [(isRepresentation_iff s A ρ).1 h, (isRepresentation_iff s A ρ).1 h]
  exact Clifford.skeinOperator_meridian_longitude_ne s hl hb A hδ hne

/-- **A homomorphism of algebras which is not the representation**: for a Heegaard splitting
whose handlebodies are the two solid tori bounded by the Clifford torus, over a field, when
`A² + A⁻² ≠ 0` and `A⁴ + A⁻⁴ ≠ A² + A⁻²`, some homomorphism of algebras from the skein algebra
of the torus to the endomorphisms of the space is not the Witten–Reshetikhin–Turaev
representation.  It is the representation conjugated by a transvection which moves the vector
of the empty link in the direction of the vector of the core: the two vectors are eigenvectors
of the meridian for different eigenvalues, so the conjugate sends the meridian to another
operator. -/
theorem exists_not_isRepresentation {k : Type*} [Field k]
    (s : HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = Clifford.lower)
    (hu : s.upper = Clifford.upper) (hb : s.bicollar = Clifford.bicollar) {A : kˣ}
    (hδ : (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k) ≠ 0)
    (hne : (A : k) ^ 4 + ((A⁻¹ : kˣ) : k) ^ 4 ≠
      (A : k) * (A : k) + ((A⁻¹ : kˣ) : k) * ((A⁻¹ : kˣ) : k)) :
    ∃ ρ : SkeinAlgebra Surface.torusOrientation k A →ₐ[k] Module.End k (BHMVSpace s k A),
      ¬ IsRepresentation s k A ρ := by
  obtain ⟨ρ₀, hρ₀⟩ := s.exists_algHom_skeinOperator k A
  obtain ⟨e0, e1, hv₁⟩ := BHMVSpaceSanity.skeinOperator_meridian (R := k) s hl hu hb A
  rw [← hρ₀, ← neg_smul] at e0
  rw [← hρ₀, ← neg_smul] at e1
  obtain ⟨ρ, hρ⟩ := exists_algHom_apply_ne ρ₀
    (curveClass Surface.torusOrientation k A (torusCurve 0 1)) e0 e1
    (fun h => hne (neg_injective h).symm) (BHMVSpaceSanity.ofLink_empty_ne_zero s A) (hv₁ hδ)
  refine ⟨ρ, fun h => hρ ?_⟩
  rw [(isRepresentation_iff s A ρ).1 h, hρ₀]

end Clifford

/-! ### The setting of the source -/

section Source

/-- **Genus one over the complex numbers at a root of unity of odd order**, the setting of the
source: there is a Heegaard splitting of genus one of the 3-sphere along the torus, whose
handlebodies are the two solid tori bounded by the Clifford torus; for a root of unity `A` of
odd order `N` it has exactly one Witten–Reshetikhin–Turaev representation, and this
representation sends the meridian of the first solid torus to an operator `T` with
`T [∅] = -(A² + A⁻²) [∅]` and `T_N(T) [∅] = -2 [∅]`. -/
theorem existsUnique_isRepresentation_torus (A : ℂˣ) {N : ℕ} (hN : Odd N)
    (hA : orderOf A = N) :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      ∃! ρ : SkeinAlgebra Surface.torusOrientation ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
        IsRepresentation s ℂ A ρ ∧
        ρ (curveClass Surface.torusOrientation ℂ A (torusCurve 0 1)) (BHMVSpace.ofLink s ℂ A ∅) =
          -(((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) •
            BHMVSpace.ofLink s ℂ A ∅) ∧
        Polynomial.aeval (ρ (curveClass Surface.torusOrientation ℂ A (torusCurve 0 1)))
            (Polynomial.Chebyshev.C ℂ N) (BHMVSpace.ofLink s ℂ A ∅) =
          (-2 : ℂ) • BHMVSpace.ofLink s ℂ A ∅ := by
  obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
  have hA' : (A : ℂ) ^ (2 * N) = 1 := by
    rw [← Units.val_pow_eq_pow_val, mul_comm, pow_mul, ← hA, pow_orderOf_eq_one, one_pow,
      Units.val_one]
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_isRepresentation (cliffordSplitting oN hoN) ℂ A
  exact ⟨cliffordSplitting oN hoN, ρ,
    ⟨hρ, (apply_meridian (cliffordSplitting oN hoN) rfl rfl rfl hρ).1,
      (aeval_chebyshev_apply_meridian (cliffordSplitting oN hoN) rfl rfl rfl hN hA' hρ).1⟩,
    fun ρ' h' => huniq ρ' h'.1⟩

/-- **Genus zero**: the two hemispheres around the poles `-v` and `v` form a Heegaard splitting
of genus zero of the 3-sphere along the 2-sphere, and it has exactly one
Witten–Reshetikhin–Turaev representation over the complex numbers at every unit; this
representation is not zero. -/
theorem existsUnique_isRepresentation_sphere
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (A : ℂˣ) :
    ∃ s : HeegaardSplitting (Manifold.sphereOrientation 2) 0,
      s.lower = lowerHemisphere v ∧ s.upper = upperHemisphere v ∧
      ∃! ρ : SkeinAlgebra (Manifold.sphereOrientation 2) ℂ A →ₐ[ℂ]
          Module.End ℂ (BHMVSpace s ℂ A),
        IsRepresentation s ℂ A ρ ∧ ρ 1 ≠ 0 := by
  obtain ⟨s, hl, hu, -⟩ := exists_heegaardSplitting_hemispheres v
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_isRepresentation s ℂ A
  refine ⟨s, hl, hu, ρ, ⟨hρ, fun h0 => ?_⟩, fun ρ' h' => huniq ρ' h'.1⟩
  have h1 : ρ ((1 : ℂ) • 1) = 0 := by
    rw [one_smul]
    exact h0
  exact one_ne_zero ((apply_smul_one_eq_zero_iff hρ 1).1 h1)

end Source

end

end RepresentationSanity

end WRT
