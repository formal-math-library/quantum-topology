import Canon.AlgebraicTopology.Quasicategory.IndCompletion
import Canon.DerivedGeometry.MappingStack
import Canon.LanglandsStatement.LocalSystem.NilpotentSupport
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Invariants

universe u v w x

open CategoryTheory AlgebraicGeometry DerivedGeometry Simplicial

set_option linter.checkUnivs false

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The inverse image `f^!(N) ⊆ Sing(Y')` of a set `N` of singular codirections of `Y` along
`f : Y' ⟶ Y`: the values of the singular codifferential `Sing(Y) ×_Y Y' → Sing(Y')` at the points
over `N`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §8.4. -/
def SupportCondition.pullback {Y' Y : Prestack k} (f : Y' ⟶ Y) (N : SupportCondition Y) :
    SupportCondition Y' := .ofCharts fun y' =>
  {q | ∃ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge y.1 ((dgPointsMap f).app _ y'.1))
      (φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y').app _ y')).1),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge ∧ ∃ p ∈ N y, DG.LiesOver φ q p}

end DerivedGeometry.Prestack

namespace GeometricLanglands

variable {k : Type u} [Field k] {G : Type v} [Group G] {𝔤 : Type w} [AddCommGroup 𝔤] [Module k 𝔤]

/-- The `Ǧ`-invariant polynomial functions on `ǧ*`, i.e. the `p ∈ Sym(ǧ)` fixed by the
algebra automorphisms `Sym(Ad g)`; they are the functions on `ǧ* // Ǧ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-nilpotent-singular-support-condition-stack-local-systems. -/
def adjointInvariantPolynomials (Ad : Representation k G 𝔤) : Set (SymmetricAlgebra k 𝔤) :=
  {p | ∀ g : G, SymmetricAlgebra.lift (SymmetricAlgebra.ι k 𝔤 ∘ₗ Ad g) p = p}

/-- The nilpotent cone of `ǧ*`: the `ξ` with `p(ξ) = p(0)` for every `G`-invariant polynomial `p`.
Caveat: this is the fibre over `0` of the characteristic polynomial map `χ : ǧ* → ǧ* // Ǧ` only
when `G` is Zariski-dense in `Ǧ`, for example `k` infinite and `Ǧ` connected reductive with
`G = Ǧ(k)`. At finite `k` the `G`-invariant polynomials separate orbits and
`nilpotentCone Ad = {0}`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-nilpotent-singular-support-condition-stack-local-systems. -/
def nilpotentCone (Ad : Representation k G 𝔤) : Set (Module.Dual k 𝔤) :=
  {ξ | ∀ p ∈ adjointInvariantPolynomials Ad,
    SymmetricAlgebra.lift ξ p = SymmetricAlgebra.lift (0 : Module.Dual k 𝔤) p}

/-- The fibre of `Sing(Loc_Ǧ)` over the local system with monodromy `σ : Γ →* Ǧ`: the locally
constant sections `H⁰(Σ, ǧ*_σ)` of the coadjoint local system, the `Γ`-invariants of `ǧ*` under
`Ad^* ∘ σ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-nilpotent-singular-support-condition-stack-local-systems. -/
noncomputable def singularFibre (Ad : Representation k G 𝔤) {Γ : Type x} [Group Γ] (σ : Γ →* G) :
    Submodule k (Module.Dual k 𝔤) :=
  Representation.invariants (Ad.dual.comp σ)

variable (Ad : Representation k G 𝔤) (Γ : Type x) [Group Γ]

/-- The `k`-points of `Sing(Loc_Ǧ)`: pairs of a monodromy `σ : Γ →* Ǧ` and a singular codirection
`ξ ∈ H⁰(Σ, ǧ*_σ)`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-nilpotent-singular-support-condition-stack-local-systems. -/
abbrev SingLocSys := Σ σ : Γ →* G, singularFibre Ad σ

/-- The zero section `Loc_Ǧ ⊆ Sing(Loc_Ǧ)`, the points with `ξ = 0`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-nilpotent-singular-support-condition-stack-local-systems. -/
def singZeroSection : Set (SingLocSys Ad Γ) := {x | x.2 = 0}

/-- The spectral global nilpotent cone `Nilp ⊆ Sing(Loc_Ǧ)`: the points `(σ, ξ)` with `ξ`
nilpotent. An object has nilpotent singular support when its singular support lies in `Nilp`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-nilpotent-singular-support-condition-stack-local-systems. -/
def globalNilpotentCone : Set (SingLocSys Ad Γ) := {x | (x.2 : Module.Dual k 𝔤) ∈ nilpotentCone Ad}

section Stack

open DerivedGeometry.Prestack

variable (k) in
/-- The curve `Σ` on which the local systems live: a closed oriented surface, for locally constant
torsors (Betti), or a smooth projective curve over `k`, for torsors with a connection (de Rham). Other
spaces and schemes are allowed.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered. -/
inductive LocSysDomain : Type (u + 1)
  /-- A topological space. -/
  | betti (M : TopCat.{u})
  /-- A scheme over `k`. -/
  | deRham (X : Over (Spec (CommRingCat.of k)))

/-- The stack of local systems on `Σ` with values in `Z`: the maps from the homotopy type of a space,
or from the de Rham stack of a scheme, to `Z`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered. -/
noncomputable def LocSysDomain.localSystems (T : LocSysDomain k) (Z : Prestack k) : Prestack k :=
  match T with
  | .betti M => mappingStackOfSpace M Z
  | .deRham X => LanglandsStatement.localSystems X Z

/-- Composition with `f : Z' ⟶ Z`, on stacks of local systems. -/
noncomputable def LocSysDomain.localSystemsMap (T : LocSysDomain k) {Z' Z : Prestack k}
    (f : Z' ⟶ Z) : T.localSystems Z' ⟶ T.localSystems Z :=
  match T with
  | .betti _ => mappingStack.map _ f
  | .deRham X => LanglandsStatement.localSystemsMap X f

/-- The stack `Loc_Ǧ(Σ)` of `Ǧ`-local systems on `Σ`, `Ǧ = Spec H`, as the maps from `Σ` to a
classifying stack `pt/Ǧ`. Singular supports are sets in its stack of singularities.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-spectral-category-qc-safe-version. -/
structure LocSysSingularSupport (T : LocSysDomain k) (H : Type u) [CommRing H] [HopfAlgebra k H] where
  /-- The stack `pt/Ǧ`. -/
  BG : Prestack k
  /-- The trivial torsor with its automorphisms, as a map to `pt/Ǧ`. -/
  η : classifyingPoints k H ⟶ BG.obj
  isClassifyingStack : IsClassifyingStack k H η

variable {T : LocSysDomain k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  (D : LocSysSingularSupport T H)

namespace LocSysSingularSupport

/-- The stack `Loc_Ǧ(Σ)`. -/
noncomputable abbrev loc : Prestack k :=
  T.localSystems D.BG

/-- The spectral global nilpotent cone `Nilp ⊆ Sing(Loc_Ǧ(Σ))`. A singular codirection at `σ` is a
section `A` of the coadjoint local system of `σ`, and it is nilpotent if `σ` has a reduction to a
parabolic `P` of `Ǧ` such that `A` vanishes on the deformations of this `P`-local system.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-spectral-category-qc-safe-version. -/
noncomputable def nilp [IsAlgClosed k] : SupportCondition D.loc := .ofCharts fun y =>
  {p | ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H')
      (P : LocSysSingularSupport T H') (f : P.BG ⟶ D.BG),
    HopfAlgebra.IsParabolic π ∧ IsInducedClassifyingMap π P.η D.η f ∧
      ∃ (y' : (smoothPoints P.loc : SSet.{u + 1}) _⦋0⦌)
        (e : SSet.Edge y.1 ((dgPointsMap (T.localSystemsMap f)).app _ y'.1))
        (φ : (algebraOf ((smoothPoints.algebra D.loc).app _ y)).1 ⟶
          (algebraOf ((smoothPoints.algebra P.loc).app _ y')).1)
        (x : PrimeSpectrum (DG.SingularityRingAlong φ)),
        (algebraEdge φ).edge = (dgPoints.algebra D.loc).app _ e.edge ∧
          DG.AnnihilatesImage φ x ∧ PrimeSpectrum.comap (DG.singularityProjection φ) x = p}

variable [CharZero k] (N : SupportCondition D.loc)

/-- `Coh_N(Loc_Ǧ(Σ))`: the coherent sheaves with singular support in `N`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-spectral-category-qc-safe-version. -/
noncomputable abbrev cohSupported : (QCoh D.loc : SSet.{u + 1}).Subcomplex :=
  supportedCoherent D.loc N

/-- `QC^!_N(Loc_Ǧ(Σ))`: the ind-coherent sheaves with singular support in `N`, generated under
filtered colimits by the coherent ones.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
Catalogue: rt-def-spectral-category-qc-safe-version. -/
noncomputable abbrev indSupported :
    (SSet.presheaves.{u} (D.cohSupported N : SSet.{u + 1})).Subcomplex :=
  SSet.indCategory (D.cohSupported N : SSet.{u + 1}) Cardinal.aleph0.{u} Cardinal.isRegular_aleph0

variable [IsAlgClosed k]

/-- The small spectral category `Coh_Nilp(Loc_Ǧ(Σ))`: the coherent sheaves with nilpotent singular
support.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, Definition 3.12(2).
Catalogue: rt-def-spectral-category-qc-safe-version. -/
noncomputable abbrev cohNilp : (QCoh D.loc : SSet.{u + 1}).Subcomplex :=
  D.cohSupported D.nilp

/-- The safe (large) spectral category `QC^!_Nilp(Loc_Ǧ(Σ))`: the ind-coherent sheaves with nilpotent
singular support.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §C.2, unnumbered.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, Definition 3.12(2).
Catalogue: rt-def-spectral-category-qc-safe-version. -/
noncomputable def qcNilp : (SSet.presheaves.{u} (D.cohNilp : SSet.{u + 1})).Subcomplex :=
  D.indSupported D.nilp

end LocSysSingularSupport

/-- The category of coherent character sheaves `Coh_N(Loc_Ǧ(T²))`: the small spectral category of the
torus `T²`. As `π₁(T²) = ℤ²`, the stack `Loc_Ǧ(T²)` is the derived commuting stack, the derived loop
space of `Ǧ/Ǧ`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, §3.8.1, prose.
Catalogue: rt-def-coherent-character-sheaves. -/
noncomputable def coherentCharacterSheaves [CharZero k] [IsAlgClosed k]
    (D : LocSysSingularSupport (.betti (TopCat.of (ULift.{u} (Circle × Circle))) : LocSysDomain k) H) :
    (QCoh D.loc : SSet.{u + 1}).Subcomplex :=
  D.cohNilp

/-- A Levi quotient `q : P̌ → M̌`, the quotient of an affine algebraic group by its unipotent radical, as
a map on functions: it is injective, and the functions on `M̌` that vanish at `1` generate the ideal of
the unipotent radical of `P̌`. The group `P̌` is smooth over a perfect field; in the source it is a
parabolic subgroup of a reductive group.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §12.7.4, statement
of Lemma 12.7.5.
Catalogue: rt-def-subcategory-indcoh-m-indcoh-singular-support-condition. -/
structure LeviQuotient (k : Type u) [Field k] [PerfectField k] (HP HM : Type u) [CommRing HP]
    [HopfAlgebra k HP] [Algebra.Smooth k HP] [CommRing HM] [HopfAlgebra k HM] where
  /-- Composition with the projection `P̌ → M̌`, on functions. -/
  q : HM →ₐc[k] HP
  injective : Function.Injective q
  isUnipotentRadical : HopfAlgebra.IsUnipotentRadical k
    ((RingHom.ker (Bialgebra.counitAlgHom k HM)).map q)

variable [PerfectField k] {HP HM : Type u} [CommRing HP] [HopfAlgebra k HP] [Algebra.Smooth k HP]
  [CommRing HM] [HopfAlgebra k HM] (L : LeviQuotient k HP HM) (D : LocSysSingularSupport T HP)

/-- The inverse image in `Sing(LS_P̌)`, along `LS_P̌ → LS_M̌`, of singular codirections `N` of `LS_M̌`: the
codirections `A ∘ dq` for `A` in `N`. The classifying stack of `M̌` may be any, by universality.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §12.7.4. -/
noncomputable def LeviQuotient.inverseImage (N : ∀ M : LocSysSingularSupport T HM, SupportCondition M.loc) :
    SupportCondition D.loc :=
  ⟨{x | ∃ (M : LocSysSingularSupport T HM) (f : D.BG ⟶ M.BG),
    IsInducedClassifyingMap L.q D.η M.η f ∧ x ∈ ((N M).pullback (T.localSystemsMap f)).points}⟩

/-- `Sing(LS_M̌) ×_{LS_M̌} LS_{P̌⁻} ⊆ Sing(LS_{P̌⁻})`: the codirections that come from `LS_M̌` along the
singular codifferential of `LS_{P̌⁻} → LS_M̌`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §12.7.4, statement
of Lemma 12.7.5.
Catalogue: rt-def-subcategory-indcoh-m-indcoh-singular-support-condition. -/
noncomputable def LeviQuotient.singularLocus : SupportCondition D.loc :=
  L.inverseImage D fun _ => ⊤

/-- `IndCoh_M̌(LS_{P̌⁻})`: the ind-coherent sheaves on `LS_{P̌⁻}` whose singular support lies in
`Sing(LS_M̌) ×_{LS_M̌} LS_{P̌⁻}`.
See more: Gaitsgory et al., *Proof of the geometric Langlands conjecture III*, §12.7.4, statement
of Lemma 12.7.5.
Catalogue: rt-def-subcategory-indcoh-m-indcoh-singular-support-condition. -/
noncomputable def LocSysSingularSupport.indCohLevi [CharZero k] :
    (SSet.presheaves.{u} (D.cohSupported (L.singularLocus D) : SSet.{u + 1})).Subcomplex :=
  D.indSupported (L.singularLocus D)

end Stack

end GeometricLanglands
