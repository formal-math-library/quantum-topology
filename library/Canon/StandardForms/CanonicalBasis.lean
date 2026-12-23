/-
Root datum quantum groups, integrable modules and presented highest weight modules.
-/
import Canon.QuantumGroup.IntegralForm
import Canon.QuantumGroup.LusztigCanonicalBasis
import Canon.QuantumGroup.Triangular
import Canon.QuantumGroup.WeightModule
import Canon.QuantumGroup.UqBar
import Canon.QuantumGroup.IntegrableModule
import Canon.LinearAlgebra.RootSystem.RootDatumOfType
import Canon.StandardForms.CanonicalBasis.RationalQuantumGroup

/-!
# Highest weight modules for canonical bases

The notions needed to state the theorems on canonical and crystal bases of the integrable highest
weight modules in their standard form: the quantum group of a root datum, its negative part with
its canonical basis and weight spaces, integrable modules, and the module presented by the
relations of a highest weight vector.  The quantum group over `ℚ(q)` itself is in
`Canon.StandardForms.CanonicalBasis.RationalQuantumGroup`.

## Main definitions

* `StandardForms.CanonicalBasis.rootDatumLattice D`,
  `weightLatticeDatum root coroot form h₇ h₈ h`: the lattice data of a root datum `(Y, X)` and of
  simple roots in a group `P` with an inner product and simple coroots in `Hom (P, ℤ)`.
* `StandardForms.CanonicalBasis.IsIntegrable R V`, `IsIntegrableHighestWeight R V wt v`:
  integrable modules and integrable highest weight modules.
* `StandardForms.CanonicalBasis.highestWeightForm R V v hv`, `IsBarInvolution R V v hv ψ`: the
  integral form and the bar involution of a highest weight module.
* `StandardForms.CanonicalBasis.negWeightSpace R ν`: the part `(U⁻)_{-ν}` of the negative part.
* `StandardForms.CanonicalBasis.negCanonicalBasis R`: the canonical basis of the negative part.
* `StandardForms.CanonicalBasis.PresentedModule R wt`: the quotient of the quantum group by the
  left ideal of the relations of a highest weight vector of weight `wt`.
-/

noncomputable section

namespace StandardForms.CanonicalBasis

open QuantumGroup

variable {I : Type*} {C : CartanDatum I}

/-- The lattice data of the quantum group of a root datum `(Y, X)` of a Cartan datum: the
generators `K_μ` are indexed by `μ` in `Y`, the element of `Y` in the commutator of `E_i` and
`F_i` is `(i · i / 2) i = d_i i`, and `K_μ E_i K_{-μ} = q ^ ⟨μ, i'⟩ E_i`, where `i` and `i'` are
the images of an index in `Y` and in `X`.

See more: khovanov-lauda-iii p.7 -/
def rootDatumLattice {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X]
    [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (D : C.cartan.RootDatumOfType X Y) : LatticeDatum C Y :=
  LatticeDatum.mk (fun i => C.d i • D.coroot i)
    (fun j => (D.pairing.flip (D.root j)).toAddMonoidHom) fun i j => by
      simp [D.pairing_coroot_root]

/-- The lattice data of Kashiwara's quantum group `U_q(𝔤)`, by which its torus enters the relations:
the generators `q ^ h` are indexed by `h` in `P* = Hom (P, ℤ)`, the element `t_i` in the commutator
of `e_i` and `f_i` is `q ^ ((α_i, α_i) h_i / 2) = q ^ (d_i h_i)`, and
`q ^ h e_i q ^ (-h) = q ^ ⟨h, α_i⟩ e_i`.  They are formed from simple roots `α_i` in a group `P`,
simple coroots `h_i` in `P*` and an inner product `( , )` on `P`, with `(α_i, α_i) = 2 d_i`, with
`⟨h_i, λ⟩ = 2 (α_i, λ) / (α_i, α_i)` for every `λ` and with `⟨h_i, α_j⟩` the Cartan matrix.

See more: kashiwara-saito-geometric-crystal p.3
Convention: the group, roots, coroots and inner product that the source starts from are arguments and are not kept in the value. `( , )` is the restriction to `P` of the source's form on `𝔱*`, rational-valued. `P` is any abelian group, so a lattice is allowed; the form is not asked to be symmetric or positive, nor the roots and coroots independent: only `P* = Hom (P, ℤ)`, `(α_i, α_i)` and `⟨h, α_i⟩` enter these data. -/
def weightLatticeDatum {P : Type*} [AddCommGroup P] (root : I → P) (coroot : I → P →+ ℤ)
    (form : P →+ P →+ ℚ) (_h₇ : ∀ i, form (root i) (root i) = 2 * (C.d i : ℚ))
    (_h₈ : ∀ i lam, (coroot i lam : ℚ) = 2 * form (root i) lam / form (root i) (root i))
    (h : ∀ i j, coroot i (root j) = C.cartan i j) : LatticeDatum C (P →+ ℤ) :=
  LatticeDatum.mk (fun i => C.d i • coroot i) (fun i => AddMonoidHom.eval (root i))
    fun i j => by simp [h]

/-- A module `V` over the quantum group over `ℚ(q)` is integrable when it is the sum of its
weight spaces at integral weights and every `E_i` and every `F_i` acts locally nilpotently on it.

See more: standard textbooks
Convention: the sum of weight spaces is then direct, as `q` is not a root of unity; a weight is an additive map on the group of the `K_μ`, which for a root datum `(Y, X)` is an element of `X`. -/
structure IsIntegrable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) (V : Type*)
    [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
    [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V] : Prop where
  /-- `V` is the sum of its weight spaces at integral weights. -/
  typeOne : IsTypeOne (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V
  /-- Every `E_i` is locally nilpotent on `V`. -/
  nilpotent_E : ∀ (i : I) (v : V), ∃ m : ℕ,
    Uq.E (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ m • v = 0
  /-- Every `F_i` is locally nilpotent on `V`. -/
  nilpotent_F : ∀ (i : I) (v : V), ∃ m : ℕ,
    Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R i ^ m • v = 0

variable {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

section Modules

variable (V : Type*) [AddCommGroup V] [Module (RatFunc ℚ) V] [Module (RationalQuantumGroup R) V]
  [IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) V]

/-- `V` is an integrable highest weight module of highest weight `wt` with highest weight vector
`v`: it is integrable, `v` is a nonzero vector of weight `wt` killed by every `E_i`, and `v`
generates `V`.

See more: standard textbooks -/
structure IsIntegrableHighestWeight (wt : Λ →+ ℤ) (v : V) : Prop extends IsIntegrable R V where
  /-- `v` is a highest weight vector of weight `wt`. -/
  highest : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V wt v
  /-- `v` generates `V`. -/
  generates : Submodule.span (RationalQuantumGroup R) {v} = ⊤

/-- The integral form `V_A = U⁻_A v` of a module with a highest weight vector `v`, for
`A = ℤ[q, q⁻¹]`: the `A`-span of the vectors `u v`, for `u` in the subalgebra `U⁻_A` generated
over `A` by the divided powers of the `F_i`.

See more: standard textbooks
Convention: `v` is any highest weight vector; it need not generate `V`, and then this is the integral form of the submodule that it generates. -/
def highestWeightForm {wt : Λ →+ ℤ} (v : V)
    (_hv : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V wt v) :
    Submodule (laurentSubalgebra ℤ ℚ) V :=
  Submodule.span (laurentSubalgebra ℤ ℚ)
    ((fun u : RationalQuantumGroup R => u • v) ''
      (Uq.lusztigFormNeg ℤ ℚ R : Set (RationalQuantumGroup R)))

/-- A `ℚ`-linear map `ψ` of a module with a highest weight vector `v` is its bar involution when
`ψ (u v) = ū v` for every `u` in the negative part `U⁻`, where `u ↦ ū` is the bar involution of
the quantum group.

See more: standard textbooks
Convention: this is the defining condition of the bar involution of a highest weight module; that exactly one map satisfies it is a theorem on those modules when they are integrable. `v` is any highest weight vector; it need not generate `V`, and then this asks only that `ψ` restrict to the bar involution of the submodule that `v` generates. -/
def IsBarInvolution [Module ℚ V] {wt : Λ →+ ℤ} (v : V)
    (_hv : IsHighestWeightVector (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R V wt v)
    (ψ : V →ₗ[ℚ] V) : Prop :=
  ∀ u ∈ Uq.negPart (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R,
    ψ (u • v) = id (α := RationalQuantumGroup R) (Uq.barInvolution R u) • v

end Modules

/-- The part `(U⁻)_{-ν}` of the negative part, for `ν` in the nonnegative root cone: the span of
the monomials `F_{i₁} ⋯ F_{iᵣ}` in which each index `i` occurs `ν i` times.

See more: standard textbooks -/
def negWeightSpace (ν : I →₀ ℕ) : Submodule (RatFunc ℚ) (RationalQuantumGroup R) :=
  Submodule.span (RatFunc ℚ) {x | ∃ w : List I, LusztigFree.weight w = ν ∧
    x = (w.map (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R)).prod}

/-- The canonical basis `B` of the negative part `U⁻` of a quantum group over `ℚ(q)`: Lusztig's
canonical basis of his algebra `f` carried to `U⁻` by the rule `θ_i ↦ F_i`.

See more: standard textbooks
Convention: an element of `B` is the value at the `F_i` of a noncommutative polynomial whose class in `f` lies in the canonical basis of `f`; this is the image of that basis under the isomorphism `f ≅ U⁻`, `θ_i ↦ F_i`. -/
def negCanonicalBasis : Set (RationalQuantumGroup R) :=
  FreeAlgebra.lift (RatFunc ℚ)
      (Uq.F (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) ''
    {w | LusztigAlgebraB.mk C w ∈ LusztigAlgebraB.canonicalBasis C}

/-- The exponent `⟨h_i, λ⟩` of a weight given by the additive map `wt` on the group of the `K_μ`:
the quotient of `wt (root i) = d_i ⟨h_i, λ⟩` by `d_i`, as a natural number. -/
def corootValue (wt : Λ →+ ℤ) (i : I) : ℕ :=
  (wt (R.root i) / (C.d i : ℤ)).toNat

/-- The left ideal of the quantum group generated by all `E_i`, all `K_μ - q ^ (wt μ)` and all
`F_i ^ (⟨h_i, λ⟩ + 1)`. -/
def presentationIdeal (wt : Λ →+ ℤ) :
    Submodule (RationalQuantumGroup R) (RationalQuantumGroup R) :=
  Submodule.span _
    (Set.range (Uq.E (RatFunc ℚ) (genericParameter ℚ) R) ∪
      Set.range (fun μ => Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ -
        algebraMap (RatFunc ℚ) _ ((genericParameter ℚ ^ wt μ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) ∪
      Set.range fun i => Uq.F (RatFunc ℚ) (genericParameter ℚ) R i ^ (corootValue R wt i + 1))

/-- The module `M(λ)` presented by the relations of a highest weight vector: the quotient of the
quantum group over `ℚ(q)` by the left ideal generated by all `E_i`, all `K_μ - q ^ ⟨μ, λ⟩` and
all `F_i ^ (⟨h_i, λ⟩ + 1)`, for a dominant weight `λ`, given by the map `wt : μ ↦ ⟨μ, λ⟩`.

See more: standard textbooks
Convention: `⟨h_i, λ⟩` is read as `wt (root i) / d i`; the module is meant for dominant weights, and a negative value of this quotient is replaced by `0`. -/
def PresentedModule (wt : Λ →+ ℤ) : Type _ :=
  RationalQuantumGroup R ⧸ presentationIdeal R wt

namespace PresentedModule

variable (wt : Λ →+ ℤ)

instance instAddCommGroup : AddCommGroup (PresentedModule R wt) :=
  Submodule.Quotient.addCommGroup (presentationIdeal R wt)

instance instModuleUq : Module (RationalQuantumGroup R) (PresentedModule R wt) :=
  Submodule.Quotient.module (presentationIdeal R wt)

instance instModuleField : Module (RatFunc ℚ) (PresentedModule R wt) :=
  Submodule.Quotient.module' (presentationIdeal R wt)

/-- `M(λ)` as a vector space over `ℚ`. -/
instance instModuleRat : Module ℚ (PresentedModule R wt) :=
  Module.compHom (PresentedModule R wt) (algebraMap ℚ (RatFunc ℚ))

instance instIsScalarTower :
    IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R) (PresentedModule R wt) :=
  inferInstanceAs (IsScalarTower (RatFunc ℚ) (RationalQuantumGroup R)
    (RationalQuantumGroup R ⧸ presentationIdeal R wt))

/-- The generator `v` of `M(λ)`: the class of `1`.

See more: standard textbooks -/
def vector : PresentedModule R wt :=
  (presentationIdeal R wt).mkQ 1

end PresentedModule

end StandardForms.CanonicalBasis

end
