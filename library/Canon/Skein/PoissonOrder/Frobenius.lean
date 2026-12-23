import Canon.Skein.PoissonOrder.Basic
import Canon.AlgebraicTopology.FactorizationHomology.HarishChandra

noncomputable section

open TensorProduct

variable {k H U Z Aq : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring U] [Bialgebra k U]
  [CommRing Z] [Algebra k Z] [Ring Aq] [Algebra k Aq]

variable (fr : H →ₐ[k] U) (δ : U →ₗ[k] U ⊗[k] U) (P : PoissonAlgebra k Z)
  (MA : Bialgebra.ModuleAlgebra k H Aq)

/-- A Frobenius Poisson order `(A_q, Z, D)`: an algebra `A_q ∈ Rep_q(G)`, a Poisson algebra `Z`
with a Poisson `G`-action (through `U`, with cobracket `δ`), a central embedding `Fr^*(Z) ⊂ A_q`
in `Rep_q(G)` (`i(fr(h).z) = h.i(z)`), and `D : Z → Der(A_q)` making `(A_q, Z)` a Poisson order.
See more: ganev-jordan-safronov, Definition 3.16.
See more: ganev-jordan-safronov, §1.4, unnumbered.
Catalogue: qt-def-frobenius-poisson-order. -/
structure FrobeniusPoissonOrder extends PoissonOrder P Aq where
  /-- The `G`-action on `Z`. -/
  actZ : Bialgebra.ModuleAlgebra k U Z
  /-- The action is Poisson: `x.{a, b} = {x₍₁₎.a, x₍₂₎.b} + (δx)'.a (δx)''.b`. -/
  act_bracket (x : U) (a b : Z) : actZ.act x (P.bracket a b) =
    lift (P.bracket.compl₁₂ (actZ.act.toLinearMap.flip a) (actZ.act.toLinearMap.flip b))
        (Coalgebra.comul (R := k) x) +
      lift ((LinearMap.mul k Z).compl₁₂ (actZ.act.toLinearMap.flip a)
        (actZ.act.toLinearMap.flip b)) (δ x)
  /-- `Fr^*(Z) → A_q` is a map in `Rep_q(G)`. -/
  toAlgHom_act (h : H) (z : Z) : toAlgHom (actZ.act (fr h) z) = MA.act h (toAlgHom z)

/-- The Hopf kernel `u ⊆ H` of `fr`: a sub-bialgebra (`Δ(u) ⊆ u ⊗ u`) with `fr(h) = ε(h) 1` for
`h ∈ u`, whose augmentation ideal `u⁺ = u ∩ ker ε` generates `ker fr`, `H · u⁺ = ker fr` (the exact
sequence `u → H → U` of (1.1); for the source's normal `u_q(𝔤)` the left ideal `H · u⁺` is the
two-sided ideal of (1.1)). See more: the small quantum group `u_q(𝔤) = ker Fr ⊆ U_q^L(𝔤)`.
See more: ganev-jordan-safronov, §3.5, unnumbered, p. 28.
See more: ganev-jordan-safronov, §1.4, eq. (1.1), p. 5.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
structure HopfAlgebra.KernelSubalgebra where
  /-- The subalgebra `u ⊆ H`. -/
  toSubalgebra : Subalgebra k H
  /-- `u` is a subcoalgebra: `Δ(h) ∈ u ⊗ u`. -/
  comul_mem (h : H) (hh : h ∈ toSubalgebra) : Coalgebra.comul (R := k) h ∈
    LinearMap.range (TensorProduct.map toSubalgebra.val.toLinearMap toSubalgebra.val.toLinearMap)
  /-- `u` lies in the kernel of `fr`: `fr(h) = ε(h) 1`. -/
  fr_eq (h : H) (hh : h ∈ toSubalgebra) : fr h = algebraMap k U (Coalgebra.counit (R := k) h)
  /-- Exactness of `u → H → U`: `u⁺` generates the kernel of `fr`, `H · u⁺ = ker fr`. -/
  ker_eq : Ideal.span {h : H | h ∈ toSubalgebra ∧ Coalgebra.counit (R := k) h = 0} =
    RingHom.ker fr

namespace FrobeniusPoissonOrder

variable {fr δ P MA} (O : FrobeniusPoissonOrder fr δ P MA)

/-- The invariants `Z^G = {z | x.z = ε(x) z for all x}`.
See more: ganev-jordan-safronov, Definition 3.19.
Catalogue: qt-def-g-hamiltonian-frobenius-poisson-order. -/
def invariants : Submodule k Z :=
  ⨅ x : U, LinearMap.ker (O.actZ.act x - Coalgebra.counit (R := k) x • LinearMap.id)

variable {H' OG : Type*} [Ring H'] [Algebra k H'] [CommRing OG] [Algebra k OG]
  (S : HopfAlgebra.MomentMapSetup k H H') (incl : OG →ₐ[k] H')

/-- A Frobenius quantum moment map: a quantum moment map `μ_q : O_q(G) → A_q` such that
`O(G) ⊂ O_q(G) → A_q` factors through `Z ⊂ A_q`, as `μ^* : O(G) → Z`.
See more: ganev-jordan-safronov, §1.4, unnumbered.
Catalogue: qt-def-frobenius-quantum-moment-map. -/
structure FrobeniusQuantumMomentMap extends
    HopfAlgebra.QuantumMomentMap S.coaction S.action MA.act.toLinearMap where
  /-- The induced `μ^* : O(G) → Z`. -/
  classical : OG →ₐ[k] Z
  toAlgHom_incl (h : OG) : toAlgHom (incl h) = O.toAlgHom (classical h)

variable (MG : Bialgebra.ModuleAlgebra k U OG) (dr : OG →ₗ[k] OG ⊗[k] U)

/-- A weakly `G`-Hamiltonian Frobenius Poisson order `(A_q, Z, μ_q, μ)`: a quantum moment map
`μ_q` and a classical moment map `μ` (`G`-equivariant, `{μ^* h, a} = ∑ᵢ μ^*(ã(eⁱ).h) eᵢ.a`) with
`μ_q ∘ incl = i ∘ μ^*`.
See more: ganev-jordan-safronov, Definition 3.18.
Catalogue: qt-def-weakly-g-hamiltonian-frobenius-poisson-order. -/
structure WeaklyHamiltonian extends FrobeniusQuantumMomentMap O S incl where
  classical_act (x : U) (h : OG) : classical (MG.act x h) = O.actZ.act x (classical h)
  classical_bracket (h : OG) (a : Z) : P.bracket (classical h) a =
    lift ((LinearMap.mul k Z).compl₁₂ classical.toLinearMap (O.actZ.act.toLinearMap.flip a)) (dr h)

/-- A `G`-Hamiltonian Frobenius Poisson order: weakly `G`-Hamiltonian, with `D(z)(μ_q(h)) = 0`
and `D(z)` `U_q^L(𝔤)`-equivariant for every `z ∈ Z^G`.
See more: ganev-jordan-safronov, Definition 3.19.
Catalogue: qt-def-g-hamiltonian-frobenius-poisson-order. -/
structure Hamiltonian extends WeaklyHamiltonian O S incl MG dr where
  derivation_toAlgHom (z : Z) (hz : z ∈ O.invariants) (h : H') :
    O.derivation z (toAlgHom h) = 0
  derivation_act (z : Z) (hz : z ∈ O.invariants) (x : H) (a : Aq) :
    O.derivation z (MA.act x a) = MA.act x (O.derivation z a)

namespace WeaklyHamiltonian

variable {O S incl MG dr} (W : WeaklyHamiltonian O S incl MG dr) (ξq : H' →ₐ[k] k)

/-- The moment map ideal `I ⊆ Z`, generated by the `μ^*(h)` with `h ∈ O(G)` vanishing at `ξ`,
the restriction of `ξ_q` to `O(G)`.
See more: ganev-jordan-safronov, §3.5, unnumbered, p. 28.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
def momentIdeal : Ideal Z :=
  Ideal.span (W.classical '' (RingHom.ker (ξq.comp incl) : Set OG))

/-- `A_q / I = A_q / i(I) A_q`, the sheaf of algebras over `μ⁻¹(ξ) = Spec(Z / I)`.
See more: ganev-jordan-safronov, §3.5, unnumbered, p. 28.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
abbrev MomentFiber : Type _ :=
  Aq ⧸ O.fiberIdeal (W.momentIdeal ξq)

/-- `E^ξ = (A_q / I) ⫽ u = (A_q / I_q)^u`: the classes `[a]` with `h.a - ε(h) a ∈ I_q` for
`h ∈ u`, `u` the Hopf kernel of `fr` (source: `u = u_q(𝔤) = ker Fr`).
See more: ganev-jordan-safronov, §3.5, unnumbered, p. 28.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
def smallReduction (u : HopfAlgebra.KernelSubalgebra fr) : Submodule k (Aq ⧸ W.reductionIdeal ξq) :=
  Submodule.map ((W.reductionIdeal ξq).mkQ.restrictScalars k) (⨅ h : u.toSubalgebra,
    ((W.reductionIdeal ξq).restrictScalars k).comap
      (MA.act (h : H) - Coalgebra.counit (R := k) (h : H) • LinearMap.id))

end WeaklyHamiltonian

end FrobeniusPoissonOrder
