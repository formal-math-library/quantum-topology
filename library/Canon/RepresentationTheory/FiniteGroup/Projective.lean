import Canon.RepresentationTheory.FiniteGroup.Constructions
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Induced

noncomputable section

open scoped MonoidAlgebra

universe u v w

namespace LinearMap

variable {A : Type u} {V : Type v} {U : Type w} [Ring A] [AddCommGroup V] [Module A V]
  [AddCommGroup U] [Module A U]

/-- A homomorphism `f : V → U` is an essential monomorphism when it is injective and every
homomorphism `g : U → W` for which `g ∘ f` is injective is itself injective. The modules `W` range
over the universe of `U`; this loses nothing, since it suffices to test the quotients `U ⧸ N`.
See more: webb-finite-group-rep-theory, §8.5, unnumbered, p. 135.
Catalogue: rt-def-essential-extension. -/
def IsEssentialMono (f : V →ₗ[A] U) : Prop :=
  Function.Injective f ∧ ∀ (W : Type w) [AddCommGroup W] [Module A W] (g : U →ₗ[A] W),
    Function.Injective (g ∘ₗ f) → Function.Injective g

end LinearMap

namespace Representation

variable {R : Type u} {G : Type v} {V : Type w} [CommRing R] [Group G] [AddCommGroup V]
  [Module R V]

/-- An `RG`-module `ρ` is `H`-free, for a subgroup `H ≤ G`, when it is isomorphic to an induced
module `W↑^G_H` for some `RH`-module `W`. Induction is Mathlib's `Representation.ind` along the
inclusion `H → G`. The module `W` ranges over the universe of `V`, which loses nothing, because
`W` embeds in `W↑^G_H`.

Not claimed: that `G` is finite, as it is in Webb. `G` is any group and `H` any subgroup, and
`W↑^G_H` is always the tensor induction `RG ⊗_{RH} W`, also when `H` has infinite index. No
condition is put on `W`: a `1`-free module `RG ⊗_R W` need not be projective.
See more: webb-finite-group-rep-theory, §11.3, unnumbered, p. 194.
Catalogue: rt-def-h-free-module. -/
def IsInduced (H : Subgroup G) (ρ : Representation R G V) : Prop :=
  ∃ (W : Type w) (_ : AddCommGroup W) (_ : Module R W) (σ : Representation R H W),
    Nonempty (ρ.Equiv (ind H.subtype σ))

section FixedPoints

variable (ρ : Representation R G V)

/-- The restriction `res^H_K : U^H → U^K` on fixed points, for subgroups `K ≤ H ≤ G`. It is the
inclusion of `H`-fixed vectors among the `K`-fixed vectors. Webb introduces it for `H ≤ G` as
`res^G_H : U^G ↪ U^H` (§11.3, p. 194), which is `resInvariants ρ le_top`, and uses `res^H_K` for
`K ≤ H` in Lemma 11.3.1; §12.5 (p. 243) writes it out as `res^H_K : U^H → U^K`.
See more: webb-finite-group-rep-theory, §11.3, unnumbered, p. 194.
Catalogue: rt-not-restriction-conjugation-maps-fixed-point-submodules. -/
def resInvariants {K H : Subgroup G} (hKH : K ≤ H) :
    invariants (ρ.comp H.subtype) →ₗ[R] invariants (ρ.comp K.subtype) :=
  Submodule.inclusion fun _ hv k ↦ hv ⟨k, hKH k.2⟩

/-- The conjugation `c_g : U^H → U^{ᵍH}`, `u ↦ g u`, onto the fixed points of the conjugate
subgroup `ᵍH = g H g⁻¹`.
See more: webb-finite-group-rep-theory, §11.3, unnumbered, p. 194.
Catalogue: rt-not-restriction-conjugation-maps-fixed-point-submodules. -/
def conjInvariants (H : Subgroup G) (g : G) :
    invariants (ρ.comp H.subtype) →ₗ[R]
      invariants (ρ.comp (H.map (MulAut.conj g : G →* G)).subtype) :=
  (ρ g).restrict fun v hv ↦ by
    rw [mem_invariants] at hv ⊢
    rintro ⟨x, hx⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp hx
    have hv' : ρ h v = v := hv ⟨h, hh⟩
    change ρ (g * h * g⁻¹) (ρ g v) = ρ g v
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply,
      hv']

/-- The relative trace `tr^H_K : U^K → U^H`, `u ↦ Σᵢ hᵢ u`, where `h₁, …, hₙ` are representatives
of the left cosets `hᵢ(H ∩ K)` of `H ∩ K` in `H`, assumed finitely many. Each coset contributes
`h u`, which does not depend on the representative `h` because `u` is `K`-fixed, so no choice is
made. For `K ≤ H` this is Webb's `tr^H_K`; Webb's `tr^G_H : U^H → U^G` of §11.3 is
`relativeTrace ρ H ⊤`.

Not claimed: `K ≤ H` is not a hypothesis. For `K ≰ H` the map is `tr^H_{H ∩ K}` applied to `u` as
an `H ∩ K`-fixed vector, a map Webb does not name; the identities of his Lemma 11.3.1 are stated
for `K ≤ H`.
See more: webb-finite-group-rep-theory, §11.3, unnumbered, p. 194.
Catalogue: rt-def-relative-trace-map. -/
def relativeTrace (K H : Subgroup G) [(K.subgroupOf H).FiniteIndex] :
    invariants (ρ.comp K.subtype) →ₗ[R] invariants (ρ.comp H.subtype) :=
  letI := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  LinearMap.codRestrict _
    (∑ q : H ⧸ K.subgroupOf H, Quotient.liftOn' q
      (fun h : H ↦ ρ h ∘ₗ (invariants (ρ.comp K.subtype)).subtype) fun a b hab ↦ by
        ext u
        have hu : ρ (a : G)⁻¹ (ρ b u) = u := by
          have := (mem_invariants _ _).mp u.2
            ⟨_, Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)⟩
          simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_mul,
            InvMemClass.coe_inv, map_mul, Module.End.mul_apply] using this
        change ρ (a : G) u = ρ (b : G) u
        calc ρ (a : G) u = ρ (a : G) (ρ (a : G)⁻¹ (ρ b u)) := by rw [hu]
          _ = ρ b u := self_inv_apply _ _ _)
    fun u ↦ by
      rw [mem_invariants]
      intro h
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, LinearMap.sum_apply, map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun q ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change ρ (h : G) (ρ (x : G) u) = ρ ((h * x : H) : G) u
      rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply]

end FixedPoints

section Permutation

variable (R) in
/-- The orbit sum `Ω̃ = Σ_{ω ∈ Ω} ω` of a finite set `Ω`, an element of the permutation module
`R Ω`. Webb writes it `Ω̃` here because the bar is used for something else in this context.

Not claimed: that `Ω` is a single orbit. The sum runs over all of `Ω` and uses no group action:
Webb's `Ω` is an `H`-set, and the action enters only through `Representation.ofMulAction R H Ω`,
whose carrier is this `R[Ω]`. Webb's coefficients are a field `k` of characteristic `p`; here `R`
is any commutative ring. For `Ω` empty the sum is `0`.
Regime: the source assumes `Ω` is an `H`-set and `Ω̃` an element of the permutation module `kΩ`;
here `Ω` is any finite type with no action; recovered by reading `R[Ω]` as the carrier of
`Representation.ofMulAction R H Ω` for an `H`-set `Ω`.
See more: webb-finite-group-rep-theory, §12.5, unnumbered, p. 245.
Catalogue: rt-not-orbit-sum-notation-permutation-module. -/
def orbitSum (Ω : Type*) [Fintype Ω] : R[Ω] :=
  ∑ ω : Ω, MonoidAlgebra.single ω 1

/-- For a set `𝒮` of subgroups of `G`, an `RG`-module `ρ` is an `𝒮`-projective permutation module
(an `ℓ`-permutation `𝒮`-projective module when `R = ℤ_ℓ`) when it is a direct summand of a
transitive permutation module `R Ω`. Here `Ω` is a finite, nonempty, transitive `G`-set, and
the stabiliser of each point is subconjugate to some member of `𝒮`: it lies in `g S g⁻¹` for
some `S ∈ 𝒮` and `g ∈ G`. This is the same as asking that `Ω ≅ G/S'` for some subgroup `S'`
contained in a member of `𝒮`, so that `R (G/S)` qualifies for every subgroup `S` of finite index
in `G` that lies in a member of `𝒮`, whether or not `𝒮` is closed under conjugation.
⸢Direct summand⸣ means that there are module maps `i : ρ → R Ω` and `p : R Ω → ρ`
with `p ∘ i = 1`. The set `Ω` ranges over `Type`, which loses nothing, because a finite `G`-set
is isomorphic to one on some `Fin n`.

Not claimed: closure under direct sums; a summand of a sum of several such `R (G/S)` need not
qualify, as in Broué. Broué's `G` is finite and his `R` is `ℤ_ℓ`; here `G` is any group and `R` any
commutative ring, and for `G` infinite only subgroups of finite index contribute. For `𝒮 = ∅` no
module qualifies, not even `0`.
See more: broue-1990-isometries-parfaites, §2A, unnumbered (before Lemme 2.2), p. 66.
Catalogue: rt-def-permutation-s-projective-module. -/
def IsPermProjective (𝒮 : Set (Subgroup G)) (ρ : Representation R G V) : Prop :=
  ∃ (Ω : Type) (_ : MulAction G Ω) (_ : Finite Ω) (_ : MulAction.IsPretransitive G Ω)
    (_ : Nonempty Ω),
    (∀ ω : Ω, ∃ S ∈ 𝒮, ∃ g : G, MulAction.stabilizer G ω ≤ S.map (MulAut.conj g : G →* G)) ∧
    ∃ (i : IntertwiningMap ρ (ofMulAction R G Ω)) (p : IntertwiningMap (ofMulAction R G Ω) ρ),
      p.comp i = IntertwiningMap.id ρ

end Permutation

end Representation
