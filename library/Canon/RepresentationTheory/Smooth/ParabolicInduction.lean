import Canon.RepresentationTheory.Smooth.HeckeModule
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup

universe u

open CategoryTheory
open scoped NNReal

noncomputable section

namespace MeasureTheory.Measure

/-- `δ^{1/2}`: the character `h ↦ √δ_H(h)` of a locally compact group `H` with values in `ℂˣ`,
`δ_H` the modular character (`modularCharacter`, positive valued).
See more: casselman-admissible-representations, §3.1.
See more: bernstein-zelevinsky-induced, 2.3.
See more: getz-hahn, §9.3, unnumbered.
See more: getz-hahn, §11.1, eq. (11.1.1).
Catalogue: nt-def-parabolic-induction. -/
def sqrtModularCharacter (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] : H →* ℂˣ where
  toFun h := Units.mk0 ((NNReal.sqrt (modularCharacter h) : ℝ) : ℂ) (Complex.ofReal_ne_zero.2
    (NNReal.coe_ne_zero.2 (NNReal.sqrt_pos.2 (modularCharacterFun_pos h)).ne'))
  map_one' := Units.ext (by simp only [map_one, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one, Units.val_mk0, Units.val_one])
  map_mul' a b := Units.ext (by simp only [map_mul, NNReal.sqrt_mul, NNReal.coe_mul,
    Complex.ofReal_mul, Units.val_mk0, Units.val_mul])

end MeasureTheory.Measure

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `σ δ_P^{1/2}`: the representation `p ↦ δ_P(p)^{1/2} σ(pN)` of `P` inflated from the
representation `σ` of `M = P/N` and twisted by the square root of the modulus `δ_P`.
See more: casselman-admissible-representations, §3.1.
See more: bernstein-zelevinsky-induced, 2.3.
See more: getz-hahn, §9.3, unnumbered.
See more: getz-hahn, §11.1, eq. (11.1.1).
Catalogue: nt-def-parabolic-induction. -/
def normalizedInducingRep (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (σ : Representation ℂ (P ⧸ N) U) : Representation ℂ P U :=
  Representation.twist (σ.comp (QuotientGroup.mk' N))
    (MeasureTheory.Measure.sqrtModularCharacter P)

/-- Normalized parabolic induction `i_P^G σ = Ind_P^G(σ δ_P^{1/2})`: smooth `f : G → U` with
`f(pg) = δ_P(p)^{1/2} σ(pN) f(g)`, with `G` acting by right translation `(R_g f)(x) = f(xg)`.
See more: casselman-admissible-representations, §3.1.
See more: bernstein-zelevinsky-induced, 2.3.
See more: getz-hahn, §9.3, unnumbered.
See more: getz-hahn, §11.1, eq. (11.1.1).
Catalogue: nt-def-parabolic-induction. -/
def normalizedInduction (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (σ : Representation ℂ (P ⧸ N) U) :
    Representation ℂ G (P.smoothInductionSpace (P.normalizedInducingRep N σ)) :=
  P.smoothInducedRep _

/-- `i_P^G` on intertwining maps: `T : σ → σ'` induces `i_P^G T : i_P^G σ → i_P^G σ'`,
`f ↦ T ∘ f` (post-composition), the action on morphisms of the functor `i_P^G`.
See more: casselman-admissible-representations, §3.1.
See more: bernstein-zelevinsky-induced, 2.3.
Catalogue: nt-def-parabolic-induction. -/
def normalizedInductionMap (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    {U' : Type*} [AddCommGroup U'] [Module ℂ U'] {σ : Representation ℂ (P ⧸ N) U}
    {σ' : Representation ℂ (P ⧸ N) U'} (T : σ.IntertwiningMap σ') :
    (P.normalizedInduction N σ).IntertwiningMap (P.normalizedInduction N σ') where
  toLinearMap := (LinearMap.compLeft T.toLinearMap G).restrict fun f hf => by
    refine Submodule.iSup_induction _ (motive := fun f =>
      LinearMap.compLeft T.toLinearMap G f ∈ P.smoothInductionSpace (P.normalizedInducingRep N σ'))
      hf (fun K f hf => Submodule.mem_iSup_of_mem K ⟨fun p g => ?_, fun g k hk => ?_⟩)
      (by rw [map_zero]; exact zero_mem _) fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂
    · show T (f (p * g)) = P.normalizedInducingRep N σ' p (T (f g))
      rw [hf.1 p g]
      simp only [normalizedInducingRep, Representation.twist_apply, LinearMap.smul_apply,
        map_smul, MonoidHom.coe_comp, Function.comp_apply,
        Representation.IntertwiningMap.isIntertwining]
    · show T (f (g * k)) = T (f g)
      rw [hf.2 g k hk]
  isIntertwining' _ := rfl

/-- `ρ ≅ i_P^G σ` for a smooth irreducible representation `σ` of `P/N`, for an arbitrary
subgroup `P` and `N ⊴ P`; the principal series (`IsPrincipalSeries`) is the case `P` a minimal
parabolic, `N` its unipotent radical.
See more: casselman-admissible-representations, §3.1.
Catalogue: nt-def-principal-series-representation. -/
def IsNormalizedInductionOfIrreducible (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] {V : Type u} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop :=
  ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ (P ⧸ N) W),
    σ.IsSmooth ∧ σ.IsIrreducible ∧ Nonempty (ρ.Equiv (P.normalizedInduction N σ))

end Subgroup

namespace Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The pairing `⟨u, ũ⟩*` of `U` with the smooth dual `Ũ`: the canonical pairing `ũ(u)`, read as
the map `(σ ⊗ δ_P^{1/2}) ⊗ (σ̃ ⊗ δ_P^{1/2}) → δ_P` (`M` any topological group; the source: the
Levi of `P`, with a good compact subgroup `K` fixed for the later `∫_K`).
See more: casselman-admissible-representations, §3.1, unnumbered (before Proposition 3.1.3).
Catalogue: nt-con-pairing-between-twisted-and-its-contragredient. -/
def twistedPairing {M : Type*} [Group M] [TopologicalSpace M] (σ : Representation ℂ M V) :
    V →ₗ[ℂ] σ.smoothDual →ₗ[ℂ] ℂ :=
  σ.smoothPairing

/-- The degenerate subspace `V(N) = ⋃_{N₀} V(N₀)` of a representation of `N`, over the compact
open subgroups `N₀` of `N`, `V(N₀)` spanned by the `π(n)v - v`, `n ∈ N₀`; as their supremum.
See more: casselman-admissible-representations, §3.2, unnumbered.
Catalogue: nt-def-the-degenerate-subspace-v-n-of-a-smooth-n-representation. -/
def degenerateSubspace {N : Type*} [Group N] [TopologicalSpace N] (ρ : Representation ℂ N V) :
    Submodule ℂ V :=
  ⨆ N₀ : {N₀ : Subgroup N // IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N)}, ρ.averagingKernel N₀.1

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- `π_N`: the action of `P` on `V_N = V / V(N)` induced by `π`, for `N ⊴ P` (`V(N)` is
`P`-stable: `π(p)(π(n)v - v) = π(pnp⁻¹)π(p)v - π(p)v` and `pN₀p⁻¹` is compact open in `N`).
See more: casselman-admissible-representations, §3.2, unnumbered.
Catalogue: nt-def-jacquet-module. -/
def jacquetRep (ρ : Representation ℂ P V) (N : Subgroup P) [N.Normal] :
    Representation ℂ P (V ⧸ degenerateSubspace (ρ.comp N.subtype)) :=
  ρ.quotient _ fun p => by
    have hc (q : P) : Continuous fun n : N => MulAut.conjNormal q n :=
      continuous_induced_rng.2 (by simp only [Function.comp_def, MulAut.conjNormal_apply]; fun_prop)
    have hi (q : P) (n : N) : MulAut.conjNormal q (MulAut.conjNormal q⁻¹ n) = n :=
      Subtype.ext (by simp only [MulAut.conjNormal_apply]; group)
    refine iSup_le fun K => Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, v, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have key : ρ (p * k * p⁻¹) (ρ p v) = ρ p (ρ k v) := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
    refine Submodule.mem_iSup_of_mem ⟨K.1.map (MulAut.conjNormal p).toMonoidHom, ?_, ?_⟩
      (Submodule.subset_span ⟨MulAut.conjNormal p k, Subgroup.mem_map_of_mem _ hk, ρ p v, ?_⟩)
    · rw [Subgroup.coe_map]; exact K.2.1.image (hc p)
    · rw [Subgroup.coe_map]
      exact IsOpenMap.of_inverse (hc p⁻¹) (hi p) (fun n => by simpa only [inv_inv] using hi p⁻¹ n)
        _ K.2.2
    · show ρ p (ρ k v - v) = ρ (p * k * p⁻¹) (ρ p v) - ρ p v
      rw [map_sub, key]

/-- The Jacquet module `(π_N, V_N)`: `V_N = V / V(N)` as a representation of `P/N`, for `N ⊴ P`
with every `n ∈ N` in some compact open subgroup of `N` (so that `N` acts trivially on `V_N`).
See more: casselman-admissible-representations, §3.2, unnumbered.
Catalogue: nt-def-jacquet-module. -/
def jacquetModule (ρ : Representation ℂ P V) (N : Subgroup P) [N.Normal]
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀) :
    Representation ℂ (P ⧸ N) (V ⧸ degenerateSubspace (ρ.comp N.subtype)) where
  toFun := QuotientGroup.lift N (jacquetRep ρ N) fun n hn => by
    obtain ⟨N₀, hc, ho, hn₀⟩ := hN ⟨n, hn⟩
    refine MonoidHom.mem_ker.2 (LinearMap.ext fun x => ?_)
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
    show Submodule.Quotient.mk (ρ n v) = Submodule.Quotient.mk v
    exact (Submodule.Quotient.eq _).2 (Submodule.mem_iSup_of_mem ⟨N₀, hc, ho⟩
      (Submodule.subset_span ⟨⟨n, hn⟩, hn₀, v, rfl⟩))
  map_one' := map_one _
  map_mul' := map_mul _

end Representation
