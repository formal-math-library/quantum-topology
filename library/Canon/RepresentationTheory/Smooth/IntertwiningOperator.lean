import Canon.RepresentationTheory.Smooth.GeometricLemma

open MeasureTheory MeasureTheory.Measure

noncomputable section

namespace DoubleCoset

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- `G_w^{**}`: the complement in `G` of the closure of the double coset `C(w) = PwQ`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-con-the-sets-g-w-g-w-and-subspaces-i-w-i-w. -/
def awayFromClosure (P Q : Subgroup G) (w : Quotient (P : Set G) Q) : Set G :=
  (closure {g | mk P Q g = w})ᶜ

/-- `G_w^* = G_w^{**} ∪ PwQ`, in which `PwQ` is closed.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-con-the-sets-g-w-g-w-and-subspaces-i-w-i-w. -/
def awayFromClosureWithCell (P Q : Subgroup G) (w : Quotient (P : Set G) Q) : Set G :=
  awayFromClosure P Q w ∪ {g | mk P Q g = w}

end DoubleCoset

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `I_w^{**} ⊆ i_P^G σ`: the induced functions supported in `G_w^{**}`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-con-the-sets-g-w-g-w-and-subspaces-i-w-i-w. -/
def awayFromClosureSubspace (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (Q : Subgroup G) (σ : Representation ℂ (P ⧸ N) U) (w : DoubleCoset.Quotient (P : Set G) Q) :
    Submodule ℂ (P.smoothInductionSpace (P.normalizedInducingRep N σ)) where
  carrier := {f | Function.support f.1 ⊆ DoubleCoset.awayFromClosure P Q w}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, Function.support_zero, Set.empty_subset]
  add_mem' hf hf' := (Function.support_add _ _).trans (Set.union_subset hf hf')
  smul_mem' c f hf := (Function.support_const_smul_subset c f.1).trans hf

/-- `I_w^* ⊆ i_P^G σ`: the induced functions supported in `G_w^*`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-con-the-sets-g-w-g-w-and-subspaces-i-w-i-w. -/
def awayFromClosureWithCellSubspace (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (Q : Subgroup G) (σ : Representation ℂ (P ⧸ N) U)
    (w : DoubleCoset.Quotient (P : Set G) Q) :
    Submodule ℂ (P.smoothInductionSpace (P.normalizedInducingRep N σ)) where
  carrier := {f | Function.support f.1 ⊆ DoubleCoset.awayFromClosureWithCell P Q w}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, Function.support_zero, Set.empty_subset]
  add_mem' hf hf' := (Function.support_add _ _).trans (Set.union_subset hf hf')
  smul_mem' c f hf := (Function.support_const_smul_subset c f.1).trans hf

variable [MeasurableSpace G]

/-- Bruhat's map `P_σ f(g) = ∫_P σ^{-1}δ_P^{1/2}(p) f(pg) dp`, i.e. the integrand is
`δ_P(p)^{1/2} σ(p⁻¹N) f(pg)`, for a measure `dp` on `P`.
See more: casselman-admissible-representations, §6.4, unnumbered (relation to Bruhat [11]).
Catalogue: nt-con-the-surjection-p-c-c-g-u-i-g-p. -/
def inductionAverage (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (σ : Representation ℂ (P ⧸ N) U) (μ : Measure P) (f : G → U) (g : G) : U :=
  ∑ᶠ u : U, (μ.real ((fun p : P => ((sqrtModularCharacter P p : ℂˣ) : ℂ) •
    σ (QuotientGroup.mk p⁻¹) (f (p * g))) ⁻¹' {u}) : ℂ) • u

/-- `Λ_{x⁻¹,dn}(f) = ∫ f(xn) dn`, the integral over `N'` (the source's
`(x⁻¹N_Θx ∩ N_Ω)\N_Ω ≅ N_{w⁻¹}`) against the measure `dn`, `x` a representative of `w`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-con-the-map-x-1-dn-i-w-n-x-1-1-2. -/
def intertwiningFunctional (N' : Subgroup G) (μ : Measure N') (x : G) (f : G → U) : U :=
  ∑ᶠ u : U, (μ.real ((fun n : N' => f (x * n)) ⁻¹' {u}) : ℂ) • u

/-- The standard intertwining operator `T_{x⁻¹}(σ) : i_P^G σ → i_Q^G τ` (`τ = x⁻¹σ`): the
`G`-morphism which corresponds under Frobenius reciprocity to `Λ_{x⁻¹,dn}`, i.e.
`(T f)(1) = ∫ f(xn) dn` for `f ∈ I_w^*`, `w = PxQ`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-con-standard-intertwining-operator. -/
structure StandardIntertwiningOperator (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P)
    [N.Normal] (σ : Representation ℂ (P ⧸ N) U) (Q : Subgroup G) [LocallyCompactSpace Q]
    (NQ : Subgroup Q) [NQ.Normal] (τ : Representation ℂ (Q ⧸ NQ) U) (x : G) (N' : Subgroup G)
    (μ : Measure N') where
  /-- The `G`-morphism `i_P^G σ → i_Q^G τ`. -/
  toIntertwiningMap : (P.normalizedInduction N σ).IntertwiningMap (Q.normalizedInduction NQ τ)
  /-- Frobenius reciprocity: `(T f)(1) = Λ_{x⁻¹,dn}(f)` on `I_w^*`, `w = PxQ`. -/
  apply_one : ∀ f ∈ P.awayFromClosureWithCellSubspace N Q σ (DoubleCoset.mk P Q x),
    (toIntertwiningMap f).1 1 = intertwiningFunctional N' μ x f.1

/-- `γ(σ)`: the scalar with `T_{x⁻¹}(xσ) T_x(σ) = γ(σ) · id` on `i_P^G σ ≠ 0`, for standard
operators `T = T_x(σ) : i_P^G σ → i_Q^G τ` (representative `x⁻¹`) and
`T' = T_{x⁻¹}(xσ) : i_Q^G τ → i_P^G σ` (representative `x`) whose composite is scalar.
See more: casselman-admissible-representations, §6.6, unnumbered.
Catalogue: nt-def-the-scalar-attached-to-a-self-intertwining-of-i-g-p. -/
def reducibilityScalar {P : Subgroup G} [LocallyCompactSpace P] {N : Subgroup P} [N.Normal]
    {σ : Representation ℂ (P ⧸ N) U} {Q : Subgroup G} [LocallyCompactSpace Q] {NQ : Subgroup Q}
    [NQ.Normal] {τ : Representation ℂ (Q ⧸ NQ) U} {x : G} {N₁ N₂ : Subgroup G} {μ₁ : Measure N₁}
    {μ₂ : Measure N₂} (T : StandardIntertwiningOperator P N σ Q NQ τ x⁻¹ N₁ μ₁)
    (T' : StandardIntertwiningOperator Q NQ τ P N σ x N₂ μ₂)
    [Nontrivial (P.smoothInductionSpace (P.normalizedInducingRep N σ))]
    (h : ∃ c : ℂ, ∀ f, T'.toIntertwiningMap (T.toIntertwiningMap f) = c • f) : ℂ :=
  h.choose

/-- `π_Θ = i_{P_Θ}^G δ_Θ^{-1/2} = Ind_{P_Θ}^G 1`: smooth `f : G → ℂ` with `f(pg) = f(g)`, i.e.
`C^∞(P_Θ\G)`, with `G` acting by right translation.
See more: casselman-admissible-representations, §8.1, unnumbered.
Catalogue: nt-con-the-family-of-representations-i-g-p-1-2. -/
def trivialInduction (P : Subgroup G) :
    Representation ℂ G (P.smoothInductionSpace (Representation.trivial ℂ P ℂ)) :=
  P.smoothInducedRep _

/-- `Σ_{Θ ≠ ∅} π_Θ ⊆ π_∅`: the sum over the nonempty `Θ ⊆ Δ` of the `π_Θ`, inside `π_∅`.
See more: casselman-admissible-representations, §8.1, unnumbered.
Catalogue: nt-def-steinberg-representation. -/
def steinbergSubspace {Δ : Type*} (P : Set Δ → Subgroup G) :
    Submodule ℂ ((P ∅).smoothInductionSpace (Representation.trivial ℂ (P ∅) ℂ)) :=
  (⨆ Θ : {Θ : Set Δ // Θ.Nonempty}, (P Θ).smoothInductionSpace
    (Representation.trivial ℂ (P Θ) ℂ)).comap ((P ∅).smoothInductionSpace _).subtype

/-- The Steinberg representation `π_∅ / Σ_{Θ ≠ ∅} π_Θ`, for `P_∅ = P ∅` the minimal parabolic
(`π_∅ = Ind_{P_∅}^G 1` with right translation, i.e. `(P ∅).trivialInduction`).
See more: casselman-admissible-representations, §8.1, unnumbered.
Catalogue: nt-def-steinberg-representation. -/
def steinbergRep {Δ : Type*} (P : Set Δ → Subgroup G) :
    Representation ℂ G (_ ⧸ steinbergSubspace P) :=
  ((P ∅).smoothInducedRep _).quotient _ fun g f hf => by
    show LinearMap.funLeft ℂ ℂ (· * g) f.1 ∈ ⨆ Θ : {Θ : Set Δ // Θ.Nonempty},
      (P Θ).smoothInductionSpace (Representation.trivial ℂ (P Θ) ℂ)
    refine Submodule.iSup_induction _ (motive := fun h => LinearMap.funLeft ℂ ℂ (· * g) h ∈
      ⨆ Θ : {Θ : Set Δ // Θ.Nonempty}, (P Θ).smoothInductionSpace
        (Representation.trivial ℂ (P Θ) ℂ)) hf
      (fun Θ h hh => Submodule.mem_iSup_of_mem Θ ((P Θ.1).smoothInducedRep _ g ⟨h, hh⟩).2)
      (by rw [map_zero]; exact zero_mem _) fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂

end Subgroup
