import Canon.RepresentationTheory.Smooth.ParabolicInduction

universe u v

open CategoryTheory

noncomputable section

namespace Representation

variable {G : Type*} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- `V_a^{K₀} = P^{K₀}(π(a) V^{K₀}) = π(K₀ a K₀) V`: the span of the averages over `K₀` of the
translates `π(a) v` of the `K₀`-fixed vectors `v`.
See more: casselman-admissible-representations, §4.1, unnumbered (p.38).
Catalogue: nt-def-the-subspace-v-a-k0. -/
def doubleCosetSubspace (ρ : Representation ℂ G V) (K₀ : Subgroup G) (a : G) : Submodule ℂ V :=
  Submodule.span ℂ
    ((fun v => ρ.averagingProjection K₀ (ρ a v)) '' (invariants (ρ.comp K₀.subtype) : Set V))

/-- The stable subspace `V_{A^-}^{K₀}`: the common value of the `V_a^{K₀}` for `a ∈ A^-` with
`a N₁ a⁻¹ ⊆ N₀`, as their supremum (`0` if there is no such `a`).
See more: casselman-admissible-representations, §4.1, unnumbered (p.39).
Catalogue: nt-def-the-stable-subspace-v-a-k0. -/
def stableSubspace (ρ : Representation ℂ G V) (K₀ N₀ N₁ : Subgroup G) (Aminus : Set G) :
    Submodule ℂ V :=
  ⨆ (a : G) (_ : a ∈ Aminus ∧ ∀ n ∈ N₁, a * n * a⁻¹ ∈ N₀), ρ.doubleCosetSubspace K₀ a

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The restriction `V_{A^-}^{K₀} → V_N` of the canonical projection `V → V_N = V/V(N)`.
See more: casselman-admissible-representations, §4.1, unnumbered (p.40).
Catalogue: nt-def-canonical-lifting. -/
def stableProjection (ρ : Representation ℂ G V) (K₀ N₀ N₁ : Subgroup G) (Aminus : Set G)
    (P : Subgroup G) (N : Subgroup P) :
    ρ.stableSubspace K₀ N₀ N₁ Aminus →ₗ[ℂ]
      V ⧸ degenerateSubspace ((ρ.comp P.subtype).comp N.subtype) :=
  (degenerateSubspace ((ρ.comp P.subtype).comp N.subtype)).mkQ ∘ₗ
    (ρ.stableSubspace K₀ N₀ N₁ Aminus).subtype

/-- The canonical lifting `V_N^{M₀} → V_{A^-}^{K₀}`: the inverse of the stable projection
`V → V_N`, which is injective with image the `K₀ ∩ P`-fixed vectors of `V_N` (Prop. 4.1.4).
See more: casselman-admissible-representations, §4.1, unnumbered (p.40).
Catalogue: nt-def-canonical-lifting. -/
def canonicalLifting (ρ : Representation ℂ G V) (K₀ N₀ N₁ : Subgroup G) (Aminus : Set G)
    (P : Subgroup G) (N : Subgroup P) [N.Normal]
    (hinj : Function.Injective (ρ.stableProjection K₀ N₀ N₁ Aminus P N))
    (hrange : LinearMap.range (ρ.stableProjection K₀ N₀ N₁ Aminus P N) =
      invariants ((jacquetRep (ρ.comp P.subtype) N).comp (K₀.subgroupOf P).subtype)) :
    invariants ((jacquetRep (ρ.comp P.subtype) N).comp (K₀.subgroupOf P).subtype) ≃ₗ[ℂ]
      ρ.stableSubspace K₀ N₀ N₁ Aminus :=
  ((LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)).symm

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The canonical pairing for one `K₀`: `⟨u, ũ⟩_N = ⟨v, ṽ⟩` on `V_N^{M₀} × W_{N'}^{M₀}`, `v`, `ṽ`
the canonical lifts of `u`, `ũ` (for `P` and `P'`; the source: `W = V~`, `P' = P⁻`, `B` the
pairing).
See more: casselman-admissible-representations, §4.2, unnumbered (paragraph following the proof of
Lemma 4.2.2).
Catalogue: nt-def-canonical-pairing-between-a-jacquet-module-and-the-jacquet-m. -/
def canonicalPairingAt (ρ : Representation ℂ G V) (ρ' : Representation ℂ G W)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (K₀ N₀ N₁ N₀' N₁' : Subgroup G) (Aminus Aminus' : Set G)
    (P P' : Subgroup G) (N : Subgroup P) [N.Normal] (N' : Subgroup P') [N'.Normal]
    (hinj : Function.Injective (ρ.stableProjection K₀ N₀ N₁ Aminus P N))
    (hrange : LinearMap.range (ρ.stableProjection K₀ N₀ N₁ Aminus P N) =
      invariants ((jacquetRep (ρ.comp P.subtype) N).comp (K₀.subgroupOf P).subtype))
    (hinj' : Function.Injective (ρ'.stableProjection K₀ N₀' N₁' Aminus' P' N'))
    (hrange' : LinearMap.range (ρ'.stableProjection K₀ N₀' N₁' Aminus' P' N') =
      invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp (K₀.subgroupOf P').subtype)) :
    invariants ((jacquetRep (ρ.comp P.subtype) N).comp (K₀.subgroupOf P).subtype) →ₗ[ℂ]
      invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp (K₀.subgroupOf P').subtype) →ₗ[ℂ] ℂ :=
  LinearMap.compl₁₂ B ((ρ.stableSubspace K₀ N₀ N₁ Aminus).subtype ∘ₗ
      (ρ.canonicalLifting K₀ N₀ N₁ Aminus P N hinj hrange).toLinearMap)
    ((ρ'.stableSubspace K₀ N₀' N₁' Aminus').subtype ∘ₗ
      (ρ'.canonicalLifting K₀ N₀' N₁' Aminus' P' N' hinj' hrange').toLinearMap)

/-- The canonical pairing `⟨ , ⟩_N : V_N × W_{N'} → ℂ` (the source: `V_N × V~_{N⁻}`), glued from
the pairings `canonicalPairingAt` of a family `K i` of `K₀`'s directed under `≤` (`hdir`), with
the data of Prop. 4.1.4 for each `K i` (`hinj`, `hrange`, `hinj'`, `hrange'`), every pair
`(u, ũ)` fixed by some `K i ∩ P`, `K i ∩ P'` (`hcover`) and Lemma 4.2.2 (`hcompat`: the values at
two such `K i` agree): `⟨u, ũ⟩_N = ⟨v, ṽ⟩` for the canonical lifts at any `K i` fixing `u`, `ũ`.
See more: casselman-admissible-representations, §4.2, unnumbered (paragraph following the proof of
Lemma 4.2.2).
Catalogue: nt-def-canonical-pairing-between-a-jacquet-module-and-the-jacquet-m. -/
def canonicalPairing (ρ : Representation ℂ G V) (ρ' : Representation ℂ G W)
    (B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) {ι : Type*} (K N₀ N₁ N₀' N₁' : ι → Subgroup G)
    (Aminus Aminus' : ι → Set G) (P P' : Subgroup G) (N : Subgroup P) [N.Normal]
    (N' : Subgroup P') [N'.Normal]
    (hinj : ∀ i, Function.Injective (ρ.stableProjection (K i) (N₀ i) (N₁ i) (Aminus i) P N))
    (hrange : ∀ i, LinearMap.range (ρ.stableProjection (K i) (N₀ i) (N₁ i) (Aminus i) P N) =
      invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K i).subgroupOf P).subtype))
    (hinj' : ∀ i,
      Function.Injective (ρ'.stableProjection (K i) (N₀' i) (N₁' i) (Aminus' i) P' N'))
    (hrange' : ∀ i,
      LinearMap.range (ρ'.stableProjection (K i) (N₀' i) (N₁' i) (Aminus' i) P' N') =
        invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K i).subgroupOf P').subtype))
    (hdir : ∀ i j, ∃ k, K k ≤ K i ∧ K k ≤ K j)
    (hcover : ∀ (u : V ⧸ degenerateSubspace ((ρ.comp P.subtype).comp N.subtype))
      (w : W ⧸ degenerateSubspace ((ρ'.comp P'.subtype).comp N'.subtype)), ∃ i,
      u ∈ invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K i).subgroupOf P).subtype) ∧
        w ∈ invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K i).subgroupOf P').subtype))
    (hcompat : ∀ i j u w
      (hu : u ∈ invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K i).subgroupOf P).subtype))
      (hw : w ∈
        invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K i).subgroupOf P').subtype))
      (hu' : u ∈ invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K j).subgroupOf P).subtype))
      (hw' : w ∈
        invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K j).subgroupOf P').subtype)),
      ρ.canonicalPairingAt ρ' B (K i) (N₀ i) (N₁ i) (N₀' i) (N₁' i) (Aminus i) (Aminus' i) P P'
          N N' (hinj i) (hrange i) (hinj' i) (hrange' i) ⟨u, hu⟩ ⟨w, hw⟩ =
        ρ.canonicalPairingAt ρ' B (K j) (N₀ j) (N₁ j) (N₀' j) (N₁' j) (Aminus j) (Aminus' j) P P'
          N N' (hinj j) (hrange j) (hinj' j) (hrange' j) ⟨u, hu'⟩ ⟨w, hw'⟩) :
    (V ⧸ degenerateSubspace ((ρ.comp P.subtype).comp N.subtype)) →ₗ[ℂ]
      (W ⧸ degenerateSubspace ((ρ'.comp P'.subtype).comp N'.subtype)) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun u w => ρ.canonicalPairingAt ρ' B (K (hcover u w).choose) (N₀ (hcover u w).choose)
      (N₁ (hcover u w).choose) (N₀' (hcover u w).choose) (N₁' (hcover u w).choose)
      (Aminus (hcover u w).choose) (Aminus' (hcover u w).choose) P P' N N'
      (hinj _) (hrange _) (hinj' _) (hrange' _) ⟨u, (hcover u w).choose_spec.1⟩
      ⟨w, (hcover u w).choose_spec.2⟩)
    (fun u₁ u₂ w => by
      have hi := hcover u₁ w
      have hj := hcover u₂ w
      obtain ⟨i, hi⟩ := hi
      obtain ⟨j, hj⟩ := hj
      have hk := hdir i j
      obtain ⟨k, hki, hkj⟩ := hk
      have h₁ : u₁ ∈
          invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K k).subgroupOf P).subtype) :=
        (mem_invariants _ u₁).2 fun g => (mem_invariants _ u₁).1 hi.1
          ⟨g.1, Subgroup.mem_subgroupOf.2 (hki (Subgroup.mem_subgroupOf.1 g.2))⟩
      have h₂ : u₂ ∈
          invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K k).subgroupOf P).subtype) :=
        (mem_invariants _ u₂).2 fun g => (mem_invariants _ u₂).1 hj.1
          ⟨g.1, Subgroup.mem_subgroupOf.2 (hkj (Subgroup.mem_subgroupOf.1 g.2))⟩
      have hw : w ∈
          invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K k).subgroupOf P').subtype) :=
        (mem_invariants _ w).2 fun g => (mem_invariants _ w).1 hi.2
          ⟨g.1, Subgroup.mem_subgroupOf.2 (hki (Subgroup.mem_subgroupOf.1 g.2))⟩
      exact (hcompat _ k (u₁ + u₂) w _ _ (add_mem h₁ h₂) hw).trans (Eq.symm
        ((congrArg₂ (· + ·) (hcompat _ k u₁ w _ _ h₁ hw) (hcompat _ k u₂ w _ _ h₂ hw)).trans
          (LinearMap.map_add₂ _ _ _ _).symm)))
    (fun c u w => by
      have h := hcover u w
      obtain ⟨i, hu, hw⟩ := h
      exact (hcompat _ i (c • u) w _ _ (Submodule.smul_mem _ c hu) hw).trans (Eq.symm
        ((congrArg (HSMul.hSMul c) (hcompat _ i u w _ _ hu hw)).trans
          (LinearMap.map_smul₂ _ _ _ _).symm)))
    (fun u w₁ w₂ => by
      have hi := hcover u w₁
      have hj := hcover u w₂
      obtain ⟨i, hi⟩ := hi
      obtain ⟨j, hj⟩ := hj
      have hk := hdir i j
      obtain ⟨k, hki, hkj⟩ := hk
      have hu : u ∈
          invariants ((jacquetRep (ρ.comp P.subtype) N).comp ((K k).subgroupOf P).subtype) :=
        (mem_invariants _ u).2 fun g => (mem_invariants _ u).1 hi.1
          ⟨g.1, Subgroup.mem_subgroupOf.2 (hki (Subgroup.mem_subgroupOf.1 g.2))⟩
      have h₁ : w₁ ∈
          invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K k).subgroupOf P').subtype) :=
        (mem_invariants _ w₁).2 fun g => (mem_invariants _ w₁).1 hi.2
          ⟨g.1, Subgroup.mem_subgroupOf.2 (hki (Subgroup.mem_subgroupOf.1 g.2))⟩
      have h₂ : w₂ ∈
          invariants ((jacquetRep (ρ'.comp P'.subtype) N').comp ((K k).subgroupOf P').subtype) :=
        (mem_invariants _ w₂).2 fun g => (mem_invariants _ w₂).1 hj.2
          ⟨g.1, Subgroup.mem_subgroupOf.2 (hkj (Subgroup.mem_subgroupOf.1 g.2))⟩
      exact (hcompat _ k u (w₁ + w₂) _ _ hu (add_mem h₁ h₂)).trans (Eq.symm
        ((congrArg₂ (· + ·) (hcompat _ k u w₁ _ _ hu h₁) (hcompat _ k u w₂ _ _ hu h₂)).trans
          (LinearMap.map_add _ _ _).symm)))
    (fun c u w => by
      have h := hcover u w
      obtain ⟨i, hu, hw⟩ := h
      exact (hcompat _ i u (c • w) _ _ hu (Submodule.smul_mem _ c hw)).trans (Eq.symm
        ((congrArg (HSMul.hSMul c) (hcompat _ i u w _ _ hu hw)).trans
          (LinearMap.map_smul _ _ _).symm)))

/-- The exponents (central characters) of `π` with respect to `P`: the restrictions to `A ≤ Z(M)`,
`M = P/N`, of the characters `χ` of `Z(M)` with `(V_N)_{χ,∞} ≠ 0`.
See more: casselman-admissible-representations, §4.4, unnumbered (paragraph before Theorem 4.4.6).
Catalogue: nt-def-exponents-of-a-representation-jacquet. -/
def jacquetExponents (ρ : Representation ℂ G V) (P : Subgroup G) (N : Subgroup P) [N.Normal]
    (hN : ∀ n : N, ∃ N₀ : Subgroup N, IsCompact (N₀ : Set N) ∧ IsOpen (N₀ : Set N) ∧ n ∈ N₀)
    (A : Subgroup (Subgroup.center (P ⧸ N))) : Set (A →* ℂˣ) :=
  {ψ | ∃ χ : Subgroup.center (P ⧸ N) →* ℂˣ, χ.comp A.subtype = ψ ∧
    (jacquetModule (ρ.comp P.subtype) N hN).centralMaxGenEigenspace χ ≠ ⊥}

variable (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]

/-- An (irreducible) `π` is of type `{σ}`: `π_N` has `ρ δ_P^{1/2}` as a composition factor (an
irreducible subquotient) for some `ρ` in the class `{σ} = {wσ}`.
See more: casselman-admissible-representations, §7.3, unnumbered.
Catalogue: nt-def-type-of-an-admissible-representation. -/
def IsOfJacquetFactorType {X : Type*} [AddCommGroup X] [Module ℂ X]
    (orbit : Set (Representation ℂ (P ⧸ N) X)) (ρ : Representation ℂ G V) : Prop :=
  ∃ τ ∈ orbit, ∃ (Y : Subrepresentation (jacquetRep (ρ.comp P.subtype) N))
    (T : Y.toRepresentation.IntertwiningMap (P.normalizedInducingRep N τ)), Function.Surjective T

/-- A finite-length `π` is of type `{σ}`: every irreducible composition factor of `π` is.
See more: casselman-admissible-representations, §7.3, unnumbered.
Catalogue: nt-def-type-of-an-admissible-representation. -/
def AllFactorsOfJacquetFactorType {X : Type*} [AddCommGroup X] [Module ℂ X]
    (orbit : Set (Representation ℂ (P ⧸ N) X)) (ρ : Representation ℂ G V) : Prop :=
  ∀ (Y : Subrepresentation ρ) (Z : Type v) [AddCommGroup Z] [Module ℂ Z]
    (τ : Representation ℂ G Z) (T : Y.toRepresentation.IntertwiningMap τ),
    Function.Surjective T → τ.IsIrreducible → IsOfJacquetFactorType P N orbit τ

end Representation
