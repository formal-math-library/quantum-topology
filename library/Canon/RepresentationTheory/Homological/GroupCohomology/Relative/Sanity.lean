import Canon.Lemmas.ComplementaryLemmas.RelativeExt.Uniqueness
import Canon.RepresentationTheory.Homological.GroupCohomology.Relative
import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.Topology.Instances.ZMod

universe u

open CategoryTheory MonoidalCategory

namespace Rep

section Topological

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Agreement: for a discrete group `G` (the finite case of the source) every `H`-equivariant
function lies in `Ind_H^G M`, which is then Mathlib's `coind`.
Catalogue: nt-def-coinduced-module. -/
theorem mem_contCoind_of_discreteTopology [DiscreteTopology G] (H : Subgroup G) (M : Rep.{u} k H)
    (f : Representation.coindV H.subtype M.ρ) : f ∈ (contCoind H M).toSubmodule :=
  IsLocallyConstant.of_discrete _

/-- Non-instance: on a connected group every element of `Ind_H^G M` is constant, so a non-constant
equivariant function is not in it.
Catalogue: nt-def-coinduced-module. -/
theorem contCoind_apply_eq_of_preconnectedSpace [PreconnectedSpace G] (H : Subgroup G)
    (M : Rep.{u} k H) (f : Representation.coindV H.subtype M.ρ)
    (hf : f ∈ (contCoind H M).toSubmodule) (x y : G) : f.1 x = f.1 y :=
  IsLocallyConstant.apply_eq_of_preconnectedSpace hf x y

/-- Agreement with Mathlib's continuous coinduction: for the discrete topologies on `k` and `M`,
`f ∈ Ind_H^G M` iff `f` is continuous, i.e. iff `f` underlies an element of
`ContRepresentation.coindV` along `H.subtype` of the continuous representation `M.ρ`.
Catalogue: nt-def-coinduced-module. -/
theorem mem_contCoind_iff_exists_coindV [TopologicalSpace k] [DiscreteTopology k]
    (H : Subgroup G) (M : Rep.{u} k H) [TopologicalSpace M] [DiscreteTopology M]
    (f : Representation.coindV H.subtype M.ρ) :
    haveI : IsTopologicalAddGroup M :=
      { continuous_add := continuous_of_discreteTopology
        continuous_neg := continuous_of_discreteTopology }
    haveI : ContinuousSMul k M := ⟨continuous_of_discreteTopology⟩
    f ∈ (contCoind H M).toSubmodule ↔
      ∃ F ∈ ContRepresentation.coindV ⟨H.subtype, continuous_subtype_val⟩
        (ContRepresentation.ofMonoidHom
          { toFun h := ⟨M.ρ h, continuous_of_discreteTopology⟩
            map_one' := ContinuousLinearMap.coe_injective (map_one M.ρ)
            map_mul' a b := ContinuousLinearMap.coe_injective (map_mul M.ρ a b) }),
        ⇑F = f.1 := by
  refine ⟨fun hf => ⟨⟨f.1, hf.continuous⟩, fun h x => f.2 h x, rfl⟩, ?_⟩
  rintro ⟨F, -, hF⟩
  show IsLocallyConstant f.1
  rw [← hF]
  exact (IsLocallyConstant.iff_continuous _).2 F.continuous

variable (H : Subgroup G) [H.Normal] (M N : Rep.{u} k G)

/-- Agreement: for a discrete group `G`, `Hom_H(M, N)` is all of `Hom(M, N)^H`.
Catalogue: nt-def-smooth-locally-invariant-hom-module-hom-h-m-n. -/
theorem mem_smoothLinHom_of_discreteTopology [DiscreteTopology G]
    (f : Representation.invariants ((M.ρ.linHom N.ρ).comp H.subtype)) :
    f ∈ (smoothLinHom H M N).toSubmodule :=
  show ∃ U : OpenSubgroup G, ∀ h ∈ U, (Rep.of (M.ρ.linHom N.ρ)).ρ h f.1 = f.1 from
    ⟨{ toSubgroup := H, isOpen' := isOpen_discrete _ }, fun h hh => f.2 ⟨h, hh⟩⟩

/-- Non-instance: on a connected group the only open subgroup is `G`, so an element of `Hom_H(M, N)`
is `G`-invariant; a non-equivariant `H`-invariant map is not in `Hom_H(M, N)`.
Catalogue: nt-def-smooth-locally-invariant-hom-module-hom-h-m-n. -/
theorem smoothLinHom_invariant_of_preconnectedSpace [PreconnectedSpace G]
    (f : Representation.invariants ((M.ρ.linHom N.ρ).comp H.subtype))
    (hf : f ∈ (smoothLinHom H M N).toSubmodule) (g : G) : M.ρ.linHom N.ρ g f.1 = f.1 := by
  obtain ⟨U, hU⟩ := hf
  have hU' : (U : Set G) = Set.univ := IsClopen.eq_univ ⟨U.isClosed, U.isOpen⟩ ⟨1, U.one_mem⟩
  exact hU g (by rw [← SetLike.mem_coe, hU']; trivial)

namespace RelExt

variable {H M} (E : RelExt H M)

/-- Non-instance: `Ext_H^r(M, -) := Hom_H(M, -)` in every degree is not a relative Ext when
`Hom_H(M, I) ≠ 0` for some injective discrete module `I`, since `Ext¹_H(M, I)` must vanish.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
theorem not_forall_nonempty_ext_iso_smoothLinHomFunctor (I : DiscreteRep k G) (hI : Injective I)
    (hne : ¬ Limits.IsZero ((smoothLinHomFunctor H M).obj I)) :
    ¬ ∀ r, Nonempty (E.ext r ≅ smoothLinHomFunctor H M) :=
  fun h => hne ((E.isZero_of_injective 0 I hI).of_iso ((h 1).some.app I).symm)

/-- Dimension shifting: for `0 → N₁ → I → N₃ → 0` with `I` injective in `Mod_G`, the connecting
map `Extʳ_H(M, N₃) → Extʳ⁺¹_H(M, N₁)` is surjective.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
theorem δ_surjective {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (h₁ : S.X₁.IsDiscrete) (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete)
    (hI : Injective (⟨S.X₂, h₂⟩ : DiscreteRep k G)) (r : ℕ)
    (y : (E.ext (r + 1)).obj ⟨S.X₁, h₁⟩) : ∃ x, (E.δ hS h₁ h₂ h₃ r).hom x = y := by
  refine (E.exact₁ hS h₁ h₂ h₃ r y).1 ?_
  rw [(E.isZero_of_injective r _ hI).eq_of_tgt ((E.ext (r + 1)).map
    (ObjectProperty.homMk (X := ⟨S.X₁, h₁⟩) (Y := ⟨S.X₂, h₂⟩) S.f)) 0]
  rfl

end RelExt

end Topological

end Rep

namespace Representation

variable {k G ι : Type*} [CommRing k] [Group G] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))

/-- Characterisation: `(∏ᵢ Mᵢ)^G = ∏ᵢ Mᵢ^G` (the action is diagonal).
Catalogue: nt-def-product-g-module. -/
theorem mem_invariants_pi (v : ∀ i, V i) :
    v ∈ (pi ρ).invariants ↔ ∀ i, v i ∈ (ρ i).invariants :=
  ⟨fun h i g => congrFun (h g) i, fun h g => funext fun i => h i g⟩

/-- Characterisation (`∏ᵢ Mᵢ` is the product in `Rep k G`): each projection
`∏ᵢ Mᵢ → Mᵢ` is a `G`-map.
Catalogue: nt-def-product-g-module. -/
theorem isIntertwiningMap_proj (i : ι) : IsIntertwiningMap (pi ρ) (ρ i) (LinearMap.proj i) :=
  ⟨fun _ _ => rfl⟩

/-- Characterisation (`∏ᵢ Mᵢ` is the product in `Rep k G`): `G`-maps `fᵢ : W → Mᵢ` assemble to
the `G`-map `w ↦ (fᵢ w)ᵢ : W → ∏ᵢ Mᵢ`.
Catalogue: nt-def-product-g-module. -/
theorem isIntertwiningMap_pi {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) (f : ∀ i, W →ₗ[k] V i)
    (hf : ∀ i, IsIntertwiningMap σ (ρ i) (f i)) :
    IsIntertwiningMap σ (pi ρ) (LinearMap.pi f) :=
  ⟨fun g w => funext fun i => (hf i).isIntertwining g w⟩

end Representation

namespace Rep.IsCompatiblePair

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characterisation: the identity pair induces the identity of `Hʳ(G, M)`.
Catalogue: nt-def-compatible-pair-f-h-and-the-induced-map-on-cohomology. -/
theorem contCohomologyMap_id (M : DiscreteRep k G) (r : ℕ) :
    (⟨fun _ _ => rfl⟩ : IsCompatiblePair M.obj M.obj (ContinuousMonoidHom.id G).toMonoidHom
      LinearMap.id).contCohomologyMap (ContinuousMonoidHom.id G) r = 𝟙 _ := by
  refine (congrArg (fun f => HomologicalComplex.homologyMap f r) ?_).trans
    (HomologicalComplex.homologyMap_id _ r)
  ext i x : 3
  rfl

/-- Characterisation: `(f₁ ∘ f₂, h₂ ∘ h₁)_r = (f₂, h₂)_r ∘ (f₁, h₁)_r`.
Catalogue: nt-def-compatible-pair-f-h-and-the-induced-map-on-cohomology. -/
theorem contCohomologyMap_comp {G' G'' : Type u} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [Group G''] [TopologicalSpace G''] [IsTopologicalGroup G'']
    {M : DiscreteRep k G} {M' : DiscreteRep k G'} {M'' : DiscreteRep k G''}
    (α₁ : G' →ₜ* G) (α₂ : G'' →ₜ* G') {β₁ : M.obj →ₗ[k] M'.obj} {β₂ : M'.obj →ₗ[k] M''.obj}
    (h₁ : IsCompatiblePair M.obj M'.obj α₁.toMonoidHom β₁)
    (h₂ : IsCompatiblePair M'.obj M''.obj α₂.toMonoidHom β₂) (r : ℕ) :
    (⟨fun g m => (congrArg β₂ (h₁.map_ρ (α₂ g) m)).trans (h₂.map_ρ g (β₁ m))⟩ :
      IsCompatiblePair M.obj M''.obj (α₁.comp α₂).toMonoidHom (β₂ ∘ₗ β₁)).contCohomologyMap
        (α₁.comp α₂) r = h₁.contCohomologyMap α₁ r ≫ h₂.contCohomologyMap α₂ r := by
  refine (congrArg (fun f => HomologicalComplex.homologyMap f r) ?_).trans
    (HomologicalComplex.homologyMap_comp _ _ r)
  ext i x : 3
  rfl

end Rep.IsCompatiblePair

namespace groupCohomology.CupProduct

variable {G : Type} [Group G]

/-- Test (degree `(0,0)`): for the multiplication `ℤ ⊗ ℤ → ℤ` the cup product
`H⁰(G, ℤ) × H⁰(G, ℤ) → H⁰(G, ℤ)` is multiplication in `ℤ^G = ℤ`.
Catalogue: nt-con-cup-product-2. -/
theorem cup_H0_unit (c : CupProduct ℤ G) (x y : H0 (𝟙_ (Rep ℤ G))) :
    @id ℤ ((H0Iso _).hom.hom (c.cup (λ_ (𝟙_ (Rep ℤ G))).hom 0 0 0 rfl x y)).1 =
      @id ℤ ((H0Iso _).hom.hom x).1 * @id ℤ ((H0Iso _).hom.hom y).1 := by
  rw [c.cup_zero]
  rfl

/-- Non-instance: the zero family is not a cup product, since `[1] ∪ [1] = [1] ≠ 0` in
`H⁰(G, ℤ) = ℤ`.
Catalogue: nt-con-cup-product-2. -/
theorem exists_cup_ne_zero (c : CupProduct ℤ G) :
    ∃ x : H0 (𝟙_ (Rep ℤ G)), c.cup (λ_ (𝟙_ (Rep ℤ G))).hom 0 0 0 rfl x x ≠ 0 := by
  obtain ⟨x, hx⟩ := (H0Iso (𝟙_ (Rep ℤ G))).toLinearEquiv.surjective ⟨(1 : ℤ), fun _ => rfl⟩
  refine ⟨x, fun h => ?_⟩
  have h1 : @id ℤ ((H0Iso (𝟙_ (Rep ℤ G))).hom.hom x).1 = 1 :=
    congrArg Subtype.val hx
  have h2 := c.cup_H0_unit x x
  rw [h, map_zero, h1] at h2
  have h3 : (0 : ℤ) = 1 * 1 := h2
  norm_num at h3

end groupCohomology.CupProduct

namespace Abelianization

/-- For `G` abelian the transfer is `g ↦ g^[G:H]`.
Catalogue: nt-con-transfer-homomorphism. -/
theorem transfer_of_comm {G : Type*} [CommGroup G] (H : Subgroup G) [H.FiniteIndex] (g : G) :
    transfer H (of g) = of ⟨g ^ H.index, H.pow_index_mem g⟩ := by
  rw [transfer, lift_apply_of]
  exact MonoidHom.transfer_eq_pow _ g fun _ g₀ _ => by rw [mul_comm]; simp

/-- Degenerate case `H = G` (abelian `G`): the transfer is the identity `G^ab → G^ab`.
Catalogue: nt-con-transfer-homomorphism. -/
theorem transfer_top_of_comm {G : Type*} [CommGroup G] (g : G) :
    transfer (⊤ : Subgroup G) (of g) = of ⟨g, Subgroup.mem_top g⟩ := by
  rw [transfer_of_comm]
  exact congrArg of (Subtype.ext (by simp))

end Abelianization

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)
  (φ : groupCohomology.cocycles₂ A)

/-- Characterisation: `φ` is the coboundary of the 1-cochain `σ ↦ x_σ` in `C(φ)`:
`σx_τ - x_{στ} + x_σ = φ(σ, τ)`.
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
theorem splittingModule_coboundary (σ τ : G) :
    (A.splittingModule φ).ρ σ (A.splittingModuleGen φ τ) - A.splittingModuleGen φ (σ * τ) +
      A.splittingModuleGen φ σ = (A.splittingModuleι φ).hom (φ (σ, τ)) := by
  have key : A.splittingRep φ σ (0, Finsupp.single τ 1) - (0, Finsupp.single (σ * τ) 1) +
      (0, Finsupp.single σ 1) - (φ (σ, τ), 0) =
        ((-φ (1, 1), Finsupp.single 1 1) : A × (G →₀ k)) := by
    refine Prod.ext ?_ ?_
    all_goals simp [splittingRep]
    all_goals abel
  have h : (Submodule.Quotient.mk (A.splittingRep φ σ (0, Finsupp.single τ 1) -
      (0, Finsupp.single (σ * τ) 1) + (0, Finsupp.single σ 1)) :
        (A × (G →₀ k)) ⧸ (k ∙ ((-φ (1, 1), Finsupp.single 1 1) : A × (G →₀ k)))) =
      Submodule.Quotient.mk (φ (σ, τ), 0) := by
    rw [Submodule.Quotient.eq, key]
    exact Submodule.mem_span_singleton_self _
  exact h

/-- Characterisation: the class of `φ` dies in `H²(G, C(φ))` under `C ⟶ C(φ)`.
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
theorem splittingModule_map_H2π_eq_zero :
    (groupCohomology.map (MonoidHom.id G) (A.splittingModuleι φ) 2).hom
      ((groupCohomology.H2π A).hom φ) = 0 := by
  rw [← ModuleCat.comp_apply, groupCohomology.H2π_comp_map, ModuleCat.comp_apply,
    groupCohomology.H2π_eq_zero_iff]
  exact ⟨A.splittingModuleGen φ, funext fun p => splittingModule_coboundary A φ p.1 p.2⟩

/-- Test (`χ = 0`, `φ = 0`): `C` is a `G`-direct summand of `C(0)` (the extension is split).
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
theorem splittingModule_retraction_of_eq_zero (hφ : ∀ p, φ p = 0) :
    ∃ π : A.splittingModule φ →ₗ[k] A, (∀ σ v, π ((A.splittingModule φ).ρ σ v) = A.ρ σ (π v)) ∧
      ∀ c, π ((A.splittingModuleι φ).hom c) = c := by
  refine ⟨Submodule.liftQ _ (LinearMap.fst k A (G →₀ k))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (by simp [hφ])), fun σ v => ?_, fun c => rfl⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective
    (k ∙ ((-φ (1, 1), Finsupp.single 1 1) : A × (G →₀ k))) v
  show (A.splittingRep φ σ v).1 = A.ρ σ v.1
  simp [splittingRep, hφ, Finsupp.linearCombination_apply]

end Rep

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)

/-- Restriction to `⊤` is injective: the cochain map back along `G ≃ ⊤` is a retraction. -/
theorem restriction_top_injective_of_relative (n : ℕ) :
    Function.Injective (restriction A hA ⊤ n).hom := by
  let e : G →ₜ* (⊤ : Subgroup G) :=
    ⟨Subgroup.topEquiv.symm.toMonoidHom, continuous_id.subtype_mk _⟩
  let φ : Rep.res e.toMonoidHom (Rep.res (⊤ : Subgroup G).subtype A) ⟶ A :=
    ConcreteCategory.ofHom (C := Rep.{u} k G) ⟨LinearMap.id, fun _ => rfl⟩
  let b := inhomogeneousCochainsMap A hA
    (by exact hA.comp (continuous_subtype_val.prodMap continuous_id)) e φ continuous_id
  have hcomp : inhomogeneousCochainsMap (Rep.res (⊤ : Subgroup G).subtype A) _ hA
      ⟨(⊤ : Subgroup G).subtype, continuous_subtype_val⟩ (𝟙 _) continuous_id ≫ b = 𝟙 _ := by
    ext i x : 3
    rfl
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n) hcomp
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h
  have key : ∀ z, (HomologicalComplex.homologyMap b n).hom ((restriction A hA ⊤ n).hom z) = z :=
    fun z => congrArg (fun f => ModuleCat.Hom.hom f z) h
  intro x y hxy
  rw [← key x, ← key y, hxy]

/-- A family containing `G` itself has no nonzero locally trivial classes. -/
theorem locallyTrivial_eq_bot_of_relative {V : Type*} (D : V → Subgroup G) (n : ℕ) (v : V)
    (hv : D v = ⊤) : locallyTrivial A hA D n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot k).2 ?_
  have h0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx v)
  have key : ∀ S : Subgroup G, S = ⊤ → (restriction A hA S n).hom x = 0 → x = 0 := by
    rintro S rfl h
    exact restriction_top_injective_of_relative A hA n (h.trans (map_zero _).symm)
  exact key _ hv h0

end ContinuousCohomology

namespace DiscreteRep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characterisation: if `G` is procyclic, topologically generated by `g`, then `H¹_*(G, M) = 0`.
Catalogue: nt-def-subgroup-of-classes-trivial-on-every-closed-cyclic-subgroup. -/
theorem cyclicallyTrivialH1_eq_bot (M : DiscreteRep k G) (g : G)
    (hg : (Subgroup.zpowers g).topologicalClosure = ⊤) : M.cyclicallyTrivialH1 = ⊥ := by
  let _ : TopologicalSpace M.obj := ⊥
  have : DiscreteTopology M.obj := ⟨rfl⟩
  have : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  exact ContinuousCohomology.locallyTrivial_eq_bot_of_relative M.obj M.property
    (fun g : G => (Subgroup.zpowers g).topologicalClosure) 1 g hg

/-- Agreement with the source's reading for discrete `G` (in particular finite `G`):
`x ∈ H¹_*(G, M)` iff `x` restricts to zero on every cyclic subgroup `⟨g⟩`, without closures.
Catalogue: nt-def-subgroup-of-classes-trivial-on-every-closed-cyclic-subgroup. -/
theorem mem_cyclicallyTrivialH1_iff_of_discreteTopology [DiscreteTopology G]
    (M : DiscreteRep k G) (x : M.cohomology 1) :
    letI : TopologicalSpace M.obj := ⊥
    haveI : DiscreteTopology M.obj := ⟨rfl⟩
    haveI : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
    x ∈ M.cyclicallyTrivialH1 ↔ ∀ g : G,
      (ContinuousCohomology.restriction M.obj M.property (Subgroup.zpowers g) 1).hom x = 0 := by
  let _ : TopologicalSpace M.obj := ⊥
  have : DiscreteTopology M.obj := ⟨rfl⟩
  have : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  have hcl (g : G) : (Subgroup.zpowers g).topologicalClosure = Subgroup.zpowers g :=
    le_antisymm (Subgroup.topologicalClosure_minimal _ le_rfl (isClosed_discrete _))
      (Subgroup.le_topologicalClosure _)
  have key : ∀ S T : Subgroup G, S = T → ∀ y,
      y ∈ LinearMap.ker (ContinuousCohomology.restriction M.obj M.property S 1).hom ↔
        (ContinuousCohomology.restriction M.obj M.property T 1).hom y = 0 := by
    rintro S _ rfl y
    exact LinearMap.mem_ker
  have hinf : ∀ {ι : Type u} {N : ModuleCat.{u} k} (p : ι → Submodule k N) (y : N),
      y ∈ ⨅ i, p i ↔ ∀ i, y ∈ p i := fun p _ => Submodule.mem_iInf p
  exact (hinf _ x).trans (forall_congr' fun g => key _ _ (hcl g) x)

end DiscreteRep

namespace groupCohomology

/-- Characterisation (the source's remark in its easiest case): the Hasse principle holds for a
finite cyclic group and every `ℓ` (its Sylow subgroups are cyclic), although `H¹(G, M) ≠ 0` can
happen (`G = ℤ/2`, `M = 𝔽₂`).
Catalogue: nt-def-hasse-principle-group-theoretic-form. -/
theorem hasHassePrinciple_of_isCyclic (G : Type) [Group G] [Finite G] [IsCyclic G] (ℓ : ℕ) :
    HasHassePrinciple G ℓ := by
  unfold HasHassePrinciple
  intro M hM _ _ _
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  exact DiscreteRep.cyclicallyTrivialH1_eq_bot _ g
    (top_le_iff.1 fun x _ => Subgroup.le_topologicalClosure _ (hg x))

/-- Degenerate: the Hasse principle holds for the trivial group, for every `ℓ`.
Catalogue: nt-def-hasse-principle-group-theoretic-form. -/
theorem hasHassePrinciple_unit (ℓ : ℕ) : HasHassePrinciple Unit ℓ :=
  hasHassePrinciple_of_isCyclic Unit ℓ

end groupCohomology

namespace groupCohomology.CupProduct.Prep

variable {G : Type} [Group G]

/-- Maschke: over `ℚ` the cohomology of a finite group vanishes in positive degrees. -/
theorem subsingleton_of_pos [Finite G] (M : Rep ℚ G) {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (groupCohomology M n) := by
  have : NeZero (Nat.card G : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : Limits.IsZero (groupCohomology M (m + 1)) :=
    (isZero_Ext_succ_of_projective (Rep.trivial ℚ G ℚ) M m).of_iso <|
      groupCohomologyIsoExt _ _
  exact ModuleCat.subsingleton_of_isZero h

/-- The pairing `Mᴳ × Nᴳ → Pᴳ` induced by `φ : M ⊗ N ⟶ P`. -/
noncomputable def invPair {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) :
    M.ρ.invariants →ₗ[ℚ] N.ρ.invariants →ₗ[ℚ] P.ρ.invariants :=
  LinearMap.mk₂ ℚ (fun x y => ⟨φ.hom (x.1 ⊗ₜ[ℚ] y.1), fun g => by
      rw [← Rep.hom_comm_apply]
      congr 1
      change (M.ρ.tprod N.ρ) g (x.1 ⊗ₜ y.1) = _
      rw [Representation.tprod_apply, TensorProduct.map_tmul, x.2 g, y.2 g]⟩)
    (fun _ _ _ => by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ => by ext; simp [← TensorProduct.smul_tmul', map_smul])
    (fun _ _ _ => by ext; simp [TensorProduct.tmul_add])
    (fun _ _ _ => by ext; simp)

/-- The degree-`(0,0)` cup product, transported along `H0Iso`. -/
noncomputable def cup₀ {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) :
    groupCohomology M 0 →ₗ[ℚ] groupCohomology N 0 →ₗ[ℚ] groupCohomology P 0 :=
  ((invPair φ).compl₁₂ (groupCohomology.H0Iso M).hom.hom
    (groupCohomology.H0Iso N).hom.hom).compr₂ (groupCohomology.H0Iso P).inv.hom

/-- The cup product family: `cup₀` in degree `(0,0)`, zero otherwise. -/
noncomputable def cupFam {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) :
    ∀ r s t : ℕ, r + s = t →
      groupCohomology M r →ₗ[ℚ] groupCohomology N s →ₗ[ℚ] groupCohomology P t
  | 0, 0, 0, _ => cup₀ φ
  | _, _, _, _ => 0

/-- `cup₀` is `φ` on invariants. -/
theorem H0Iso_hom_cup₀ {M N P : Rep ℚ G} (φ : M ⊗ N ⟶ P) (x : groupCohomology M 0)
    (y : groupCohomology N 0) :
    ((groupCohomology.H0Iso P).hom.hom (cup₀ φ x y) : P) =
      φ.hom (((groupCohomology.H0Iso M).hom.hom x : M) ⊗ₜ[ℚ]
        ((groupCohomology.H0Iso N).hom.hom y : N)) := by
  simp [cup₀, invPair]

/-- Naturality of `cup₀` in `(M, N, P, φ)`. -/
theorem cup₀_naturality {M N P M' N' P' : Rep ℚ G} (φ : M ⊗ N ⟶ P) (φ' : M' ⊗ N' ⟶ P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') (hφ : φ ≫ h = (f ⊗ₘ g) ≫ φ')
    (x : groupCohomology M 0) (y : groupCohomology N 0) :
    cup₀ φ' ((groupCohomology.map (MonoidHom.id G) f 0).hom x)
        ((groupCohomology.map (MonoidHom.id G) g 0).hom y) =
      (groupCohomology.map (MonoidHom.id G) h 0).hom (cup₀ φ x y) := by
  have hmap : ∀ {A B : Rep ℚ G} (f : A ⟶ B) (x : groupCohomology A 0),
      ((groupCohomology.H0Iso B).hom.hom ((groupCohomology.map (MonoidHom.id G) f 0).hom x) :
        B) = f.hom ((groupCohomology.H0Iso A).hom.hom x : A) := fun {_ B} f x =>
    congrArg (fun u => (u.hom x : B)) (groupCohomology.map_id_comp_H0Iso_hom (k := ℚ) f)
  have hinj : Function.Injective (groupCohomology.H0Iso P').hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  apply hinj
  apply Subtype.ext
  rw [H0Iso_hom_cup₀, hmap, hmap, hmap, H0Iso_hom_cup₀]
  have := congrArg (fun u => u.hom (((groupCohomology.H0Iso M).hom.hom x : M) ⊗ₜ[ℚ]
    ((groupCohomology.H0Iso N).hom.hom y : N))) hφ
  exact this.symm

end groupCohomology.CupProduct.Prep

namespace Rep.RelExt

section Existence

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Relative Ext groups exist for every topological group, normal subgroup and module: the right
derived functors of `N ↦ Hom_H(M, N)`. Catches a list of laws that no functors satisfy, such as
connecting maps for sequences whose middle module is not discrete.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
theorem nonempty_relExt (H : Subgroup G) [H.Normal] (M : Rep.{u} k G) : Nonempty (RelExt H M) :=
  ⟨ComplementaryLemmas.RelativeExt.relExt H M⟩

/-- Relative Ext groups are unique up to isomorphisms that respect the connecting maps and the
identification in degree zero. Catches a list of laws that does not determine the functors.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
theorem exists_iso {H : Subgroup G} [H.Normal] {M : Rep.{u} k G} (E E' : RelExt H M) :
    ∃ e : ∀ r, E.ext r ≅ E'.ext r, e 0 = E.iso₀ ≪≫ E'.iso₀.symm ∧
      ∀ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (h₁ : S.X₁.IsDiscrete)
        (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) (r : ℕ),
        E.δ hS h₁ h₂ h₃ r ≫ (e (r + 1)).hom.app ⟨S.X₁, h₁⟩ =
          (e r).hom.app ⟨S.X₃, h₃⟩ ≫ E'.δ hS h₁ h₂ h₃ r :=
  ComplementaryLemmas.RelativeExt.exists_relExt_iso E E'

end Existence

section CyclicTwo

/-- The group of order two, with the discrete topology. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- `𝔽₂²` with the generator of `C₂` acting by `(a, b) ↦ (a + b, b)`. -/
def shearRep : Representation (ZMod 2) C₂ (ZMod 2 × ZMod 2) where
  toFun g := (LinearMap.fst _ _ _ + Multiplicative.toAdd g • LinearMap.snd _ _ _).prod
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [add_comm]

theorem shearRep_apply (g : C₂) (x : ZMod 2 × ZMod 2) :
    shearRep g x = (x.1 + Multiplicative.toAdd g * x.2, x.2) := rfl

theorem isDiscrete_of_finite (A : Rep (ZMod 2) C₂) : A.IsDiscrete :=
  (ComplementaryLemmas.RelativeExt.isDiscrete_iff A).2 fun _ =>
    ⟨⟨⊥, isOpen_discrete _⟩, fun g hg => by rw [show g = 1 from hg]; simp⟩

/-- The extension of `𝔽₂` by itself with middle term `𝔽₂²`, on which `C₂` acts by `shearRep`. -/
def shearSequence : ShortComplex (Rep (ZMod 2) C₂) :=
  .mk (X₁ := Rep.trivial _ _ (ZMod 2)) (X₂ := Rep.of shearRep) (X₃ := Rep.trivial _ _ (ZMod 2))
    (Rep.ofHom ⟨LinearMap.inl (ZMod 2) (ZMod 2) (ZMod 2), fun g => by
      ext <;> simp [shearRep_apply]⟩)
    (Rep.ofHom ⟨LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2), fun g => by
      ext <;> simp [shearRep_apply]⟩)
    (by ext; simp)

theorem shortExact_shearSequence : shearSequence.ShortExact where
  exact := (ComplementaryLemmas.RelativeExt.exact_iff _).2 fun x =>
    ⟨fun h => ⟨x.1, Prod.ext rfl h.symm⟩, by rintro ⟨x, rfl⟩; rfl⟩
  mono_f := (Rep.mono_iff_injective _).2 fun x y h => congrArg Prod.fst h
  epi_g := (Rep.epi_iff_surjective _).2 fun x => ⟨(0, x), rfl⟩

/-- Computed value: `Ext¹(𝔽₂, 𝔽₂) ≠ 0` for the group of order two, as the extension `shearSequence`
does not split. Catches functors that vanish in positive degrees.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
theorem nontrivial_ext_one (E : RelExt (⊤ : Subgroup C₂) (Rep.trivial (ZMod 2) C₂ (ZMod 2))) :
    Nontrivial ((E.ext 1).obj ⟨Rep.trivial (ZMod 2) C₂ (ZMod 2), isDiscrete_of_finite _⟩) := by
  by_contra h
  have := not_nontrivial_iff_subsingleton.1 h
  let N (A : Rep (ZMod 2) C₂) : DiscreteRep (ZMod 2) C₂ := ⟨A, isDiscrete_of_finite A⟩
  let f : N shearSequence.X₂ ⟶ N shearSequence.X₃ := ObjectProperty.homMk shearSequence.g
  let w : (smoothLinHomFunctor ⊤ (Rep.trivial (ZMod 2) C₂ (ZMod 2))).obj (N shearSequence.X₃) :=
    ⟨⟨LinearMap.id, fun _ => rfl⟩, ⊤, fun _ _ => rfl⟩
  obtain ⟨x, hx⟩ := (E.exact₃ shortExact_shearSequence (isDiscrete_of_finite _)
    (isDiscrete_of_finite _) (isDiscrete_of_finite _) 0
    ((E.iso₀.inv.app (N shearSequence.X₃)).hom w)).1 (this.elim _ _)
  let v := (E.iso₀.hom.app (N shearSequence.X₂)).hom x
  have hv : ((smoothLinHomFunctor _ _).map f).hom v = w :=
    (congrArg (fun u => u.hom x) (E.iso₀.hom.naturality f)).symm.trans <|
      (congrArg (E.iso₀.hom.app (N shearSequence.X₃)).hom hx).trans <|
        congrArg (fun u => u.hom w) (E.iso₀.inv_hom_id_app (N shearSequence.X₃))
  obtain ⟨y, h₁, h₂⟩ : ∃ y : ZMod 2 × ZMod 2, y.2 = 1 ∧ shearRep (.ofAdd 1) y = y :=
    ⟨v.1.1 (1 : ZMod 2), congrArg (fun u => u.1.1 (1 : ZMod 2)) hv,
      LinearMap.congr_fun (v.1.2 ⟨.ofAdd 1, Subgroup.mem_top _⟩) (1 : ZMod 2)⟩
  have h₃ := congrArg Prod.fst h₂
  rw [shearRep_apply, h₁] at h₃
  simp at h₃

end CyclicTwo

end Rep.RelExt

namespace groupCohomology.CupProduct

open Prep

/-- The cup product on `H^*(C₂, -)` with rational coefficients (Milne, *Class field theory*,
II §1, p. 74, display (18), for `G = C₂`, `k = ℚ`): `φ` on invariants in degree `(0,0)`; the
higher cohomology vanishes by Maschke.
Catalogue: nt-con-cup-product-2. -/
noncomputable def cupC₂_prepWitness : groupCohomology.CupProduct ℚ (Multiplicative (ZMod 2)) where
  cup φ r s t h := cupFam φ r s t h
  cup_naturality {M N P M' N' P'} φ φ' f g h hφ r s t hrs x y := by
    by_cases ht : t = 0
    · obtain ⟨rfl, rfl, rfl⟩ : r = 0 ∧ s = 0 ∧ t = 0 := by omega
      exact cup₀_naturality φ φ' f g h hφ x y
    · exact (subsingleton_of_pos P' ht).elim _ _
  cup_zero φ x y := H0Iso_hom_cup₀ φ x y
  cup_δ_left {S T} hS hT N φ₁ φ₂ φ₃ _ _ r s t h x y :=
    (subsingleton_of_pos T.X₁ (Nat.succ_ne_zero t)).elim _ _
  cup_δ_right {S T} hS hT M φ₁ φ₂ φ₃ _ _ r s t h x y :=
    (subsingleton_of_pos T.X₁ (Nat.succ_ne_zero t)).elim _ _

end groupCohomology.CupProduct

namespace Rep

/-- Agreement: Mathlib's `Representation.norm` (and `Rep.norm`) is the source's
`Nm_G : m ↦ Σ_{σ ∈ G} σm`, and the difference operator `Rep.applyAsHom A σ - 𝟙 A` is the source's
`σ - 1 : m ↦ σm - m` (`G` commutative, as a cyclic group is; `σ` the chosen generator).
Catalogue: nt-def-norm-map-and-difference-operator-for-a-cyclic-group. -/
theorem norm_sub_one_agreement {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
    (A : Rep.{u} k G) (σ : G) (m : A) :
    Representation.norm A.ρ m = ∑ τ : G, A.ρ τ m ∧ (Rep.norm A).hom m = ∑ τ : G, A.ρ τ m ∧
      (Rep.applyAsHom A σ - 𝟙 A).hom m = A.ρ σ m - m :=
  ⟨by simp [Representation.norm], by simp [Representation.norm], rfl⟩

end Rep

namespace Representation

/-- Agreement: Mathlib's `Representation.tprod`, the action on `M ⊗ N` in
`Rep k G` (`Rep.tensor_ρ`), is the source's diagonal action `g(m ⊗ n) = gm ⊗ gn` (the source's
`⊗_ℤ` is `k = ℤ`).
Catalogue: nt-def-tensor-product-of-g-modules. -/
theorem tprod_tmul_agreement {k G : Type u} [CommRing k] [Group G] (M N : Rep.{u} k G) (g : G)
    (m : M) (n : N) :
    Representation.tprod M.ρ N.ρ g (m ⊗ₜ[k] n) = M.ρ g m ⊗ₜ[k] N.ρ g n ∧
      (M ⊗ N).ρ g (m ⊗ₜ[k] n) = M.ρ g m ⊗ₜ[k] N.ρ g n :=
  ⟨rfl, rfl⟩

end Representation

