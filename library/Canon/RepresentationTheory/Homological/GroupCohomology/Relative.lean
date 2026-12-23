import Canon.RepresentationTheory.Homological.GroupCohomology.CupProduct
import Mathlib.GroupTheory.Transfer
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.Topology.LocallyConstant.Basic

universe u

open CategoryTheory MonoidalCategory

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The induced module `M* = Ind_H^G M` of an `H`-module, `H ≤ G`: the locally constant
(for discrete `M`, continuous) `a : G → M` with `a(hx) = h·a(x)`, `G` acting by `(ga)(x) = a(xg)`;
the subrepresentation of Mathlib's `Representation.coind` cut out by local constancy.
See more: Milne, *Arithmetic duality theorems*, Remark 0.11.
Original citation: Poonen, Rational Points on Varieties, Definition 1.4.4.
See more: Symonds, Double coset formulas for profinite groups, §2, definition of Coind; Sutherland,
18.785 Number theory I, Lecture 23, Definition 23.17; Sharifi, Algebraic Number Theory, Definition
7.5.5.
Catalogue: nt-def-coinduced-module. -/
def contCoind (H : Subgroup G) (M : Rep.{u} k H) :
    Subrepresentation (Representation.coind H.subtype M.ρ) where
  toSubmodule :=
    { carrier := {f | IsLocallyConstant f.1}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := IsLocallyConstant.const 0
      smul_mem' := fun c {_} hf => hf.comp (c • ·) }
  apply_mem_toSubmodule g _ hf := hf.comp_continuous (continuous_mul_const g)

/-- `Hom_H(M, N)` for `H` normal in `G`: the `f ∈ Hom(M, N)^H` (`f^σ = σ ∘ f ∘ σ⁻¹`) fixed by some
open subgroup `U` of `G` (then by `U ⊔ H`), i.e. `Hom(M,N)^H ∩ Hom(M,N)^•`, a `G/H`-module.
See more: Milne, *Arithmetic duality theorems*, §0, unnumbered, p. 4.
Catalogue: nt-def-smooth-locally-invariant-hom-module-hom-h-m-n. -/
noncomputable def smoothLinHom (H : Subgroup G) [H.Normal] (M N : Rep.{u} k G) :
    Subrepresentation ((M.ρ.linHom N.ρ).quotientToInvariants H) where
  toSubmodule := (Rep.of (M.ρ.linHom N.ρ)).discretePart.toSubmodule.comap (Submodule.subtype _)
  apply_mem_toSubmodule q f hf := by
    induction q using QuotientGroup.induction_on with
    | H g => exact (Rep.of (M.ρ.linHom N.ρ)).discretePart.apply_mem_toSubmodule g hf

/-- The functor `N ↦ Hom_H(M, N) : Mod_G → Mod_{G/H}` for `H` normal in `G`, a `G`-map
`f : N ⟶ N'` acting by postcomposition `u ↦ f ∘ u`; it is left exact, and `Ext_H^r(M, -)` are its
right derived functors.
See more: Milne, *Arithmetic duality theorems*, §0, unnumbered, p. 5.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
noncomputable def smoothLinHomFunctor (H : Subgroup G) [H.Normal] (M : Rep.{u} k G) :
    DiscreteRep k G ⥤ Rep.{u} k (G ⧸ H) where
  obj N := Rep.of (smoothLinHom H M N.obj).toRepresentation
  map {N N'} f := Rep.ofHom ⟨
    { toFun w := ⟨⟨f.hom.hom.toLinearMap ∘ₗ w.1.1, fun h => LinearMap.ext fun m => by
          have := congrArg f.hom.hom (LinearMap.congr_fun (w.1.2 h) m)
          simpa [Representation.linHom_apply, Rep.hom_comm_apply] using this⟩, by
        obtain ⟨U, hU⟩ := w.2
        refine ⟨U, fun g hg => LinearMap.ext fun m => ?_⟩
        have := congrArg (fun u : M →ₗ[k] N.obj => f.hom.hom (u m)) (hU g hg)
        simpa [Representation.linHom_apply, Rep.hom_comm_apply] using this⟩
      map_add' w w' := Subtype.ext <| Subtype.ext <| LinearMap.ext fun m =>
        map_add f.hom.hom (w.1.1 m) (w'.1.1 m)
      map_smul' c w := Subtype.ext <| Subtype.ext <| LinearMap.ext fun m =>
        map_smul f.hom.hom c (w.1.1 m) },
    fun q => by
      induction q using QuotientGroup.induction_on with
      | H g =>
        exact LinearMap.ext fun w => Subtype.ext <| Subtype.ext <| LinearMap.ext fun m =>
          Rep.hom_comm_apply f.hom g _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Relative `Ext_H^r(M, -) : Mod_G → Mod_{G/H}`, the right derived functors of
`N ↦ Hom_H(M, N)` on discrete `G`-modules, as an effaceable δ-functor: `Ext⁰ ≅ Hom_H(M, -)`
naturally, `Extʳ⁺¹(M, I) = 0` for `I` injective, connecting maps natural in morphisms of short
exact sequences, with exact long sequences.
See more: Milne, *Arithmetic duality theorems*, §0, unnumbered, p. 5.
Catalogue: nt-def-relative-ext-groups-ext-h-r-m-n-for-a-closed-normal-subgroup. -/
structure RelExt (H : Subgroup G) [H.Normal] (M : Rep.{u} k G) where
  /-- `N ↦ Ext_H^r(M, N)`. -/
  ext : ℕ → DiscreteRep k G ⥤ Rep.{u} k (G ⧸ H)
  /-- `Ext_H^0(M, -) ≅ Hom_H(M, -)`, naturally in `N`. -/
  iso₀ : ext 0 ≅ smoothLinHomFunctor H M
  /-- Effaceability. -/
  isZero_of_injective : ∀ (r : ℕ) (I : DiscreteRep k G), Injective I →
    Limits.IsZero ((ext (r + 1)).obj I)
  /-- The connecting map `Extʳ(M, N₃) → Extʳ⁺¹(M, N₁)` of a short exact sequence of discrete
  modules. -/
  δ : ∀ {S : ShortComplex (Rep.{u} k G)}, S.ShortExact → ∀ (h₁ : S.X₁.IsDiscrete)
    (_ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) (r : ℕ),
    (ext r).obj ⟨S.X₃, h₃⟩ ⟶ (ext (r + 1)).obj ⟨S.X₁, h₁⟩
  /-- Naturality of `δ` for a morphism `u : S ⟶ S'` of short exact sequences of discrete
  modules. -/
  δ_naturality : ∀ {S S' : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (u : S ⟶ S') (h₁ : S.X₁.IsDiscrete) (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete)
    (h₁' : S'.X₁.IsDiscrete) (h₂' : S'.X₂.IsDiscrete) (h₃' : S'.X₃.IsDiscrete) (r : ℕ),
    δ hS h₁ h₂ h₃ r ≫
        (ext (r + 1)).map (ObjectProperty.homMk (X := ⟨S.X₁, h₁⟩) (Y := ⟨S'.X₁, h₁'⟩) u.τ₁) =
      (ext r).map (ObjectProperty.homMk (X := ⟨S.X₃, h₃⟩) (Y := ⟨S'.X₃, h₃'⟩) u.τ₃) ≫
        δ hS' h₁' h₂' h₃' r
  /-- `0 → Ext⁰(M, N₁) → Ext⁰(M, N₂)`. -/
  mono₀ : ∀ {S : ShortComplex (Rep.{u} k G)}, S.ShortExact → ∀ (h₁ : S.X₁.IsDiscrete)
    (h₂ : S.X₂.IsDiscrete) (x : (ext 0).obj ⟨S.X₁, h₁⟩),
    ((ext 0).map (ObjectProperty.homMk (X := ⟨S.X₁, h₁⟩) (Y := ⟨S.X₂, h₂⟩) S.f)).hom x = 0 → x = 0
  /-- Exactness at `Extʳ(M, N₂)`. -/
  exact₂ : ∀ {S : ShortComplex (Rep.{u} k G)}, S.ShortExact → ∀ (h₁ : S.X₁.IsDiscrete)
    (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) (r : ℕ) (y : (ext r).obj ⟨S.X₂, h₂⟩),
    ((ext r).map (ObjectProperty.homMk (X := ⟨S.X₂, h₂⟩) (Y := ⟨S.X₃, h₃⟩) S.g)).hom y = 0 ↔
      ∃ x, ((ext r).map (ObjectProperty.homMk (X := ⟨S.X₁, h₁⟩) (Y := ⟨S.X₂, h₂⟩) S.f)).hom x = y
  /-- Exactness at `Extʳ(M, N₃)`. -/
  exact₃ : ∀ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (h₁ : S.X₁.IsDiscrete)
    (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) (r : ℕ) (y : (ext r).obj ⟨S.X₃, h₃⟩),
    (δ hS h₁ h₂ h₃ r).hom y = 0 ↔
      ∃ x, ((ext r).map (ObjectProperty.homMk (X := ⟨S.X₂, h₂⟩) (Y := ⟨S.X₃, h₃⟩) S.g)).hom x = y
  /-- Exactness at `Extʳ⁺¹(M, N₁)`. -/
  exact₁ : ∀ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (h₁ : S.X₁.IsDiscrete)
    (h₂ : S.X₂.IsDiscrete) (h₃ : S.X₃.IsDiscrete) (r : ℕ) (y : (ext (r + 1)).obj ⟨S.X₁, h₁⟩),
    ((ext (r + 1)).map (ObjectProperty.homMk (X := ⟨S.X₁, h₁⟩) (Y := ⟨S.X₂, h₂⟩) S.f)).hom y = 0 ↔
      ∃ x, (δ hS h₁ h₂ h₃ r).hom x = y

end Rep

namespace Representation

/-- The product `∏ᵢ Mᵢ` of `G`-modules with the diagonal action `σ(…, mᵢ, …) = (…, σmᵢ, …)`.
Original citation: Milne, Class Field Theory, §1.
See more: Wikipedia, G-module.
Catalogue: nt-def-product-g-module. -/
def pi {k G ι : Type*} [CommSemiring k] [Monoid G] {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
    [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i)) : Representation k G (∀ i, V i) where
  toFun g := LinearMap.pi fun i => ρ i g ∘ₗ LinearMap.proj i
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

end Representation

namespace Rep.IsCompatiblePair

variable {k G G' : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']

/-- The map `(f, h)_r : Hʳ(G, M) → Hʳ(G', M')` on continuous cohomology of discrete modules
induced by a continuous `f : G' → G` and a compatible `h : M → M'` (`h(f(g')m) = g'h(m)`).
See more: Milne, *Arithmetic duality theorems*, §0, unnumbered, p. 11.
Catalogue: nt-def-compatible-pair-f-h-and-the-induced-map-on-cohomology. -/
noncomputable def contCohomologyMap {M : DiscreteRep k G} {M' : DiscreteRep k G'}
    (α : G' →ₜ* G) {β : M.obj →ₗ[k] M'.obj} (h : IsCompatiblePair M.obj M'.obj α.toMonoidHom β)
    (r : ℕ) : M.cohomology r ⟶ M'.cohomology r :=
  letI : TopologicalSpace M.obj := ⊥
  haveI : DiscreteTopology M.obj := ⟨rfl⟩
  haveI : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  letI : TopologicalSpace M'.obj := ⊥
  haveI : DiscreteTopology M'.obj := ⟨rfl⟩
  haveI : ContinuousConstSMul k M'.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  HomologicalComplex.homologyMap (ContinuousCohomology.inhomogeneousCochainsMap M'.obj
    M'.property M.property α h.hom continuous_of_discreteTopology) r

end Rep.IsCompatiblePair

namespace groupCohomology

variable (k G : Type u) [CommRing k] [Group G]

/-- Cup-product pairings `Hʳ(G,M) × Hˢ(G,N) → Hʳ⁺ˢ(G,P)` defined by a `G`-pairing
`φ : M ⊗ N ⟶ P` (`φ(gx, gy) = gφ(x, y)`), `r, s ≥ 0`: natural, given in degree `(0,0)` by `φ` on
invariants, with `δx ∪ y = δ(x ∪ y)` and `x ∪ δy = (-1)^r δ(x ∪ y)` (Prop. 1.38 composed with `φ`).
Original citation: Milne, Class Field Theory, §1.
See more: Sharifi, Group and Galois Cohomology, Theorem 1.9.5, Definition 1.9.9; Löh, Group Cohomology
& Bounded Cohomology, Definition 1.8.11.
Catalogue: nt-con-cup-product-2. -/
structure CupProduct where
  /-- The cup product for the pairing `φ`, degree `t = r + s`. -/
  cup : ∀ {M N P : Rep.{u} k G} (_ : M ⊗ N ⟶ P) (r s t : ℕ) (_ : r + s = t),
    groupCohomology M r →ₗ[k] groupCohomology N s →ₗ[k] groupCohomology P t
  /-- Naturality in `(M, N, P, φ)`. -/
  cup_naturality : ∀ {M N P M' N' P' : Rep.{u} k G} (φ : M ⊗ N ⟶ P) (φ' : M' ⊗ N' ⟶ P')
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P'), φ ≫ h = (f ⊗ₘ g) ≫ φ' →
    ∀ (r s t : ℕ) (hrs : r + s = t) (x : groupCohomology M r) (y : groupCohomology N s),
      cup φ' r s t hrs ((map (MonoidHom.id G) f r).hom x) ((map (MonoidHom.id G) g s).hom y) =
        (map (MonoidHom.id G) h t).hom (cup φ r s t hrs x y)
  /-- Degree `(0,0)`: `[m] ∪ [n] = [φ(m ⊗ n)]` for invariants `m`, `n`. -/
  cup_zero : ∀ {M N P : Rep.{u} k G} (φ : M ⊗ N ⟶ P) (x : H0 M) (y : H0 N),
    ((H0Iso P).hom.hom (cup φ 0 0 0 rfl x y) : P) =
      φ.hom (((H0Iso M).hom.hom x : M) ⊗ₜ[k] ((H0Iso N).hom.hom y : N))
  /-- `δx ∪ y = δ(x ∪ y)` for pairings `φᵢ : Sᵢ ⊗ N ⟶ Tᵢ` compatible with `S`, `T`. -/
  cup_δ_left : ∀ {S T : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (hT : T.ShortExact)
    {N : Rep.{u} k G} (φ₁ : S.X₁ ⊗ N ⟶ T.X₁) (φ₂ : S.X₂ ⊗ N ⟶ T.X₂) (φ₃ : S.X₃ ⊗ N ⟶ T.X₃),
    φ₁ ≫ T.f = (S.f ▷ N) ≫ φ₂ → φ₂ ≫ T.g = (S.g ▷ N) ≫ φ₃ →
    ∀ (r s t : ℕ) (h : r + s = t) (x : groupCohomology S.X₃ r) (y : groupCohomology N s),
      cup φ₁ (r + 1) s (t + 1) (by omega) ((δ hS r (r + 1) rfl).hom x) y =
        (δ hT t (t + 1) rfl).hom (cup φ₃ r s t h x y)
  /-- `x ∪ δy = (-1)^r δ(x ∪ y)` for pairings `φᵢ : M ⊗ Sᵢ ⟶ Tᵢ` compatible with `S`, `T`. -/
  cup_δ_right : ∀ {S T : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact) (hT : T.ShortExact)
    {M : Rep.{u} k G} (φ₁ : M ⊗ S.X₁ ⟶ T.X₁) (φ₂ : M ⊗ S.X₂ ⟶ T.X₂) (φ₃ : M ⊗ S.X₃ ⟶ T.X₃),
    φ₁ ≫ T.f = (M ◁ S.f) ≫ φ₂ → φ₂ ≫ T.g = (M ◁ S.g) ≫ φ₃ →
    ∀ (r s t : ℕ) (h : r + s = t) (x : groupCohomology M r) (y : groupCohomology S.X₃ s),
      cup φ₁ r (s + 1) (t + 1) (by omega) x ((δ hS s (s + 1) rfl).hom y) =
        (-1 : k) ^ r • (δ hT t (t + 1) rfl).hom (cup φ₃ r s t h x y)

end groupCohomology

/-- The Verlagerung `V : G^ab → H^ab` for `H` of finite index: `V(g) = ∏ᵢ gᵢ g φ(gᵢ g)⁻¹ mod H'`
(`G = ⊔ H gᵢ`), Mathlib's `MonoidHom.transfer` of `H → H^ab` (left and right cosets give the
same map), factored through `G^ab`.
Original citation: Milne, Class Field Theory, p. 162.
See more: Sharifi, Algebraic Number Theory, Lemma 10.1.15, Definition 10.1.16.
Catalogue: nt-con-transfer-homomorphism. -/
noncomputable def Abelianization.transfer {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    Abelianization G →* Abelianization H :=
  Abelianization.lift (MonoidHom.transfer (Abelianization.of : H →* Abelianization H))

namespace Rep

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G)

/-- The `G`-module on `C ⊕ ⨁_{τ ∈ G} k x_τ` with `σx_τ = x_{στ} - x_σ + x_1 + φ(σ,τ) - φ(1,1)`,
a representation for every 2-cocycle `φ`; `x_1 - φ(1,1)` is fixed.
Original citation: Milne, Class Field Theory, §3.
See more: Sutherland, 18.786 Number theory II, Lecture 29, proof of Theorem 29.26.
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
noncomputable def splittingRep (φ : groupCohomology.cocycles₂ A) :
    Representation k G (A × (G →₀ k)) where
  toFun σ := LinearMap.prod (A.ρ σ ∘ₗ LinearMap.fst k A (G →₀ k) +
      Finsupp.linearCombination k (fun τ => φ (σ, τ) - φ (1, 1)) ∘ₗ LinearMap.snd k A (G →₀ k))
    (Finsupp.linearCombination k (fun τ => Finsupp.single (σ * τ) (1 : k) - Finsupp.single σ 1 +
      Finsupp.single 1 1) ∘ₗ LinearMap.snd k A (G →₀ k))
  map_one' := by
    refine LinearMap.prod_ext (LinearMap.ext fun x => Prod.ext ?_ ?_)
      (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Prod.ext ?_ ?_)) <;>
      simp [groupCohomology.cocycles₂_map_one_fst]
  map_mul' σ τ := by
    have h a := eq_sub_of_add_eq ((groupCohomology.mem_cocycles₂_iff φ).1 φ.2 σ τ a)
    refine LinearMap.prod_ext (LinearMap.ext fun x => Prod.ext ?_ ?_)
      (Finsupp.lhom_ext' fun a => LinearMap.ext_ring (Prod.ext ?_ ?_)) <;>
      simp [h, mul_assoc, groupCohomology.cocycles₂_map_one_snd φ σ]
    abel

/-- The splitting module `C(φ)` of a 2-cocycle `φ`: `C ⊕ ⨁_{σ ≠ 1} k x_σ` with
`σx_τ = x_{στ} - x_σ + φ(σ,τ)`, `x_1 = φ(1,1)`; `splittingRep` modulo `x_1 - φ(1,1)`.
Original citation: Milne, Class Field Theory, §3.
See more: Sutherland, 18.786 Number theory II, Lecture 29 (Spring 2018), proof of Theorem 29.26.
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
noncomputable def splittingModule (φ : groupCohomology.cocycles₂ A) : Rep.{u} k G :=
  Rep.of ((A.splittingRep φ).quotient (k ∙ ((-φ (1, 1), Finsupp.single 1 1) : A × (G →₀ k)))
    fun σ => (Submodule.span_singleton_le_iff_mem _ _).2 <| Submodule.mem_comap.2 <| by
      convert Submodule.mem_span_singleton_self _ using 1
      refine Prod.ext ?_ ?_ <;> simp [splittingRep, groupCohomology.cocycles₂_map_one_snd φ σ]
      abel)

/-- The inclusion `C ⟶ C(φ)`, `c ↦ [(c, 0)]`, a `G`-map.
Original citation: Milne, Class Field Theory, §3.
See more: Sutherland, 18.786 Number theory II, Lecture 29 (Spring 2018), proof of Theorem 29.26.
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
noncomputable def splittingModuleι (φ : groupCohomology.cocycles₂ A) :
    A ⟶ A.splittingModule φ :=
  ConcreteCategory.ofHom (C := Rep.{u} k G) <| LinearMap.intertwiningMap_of_isIntertwiningMap
    A.ρ (A.splittingModule φ).ρ (Submodule.mkQ _ ∘ₗ LinearMap.inl k A (G →₀ k)) fun σ c => by
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      refine Prod.ext ?_ ?_ <;> simp [splittingRep]

/-- The generators `x_σ ∈ C(φ)`, `σ ∈ G`, as the 1-cochain `σ ↦ x_σ` (`x_1 = φ(1,1)` in `C(φ)`).
Original citation: Milne, Class Field Theory, §3.
See more: Sutherland, 18.786 Number theory II, Lecture 29 (Spring 2018), proof of Theorem 29.26.
Catalogue: nt-con-splitting-module-c-for-a-2-cocycle. -/
noncomputable def splittingModuleGen (φ : groupCohomology.cocycles₂ A) :
    G → A.splittingModule φ :=
  fun σ => Submodule.Quotient.mk ((0, Finsupp.single σ 1) : A × (G →₀ k))

end Rep

namespace DiscreteRep

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- `H¹_*(G, M)`: the kernel of `H¹(G, M) → ∏_Z H¹(Z, M)`, `Z` running over the closed
(pro)cyclic subgroups, the closures `Z = ⟨g⟩⁻` of the cyclic subgroups.
See more: Milne, *Arithmetic duality theorems*, §9, p. 118, before Lemma 9.3.
Catalogue: nt-def-subgroup-of-classes-trivial-on-every-closed-cyclic-subgroup. -/
noncomputable def cyclicallyTrivialH1 (M : DiscreteRep k G) : Submodule k (M.cohomology 1) :=
  letI : TopologicalSpace M.obj := ⊥
  haveI : DiscreteTopology M.obj := ⟨rfl⟩
  haveI : ContinuousConstSMul k M.obj := ⟨fun _ => continuous_of_discreteTopology⟩
  ContinuousCohomology.locallyTrivial M.obj M.property
    (fun g : G => (Subgroup.zpowers g).topologicalClosure) 1

end DiscreteRep

/-- The Hasse principle for a finite group `G` and `ℓ`: `H¹_*(G, M) = 0` for every finite simple
`G`-module `M` with `ℓM = 0` (`G` discrete, so every `M` is discrete).
See more: Milne, *Arithmetic duality theorems*, §9, p. 119, prose.
Catalogue: nt-def-hasse-principle-group-theoretic-form. -/
def groupCohomology.HasHassePrinciple (G : Type) [Group G] [Finite G] (ℓ : ℕ) : Prop :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  ∀ (M : Rep ℤ G) (hM : M.IsDiscrete), Finite M → Simple M →
    (∀ m : M, ℓ • m = 0) → DiscreteRep.cyclicallyTrivialH1 (⟨M, hM⟩ : DiscreteRep ℤ G) = ⊥
