import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Tensor
import Canon.Lemmas.Lie.EnvelopingCyclic
import Canon.RepresentationTheory.Lie.HarishChandraPair.Restriction

open TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A filtered module over `U(h)` with its PBW filtration: an `h`-module `V` which is the union of
an increasing family of subspaces `F_p V`, `p ∈ ℤ`, with `h · F_p V ⊆ F_{p+1} V` (equivalently
`F_a U(h) · F_b V ⊆ F_{a+b} V`). The steps need not have intersection `0`.
See more: Raskin, W-algebras and Whittaker categories, §A.28, unnumbered.
Catalogue: rt-con-pbw-filtration-3. -/
structure ComplementaryLemmas.FilteredLieModule (k h V : Type*) [Field k] [LieRing h] [LieAlgebra k h]
    [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V] where
  /-- The filtration `F_p V`. -/
  filt : ℤ → Submodule k V
  /-- The filtration increases. -/
  mono : Monotone filt
  /-- The steps fill up `V`: it is the union of the `F_p V`. -/
  exists_mem_filt : ∀ v : V, ∃ p, v ∈ filt p
  /-- `h` raises the filtration degree by one. -/
  lie_mem : ∀ (x : h) (p : ℤ) (v : V), v ∈ filt p → ⁅x, v⁆ ∈ filt (p + 1)

namespace LieAlgebra

variable (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h]

/-- A profinite-dimensional structure `h = lim_i h/h_i` on a Lie algebra: a directed family of
ideals `h_i` (the open normal subalgebras), decreasing, of finite codimension, with `⋂ h_i = 0`
and `h` complete (compatible families `(x_i mod h_i)` come from an element).
See more: Raskin, W-algebras and Whittaker categories, §A.27, unnumbered.
Catalogue: rt-def-module-category-profinite-dimensional-lie-algebra. -/
structure ProfiniteStructure (ι : Type*) [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] where
  /-- The ideal `h_i`. -/
  ideal : ι → LieIdeal k h
  /-- `i ≤ j` means `h_j ⊆ h_i`. -/
  antitone : Antitone ideal
  /-- `h/h_i` is finite-dimensional. -/
  finiteCodim : ∀ i, FiniteDimensional k (h ⧸ (ideal i : Submodule k h))
  /-- Separated: `⋂ h_i = 0`. -/
  iInf_eq_bot : ⨅ i, ideal i = ⊥
  /-- Complete: a compatible family of classes `f i mod h_i` is the image of some `x`. -/
  complete : ∀ f : ι → h, (∀ i j, i ≤ j → f j - f i ∈ ideal i) → ∃ x, ∀ i, x - f i ∈ ideal i

namespace ProfiniteStructure

variable {k h} {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  (P : ProfiniteStructure k h ι)

/-- `h-mod` (its heart): the `U(h)`-modules every vector of which is killed by some `h_i`, i.e. the
union of the `(h/h_i)-mod` along the forgetful functors.
See more: Raskin, W-algebras and Whittaker categories, §A.27, unnumbered.
Catalogue: rt-def-module-category-profinite-dimensional-lie-algebra. -/
def moduleCat : CategoryTheory.ObjectProperty (ModuleCat (UniversalEnvelopingAlgebra k h)) :=
  fun M => ∀ m : M, ∃ i, ∀ x ∈ P.ideal i, UniversalEnvelopingAlgebra.ι k x • m = 0

variable (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- An object of `Fil h-mod` for the canonical (PBW) filtration: a filtered `h`-module `V` that is
discrete, i.e. every vector is killed by some `h_i`.
See more: Raskin, W-algebras and Whittaker categories, §A.28, unnumbered.
Catalogue: rt-con-pbw-filtration-3. -/
structure FilteredModule extends ComplementaryLemmas.FilteredLieModule k h V where
  /-- `V` is discrete. -/
  discrete : ∀ v : V, ∃ i, ∀ x ∈ P.ideal i, ⁅x, v⁆ = 0

end ProfiniteStructure

namespace HarishChandraPair

variable {k h} {K : Type*} [Group K] (P : HarishChandraPair k h K)
  (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- An object of `h-mod^K` with the filtration `BFil(h, K)`: a `(h, K)`-module which is the union
of an increasing filtration by `K`-stable subspaces `F_p V`, `p ∈ ℤ`, on which `h` acts in degree
`1`. As `𝔨` acts by the derivative of the action of `K`, it preserves each `F_p V`: it acts in
degree `0` (semi-classical category `QCoh((h/𝔨)^∨/K)`).
See more: Raskin, W-algebras and Whittaker categories, §A.12, unnumbered.
Catalogue: rt-con-filtration-h-mod-k-harish-chandra-pair. -/
structure FilteredGKModule extends P.GKModule V, ComplementaryLemmas.FilteredLieModule k h V where
  /-- `K` preserves each `F_p V`. -/
  rep_mem : ∀ (κ : K) (p : ℤ), filt p ≤ (filt p).comap (rep κ)

end HarishChandraPair

/-- A profinite Harish-Chandra datum `(h, K) = lim_i (h/h_i, K/K_i)`: a pair `(h, K)`, a profinite
structure `(h_i)` on `h` and normal subgroups `K_i` of `K`, decreasing, such that
* every regular function on `K` comes from some `K/K_i`, so `K = lim K/K_i`;
* `Ad(K)` preserves each `h_i`, and `K_i` acts trivially on `h/h_i`, so `K/K_i` acts on `h/h_i`;
* the Lie algebra of `K_i` is `𝔨 ∩ h_i`, so `𝔨/(𝔨 ∩ h_i)`, the Lie algebra of `K/K_i`, is a
  subalgebra of `h/h_i`.
See more: Raskin, W-algebras and Whittaker categories, §A.32, unnumbered.
Catalogue: rt-con-filtered-harish-chandra-module-category-profinite-dimensiona. -/
structure ProfiniteHarishChandraDatum (K ι : Type*) [Group K] [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] where
  /-- The Harish-Chandra pair `(h, K)`. -/
  pair : HarishChandraPair k h K
  /-- The profinite structure `h = lim_i h/h_i`. -/
  profinite : ProfiniteStructure k h ι
  /-- The subgroup `K_i`. -/
  subgroup : ι → Subgroup K
  /-- `K_i` is normal in `K`. -/
  normal : ∀ i, (subgroup i).Normal
  /-- `i ≤ j` means `K_j ⊆ K_i`. -/
  antitone : Antitone subgroup
  /-- Every regular function on `K` comes from some `K/K_i`. -/
  exists_forall_mul_eq : ∀ f ∈ pair.regular.toSubalgebra,
    ∃ i, ∀ κ ∈ subgroup i, ∀ x, f (x * κ) = f x
  /-- `Ad(K)` preserves each `h_i`. -/
  Ad_mem_ideal : ∀ i (κ : K), ∀ x ∈ profinite.ideal i,
    (pair.Ad κ : Module.End k h) x ∈ profinite.ideal i
  /-- `K_i` acts trivially on `h/h_i`. -/
  Ad_sub_mem : ∀ i, ∀ κ ∈ subgroup i, ∀ x : h,
    (pair.Ad κ : Module.End k h) x - x ∈ profinite.ideal i
  /-- The Lie algebra of `K_i` is `𝔨 ∩ h_i`. -/
  lieAlgebra_subgroup : ∀ i,
    (ComplementaryLemmas.HarishChandraPair.ofSubgroup pair (subgroup i)).lieAlgebra =
      pair.lieAlgebra ⊓ (profinite.ideal i : LieSubalgebra k h)

/-- An object of `Fil C^{K₀} := colim_i Fil C^{H_i K₀}` for a category `C` of `h`-modules with its
PBW filtration, a Harish-Chandra pair `(h, H₀)`, subgroups `H_i` of `H₀` and any subgroup `K₀` of
`H₀` (possibly trivial). The colimit is read vector by vector: a filtered `h`-module `V` with an
action of `K₀`, such that every vector lies in an `h`-submodule `W` on which the action of `K₀`
extends to some `H_i K₀` and makes `W`, with the induced filtration, a filtered module over the pair
`(h, H_i K₀)`. So the Lie algebra of `H_i K₀` acts on `W` by the derivative of the group (strong
invariants).
See more: Raskin, W-algebras and Whittaker categories, §A.37, unnumbered.
Catalogue: rt-con-restricting-filtered-action-h0-arbitrary-subgroup-k. -/
structure _root_.ComplementaryLemmas.RestrictedModule {k h H₀ ι : Type*} [Field k] [LieRing h]
    [LieAlgebra k h] [Group H₀] (P : HarishChandraPair k h H₀) (H : ι → Subgroup H₀)
    (K₀ : Subgroup H₀) (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule h V]
    [LieModule k h V] extends ComplementaryLemmas.FilteredLieModule k h V where
  /-- The action of `K₀` on `V`. -/
  rep : Representation k K₀ V
  /-- Every vector lies in an object `W ≤ V` of some stage `Fil C^{H_i K₀}`. -/
  exists_stage : ∀ v : V, ∃ (i : ι) (W : LieSubmodule k h V)
    (M : (ComplementaryLemmas.HarishChandraPair.ofSubgroup P (H i ⊔ K₀)).FilteredGKModule W), v ∈ W ∧
      (∀ p (w : W), w ∈ M.filt p ↔ (w : V) ∈ filt p) ∧
      ∀ (κ : K₀) (w : W), (M.rep ⟨κ, Subgroup.mem_sup_right κ.2⟩ w : V) = rep κ w

namespace ProfiniteHarishChandraDatum

variable {k h} {K ι : Type*} [Group K] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  (D : ProfiniteHarishChandraDatum k h K ι)
  (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- An object of `Fil h-mod^K = colim_i Fil (h/h_i)-mod^{K/K_i}`: a filtered `(h, K)`-module each
vector of which is killed by some `h_i` and fixed by `K_i`.
See more: Raskin, W-algebras and Whittaker categories, §A.32, unnumbered.
Catalogue: rt-con-filtered-harish-chandra-module-category-profinite-dimensiona. -/
structure FilteredModule extends D.pair.FilteredGKModule V where
  /-- Every vector is killed by some `h_i` and fixed by `K_i`. -/
  discrete : ∀ v : V, ∃ i, (∀ x ∈ D.profinite.ideal i, ⁅x, v⁆ = 0) ∧ ∀ κ ∈ D.subgroup i, rep κ v = v

/-- An object of `Fil C^{K₀} := colim_i Fil C^{H_i K₀}` for `C = h-mod` with its PBW filtration and
`H₀ = K` acting by `Ad`, `K₀ ≤ H₀` any subgroup (possibly trivial).
See more: Raskin, W-algebras and Whittaker categories, §A.37, unnumbered.
Catalogue: rt-con-restricting-filtered-action-h0-arbitrary-subgroup-k. -/
structure RestrictedFilteredModule (K₀ : Subgroup K)
    extends ComplementaryLemmas.RestrictedModule D.pair D.subgroup K₀ V where
  /-- `V` is discrete: every vector is killed by some `h_i`. -/
  discrete : ∀ v : V, ∃ i, ∀ x ∈ D.profinite.ideal i, ⁅x, v⁆ = 0

end ProfiniteHarishChandraDatum

end LieAlgebra

namespace LieAlgebra.HarishChandraPair

variable {k h : Type*} [Field k] [LieRing h] [LieAlgebra k h] {K : Type*} [Group K]
  (P : HarishChandraPair k h K)

/-- `Ad κ` extended to `U(h)`: the algebra automorphism `U(Ad κ)` of the enveloping algebra.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
noncomputable def envelopingAd (κ : K) :
    UniversalEnvelopingAlgebra k h →ₐ[k] UniversalEnvelopingAlgebra k h :=
  UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp
    { (P.Ad κ : Module.End k h) with map_lie' := P.map_lie κ _ _ })

/-- `U(Ad κ)` on the generators of `U(h)`. -/
theorem envelopingAd_ι (κ : K) (x : h) :
    P.envelopingAd κ (UniversalEnvelopingAlgebra.ι k x) =
      UniversalEnvelopingAlgebra.ι k ((P.Ad κ : Module.End k h) x) :=
  UniversalEnvelopingAlgebra.lift_ι_apply _ _ _

/-- The representation `κ ↦ U(Ad κ)` of `K` on `U(h)`.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
noncomputable def envelopingRep : Representation k K (UniversalEnvelopingAlgebra k h) where
  toFun κ := (P.envelopingAd κ).toLinearMap
  map_one' := by
    change _ = (AlgHom.id k _).toLinearMap
    congr 1
    ext x
    change P.envelopingAd 1 (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k x
    rw [envelopingAd_ι, map_one, Units.val_one, Module.End.one_apply]
  map_mul' κ κ' := by
    change _ = ((P.envelopingAd κ).comp (P.envelopingAd κ')).toLinearMap
    congr 1
    ext x
    change P.envelopingAd (κ * κ') (UniversalEnvelopingAlgebra.ι k x) =
      P.envelopingAd κ (P.envelopingAd κ' (UniversalEnvelopingAlgebra.ι k x))
    rw [envelopingAd_ι, envelopingAd_ι, envelopingAd_ι, map_mul, Units.val_mul,
      Module.End.mul_apply]

variable {h₁ h₂ : Type*} [LieRing h₁] [LieAlgebra k h₁] [LieRing h₂] [LieAlgebra k h₂]

/-- A morphism `(h₁, K) → (h₂, K)` of Harish-Chandra pairs that is the identity on `K`: the pairs
have the same affine group `K`, and a Lie algebra map `f : h₁ → h₂` with `f ∘ Ad₁ κ = Ad₂ κ ∘ f` is
compatible with the two maps `Lie K → hᵢ`.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
structure Hom (P₁ : HarishChandraPair k h₁ K) (P₂ : HarishChandraPair k h₂ K) where
  /-- The Lie algebra map `f : h₁ → h₂`. -/
  toLieHom : h₁ →ₗ⁅k⁆ h₂
  /-- `f` intertwines `Ad`. -/
  map_Ad : ∀ κ (x : h₁), toLieHom ((P₁.Ad κ : Module.End k h₁) x) =
    (P₂.Ad κ : Module.End k h₂) (toLieHom x)
  /-- The pairs have the same regular functions on `K`. -/
  regular_eq : P₁.regular = P₂.regular
  /-- `f` is compatible with the maps `Lie K → hᵢ`. -/
  map_lieEquiv : ∀ ξ, toLieHom (P₁.lieEquiv (ComplementaryLemmas.RegularFunctions.differential
    (MonoidHom.id K) (fun _ hf => regular_eq ▸ hf) ξ)) = P₂.lieEquiv ξ

end LieAlgebra.HarishChandraPair

/-- The inclusion `(𝔞, K) → (h, K)` for a subalgebra `𝔞` of `h` that contains `𝔨` and is stable
under `Ad`. -/
noncomputable def ComplementaryLemmas.HarishChandraPair.incl {k h K : Type*} [Field k] [LieRing h]
    [LieAlgebra k h] [Group K] (P : LieAlgebra.HarishChandraPair k h K) (𝔞 : LieSubalgebra k h)
    (h𝔞 : P.lieAlgebra ≤ 𝔞) (hAd : ∀ κ, ∀ x ∈ 𝔞, (P.Ad κ : Module.End k h) x ∈ 𝔞) :
    (ofSubalgebra P 𝔞 h𝔞 hAd).Hom P where
  toLieHom := 𝔞.incl
  map_Ad _ _ := rfl
  regular_eq := rfl
  map_lieEquiv _ := rfl

namespace LieModule

variable (k : Type*) [Field k] {h₁ h₂ : Type*} [LieRing h₁] [LieAlgebra k h₁] [LieRing h₂]
  [LieAlgebra k h₂] (f : h₁ →ₗ⁅k⁆ h₂)
  (M : Type*) [AddCommGroup M] [Module k M] [LieRingModule h₁ M] [LieModule k h₁ M]

/-- The relations `ι(f y) ⊗ m - 1 ⊗ y·m` (`y ∈ h₁`) of `U(h₂) ⊗_{U(h₁)} M`, as a left
`U(h₂)`-submodule of `U(h₂) ⊗_k M`.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
def inductionRelations :
    Submodule (UniversalEnvelopingAlgebra k h₂) (UniversalEnvelopingAlgebra k h₂ ⊗[k] M) :=
  Submodule.span _ {t | ∃ (y : h₁) (m : M),
    t = UniversalEnvelopingAlgebra.ι k (f y) ⊗ₜ[k] m - 1 ⊗ₜ[k] ⁅y, m⁆}

/-- `ind^{h₂}_{h₁} M = U(h₂) ⊗_{U(h₁)} M`, induction along `f : h₁ → h₂`, a left `U(h₂)`-module;
its `h₂`-module structure is `instLieRingModuleInduced`, its diagonal `K`-action `Induced.rep`.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
abbrev Induced : Type _ := (UniversalEnvelopingAlgebra k h₂ ⊗[k] M) ⧸ inductionRelations k f M

/-- `h₂` acts on `U(h₂) ⊗_{U(h₁)} M` through `ι : h₂ → U(h₂)`.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
noncomputable instance instLieRingModuleInduced : LieRingModule h₂ (Induced k f M) where
  bracket x v := UniversalEnvelopingAlgebra.ι k x • v
  add_lie x y v := by
    change UniversalEnvelopingAlgebra.ι k (x + y) • v = _ • v + _ • v
    rw [map_add, add_smul]
  lie_add x v w := smul_add _ v w
  leibniz_lie x y v := by
    change UniversalEnvelopingAlgebra.ι k x • UniversalEnvelopingAlgebra.ι k y • v =
      UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ • v +
        UniversalEnvelopingAlgebra.ι k y • UniversalEnvelopingAlgebra.ι k x • v
    rw [LieHom.map_lie, Ring.lie_def, sub_smul, mul_smul, mul_smul, sub_add_cancel]

/-- `U(h₂) ⊗_{U(h₁)} M` is a `k`-linear `h₂`-module.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
instance instLieModuleInduced : LieModule k h₂ (Induced k f M) where
  smul_lie t x v := by
    change UniversalEnvelopingAlgebra.ι k (t • x) • v = t • UniversalEnvelopingAlgebra.ι k x • v
    rw [map_smul, smul_assoc]
  lie_smul t x v := by
    change UniversalEnvelopingAlgebra.ι k x • t • v = t • UniversalEnvelopingAlgebra.ι k x • v
    rw [algebra_compatible_smul (UniversalEnvelopingAlgebra k h₂) t v,
      algebra_compatible_smul (UniversalEnvelopingAlgebra k h₂) t (_ • v), smul_smul, smul_smul,
      Algebra.commutes]

omit [LieModule k h₁ M] in
/-- In `U(h₂) ⊗_{U(h₁)} M` one has `ι(f y) ⊗ m = 1 ⊗ y·m`. -/
theorem Induced.mk_ι_tmul (y : h₁) (m : M) :
    (Submodule.Quotient.mk (UniversalEnvelopingAlgebra.ι k (f y) ⊗ₜ[k] m) : Induced k f M) =
      Submodule.Quotient.mk (1 ⊗ₜ[k] ⁅y, m⁆) :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨y, m, rfl⟩)

omit [LieModule k h₁ M] in
/-- The vectors `1 ⊗ m` generate `U(h₂) ⊗_{U(h₁)} M` over `h₂`. -/
theorem Induced.lieSpan_eq_top : LieSubmodule.lieSpan k h₂
    (Set.range fun m : M => (Submodule.Quotient.mk (1 ⊗ₜ[k] m) : Induced k f M)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  induction v using Submodule.Quotient.induction_on with | _ t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add s t hs ht => exact add_mem (hs trivial) (ht trivial)
  | tmul u m =>
    induction u using UniversalEnvelopingAlgebra.induction_left with
    | one => exact LieSubmodule.subset_lieSpan ⟨m, rfl⟩
    | add a c ha hc => rw [add_tmul]; exact add_mem (ha trivial) (hc trivial)
    | smul c a ha => rw [← smul_tmul']; exact SMulMemClass.smul_mem c (ha trivial)
    | ι_mul x a ha =>
      rw [← smul_eq_mul, ← smul_tmul']
      exact LieSubmodule.lie_mem _ (ha trivial)

variable {k M} {K : Type*} [Group K] {P₁ : LieAlgebra.HarishChandraPair k h₁ K}
  {P₂ : LieAlgebra.HarishChandraPair k h₂ K} (φ : P₁.Hom P₂) (G : P₁.GKModule M)

/-- The diagonal action `κ · (u ⊗ m) = Ad(κ) u ⊗ κ m` of `K` on `U(h₂) ⊗_{U(h₁)} M`, for a morphism
of Harish-Chandra pairs and a `(h₁, K)`-module `M` (well defined: the relations are `K`-stable).
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
noncomputable def Induced.rep : Representation k K (Induced k φ.toLieHom M) where
  toFun κ :=
    (Submodule.Quotient.restrictScalarsEquiv k (inductionRelations k φ.toLieHom M)).toLinearMap ∘ₗ
      ((inductionRelations k φ.toLieHom M).restrictScalars k).mapQ _
        (TensorProduct.map (P₂.envelopingRep κ) (G.rep κ)) (by
          have hs : ∀ (a : UniversalEnvelopingAlgebra k h₂) t,
              TensorProduct.map (P₂.envelopingRep κ) (G.rep κ) (a • t) =
                P₂.envelopingAd κ a • TensorProduct.map (P₂.envelopingRep κ) (G.rep κ) t := by
            intro a t
            induction t using TensorProduct.induction_on with
            | zero => simp only [smul_zero, map_zero]
            | tmul u m =>
              rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, TensorProduct.map_tmul,
                TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul]
              exact congrArg (· ⊗ₜ[k] G.rep κ m) (map_mul (P₂.envelopingAd κ) a u)
            | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, smul_add]
          intro t ht
          change t ∈ inductionRelations k φ.toLieHom M at ht
          change _ ∈ inductionRelations k φ.toLieHom M
          induction ht using Submodule.span_induction with
          | mem t ht =>
            obtain ⟨y, m, rfl⟩ := ht
            refine Submodule.subset_span ⟨(P₁.Ad κ : Module.End k h₁) y, G.rep κ m, ?_⟩
            have e₁ : P₂.envelopingRep κ (UniversalEnvelopingAlgebra.ι k (φ.toLieHom y)) =
                UniversalEnvelopingAlgebra.ι k (φ.toLieHom ((P₁.Ad κ : Module.End k h₁) y)) := by
              rw [φ.map_Ad]
              exact P₂.envelopingAd_ι κ _
            have e₂ : P₂.envelopingRep κ 1 = 1 := map_one (P₂.envelopingAd κ)
            rw [map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul, e₁, e₂, G.rep_lie]
          | zero => rw [map_zero]; exact zero_mem _
          | add s t _ _ hs ht => rw [map_add]; exact add_mem hs ht
          | smul a t _ ht => rw [hs]; exact Submodule.smul_mem _ _ ht) ∘ₗ
      (Submodule.Quotient.restrictScalarsEquiv k
        (inductionRelations k φ.toLieHom M)).symm.toLinearMap
  map_one' := by
    refine LinearMap.ext fun v => ?_
    induction v using Submodule.Quotient.induction_on with | _ t => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply,
      Submodule.Quotient.restrictScalarsEquiv_mk, map_one, TensorProduct.map_one,
      Module.End.one_apply]
  map_mul' κ κ' := by
    refine LinearMap.ext fun v => ?_
    induction v using Submodule.Quotient.induction_on with | _ t => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.mapQ_apply,
      Submodule.Quotient.restrictScalarsEquiv_mk, map_mul, Module.End.mul_apply,
      TensorProduct.map_mul]

end LieModule

namespace LieAlgebra.HarishChandraPair

variable {k : Type*} [Field k] {h₁ h₂ : Type*} [LieRing h₁] [LieAlgebra k h₁] [LieRing h₂]
  [LieAlgebra k h₂] {K : Type*} [Group K] {P₁ : HarishChandraPair k h₁ K}
  {P₂ : HarishChandraPair k h₂ K}

/-- `ind^{h₂}_{h₁} : h₁-mod^K → h₂-mod^K` on objects, along a morphism of Harish-Chandra pairs:
`U(h₂) ⊗_{U(h₁)} M` with the diagonal `K`-action `κ · (u ⊗ m) = Ad(κ) u ⊗ κ m` (for `Ad` locally
finite on `h₂`). Forgetting `h₂` gives `U(h₂) ⊗ M` in `Rep(K)`.
See more: Raskin, W-algebras and Whittaker categories, §A.16, unnumbered.
Catalogue: rt-con-induction-functor-along-morphism-harish-chandra-pairs. -/
noncomputable def Hom.inducedGKModule (φ : P₁.Hom P₂)
    (hAd : ∀ x : h₂, ∃ W : Submodule k h₂, x ∈ W ∧ FiniteDimensional k W ∧
      ∀ κ, W ≤ W.comap (P₂.Ad κ : Module.End k h₂))
    {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule h₁ M] [LieModule k h₁ M]
    (G : P₁.GKModule M) : P₂.GKModule (LieModule.Induced k φ.toLieHom M) :=
  have rep_lie κ (x : h₂) (v : LieModule.Induced k φ.toLieHom M) :
      LieModule.Induced.rep φ G κ ⁅x, v⁆ =
        ⁅(P₂.Ad κ : Module.End k h₂) x, LieModule.Induced.rep φ G κ v⁆ := by
    induction v using Submodule.Quotient.induction_on with | _ t => ?_
    induction t using TensorProduct.induction_on with
    | zero => rw [Submodule.Quotient.mk_zero, lie_zero, map_zero, lie_zero]
    | add s t hs ht =>
      rw [Submodule.Quotient.mk_add, lie_add, map_add, map_add, lie_add, hs, ht]
    | tmul u m =>
      change Submodule.Quotient.mk (P₂.envelopingAd κ (UniversalEnvelopingAlgebra.ι k x * u) ⊗ₜ[k]
        G.rep κ m) = Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι k
          ((P₂.Ad κ : Module.End k h₂) x) * P₂.envelopingAd κ u) ⊗ₜ[k] G.rep κ m)
      rw [map_mul, envelopingAd_ι]
  have isAlgebraic : P₂.regular.IsAlgebraic (LieModule.Induced.rep φ G) fun ξ =>
      LieModule.toEnd k h₂ _ (P₂.lieEquiv ξ) :=
    ComplementaryLemmas.RegularFunctions.IsAlgebraic.of_lieSpan (α := (Units.coeHom _).comp P₂.Ad)
      (ComplementaryLemmas.RegularFunctions.isAlgebraic_of_separating hAd P₂.exists_hasDerivative)
      rep_lie (LieModule.Induced.lieSpan_eq_top k φ.toLieHom M) <| by
        rintro _ ⟨m, rfl⟩
        obtain ⟨t, ht⟩ := (G.isAlgebraic.comp_hom (MonoidHom.id K)
          fun _ hf => φ.regular_eq ▸ hf).exists_isExpansion m
        refine ⟨_, ht.map ((LieModule.inductionRelations k φ.toLieHom M).mkQ.restrictScalars k ∘ₗ
          TensorProduct.mk k (UniversalEnvelopingAlgebra k h₂) M 1) (fun κ m => ?_) fun ξ m => ?_⟩
        · change _ = Submodule.Quotient.mk (P₂.envelopingAd κ 1 ⊗ₜ[k] G.rep κ m)
          rw [map_one (P₂.envelopingAd κ)]
          rfl
        · change _ = Submodule.Quotient.mk ((UniversalEnvelopingAlgebra.ι k
            (P₂.lieEquiv ξ : h₂) * 1) ⊗ₜ[k] m)
          rw [mul_one, ← φ.map_lieEquiv, LieModule.Induced.mk_ι_tmul]
          rfl
  { rep := LieModule.Induced.rep φ G
    locallyFinite := isAlgebraic.locallyFinite
    hasDerivative := isAlgebraic.hasDerivative
    rep_lie := rep_lie }

variable {h : Type*} [LieRing h] [LieAlgebra k h] (P : HarishChandraPair k h K)
  (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule P.lieAlgebra V]
  [LieModule k P.lieAlgebra V]

/-- An object of `Rep(K) = 𝔨-mod^K`: an algebraic representation of `K` with its derivative, the
action of `𝔨`. In other words, a module over the pair `(𝔨, K)`.
See more: Raskin, W-algebras and Whittaker categories, §A.14, unnumbered.
Catalogue: rt-con-induction-forgetful-adjunction-harish-chandra-module-categor. -/
abbrev KModule : Type _ :=
  (ComplementaryLemmas.HarishChandraPair.ofSubalgebra P P.lieAlgebra le_rfl P.Ad_mem).GKModule V

/-- The underlying `h`-module of `ind = ind^h_𝔨 : Rep(K) → h-mod^K`: `U(h) ⊗_{U(𝔨)} V`. Its
`(h, K)`-module structure is `KModule.induction`.
See more: Raskin, W-algebras and Whittaker categories, §A.14, unnumbered.
Catalogue: rt-con-induction-forgetful-adjunction-harish-chandra-module-categor. -/
abbrev Induction : Type _ := LieModule.Induced k P.lieAlgebra.incl V

variable {P V} in
/-- `ind = ind^h_𝔨 : Rep(K) → h-mod^K` on objects: `U(h) ⊗_{U(𝔨)} V` with the diagonal action
`κ · (u ⊗ v) = Ad(κ) u ⊗ κ v` (for `Ad` locally finite on `h`). Left adjoint to `GKModule.oblv`:
`Hom_{(h,K)}(ind V, M) ≃ Hom_K(V, Oblv M)` reads
`{g // (G.induction hAd).IsHom M g} ≃ {g // G.IsHom M.oblv g}`.
See more: Raskin, W-algebras and Whittaker categories, §A.14, unnumbered.
Catalogue: rt-con-induction-forgetful-adjunction-harish-chandra-module-categor. -/
noncomputable def KModule.induction (G : P.KModule V)
    (hAd : ∀ x : h, ∃ W : Submodule k h, x ∈ W ∧ FiniteDimensional k W ∧
      ∀ κ, W ≤ W.comap (P.Ad κ : Module.End k h)) : P.GKModule (P.Induction V) :=
  (ComplementaryLemmas.HarishChandraPair.incl P P.lieAlgebra le_rfl P.Ad_mem).inducedGKModule hAd G

variable {P} in
/-- `Oblv : h-mod^K → Rep(K)`: an `(h, K)`-module with its `K`-action and the restriction of its
`h`-action to `𝔨`.
See more: Raskin, W-algebras and Whittaker categories, §A.14, unnumbered.
Catalogue: rt-con-induction-forgetful-adjunction-harish-chandra-module-categor. -/
def GKModule.oblv {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule h W]
    [LieModule k h W] (M : P.GKModule W) : P.KModule W where
  rep := M.rep
  locallyFinite := M.locallyFinite
  hasDerivative := M.hasDerivative
  rep_lie κ y v := M.rep_lie κ y v

end LieAlgebra.HarishChandraPair
