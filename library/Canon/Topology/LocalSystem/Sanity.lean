/-
Tests for local systems for a group on a topological space.
-/
import Canon.FiniteGauge.Holonomy.Sanity
import Canon.FiniteGauge.PrincipalBundle.Sanity
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.TrivializationBridge
import Canon.Lemmas.Topology.LocalSystem
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.GLocalSystem
import Canon.Topology.LocalSystem

/-!
# Tests for local systems

* first properties in the form of the source: the projection is continuous, open and onto, the
  group acts along the fibres, freely and transitively on each of them; the local
  trivialisations as homeomorphisms `proj ⁻¹' U ≃ₜ U × H`; the transition functions are locally
  constant;
* the link with the principal bundles with discrete structure group of finite gauge theory
  (`FiniteGauge.PrincipalBundleB`) and with `IsPrincipalBundle`;
* isomorphisms of local systems, the monodromy representation and the classification of local
  systems by the homomorphisms from the fundamental group up to conjugation;
* examples: the trivial local system, the local systems on a simply connected space, the two
  local systems on the circle for the group with two elements, told apart by their monodromy;
* non-examples: a homeomorphism onto the base, a branched cover;
* the link with the older declaration `GLocalSystem`.
-/

namespace Topology

universe u v

namespace LocalSystem

open MulOpposite CategoryTheory unitInterval
open scoped Topology

section General

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X] (L : LocalSystem H X)

/-- The projection of a local system is continuous. -/
theorem continuous_proj : Continuous L.proj :=
  L.isQuotientCoveringMap_proj.continuous

/-- The group acts along the fibres of the projection. -/
theorem proj_smul (h : H) (p : L.TotalSpace) : L.proj (op h • p) = L.proj p :=
  L.toPrincipalBundleB.proj_smul (op h) p

/-- The group acts freely on the total space. -/
theorem smul_eq_self_iff (h : H) (p : L.TotalSpace) : op h • p = p ↔ h = 1 :=
  (L.toPrincipalBundleB.smul_eq_self_iff (op h) p).trans (op_eq_one_iff h)

/-- The group acts simply transitively on each fibre: two points over the same point of the base
differ by exactly one element of the group. -/
theorem existsUnique_smul_eq {p q : L.TotalSpace} (hpq : L.proj p = L.proj q) :
    ∃! h : H, op h • p = q := by
  obtain ⟨g, hg, hg'⟩ := L.toPrincipalBundleB.existsUnique_smul_eq hpq
  exact ⟨g.unop, hg, fun h hh => by rw [← hg' (op h) hh, unop_op]⟩

/-- The projection of a local system is onto. -/
theorem surjective_proj : Function.Surjective L.proj :=
  L.toPrincipalBundleB.surjective_proj

/-- The projection of a local system is an open map. -/
theorem isOpenMap_proj : IsOpenMap L.proj :=
  L.toPrincipalBundleB.isOpenMap_proj

/-- The projection of a local system is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap L.proj :=
  L.toPrincipalBundleB.isCoveringMap_proj

/-- Every fibre of an `H`-local system has as many points as `H`. -/
theorem card_fiber (x : X) : Nat.card (L.proj ⁻¹' {x}) = Nat.card H :=
  L.toPrincipalBundleB.card_fiber_eq_card x

/-- The definition in the words of the source: every point of the base has an open
neighbourhood `U` with a homeomorphism from `proj ⁻¹' U` onto `U × H`, the group being discrete,
which lies over `U` and carries the action of `h` to right multiplication by `h` on the second
factor. -/
theorem exists_homeomorph_preimage (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ f : @Homeomorph (L.proj ⁻¹' U) (U × H) _ (@instTopologicalSpaceProd U H _ ⊥),
        (∀ p, ((f p).1 : X) = L.proj p) ∧
          ∀ (p : L.proj ⁻¹' U) (h : H), ∃ hp : op h • (p : L.TotalSpace) ∈ L.proj ⁻¹' U,
            f ⟨op h • (p : L.TotalSpace), hp⟩ = ((f p).1, (f p).2 * h) := by
  let _ : TopologicalSpace H := ⊥
  obtain ⟨e, hx, he⟩ := L.exists_trivialization x
  refine ⟨e.baseSet, e.open_baseSet, hx, e.preimageHomeomorph subset_rfl,
    fun p => by rw [e.preimageHomeomorph_apply], fun p h => ?_⟩
  have hp : (p : L.TotalSpace) ∈ e.source := e.mem_source.mpr p.2
  obtain ⟨h1, h2⟩ := he p hp h
  refine ⟨e.mem_source.mp h1, ?_⟩
  rw [e.preimageHomeomorph_apply, e.preimageHomeomorph_apply]
  have h3 : (e (op h • (p : L.TotalSpace))).2 = (e (p : L.TotalSpace)).2 * h :=
    congrArg Prod.snd h2
  exact Prod.ext_iff.mpr ⟨Subtype.ext (L.proj_smul h p), h3⟩

/-- The transition functions are locally constant, the topological form of a flat connection:
two local trivialisations as in the definition differ, over the intersection of their base
sets, by the left multiplication by a function to `H` which is constant near every point. -/
theorem exists_transition :
    letI : TopologicalSpace H := ⊥
    ∀ e e' : Bundle.Trivialization H L.proj,
      (∀ p ∈ e.source, ∀ h : H,
        op h • p ∈ e.source ∧ e (op h • p) = ((e p).1, (e p).2 * h)) →
      (∀ p ∈ e'.source, ∀ h : H,
        op h • p ∈ e'.source ∧ e' (op h • p) = ((e' p).1, (e' p).2 * h)) →
      ∃ g : X → H, (∀ x ∈ e.baseSet ∩ e'.baseSet, ∀ᶠ y in 𝓝 x, g y = g x) ∧
        ∀ p ∈ e.source ∩ e'.source, (e' p).2 = g (L.proj p) * (e p).2 := by
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  intro e e' he he'
  refine ⟨fun y => (e' (e.toOpenPartialHomeomorph.symm (y, 1))).2, fun x hx => ?_,
    fun p hp => ?_⟩
  · have hx1 : ((x, 1) : X × H) ∈ e.target := e.mem_target.mpr hx.1
    have hq : e.toOpenPartialHomeomorph.symm (x, 1) ∈ e'.source := by
      rw [e'.mem_source, e.proj_symm_apply hx1]
      exact hx.2
    have h1 : ContinuousAt (fun y : X => ((y, 1) : X × H)) x :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h2 : ContinuousAt (fun y : X => e.toOpenPartialHomeomorph.symm (y, 1)) x :=
      ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm) (f := fun y : X => ((y, 1) : X × H))
        (e.toOpenPartialHomeomorph.symm.continuousAt hx1) h1
    have h3 : ContinuousAt (fun y : X => e' (e.toOpenPartialHomeomorph.symm (y, 1))) x :=
      ContinuousAt.comp (g := e') (e'.continuousAt hq) h2
    have hcont : ContinuousAt
        (fun y : X => (e' (e.toOpenPartialHomeomorph.symm (y, 1))).2) x :=
      ContinuousAt.comp (g := Prod.snd) continuous_snd.continuousAt h3
    exact hcont.eventually
      ((isOpen_discrete {(e' (e.toOpenPartialHomeomorph.symm (x, 1))).2}).mem_nhds
        (Set.mem_singleton _))
  · obtain ⟨hp, hp'⟩ := hp
    have hy : L.proj p ∈ e.baseSet := e.mem_source.mp hp
    have hy1 : ((L.proj p, 1) : X × H) ∈ e.target := e.mem_target.mpr hy
    set q := e.toOpenPartialHomeomorph.symm (L.proj p, 1) with hq
    have hqs : q ∈ e.source := e.toOpenPartialHomeomorph.map_target hy1
    have heq : e q = (L.proj p, 1) := e.toOpenPartialHomeomorph.right_inv hy1
    have hqp : op (e p).2 • q = p := by
      obtain ⟨h1, h2⟩ := he q hqs (e p).2
      refine e.injOn h1 hp ?_
      change e (op (e p).2 • q) = e p
      rw [h2, heq, one_mul]
      exact Prod.ext (e.coe_fst hp).symm rfl
    have hqs' : q ∈ e'.source := by
      rw [e'.mem_source, hq, e.proj_symm_apply hy1]
      exact e'.mem_source.mp hp'
    have h3 := (he' q hqs' (e p).2).2
    rw [hqp] at h3
    exact congrArg Prod.snd h3

end General

section PrincipalBundle

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- The principal bundle of a local system has the same total space and the same projection. -/
theorem toPrincipalBundleB_proj (L : LocalSystem H X) (p : L.TotalSpace) :
    L.toPrincipalBundleB.proj p = L.proj p :=
  rfl

/-- The principal bundle of a local system has the same action of the group. -/
theorem toPrincipalBundleB_smul (L : LocalSystem H X) (g : Hᵐᵒᵖ) (p : L.TotalSpace) :
    (g • (show L.toPrincipalBundleB.TotalSpace from p) : L.toPrincipalBundleB.TotalSpace) =
      g • p :=
  rfl

/-- **The local systems are the principal bundles with discrete structure group.**  Every
principal `H`-bundle over `X` in the sense of finite gauge theory, a free and properly
discontinuous right action of `H` with quotient `X`, is the bundle of exactly one `H`-local
system on `X`. -/
theorem existsUnique_toPrincipalBundleB_eq (P : FiniteGauge.PrincipalBundleB H X) :
    ∃! L : LocalSystem H X, L.toPrincipalBundleB = P :=
  ⟨ofPrincipalBundleB P, rfl, fun L hL => by rw [← hL]; rfl⟩

/-- The projection of a local system is a principal bundle in the sense of `IsPrincipalBundle`,
for the opposite group with the discrete topology. -/
theorem isPrincipalBundle_proj (L : LocalSystem H X) :
    @IsPrincipalBundle Hᵐᵒᵖ _ ⊥ L.TotalSpace X _ _ _ L.proj :=
  L.toPrincipalBundleB.isPrincipalBundle_proj

/-- Conversely, a principal bundle in the sense of `IsPrincipalBundle`, for the opposite group
with the discrete topology, is the projection of a local system with the same action. -/
theorem exists_proj_eq_of_isPrincipalBundle (E : Type (max u v)) [TopologicalSpace E]
    [MulAction Hᵐᵒᵖ E] (p : E → X) (h : @IsPrincipalBundle Hᵐᵒᵖ _ ⊥ E X _ _ _ p) :
    ∃ L : LocalSystem H X, L.toPrincipalBundleB =
      FiniteGauge.PrincipalBundleB.ofIsPrincipalBundle E p h :=
  ⟨ofPrincipalBundleB (FiniteGauge.PrincipalBundleB.ofIsPrincipalBundle E p h), rfl⟩

end PrincipalBundle

section Isomorphism

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- An isomorphism of `H`-local systems on `X`, as in the source: a homeomorphism of the total
spaces which commutes with the action of `H` and with the projections to `X`. -/
def IsIsomorphism (L L' : LocalSystem H X) (f : L.TotalSpace ≃ₜ L'.TotalSpace) : Prop :=
  (∀ (h : H) (p : L.TotalSpace), f (op h • p) = op h • f p) ∧ ∀ p, L'.proj (f p) = L.proj p

/-- Two local systems are isomorphic when there is an isomorphism from the one to the other. -/
def Isomorphic (L L' : LocalSystem H X) : Prop :=
  ∃ f : L.TotalSpace ≃ₜ L'.TotalSpace, IsIsomorphism L L' f

/-- The identity is an isomorphism. -/
theorem isomorphic_refl (L : LocalSystem H X) : Isomorphic L L :=
  ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ => rfl⟩

/-- The inverse of an isomorphism is an isomorphism. -/
theorem Isomorphic.symm {L L' : LocalSystem H X} (h : Isomorphic L L') : Isomorphic L' L := by
  obtain ⟨f, hf, hp⟩ := h
  refine ⟨f.symm, fun h p => ?_, fun p => ?_⟩
  · apply f.injective
    rw [hf, f.apply_symm_apply, f.apply_symm_apply]
  · rw [← hp, f.apply_symm_apply]

/-- The composite of two isomorphisms is an isomorphism. -/
theorem Isomorphic.trans {L L' L'' : LocalSystem H X} (h : Isomorphic L L')
    (h' : Isomorphic L' L'') : Isomorphic L L'' := by
  obtain ⟨f, hf, hp⟩ := h
  obtain ⟨f', hf', hp'⟩ := h'
  refine ⟨f.trans f', fun h p => ?_, fun p => ?_⟩
  · change f' (f (op h • p)) = op h • f' (f p)
    rw [hf, hf']
  · change L''.proj (f' (f p)) = L.proj p
    rw [hp', hp]

variable (H X) in
/-- The relation of being isomorphic, on the `H`-local systems on `X`. -/
def isomorphicSetoid : Setoid (LocalSystem H X) where
  r := Isomorphic
  iseqv := ⟨isomorphic_refl, Isomorphic.symm, Isomorphic.trans⟩

/-- Two local systems are isomorphic exactly when their principal bundles are isomorphic in the
category of principal bundles with discrete structure group. -/
theorem isomorphic_iff_isIsomorphic (L L' : LocalSystem H X) :
    Isomorphic L L' ↔ IsIsomorphic L.toPrincipalBundleB L'.toPrincipalBundleB := by
  constructor
  · rintro ⟨f, hf, hp⟩
    let φ : L.toPrincipalBundleB ⟶ L'.toPrincipalBundleB :=
      { toFun := f
        continuous_toFun := f.continuous
        map_smul' := fun g p => by
          have := hf g.unop p
          rwa [op_unop] at this
        proj_toFun := hp }
    have := FiniteGauge.PrincipalBundleB.hom_isIso φ
    exact ⟨asIso φ⟩
  · rintro ⟨α⟩
    have hα := FiniteGauge.PrincipalBundleB.hom_isHomeomorph α.hom
    exact ⟨hα.homeomorph, fun h p => α.hom.map_smul' (op h) p, fun p => α.hom.proj_toFun p⟩

/-- A continuous map between two local systems which commutes with the action of the group and
with the projections is an isomorphism: it is a homeomorphism. -/
theorem exists_isIsomorphism_apply_eq {L L' : LocalSystem H X} (φ : L.TotalSpace → L'.TotalSpace)
    (hφ : Continuous φ) (hsmul : ∀ (h : H) (p : L.TotalSpace), φ (op h • p) = op h • φ p)
    (hproj : ∀ p, L'.proj (φ p) = L.proj p) :
    ∃ f : L.TotalSpace ≃ₜ L'.TotalSpace, IsIsomorphism L L' f ∧ ∀ p, f p = φ p := by
  let ψ : L.toPrincipalBundleB ⟶ L'.toPrincipalBundleB :=
    { toFun := φ
      continuous_toFun := hφ
      map_smul' := fun g p => by
        have := hsmul g.unop p
        rwa [op_unop] at this
      proj_toFun := hproj }
  have hψ := FiniteGauge.PrincipalBundleB.hom_isHomeomorph ψ
  exact ⟨hψ.homeomorph, ⟨hsmul, hproj⟩, fun _ => rfl⟩

/-- The classes of isomorphism of local systems correspond to the classes of isomorphism of
principal bundles with discrete structure group. -/
def isoClassEquiv : Quotient (isomorphicSetoid H X) ≃
    Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB H X)) :=
  Quotient.congr (equivPrincipalBundleB H X) isomorphic_iff_isIsomorphic

end Isomorphism

section Monodromy

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- The monodromy representation of a local system at a point `e` of the fibre over the base
point `x`: the holonomy of its principal bundle at `e`. -/
noncomputable def monodromy (L : LocalSystem H X) {x : X} (e : L.proj ⁻¹' {x}) :
    FundamentalGroup X x →* H :=
  L.toPrincipalBundleB.holonomy e

/-- The monodromy of the class of a loop `γ` at the base point is the element of the group
which carries `e` to the end point of any lift of `γ` to the total space starting at `e`. -/
theorem op_monodromy_smul_eq_of_lift (L : LocalSystem H X) {x : X} (e : L.proj ⁻¹' {x})
    (γ : Path x x) {Γ : I → L.TotalSpace} (hΓ : Continuous Γ) (hΓγ : ∀ t, L.proj (Γ t) = γ t)
    (hΓ0 : Γ 0 = e) :
    op (L.monodromy e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) •
      (e : L.TotalSpace) = Γ 1 :=
  L.toPrincipalBundleB.op_holonomy_smul_eq_of_lift e γ hΓ hΓγ hΓ0

/-- The monodromy representation is well defined up to conjugation by `H`: at two points of the
fibre over the base point the monodromies are conjugate. -/
theorem exists_monodromy_eq_conj (L : LocalSystem H X) {x : X} (e e' : L.proj ⁻¹' {x}) :
    ∃ g : H, ∀ γ, L.monodromy e' γ = g * L.monodromy e γ * g⁻¹ :=
  L.toPrincipalBundleB.holonomy_conj e e'

/-- Every conjugate of the monodromy is the monodromy at another point of the fibre. -/
theorem exists_monodromy_eq_of_conj (L : LocalSystem H X) {x : X} (e : L.proj ⁻¹' {x}) (g : H) :
    ∃ e' : L.proj ⁻¹' {x}, ∀ γ, L.monodromy e' γ = g * L.monodromy e γ * g⁻¹ := by
  refine ⟨⟨op g⁻¹ • (e : L.TotalSpace), (L.proj_smul g⁻¹ e).trans e.2⟩, fun γ => ?_⟩
  have h := L.toPrincipalBundleB.holonomy_smul e g⁻¹ γ
  rw [inv_inv] at h
  exact h

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- Over a path-connected, locally path-connected space, two local systems are isomorphic
exactly when their monodromy representations, at points over one base point, are conjugate. -/
theorem isomorphic_iff_monodromy_conj (L L' : LocalSystem H X) {x : X} (e : L.proj ⁻¹' {x})
    (e' : L'.proj ⁻¹' {x}) :
    Isomorphic L L' ↔ ∃ g : H, ∀ γ, L'.monodromy e' γ = g * L.monodromy e γ * g⁻¹ :=
  (isomorphic_iff_isIsomorphic L L').trans
    (L.toPrincipalBundleB.isIsomorphic_iff_conj L'.toPrincipalBundleB e e')

/-- Over a path-connected, locally path-connected and semilocally simply connected space, every
homomorphism from the fundamental group to `H` is the monodromy of a local system. -/
theorem exists_monodromy_eq (hX : SemilocallySimplyConnected X) {x : X}
    (β : FundamentalGroup X x →* H) :
    ∃ (L : LocalSystem H X) (e : L.proj ⁻¹' {x}), L.monodromy e = β := by
  obtain ⟨P, e, he⟩ := FiniteGauge.PrincipalBundleB.exists_holonomy_eq hX β
  exact ⟨ofPrincipalBundleB P, e, he⟩

/-- Two homomorphisms to the group `H` are conjugate when the one is the other followed by the
conjugation by an element of `H`. -/
def conjSetoid (G : Type*) [Monoid G] (H : Type*) [Group H] : Setoid (G →* H) where
  r β β' := ∃ g : H, ∀ γ, β' γ = g * β γ * g⁻¹
  iseqv :=
    ⟨fun β => ⟨1, fun γ => by rw [one_mul, inv_one, mul_one]⟩,
      fun {β β'} ⟨g, hg⟩ => ⟨g⁻¹, fun γ => by rw [hg γ]; group⟩,
      fun {β β' β''} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g' * g, fun γ => by rw [hg' γ, hg γ]; group⟩⟩

/-- **Classification of local systems by their monodromy.**  Let `X` be path-connected, locally
path-connected and semilocally simply connected, with base point `x`.  Taking the monodromy
representation is a bijection from the set of isomorphism classes of `H`-local systems on `X`
onto the set of homomorphisms `π₁(X, x) → H` modulo conjugation by the elements of `H`. -/
theorem exists_bijective_isoClass_monodromy (hX : SemilocallySimplyConnected X) (x : X) :
    ∃ F : Quotient (isomorphicSetoid H X) → Quotient (conjSetoid (FundamentalGroup X x) H),
      Function.Bijective F ∧ ∀ (L : LocalSystem H X) (e : L.proj ⁻¹' {x}),
        F (Quotient.mk _ L) = Quotient.mk _ (L.monodromy e) := by
  have hne : ∀ L : LocalSystem H X, Nonempty (L.proj ⁻¹' {x}) := fun L => by
    obtain ⟨p, hp⟩ := L.surjective_proj x
    exact ⟨⟨p, hp⟩⟩
  let pt : ∀ L : LocalSystem H X, L.proj ⁻¹' {x} := fun L => (hne L).some
  have hwd : ∀ (L : LocalSystem H X) (e : L.proj ⁻¹' {x}),
      (Quotient.mk (conjSetoid (FundamentalGroup X x) H) (L.monodromy (pt L))) =
        Quotient.mk _ (L.monodromy e) :=
    fun L e => Quotient.sound (L.exists_monodromy_eq_conj (pt L) e)
  refine ⟨Quotient.lift (fun L : LocalSystem H X =>
    Quotient.mk (conjSetoid (FundamentalGroup X x) H) (L.monodromy (pt L))) ?_, ⟨?_, ?_⟩, hwd⟩
  · intro L L' hLL'
    exact Quotient.sound ((isomorphic_iff_monodromy_conj L L' (pt L) (pt L')).mp hLL')
  · intro c c'
    induction c using Quotient.inductionOn with | h L => ?_
    induction c' using Quotient.inductionOn with | h L' => ?_
    intro h
    exact Quotient.sound ((isomorphic_iff_monodromy_conj L L' (pt L) (pt L')).mpr
      (Quotient.exact h))
  · intro c
    induction c using Quotient.inductionOn with | h β => ?_
    obtain ⟨L, e, he⟩ := exists_monodromy_eq hX β
    exact ⟨Quotient.mk _ L, by rw [← he]; exact hwd L e⟩

end Monodromy

section Trivial

variable (H : Type v) [Group H] (X : Type u) [TopologicalSpace X]

/-- The trivial `H`-local system on `X`: the product `X × H`, the group being discrete, with the
projection to the first factor and `H` acting by right multiplication on the second. -/
def trivial : LocalSystem H X :=
  ofPrincipalBundleB (FiniteGauge.PrincipalBundleB.trivial H X)

/-- Example: there is an `H`-local system on every space, for every group, commutative or
not. -/
theorem nonempty : Nonempty (LocalSystem H X) :=
  ⟨trivial H X⟩

variable {H X}

/-- The projection of the trivial local system is the first coordinate. -/
theorem trivial_proj (p : X × H) : (trivial H X).proj p = p.1 :=
  rfl

/-- The group acts on the trivial local system by right multiplication on the second
coordinate. -/
theorem trivial_smul (h : H) (p : X × H) :
    (op h • (show (trivial H X).TotalSpace from p) : (trivial H X).TotalSpace) =
      ((p.1, p.2 * h) : X × H) :=
  rfl

/-- A local system is isomorphic to the trivial one exactly when its projection has a continuous
section. -/
theorem isomorphic_trivial_iff (L : LocalSystem H X) :
    Isomorphic L (trivial H X) ↔
      ∃ s : X → L.TotalSpace, Continuous s ∧ ∀ x, L.proj (s x) = x :=
  (isomorphic_iff_isIsomorphic L (trivial H X)).trans
    (FiniteGauge.PrincipalBundleB.nonempty_iso_trivial_iff L.toPrincipalBundleB)

/-- The monodromy representation of the trivial local system is trivial, at every point. -/
theorem monodromy_trivial {x : X} (e : (trivial H X).proj ⁻¹' {x}) :
    (trivial H X).monodromy e = 1 :=
  FiniteGauge.PrincipalBundleB.holonomy_trivial e

/-- On a simply connected, locally path-connected space any two `H`-local systems are
isomorphic: every local system is trivial. -/
theorem isomorphic_of_simplyConnectedSpace [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (L L' : LocalSystem H X) : Isomorphic L L' :=
  (isomorphic_iff_isIsomorphic L L').mpr
    (FiniteGauge.PrincipalBundleB.isIsomorphic_of_simplyConnectedSpace _ _)

/-- Example of the source: every local system on a disc is isomorphic to the trivial one. -/
theorem isomorphic_trivial_of_disc (L : LocalSystem H (Metric.ball (0 : ℂ) 1)) :
    Isomorphic L (trivial H (Metric.ball (0 : ℂ) 1)) := by
  have : ContractibleSpace (Metric.ball (0 : ℂ) 1) := Metric.contractibleSpace_ball one_pos
  have : LocallyPathConnectedSpace (Metric.ball (0 : ℂ) 1) :=
    Metric.isOpen_ball.locallyPathConnectedSpace
  exact isomorphic_of_simplyConnectedSpace L _

end Trivial

section Circle

open FiniteGauge.PrincipalBundleB (CircleTwoTorsion circleHalf circleDoubleCoverZero)

/-- The connected double cover of the circle `ℝ/ℤ`, a local system for the group with two
elements: the circle itself, projecting by `x ↦ 2 • x`, the group acting by translation. -/
noncomputable def circleDoubleCover : LocalSystem CircleTwoTorsion (AddCircle (1 : ℝ)) :=
  ofPrincipalBundleB FiniteGauge.PrincipalBundleB.circleDoubleCover

/-- The double cover projects by doubling. -/
theorem circleDoubleCover_proj (x : AddCircle (1 : ℝ)) : circleDoubleCover.proj x = 2 • x :=
  rfl

/-- The non-trivial element of the group acts on the double cover by the half turn. -/
theorem circleDoubleCover_smul (x : AddCircle (1 : ℝ)) :
    (op circleHalf • (show circleDoubleCover.TotalSpace from x) : circleDoubleCover.TotalSpace) =
      (((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + x : AddCircle (1 : ℝ)) :=
  rfl

/-- A value: the monodromy of the double cover of the circle along the loop `t ↦ k * t`, which
winds `k` times around the circle, is the `k`-th power of the non-trivial element of the
group. -/
theorem monodromy_circleDoubleCover_loop (k : ℤ) :
    circleDoubleCover.monodromy circleDoubleCoverZero
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop 1 0 k))) =
      circleHalf ^ k :=
  FiniteGauge.PrincipalBundleB.holonomy_circleDoubleCover_loop k

/-- The loop running once around the circle has non-trivial monodromy on the double cover,
and trivial monodromy on the trivial local system. -/
theorem monodromy_circleDoubleCover_loop_one_ne_one :
    circleDoubleCover.monodromy circleDoubleCoverZero
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (AddCircle.loop 1 0 1))) ≠ 1 :=
  FiniteGauge.PrincipalBundleB.holonomy_circleDoubleCover_loop_one_ne_one

/-- The double cover of the circle is not isomorphic to the trivial local system. -/
theorem not_isomorphic_circleDoubleCover_trivial :
    ¬ Isomorphic circleDoubleCover (trivial CircleTwoTorsion (AddCircle (1 : ℝ))) := fun h =>
  FiniteGauge.PrincipalBundleB.circleDoubleCover_not_trivial
    ((isomorphic_iff_isIsomorphic _ _).mp h)

/-- The `H`-local systems on the circle, up to isomorphism, are as many as the conjugacy classes
of `H`: a local system on the circle is given by its monodromy around the circle, up to
conjugation. -/
theorem card_isoClass_circle (H : Type v) [Group H] :
    Nat.card (Quotient (isomorphicSetoid H Circle)) = Nat.card (ConjClasses H) :=
  (Nat.card_congr isoClassEquiv).trans (FiniteGauge.PrincipalBundleB.card_isoClasses_circle H)

/-- There are exactly two local systems on the circle for the group with two elements, up to
isomorphism: the trivial one and the connected double cover. -/
theorem card_isoClass_circle_zmod_two :
    Nat.card (Quotient (isomorphicSetoid (Multiplicative (ZMod 2)) Circle)) = 2 :=
  (Nat.card_congr isoClassEquiv).trans
    FiniteGauge.PrincipalBundleB.card_isoClasses_circle_zmod_two

end Circle

section NonExamples

variable {H : Type v} [Group H] {X : Type u} [TopologicalSpace X]

/-- Non-example: over a non-empty space and for a non-trivial finite group, the projection of a
local system is never injective.  So a homeomorphism onto the base, with any action of the
group, for instance the trivial one, is no local system. -/
theorem not_injective_proj [Finite H] [Nontrivial H] [Nonempty X] (L : LocalSystem H X) :
    ¬ Function.Injective L.proj :=
  L.toPrincipalBundleB.not_injective_proj

/-- Non-example: the squaring map of the complex plane, a cover branched at the origin, is not
the projection of a local system for a non-trivial finite group, whatever the action and the
topology upstairs: over the origin there is only one point. -/
theorem not_exists_proj_eq_sq (H : Type v) [Group H] [Finite H] [Nontrivial H] :
    ¬ ∃ (L : LocalSystem H ℂ) (h : L.TotalSpace ≃ ℂ), ∀ e, L.proj e = h e ^ 2 := by
  rintro ⟨L, h, hL⟩
  exact FiniteGauge.PrincipalBundleB.not_exists_proj_eq_sq H ⟨L.toPrincipalBundleB, h, hL⟩

end NonExamples

section OlderDeclaration

variable {H X : Type u} [Group H] [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace X]

/-- The local system of a bundle of the older declaration `GLocalSystem`, a bundle with local
trivialisations for a group with a topology which is discrete: the same total space, with the
same action and the same projection. -/
def ofGLocalSystem (P : GLocalSystem H X) : LocalSystem H X :=
  ofPrincipalBundleB (PrincipalBundle.toCovering P)

/-- The local system of a bundle of `GLocalSystem` has the same projection. -/
theorem ofGLocalSystem_proj (P : GLocalSystem H X) (p : P.E) :
    (ofGLocalSystem P).proj p = P.proj p :=
  rfl

/-- The local system of a bundle of `GLocalSystem` has the same action of the group. -/
theorem ofGLocalSystem_smul (P : GLocalSystem H X) (g : Hᵐᵒᵖ) (p : P.E) :
    (g • (show (ofGLocalSystem P).TotalSpace from p) : (ofGLocalSystem P).TotalSpace) = g • p :=
  rfl

/-- **The two declarations agree.**  When the total spaces are taken in one universe, the
`H`-local systems on `X` are the bundles of the older declaration `GLocalSystem` for the
discrete group `H`: every local system comes from exactly one of them. -/
theorem bijective_ofGLocalSystem :
    Function.Bijective (ofGLocalSystem : GLocalSystem H X → LocalSystem H X) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun L => PrincipalBundle.ofCovering L.toPrincipalBundleB, fun _ => rfl, fun _ => rfl⟩

end OlderDeclaration

end LocalSystem

end Topology
