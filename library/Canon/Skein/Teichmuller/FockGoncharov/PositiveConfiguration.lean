import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity
import Canon.Skein.Teichmuller.FockGoncharov.Positive
import Canon.Skein.Cluster.FockGoncharov.Tropical
import Canon.Skein.Cluster.FockGoncharov.HigherTeichmuller

noncomputable section
open MulAction CategoryTheory AlgebraicGeometry
open scoped MatrixGroups Pointwise

universe w

namespace Matrix.SpecialLinearGroup
variable {n : ℕ} {K : Type*} [Field K]

/-- The Borel subgroup `gB⁺g⁻¹ = g·B⁺` of the flag `gB⁺`; the conjugation `u·B = uBu⁻¹` of a
Borel `B` is Mathlib's pointwise `MulAut.conj u • B`, and `(u • x).borel = u·(x.borel)`.
See more: fock-goncharov-moduli-local-systems, p. 13, unnumbered.
Catalogue: qt-not-notation-u-b-for-the-conjugation-action-on-flags. -/
def FlagVariety.borel : FlagVariety n K → Subgroup SL(n + 1, K) :=
  Quotient.lift (fun g => MulAut.conj g • (upperBorel : Subgroup SL(n + 1, K))) fun g h hgh => by
    replace hgh : g⁻¹ * h ∈ upperBorel := QuotientGroup.leftRel_apply.1 hgh
    show MulAut.conj g • upperBorel = MulAut.conj h • upperBorel
    rw [← mul_inv_cancel_left g h, map_mul, mul_smul, Subgroup.conj_smul_eq_self_of_mem hgh]

/-- The regular embedding `β : B → G/U`, `b ↦ bwU`: `β₁⁻ = borelEmbedding U⁻ B⁻ w̄₀`,
`β₂⁻ = borelEmbedding U⁻ B⁺ 1`, `β₁⁺ = borelEmbedding U⁺ B⁺ w̄₀`,
`β₂⁺ = borelEmbedding U⁺ B⁻ 1`; the two positive structures on `G/U∓` (those of `B∓`, `B±`
transported along `β₁∓`, `β₂∓`) are not declared: the library has no positive atlas on `B±`.
See more: fock-goncharov-moduli-local-systems, §8.2, unnumbered, p. 116.
Catalogue: qt-con-two-positive-structures-on-g-u-via-borel-embeddings-and-the. -/
def borelEmbedding (U B : Subgroup SL(n + 1, K)) (w : SL(n + 1, K)) (b : B) :
    SL(n + 1, K) ⧸ U :=
  QuotientGroup.mk ((b : SL(n + 1, K)) * w)

/-- The rational map `Φ : B⁻ ⇢ B⁺` with `β₂⁺ = β₁⁺ ∘ Φ`: defined at `b⁻` iff `b⁻U⁺ = b⁺w̄₀U⁺` for
some `b⁺ ∈ B⁺` (then unique), with value that `b⁺`; `w̄₀` the lift along `longestWord n`.
See more: fock-goncharov-moduli-local-systems, §8.2, unnumbered, p. 116.
Catalogue: qt-con-two-positive-structures-on-g-u-via-borel-embeddings-and-the. -/
def borelComparison (b : lowerBorel (n := Fin (n + 1)) (R := K)) :
    Part (upperBorel (n := Fin (n + 1)) (R := K)) :=
  ⟨∃ c, borelEmbedding (unitriangularSubgroup id Function.injective_id) upperBorel
      ((longestWord n).map simpleReflectionLift).prod c =
    borelEmbedding (unitriangularSubgroup id Function.injective_id) lowerBorel 1 b, fun h => h.choose⟩

variable (n) in
/-- The configuration functor `Conf` on the finite cyclic subsets `s ⊆ C`: a positive chart
`torus s` of `Conf_s(B)`; `Res` along every cyclic injection `f : s → t` (inclusions, and
restrictions of automorphisms of `C`) as a positive map `Conf_t(B) → Conf_s(B)`, functorially;
and `Conf_s(B)(ℝ>0) = Conf⁺_s(B)`, compatibly with `Res` (eq. (6.18) on `ℝ>0`-points).
Hypothesis-form: `realPoints` is a bijection of sets, so the chart is pinned to `Conf_s(B)` only on
`ℝ>0`-points; FG's coordinates (a theorem of the source) are not constructed here.
See more: fock-goncharov-moduli-local-systems, §6.8, unnumbered, equation (6.18).
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
structure FlagConfigurationFunctor (C : Type) [CircularOrder C] where
  /-- A positive chart of `Conf_s(B)`. -/
  torus : Finset C → PositiveTorus
  /-- `Res` along a cyclic injection `f : s → t`. -/
  res : ∀ {s t : Finset C} (f : s → t), Function.Injective f →
    (∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) → (torus t ⟶ torus s)
  res_id : ∀ s : Finset C, res (id : s → s) Function.injective_id (fun _ _ _ h => h) = 𝟙 _
  res_comp : ∀ {s t u : Finset C} (f : s → t) (g : t → u) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (hg : Function.Injective g)
    (hg' : ∀ a b c, sbtw a b c → sbtw (g a) (g b) (g c)),
    res (g ∘ f) (hg.comp hf) (fun a b c h => hg' _ _ _ (hf' a b c h)) = res g hg hg' ≫ res f hf hf'
  /-- `Conf_s(B)(ℝ>0) = Conf⁺_s(B)`. -/
  realPoints : ∀ s : Finset C, (torus s).Point {x : ℝ // 0 < x} ≃ positiveMapConfigurations n s
  realPoints_res : ∀ {s t : Finset C} (f : s → t) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) (x : (torus t).Point {x : ℝ // 0 < x}),
    (realPoints s ((PositiveTorus.pointsFunctor _).map (res f hf hf') x)).1 =
      configurationSpace.comap f (realPoints t x).1

namespace FlagConfigurationFunctor
variable {C : Type} [CircularOrder C] (F : FlagConfigurationFunctor n C)
variable (P : Type w) [ClusterAlgebra.CoefficientSemifield P]

/-- `Res_{t/s} : Conf_t(B)(P) → Conf_s(B)(P)` on `P`-points along a cyclic injection `f : s → t`.
See more: fock-goncharov-moduli-local-systems, §6.8, unnumbered, equation (6.18).
Catalogue: qt-con-restriction-map-and-the-configuration-functor-on-finite-cycl. -/
def resPoints {s t : Finset C} (f : s → t) (hf : Function.Injective f)
    (hf' : ∀ a b c, sbtw a b c → sbtw (f a) (f b) (f c)) :
    (F.torus t).Point P → (F.torus s).Point P :=
  fun x => (PositiveTorus.pointsFunctor P).map (F.res f hf hf') x

/-- `Conf_C(B)(P) = lim_{s ⊆ C finite} Conf_s(B)(P)`: families `x_s ∈ Conf_s(B)(P)` compatible
with `Res` along every inclusion `s ⊆ t` (restriction to `D ⊆ C` is `restrictPoints`).
See more: fock-goncharov-moduli-local-systems, §6.8, unnumbered.
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
def points : Set ((s : Finset C) → (F.torus s).Point P) :=
  {x | ∀ (s t : Finset C) (h : s ⊆ t), F.resPoints P (fun c => ⟨c.1, h c.2⟩)
    (fun _ _ e => Subtype.ext (Subtype.mk.inj e)) (fun _ _ _ h => h) (x t) = x s}

/-- `Conf_D(B)(P)` for a cyclic subset `D ⊆ C`: the families over the finite `s ⊆ D`
compatible with `Res` along inclusions (`pointsOn Set.univ` is `points`).
See more: fock-goncharov-moduli-local-systems, §6.8, unnumbered.
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
def pointsOn (D : Set C) : Set ((s : {s : Finset C // (s : Set C) ⊆ D}) → (F.torus s.1).Point P) :=
  {x | ∀ (s t : {s : Finset C // (s : Set C) ⊆ D}) (h : s.1 ⊆ t.1),
    F.resPoints P (fun c => ⟨c.1, h c.2⟩) (fun _ _ e => Subtype.ext (Subtype.mk.inj e))
      (fun _ _ _ h => h) (x t) = x s}

/-- `Res_{E/D} : Conf_E(B)(P) → Conf_D(B)(P)` for cyclic subsets `D ⊆ E ⊆ C` (the morphism part
of `C ↦ Conf_C(B)(P)` on inclusions of cyclic sets).
See more: fock-goncharov-moduli-local-systems, §6.8, unnumbered.
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
def restrictPoints {D E : Set C} (h : D ⊆ E)
    (x : (s : {s : Finset C // (s : Set C) ⊆ E}) → (F.torus s.1).Point P) :
    (s : {s : Finset C // (s : Set C) ⊆ D}) → (F.torus s.1).Point P :=
  fun s => x ⟨s.1, s.2.trans h⟩

/-- The map `Conf_C(B)(P) → Conf_C(B)(Q)` along a homomorphism of semifields `φ : P → Q`
(covariance of `Conf_C(B)(K)` in `K`), chartwise `l ↦ φ ∘ l`.
See more: fock-goncharov-moduli-local-systems, §6.8, unnumbered.
Catalogue: qt-con-extension-of-the-configuration-functor-to-the-category-cyc-a. -/
def mapPoints {Q : Type w} [ClusterAlgebra.CoefficientSemifield Q] (φ : P →* Q)
    (hφ : ∀ a b, φ (a + b) = φ a + φ b) (x : (s : Finset C) → (F.torus s).Point P) :
    (s : Finset C) → (F.torus s).Point Q :=
  fun s =>
    { toFun := fun f => φ ((x s).toFun f)
      map_add' := fun f g h e => by rw [(x s).map_add' f g h e, hφ]
      map_mul' := fun f g h e => by rw [(x s).map_mul' f g h e, map_mul] }

/-- `Conf_{C,π}(B)(P)`, `π` acting on `C` by cyclic automorphisms: the `x ∈ Conf_C(B)(P)` whose
restrictions along `s` and along `γs` agree, `Res_{γ|s}(x_t) = x_s` whenever `γs ⊆ t`.
See more: fock-goncharov-moduli-local-systems, Definition 6.6.
Catalogue: qt-def-equivariant-k-positive-configurations-of-flags. -/
def equivariantPoints (π : Type*) [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)) :
    Set ((s : Finset C) → (F.torus s).Point P) :=
  {x | x ∈ F.points P ∧ ∀ (γ : π) (s t : Finset C) (h : ∀ c ∈ s, γ • c ∈ t),
    F.resPoints P (fun c => ⟨γ • c.1, h c.1 c.2⟩)
      (fun _ _ e => Subtype.ext (MulAction.injective γ (Subtype.mk.inj e)))
      (fun _ _ _ h => hπ γ _ _ _ h) (x t) = x s}

/-- The action of `γ ∈ Γ` (acting on `C` by cyclic automorphisms) on `P`-points:
`(γ x)_s = Res_{γ⁻¹|s}(x_{γ⁻¹s})`, i.e. `γ[ψ] = [ψ ∘ γ⁻¹]`; with `Γ` also acting on `π`
compatibly it preserves `Conf_{C,π}(B)(P)`.
See more: fock-goncharov-moduli-local-systems, §6.8, Remark 2.
Catalogue: qt-con-action-on-the-set-of-equivariant-k-positive-configurations. -/
def translate {Γ : Type*} [Group Γ] [MulAction Γ C]
    (hΓ : ∀ (γ : Γ) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)) (γ : Γ)
    (x : (s : Finset C) → (F.torus s).Point P) : (s : Finset C) → (F.torus s).Point P :=
  fun s => F.resPoints P (t := s.map (MulAction.toPerm γ⁻¹).toEmbedding)
    (fun c => ⟨γ⁻¹ • c.1, Finset.mem_map_of_mem _ c.2⟩)
    (fun _ _ e => Subtype.ext (MulAction.injective γ⁻¹ (Subtype.mk.inj e)))
    (fun _ _ _ h => hΓ γ⁻¹ _ _ _ h) (x _)

/-- The `A`-laminations `Conf_{C,π}(B)(A^t)`, `A^t` max-plus: `L_{G,S}(A)` for `C = G∞(S)`,
`π = π₁(S)` (Definition 6.7 (ii)), `X_{G,Ŝ}(A^t)` for `C = F∞(Ŝ)` (Definition 6.2 b)).
See more: fock-goncharov-moduli-local-systems, Definition 6.7.
See more: fock-goncharov-moduli-local-systems, Definition 6.2.
Catalogue: qt-def-higher-teichm-ller-space-lamination-space. -/
abbrev laminations (π : Type*) [Group π] [MulAction π C]
    (hπ : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c))
    (A : Type) [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A] :
    Set ((s : Finset C) → (F.torus s).Point (MaxPlusTropical A)) :=
  F.equivariantPoints (MaxPlusTropical A) π hπ

end FlagConfigurationFunctor

/-- The gluing requirement on `ψ : ∂ℍ → B(ℝ)` for the initial glued pair with boundary `A`
(`D₁' * D₂'`): for every `g ∈ Γ = π₁(S)` (carrying it to any other glued pair) the configuration
on `gA` equals the one on `A`, `[ψ ∘ g|_A] = [ψ|_A]` in `Conf_A(B)`.
See more: fock-goncharov-moduli-local-systems, p. 105, unnumbered ('Gluing requirement').
Catalogue: qt-def-gluing-requirement-for-consistency-of-the-infinite-gluing-co. -/
def IsGluingConsistent (Γ : Subgroup (GL (Fin 2) ℝ)) (A : Set (OnePoint ℝ))
    (ψ : OnePoint ℝ → FlagVariety n ℝ) : Prop :=
  ∀ g ∈ Γ, configurationSpace.mk (G := SL(n + 1, ℝ)) (fun a : A => ψ (g • a.1)) =
    configurationSpace.mk (fun a : A => ψ a.1)

end Matrix.SpecialLinearGroup

/-- `P * Q` for `P = (p₊, p₋, p₁, …)`, `Q = (p₋, p₊, q₁, …)` in an ambient cyclic set `X`: the arc
of `Q` from `p₊` to `p₋`, then the arc of `P` from `p₋` to `p₊`: `(p₊, q₁, …, p₋, p₁, …)`.
See more: fock-goncharov-moduli-local-systems, §8 (Gluing positive configurations of flags),
unnumbered.
Catalogue: qt-con-gluing-two-cyclic-sets-along-a-shared-two-element-subset. -/
def Set.cyclicGlue {X : Type*} [CircularOrder X] (P Q : Set X) (pp pm : X) : Set X :=
  {x | x ∈ Q ∧ btw pp x pm ∨ x ∈ P ∧ btw pm x pp}

namespace Subgroup
variable (Γ : Subgroup (GL (Fin 2) ℝ))

/-- The `∂∞` set glued from the pieces `A ⊆ ∂ℍ` following `D = ⋃ γ(D₁ ∪ D₂)` (Lemma 7.4), as we formalise it: the
closure of the union of the `Γ`-translates of `A`; for `A = ∂∞π₁(S₁) ∪ ∂∞π₁(S₂)` we read this
as `∂∞π₁(S) = Λ(Γ)` (the union alone differs from it by the endpoints of axes crossing the glued loop).
See more: fock-goncharov-moduli-local-systems, p. 102-103, unnumbered Construction.
Catalogue: qt-con-1-s-and-g-s-glued-from-the-pieces-attached-to-s1-s2. -/
def gluedSet (A : Set (OnePoint ℝ)) : Set (OnePoint ℝ) :=
  _root_.closure {x | ∃ g ∈ Γ, ∃ a ∈ A, g • a = x}

/-- The self-gluing: `∂∞π₁(S)` as the closure of the `Γ`-translates of `∂∞π₁(S') = Λ(Γ')`,
`Γ' = π₁(S')`.
See more: fock-goncharov-moduli-local-systems, p. 103, unnumbered.
Catalogue: qt-con-universal-cover-of-s-glued-from-two-copies-of-the-universal. -/
abbrev selfGluedSet (Γ' : Subgroup (GL (Fin 2) ℝ)) : Set (OnePoint ℝ) := Γ.gluedSet Γ'.limitSet

/-- `s'` is opposite to `s` in `G∞(S)`: `s ≠ s'` are the endpoints of the axis of an
orientation-preserving hyperbolic `g ∈ Γ` (a lift of a closed geodesic), i.e. both fixed by `g`.
See more: fock-goncharov-moduli-local-systems, p. 108, unnumbered.
Catalogue: qt-def-opposite-points-in-g-s. -/
def IsOppositePoint (s s' : OnePoint ℝ) : Prop :=
  s ≠ s' ∧ ∃ g ∈ Γ, 0 < (g : GL (Fin 2) ℝ).det.val ∧ g.IsHyperbolic ∧ g • s = s ∧ g • s' = s'

end Subgroup
