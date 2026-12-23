import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.Stalks

universe u v

open CategoryTheory Opposite TopologicalSpace Bundle

noncomputable section

namespace ComplementaryLemmas

/-- A preirreducible space is locally connected: its open subsets are preconnected. -/
instance (priority := 100) locallyConnectedSpace_of_preirreducibleSpace (X : Type*)
    [TopologicalSpace X] [PreirreducibleSpace X] : LocallyConnectedSpace X :=
  locallyConnectedSpace_of_connected_bases (fun _ s => s) (fun x s => x ∈ s ∧ IsOpen s)
    (fun x => nhds_basis_opens x) fun _ _ hs =>
      ((PreirreducibleSpace.isPreirreducible_univ (X := X)).open_subset hs.2
        (Set.subset_univ _)).isPreconnected

/-- The connected open subsets of a space. -/
abbrev ConnectedOpens (X : Type*) [TopologicalSpace X] : Type _ :=
  {V : Opens X // IsConnected (V : Set X)}

end ComplementaryLemmas

namespace TopCat

namespace LocalSystemOf

variable {C : Type u} [Category.{0} C] {T : TopCat.{0}}

/-- The functor `S ↦ Z(V)(S)` of sections over an open `V` of a functor `Z` from `Cᵒᵖ` to
sheaves of sets on `T`.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-def-local-system-schemes-topological-space. -/
abbrev sectionsAt (Z : Cᵒᵖ ⥤ T.Sheaf (Type)) (V : Opens T) : Cᵒᵖ ⥤ Type :=
  Z ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)

/-- The restriction `Z(V)(S) → Z(W)(S)` for opens `W ⊆ V`, natural in `S`.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-def-local-system-schemes-topological-space. -/
abbrev restrictAt (Z : Cᵒᵖ ⥤ T.Sheaf (Type)) {W V : Opens T} (h : W ≤ V) :
    sectionsAt Z V ⟶ sectionsAt Z W :=
  Functor.whiskerLeft (Z ⋙ sheafToPresheaf _ _) ((evaluation _ _).map (homOfLE h).op)

end LocalSystemOf

/-- A *local system of objects of `C`* over a locally connected space `T`. It is a functor
`S ↦ Z(·)(S)` from `Cᵒᵖ` to sheaves of sets on `T`. Every point has an open neighbourhood `U` (the
`U_α` of a cover) such that `S ↦ Z(V)(S)` is representable for each connected open `V ⊆ U`. For
connected opens `W ⊆ V ⊆ U` the restriction `Z(V) → Z(W)` is an isomorphism.

Nothing is asked of the sections over a disconnected open. They form a product of copies of the
fibre, one for each component, and `C` need not have infinite products: finite sets, schemes of
finite type and analytic spaces do not. The space `T` is locally connected, as the spaces `S^an` of
the source are. Its connected opens then determine the sheaves.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-def-local-system-schemes-topological-space. -/
structure LocalSystemOf (C : Type u) [Category.{0} C] (T : TopCat.{0})
    [LocallyConnectedSpace T] where
  /-- The functor `S ↦ Z(·)(S)`. -/
  functor : Cᵒᵖ ⥤ T.Sheaf (Type)
  /-- Near each point: representable and constant on small connected opens. -/
  isLocallyConstant : ∀ t : T, ∃ U : Opens T, t ∈ U ∧
    (∀ V : Opens T, V ≤ U → [ConnectedSpace V] →
      (LocalSystemOf.sectionsAt functor V).IsRepresentable) ∧
    ∀ (W V : Opens T) (h : W ≤ V), V ≤ U → IsConnected (W : Set T) →
      IsConnected (V : Set T) → IsIso (LocalSystemOf.restrictAt functor h)

namespace LocalSystemOf

variable {C : Type u} [Category.{0} C] {T : TopCat.{0}} [LocallyConnectedSpace T]

/-- The stalk `S ↦ Z_t(S) = colim_{V ∋ t} Z(V)(S)` of a local system at `t ∈ T`.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-def-local-system-schemes-topological-space. -/
def stalk (Z : LocalSystemOf C T) (t : T) : Cᵒᵖ ⥤ Type :=
  Z.functor ⋙ sheafToPresheaf _ _ ⋙ Presheaf.stalkFunctor (Type) t

end LocalSystemOf

/-- A *local system of schemes* over `T`: a local system of `ℂ`-schemes, i.e. of objects of
`Over (Spec ℂ)`.
See more: simpson-moduli-ii, p. 12, prose (§6).
Catalogue: rt-def-local-system-schemes-topological-space. -/
abbrev LocalSystemOfSchemes (T : TopCat.{0}) [LocallyConnectedSpace T] :=
  LocalSystemOf (Over (AlgebraicGeometry.Spec (.of ℂ))) T

/-- A *local system of complex analytic spaces* over `T`: Simpson's definition with ⸢scheme⸣
replaced by ⸢complex analytic space⸣. The category of complex analytic spaces is passed as `An`,
since Mathlib does not have it.
See more: simpson-moduli-ii, p. 13, prose (§6).
Catalogue: rt-def-local-system-complex-analytic-spaces-topological-space. -/
abbrev LocalSystemOfAnalyticSpaces (An : Type v) [Category.{0} An] (T : TopCat.{0})
    [LocallyConnectedSpace T] :=
  LocalSystemOf An T

namespace LocalSystemOf

variable {C : Type u} [Category.{0} C] {An : Type v} [Category.{0} An] {T : TopCat.{0}}
  [LocallyConnectedSpace T]

/-- The *associated local system* `Z^an` of a local system `Z` along an analytification
`an : C ⥤ An`. It is a local system over `T`. If `Z(V)` is represented by `Y`, for a connected open
`V`, then `Z^an(V)` is represented by `an(Y)`. For connected opens `W ⊆ V` the restriction
`Z^an(V) → Z^an(W)` is `an` of the morphism `Z(V) → Z(W)` that represents `Z`'s restriction.
Over an open with infinitely many components `Z(V)` can be a scheme of infinite dimension, which has
no analytification. So nothing is asked there; the sheaf condition gives those sections of `Z^an`.
For a smooth projective `f : X → S` with section `ξ`, `R_B^an(X/S, ξ, n)` is
`Z^an` for `Z = R_B(X/S, ξ, n)` over `T = S^an`.
See more: simpson-moduli-ii, p. 13, prose (§6).
See more: simpson-moduli-ii, §7, unnumbered (introductory prose).
Catalogue: rt-def-local-system-complex-analytic-spaces-topological-space. -/
structure Analytification (an : C ⥤ An) (Z : LocalSystemOf C T) where
  /-- The local system `Z^an` of analytic spaces. -/
  toLocalSystemOf : LocalSystemOf An T
  /-- A representation of `Z(V)` by `Y` gives one of `Z^an(V)` by `an(Y)`, for connected `V`. -/
  repr : ∀ {V : ComplementaryLemmas.ConnectedOpens T} {Y : C},
    (sectionsAt Z.functor V.1).RepresentableBy Y →
      (sectionsAt toLocalSystemOf.functor V.1).RepresentableBy (an.obj Y)
  /-- The restrictions of `Z^an` between connected opens are `an` of those of `Z`. -/
  repr_restrict : ∀ {W V : ComplementaryLemmas.ConnectedOpens T} (h : W.1 ≤ V.1) {Y Y' : C}
    (eV : (sectionsAt Z.functor V.1).RepresentableBy Y)
    (eW : (sectionsAt Z.functor W.1).RepresentableBy Y'),
    (restrictAt toLocalSystemOf.functor h).app (op (an.obj Y)) ((repr eV).homEquiv (𝟙 _)) =
      (repr eW).homEquiv
        (an.map (eW.homEquiv.symm ((restrictAt Z.functor h).app (op Y) (eV.homEquiv (𝟙 Y)))))

end LocalSystemOf

end TopCat

namespace CovariantDerivative

open scoped Manifold

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {E : Type} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {F : Type} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {V : M → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x : M, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul 𝕜 (V x)] [FiberBundle F V]

/-- A section `v` of `V` over an open `U` is *flat on `U`* if it is the restriction of a global
section `σ` which at every point of `U` is differentiable with `∇σ = 0`.
See more: simpson-1992-higgs-local-systems, p. 23, prose.
Catalogue: rt-con-local-system-associated-flat-connection. -/
def flatPrelocal (cov : CovariantDerivative I F V) :
    TopCat.PrelocalPredicate (fun x : TopCat.of M => V x) where
  pred {U} v := ∃ σ : Π x, V x, (∀ x : U, σ x = v x) ∧
    ∀ x ∈ U, MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y => TotalSpace.mk' F y (σ y)) x ∧
      cov σ x = 0
  res i _ := fun ⟨σ, hσ, h⟩ =>
    ⟨σ, fun x => hσ ⟨x.1, i.le x.2⟩, fun x hx => h x (i.le hx)⟩

/-- The sheaf `V^∇` of *flat sections* of a vector bundle `V` with covariant derivative `∇`, as
a sheaf of sets. Its sections over `U` are the sections `v` of `V` over `U` with `∇v = 0`.
Flatness of `v` is local (`flatPrelocal` near each point). Its `𝕜`-linear structure is
`flatSectionsModuleSheaf 𝕜`.
See more: simpson-1992-higgs-local-systems, p. 23, prose.
Catalogue: rt-con-local-system-associated-flat-connection. -/
def flatSectionsSheaf (cov : CovariantDerivative I F V) : (TopCat.of M).Sheaf (Type) :=
  TopCat.subsheafToTypes (flatPrelocal cov).sheafify

variable (K : Type) [Field K] [∀ x, Module K (V x)]

/-- A section `v` of `V` over an open `U` is a *linear combination of flat sections on `U`* if it
lies in the `K`-span of the sections flat on `U` (`flatPrelocal`), for a field `K` acting on the
fibres of `V` (`K = 𝕜`, or `K = ℂ` for a complex bundle over a real manifold). The hypothesis
`_hK` ties `K` to `∇`: a constant `K`-multiple of a section flat on `U` is flat on `U` (`∇` is
`K`-linear on flat sections). Under it the span adds nothing to the flat sections.
See more: simpson-1992-higgs-local-systems, p. 23, prose.
Catalogue: rt-con-local-system-associated-flat-connection. -/
def flatSpanPrelocal (cov : CovariantDerivative I F V)
    (_hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v)) :
    TopCat.PrelocalPredicate (fun x : TopCat.of M => V x) where
  pred {U} v := v ∈ Submodule.span K {w : Π x : U, V x | (flatPrelocal cov).pred w}
  res {U W} i v h := by
    have h' := Submodule.mem_map_of_mem
      (f := LinearMap.pi (R := K) fun x : U =>
        LinearMap.proj (φ := fun y : W => V y) ⟨x.1, i.le x.2⟩) h
    rw [Submodule.map_span] at h'
    exact Submodule.span_mono (by rintro _ ⟨w, hw, rfl⟩; exact (flatPrelocal cov).res i w hw) h'

/-- The `K`-submodule of the sections of `V` over `U` that are flat: near each point of `U`
they are `K`-linear combinations of flat sections (`flatSpanPrelocal`, sheafified). Under the
compatibility `hK` (constant `K`-multiples of flat sections are flat) these are exactly the
sections of `flatSectionsSheaf ∇` over `U`, the sections with `∇v = 0`.
See more: simpson-1992-higgs-local-systems, p. 23, prose.
Catalogue: rt-con-local-system-associated-flat-connection. -/
def flatSubmodule (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v))
    (U : Opens (TopCat.of M)) :
    Submodule K (Π x : U, V x) where
  carrier := {v | (flatSpanPrelocal K cov hK).sheafify.pred v}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (Submodule.zero_mem _)
  add_mem' ha hb :=
    (flatSpanPrelocal K cov hK).sheafify_inductionOn₂' _ _ (fun a b => a + b)
      (fun {U₁ U₂} {a b} ha hb =>
        Submodule.add_mem _ ((flatSpanPrelocal K cov hK).res (Opens.infLELeft U₁ U₂) a ha)
          ((flatSpanPrelocal K cov hK).res (Opens.infLERight U₁ U₂) b hb)) ha hb
  smul_mem' c _ hv :=
    (flatSpanPrelocal K cov hK).sheafify_inductionOn' (fun a => c • a)
      (fun ha => Submodule.smul_mem _ c ha) hv

/-- The presheaf `U ↦ flatSubmodule K ∇ U` of `K`-vector spaces, with restriction of sections,
for `K` compatible with `∇` (`hK`: constant `K`-multiples of flat sections are flat).
See more: simpson-1992-higgs-local-systems, p. 23, prose.
Catalogue: rt-con-local-system-associated-flat-connection. -/
def flatSectionsModulePresheaf (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v)) :
    (TopCat.of M).Presheaf (ModuleCat K) where
  obj U := ModuleCat.of K (flatSubmodule K cov hK U.unop)
  map i := ModuleCat.ofHom
    { toFun v := ⟨fun x => v.1 ⟨x.1, i.unop.le x.2⟩,
        (flatSpanPrelocal K cov hK).sheafify.res i.unop v.1 v.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf `V^∇` of *flat sections* of a vector bundle `V` with covariant derivative `∇`, a
sheaf of `K`-vector spaces for a field `K` acting on the fibres and compatible with `∇` (`hK`:
a constant `K`-multiple of a section flat on `U` is flat on `U`). Its sections over `U` are
near each point `K`-linear combinations of sections extending to global sections differentiable
with `∇σ = 0` there. Under `hK` these are exactly the sections `v` of `V` over `U` with
`∇v = 0`: its underlying sheaf of sets is that of `flatSectionsSheaf`. `hK` holds for `K = 𝕜`
(the Leibniz rule with constant scalars). For Simpson's `C^∞` complex bundle (`𝕜 = ℝ`, a
`ComplexCovariantDerivative`) `K = ℂ` with `hK` gives the sheaf of `ℂ`-vector spaces.
See more: simpson-1992-higgs-local-systems, p. 23, prose.
Catalogue: rt-con-local-system-associated-flat-connection. -/
def flatSectionsModuleSheaf (cov : CovariantDerivative I F V)
    (hK : ∀ (c : K) {U : Opens (TopCat.of M)} (v : Π x : U, V x),
      (flatPrelocal cov).pred v → (flatPrelocal cov).pred (c • v)) :
    (TopCat.of M).Sheaf (ModuleCat K) :=
  ⟨flatSectionsModulePresheaf K cov hK,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat K)) _).2
      (TopCat.Presheaf.isSheaf_of_iso
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
        (TopCat.subpresheafToTypes.isSheaf (flatSpanPrelocal K cov hK).sheafify))⟩

end CovariantDerivative
