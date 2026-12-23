import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.Moduli

universe u v w

open CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace TopCat.LocalSystemOf

variable {C : Type u} [Category.{0} C] {T : TopCat.{0}} [LocallyConnectedSpace T]

/-- The germ map `Z(V)(S) → Z_t(S)` at a point `t ∈ V`, natural in the test object `S`.

See more: simpson-moduli-ii, §8, subsection 'The Gauss-Manin connections', unnumbered (p. 46).
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
def germ (Z : LocalSystemOf C T) (V : Opens T) (t : T) (ht : t ∈ V) :
    sectionsAt Z.functor V ⟶ Z.stalk t where
  app S := Presheaf.germ ((sheafToPresheaf _ _).obj (Z.functor.obj S)) V t ht
  naturality _ _ g :=
    (Presheaf.stalkFunctor_map_germ V t ht ((sheafToPresheaf _ _).map (Z.functor.map g))).symm

/-- `Z` is a *product over the open `V`* (Simpson's local product `U × Z`): at every point `t ∈ V`
the germ map `Z(V) → Z_t` is an isomorphism, so `Z|_V` is the constant local system with value
`Z(V)`. The empty open is a product.

See more: simpson-moduli-ii, §8, subsection 'The Gauss-Manin connections', unnumbered (p. 46).
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
structure IsTrivialOn (Z : LocalSystemOf C T) (V : Opens T) : Prop where
  /-- The germ map `Z(V) → Z_t` is an isomorphism at every `t ∈ V`. -/
  isIso_germ : ∀ (t : T) (ht : t ∈ V), IsIso (Z.germ V t ht)

/-- The *connection given by local triviality* over a product open `V` (`IsTrivialOn`): for
`s, t ∈ V` the identification `Z_s ≅ Z(V) ≅ Z_t` of the fibres, the inverse of the germ map at
`s` followed by the germ map at `t`. Equivalently, it is an identification over `V × V` of the
two pullbacks of `V × Z(V)`. For `Z = R_B^an(X/S, σ, n)` or `M_B^an(X/S, n)` over `T = S^an` it
is Simpson's analytic relative integrable connection. Over a smaller product open it agrees with
the one over a larger one, so the local identifications glue.

See more: simpson-moduli-ii, §8, subsection 'The Gauss-Manin connections', unnumbered (p. 46).
Catalogue: rt-con-connection-local-system-given-local-triviality. -/
def connection (Z : LocalSystemOf C T) {V : Opens T} (hV : Z.IsTrivialOn V) {s t : T}
    (hs : s ∈ V) (ht : t ∈ V) : Z.stalk s ≅ Z.stalk t :=
  haveI := hV.isIso_germ s hs
  haveI := hV.isIso_germ t ht
  (asIso (Z.germ V s hs)).symm ≪≫ asIso (Z.germ V t ht)

end TopCat.LocalSystemOf

namespace AlgebraicGeometry

/-- Auxiliary to `RelativeBettiModuliStalkGL`: the permutation data of the stalk at `s` of the
*relative Betti moduli space* `M_B(X/S, n)` when the fibre `X_s` may be disconnected, for an
arbitrary family `M i` of factors indexed by the connected components `X_i` of `X_s` (objects of a
category `C` with the product, in any universe). Its space is `∏ᵢ M i` (`space`). The fundamental
group `π₁(S, s)` acts on it as follows.
* `perm`: the permutation of the components of `X_s` by monodromy. A loop `γ` sends the component
  of `z` to the component of `Φ(1, z)`, for a lift `Φ : [0,1] × X_s → X` of `γ` that starts at the
  inclusion of `X_s`.
* `action`: an automorphism of the product that carries the factor of `X_i` to the factor of
  `γ · X_i`, by some isomorphism `M i ≅ M (γ · X_i)`.
An empty fibre has no components, and its stalk is the empty product, a terminal object. The
factor isomorphisms are not tied to the topology here; `RelativeBettiModuliStalkGL` ties them to
the transport for `M i = M_B(X_i, n)` as `k`-schemes (`C = Over (Spec k)`).

See more: simpson-moduli-ii, p. 15, prose (§6).
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
structure RelativeBettiModuliStalk {C : Type u} [Category.{v} C] {X S : TopCat.{w}} (f : X ⟶ S)
    (s : S) (M : ConnectedComponents {z : X // f z = s} → C) [HasProduct M] where
  /-- The monodromy permutation of the connected components of the fibre `X_s`. -/
  perm : FundamentalGroup S s →* Equiv.Perm (ConnectedComponents {z : X // f z = s})
  /-- A loop moves each component to the one containing the end of a lift of the loop. -/
  perm_isTransport : ∀ γ : Path s s, ∃ (Φ : C(unitInterval × {z : X // f z = s}, X))
    (h : {z : X // f z = s} → {z : X // f z = s}),
    (∀ t z, f (Φ (t, z)) = γ t) ∧ (∀ z, Φ (0, z) = z.1) ∧ (∀ z, (h z).1 = Φ (1, z)) ∧
      ∀ z, perm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
        (ConnectedComponents.mk z) = ConnectedComponents.mk (h z)
  /-- The action of `π₁(S, s)` on `∏ᵢ M i`. -/
  action : FundamentalGroup S s →* Aut (∏ᶜ M)
  /-- It carries the factor of `X_i` to that of `γ · X_i` by an isomorphism of the factors. -/
  action_permutes : ∀ γ i, ∃ e : M i ≅ M (perm γ i),
    (action γ).hom ≫ Pi.π M (perm γ i) = Pi.π M i ≫ e.hom

namespace RelativeBettiModuliStalk

variable {C : Type u} [Category.{v} C] {X S : TopCat.{w}} {f : X ⟶ S} {s : S}
  {M : ConnectedComponents {z : X // f z = s} → C} [HasProduct M]

/-- The space `∏ᵢ M i` of the stalk: the product of the factors over the connected components of
the fibre; `M_B(X/S, n)_s = M_B(X_1, n) ×_k ⋯ ×_k M_B(X_r, n)` for `RelativeBettiModuliStalkGL`,
where `C = Over (Spec k)` and the product is the fibre product over `Spec k`.

See more: simpson-moduli-ii, p. 15, prose (§6).
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
@[nolint unusedArguments]
abbrev space (_Z : RelativeBettiModuliStalk f s M) : C := ∏ᶜ M

end RelativeBettiModuliStalk

open Space in
/-- The stalk at `s` of the *relative Betti moduli space* `M_B(X/S, n)` when the fibre `X_s` may be
disconnected. `f : X → S` is a map of spaces whose fibre `X_s` has finitely many connected
components `X_i`, `x i ∈ X_i` is a base point, and `e i` corepresents the `GL_n`-representations
of `π₁(X_i, x_i)` (taken as `π₁(X_s, x_i)`: loops and homotopies at `x_i` stay in `X_i`). The
factor of `X_i` is the `k`-scheme `M_B(X_i, n) = Spec (inv R_i) → Spec k` (the scheme
`characterVariety (e i)` with its structure map, an object of `Over (Spec k)`), and the stalk is
the product of `k`-schemes `M_B(X/S, n)_s = M_B(X_1, n) ×_k ⋯ ×_k M_B(X_r, n)` (`space`), a fibre
product over `Spec k`. The fundamental group `π₁(S, s)` acts on it by `k`-automorphisms (the fields
of `RelativeBettiModuliStalk`): `perm` permutes the components by monodromy, and `action` carries
the factor of `X_i` to that of `γ · X_i`. On each factor the action is induced by the transport
(`action_transport`): for every lift `Φ` of `γ` starting at the inclusion of `X_s`, with end map
`h`, and every path `δ` in `X_s` from `h(x_i)` to the base point `x_j` of `X_j = γ · X_i`, the
inverse action maps the factor of `X_j` to that of `X_i` by `ρ ↦ ρ ∘ ψ`, for
`ψ = δ_* ∘ h_* : π₁(X_i, x_i) → π₁(X_j, x_j)`. On coordinate rings this is the `k`-algebra map
`θ : f ↦ f(− ∘ ψ)`, as in `Space.RelativeBettiModuliSpace.action_spec`. For a connected fibre it
is the connected-fibre relative Betti moduli space at `s`.

See more: simpson-moduli-ii, p. 15, prose (§6).
Catalogue: rt-con-extension-relative-betti-moduli-space-disconnected-fibers. -/
structure RelativeBettiModuliStalkGL {k : CommRingCat.{u}} {X S : TopCat.{u}} (f : X ⟶ S) (s : S)
    (n : ℕ) (x : ConnectedComponents {z : X // f z = s} → {z : X // f z = s})
    (hx : ∀ i, ConnectedComponents.mk (x i) = i)
    {R : ConnectedComponents {z : X // f z = s} → CommAlgCat.{u} k}
    (e : ∀ i, (representations (FundamentalGroup {z : X // f z = s} (x i))
      (generalLinear (k := k) n)).CorepresentableBy (R i))
    [Finite (ConnectedComponents {z : X // f z = s})] extends
    RelativeBettiModuliStalk f s fun i =>
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (conjInvariants (e i))))) where
  /-- On each factor the action is precomposition with the transport `δ_* ∘ h_*` on `π₁`. -/
  action_transport : ∀ (γ : Path s s) (Φ : C(unitInterval × {z : X // f z = s}, X))
    (h : C({z : X // f z = s}, {z : X // f z = s})), (∀ t z, f (Φ (t, z)) = γ t) →
    (∀ z, Φ (0, z) = z.1) → (∀ z, (h z).1 = Φ (1, z)) → ∀ (i : ConnectedComponents _)
    (δ : Path (h (x i)) (x (perm (FundamentalGroup.fromPath (.mk γ)) i))),
    ∃ θ : conjInvariants (e i) →ₐ[k]
      conjInvariants (e (perm (FundamentalGroup.fromPath (.mk γ)) i)),
      ((action (FundamentalGroup.fromPath (.mk γ))).inv ≫ Pi.π _ i).left =
        (Pi.π (fun i =>
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (conjInvariants (e i))))))
          (perm (FundamentalGroup.fromPath (.mk γ)) i)).left ≫
          Spec.map (CommRingCat.ofHom θ.toRingHom) ∧
      ∀ (g : conjInvariants (e i)) (A : CommAlgCat.{u} k)
        (φ : R (perm (FundamentalGroup.fromPath (.mk γ)) i) ⟶ A),
        φ (θ g : R _) = (e i).homEquiv.symm (((e _).homEquiv φ).comp
          ((FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom.comp
            (FundamentalGroup.map h (x i)))) g

end AlgebraicGeometry
