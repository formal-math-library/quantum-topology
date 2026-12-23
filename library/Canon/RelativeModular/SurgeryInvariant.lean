/-
Relative modular categories with their modified dimension and representatives, and the invariant
`N` of Costantino, Geer and Patureau-Mirand of a compatible triple.
-/
import Canon.CGP.RenormalizedGraph
import Canon.CGP.SurgeryPresentation
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.ModifiedTrace
import Canon.RelativeModular
import Canon.RibbonDiagram.Renormalized
import Canon.RibbonGraph.Deformation

/-!
# The surgery invariant `N` of a relative modular category

Let `C` be a ribbon category, linear over a field `k`, that is modular relative to a grading by
an abelian group `G`, a small symmetric set `X` of singular degrees and a periodicity group `Z`
realised by objects `σ z` of degree `0`, in the sense of Costantino, Geer and Patureau-Mirand:
it has a modified trace `t` on an ideal `A`, with modified dimension `d(V) = t_V(id_V)`, and for
every degree `g` outside `X` a finite set `S g` of representatives of the simple objects of
degree `g` up to tensoring with the objects `σ z`.  The Kirby colour of degree `g` is the formal
sum `Ω_g = ∑_{V ∈ S g} d(V) V`.  For a compatible triple `(M, T, ω)` with a computable surgery
presentation `L`, Costantino, Geer and Patureau-Mirand put

`N(M, T, ω) = F'(L ∪ T) / (Δ₊^p Δ₋^s)`,

where the component `L_i` is coloured by the Kirby colour of the degree that `ω` gives to its
meridian, `F'` is the renormalised invariant of `C`-coloured ribbon graphs, `(p, s)` is the
signature of the linking matrix of `L`, and `Δ₊`, `Δ₋` are the stabilisation coefficients: the
scalars by which a circle with framing `±1` coloured by a Kirby colour acts on a strand.

## Main definitions

* `RelativeModular.modifiedDim A t`: the modified dimension of the trace `t`.
* `RelativeModular.kirbyColour d s`: the formal sum `∑_{V ∈ s} d(V) V`.
* `RelativeModular.IsRelativeModular θ 𝒞 X σ A t S`: the category is modular relative to the
  grading `𝒞`, the set `X` and the objects `σ z`, with the modified trace `t` on the ideal `A`
  and the representatives `S g`.
* `RelativeModular.IsSurgeryValue.IsStabilisation θ 𝒞 X d S Δ₊ Δ₋`: `Δ₊` and `Δ₋` are the
  stabilisation coefficients.
* `RelativeModular.IsSurgeryValue.IsFormalValue θ A d Λ κ c x`: `x` is the value of `F'` on a
  graph some of whose ribbons are coloured by formal linear combinations of objects.
* `RelativeModular.IsSurgeryValue.normalization Δ₊ Δ₋ B`: the factor `Δ₊^p Δ₋^s`.
* `RelativeModular.IsSurgeryValue θ 𝒞 X σ A t S Δ₊ Δ₋ T ω x`: `x` is a value of `N(M, T, ω)`.
-/

universe u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RelativeModular

open AlgebraicTopology Metric

variable {k : Type*} [Field k] {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] [Linear k C] {G : Type*} [AddCommGroup G]
  {Z : Type*} [AddCommGroup Z]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The modified dimension `d(V) = t_V(id_V)` of an object `V` of the class `A`, for a family
`t` of linear forms on the endomorphism algebras of the objects of `A` (in use: a modified trace
on an ideal); it is `0` on the objects outside `A`. -/
def modifiedDim (A : ObjectProperty C)
    (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (V : C) : k :=
  haveI := Classical.propDecidable (A V)
  if h : A V then t ⟨V, h⟩ (𝟙 V) else 0

/-- The formal sum `∑_{V ∈ s} d(V) V` of the objects of the finite set `s`, each with the
coefficient `d(V)`: for the modified dimension `d` and the representatives `s` of the simple
objects of a degree `g`, it is the Kirby colour `Ω_g`. -/
def kirbyColour (d : C → k) (s : Finset C) : C →₀ k :=
  ∑ V ∈ s, Finsupp.single V (d V)

/-- The `k`-linear ribbon category `C`, with twist `θ`, is *modular relative to* the grading by
the abelian group `G` through the classes `𝒞 g` of objects of degree `g`, the set `X` of
singular degrees and the objects `σ z` indexed by the abelian group `Z`, the periodicity group,
*with* the modified trace `t` on the ideal `A`, of modified dimension `d(V) = t_V(id_V)`, and
the representatives `S g`, in the sense of Costantino, Geer and Patureau-Mirand:

* `𝒞` is a grading, `X` is symmetric and small, and the unit object is simple;
* the objects `σ z` have degree `0` and trivial twist, `σ 0` is the unit object and
  `σ z ⊗ σ z'` is `σ (z + z')`, up to isomorphism, and `V ⊗ σ z` is not isomorphic to `V` for
  `V` simple and `z ≠ 0`;
* the double braiding of `σ z` with an object of degree `g` is the scalar `ψ (g, z)` of a
  pairing `ψ : G × Z → kˣ`, multiplicative in each argument;
* `θ` is a ribbon structure, `A` is an ideal and `t` is a modified trace on it;
* some degree outside `X` has a simple object, so that the conditions below are not empty; by the
  last of them every degree outside `X` then has one;
* for `g ∉ X` every object of degree `g` is a direct sum of finitely many simple objects of
  degree `g`, non-isomorphic simple objects of degree `g` have no non-zero morphisms between
  them, and the simple objects of degree `g` lie in `A`;
* for `g ∉ X` the finite set `S g` consists of simple objects of degree `g`, and every simple
  object of degree `g` is isomorphic to `U ⊗ σ z` for exactly one `U` of `S g` and some `z`;
* for some `ζ ≠ 0` and all `g, h ∉ X` and `U, V` in `S g`: `d(U) ≠ 0`, and the circle coloured
  by the Kirby colour `Ω_h = ∑_{W ∈ S h} d(W) W` around a strand coloured `U` and a strand
  coloured by the dual of `V` is `0` for `U ≠ V` and `ζ / d(U)` times evaluation followed by
  coevaluation for `U = V`.

The trace, its ideal and the representatives are arguments, since the invariant `N` rests on
them. -/
def IsRelativeModular [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (𝒞 : G → ObjectProperty C) (X : Set G) (σ : Z → C) (A : ObjectProperty C)
    (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (S : G → Finset C) : Prop :=
  IsGrading 𝒞 ∧ IsSmallSymmetric X ∧ ModifiedTrace.IsSimple k (𝟙_ C) ∧
    (∀ z : Z, 𝒞 0 (σ z)) ∧ Nonempty (σ 0 ≅ 𝟙_ C) ∧
    (∀ z z' : Z, Nonempty (σ z ⊗ σ z' ≅ σ (z + z'))) ∧
    (∀ z : Z, θ.hom.app (σ z) = 𝟙 (σ z)) ∧
    (∀ z : Z, z ≠ 0 → ∀ V : C, ModifiedTrace.IsSimple k V → IsEmpty (V ⊗ σ z ≅ V)) ∧
    (∃ ψ : G → Z → kˣ,
      (∀ g h z, ψ (g + h) z = ψ g z * ψ h z) ∧ (∀ g z z', ψ g (z + z') = ψ g z * ψ g z') ∧
        ∀ (g : G) (V : C), 𝒞 g V → ∀ z : Z,
          (β_ V (σ z)).hom ≫ (β_ (σ z) V).hom = (ψ g z : k) • 𝟙 (V ⊗ σ z)) ∧
    TensorCat.IsRibbon θ ∧ ModifiedTrace.IsRightTrace θ A t ∧
    ((∃ g : G, g ∉ X ∧ ∃ V : C, 𝒞 g V ∧ ModifiedTrace.IsSimple k V) ∧ ∀ g : G, g ∉ X →
      (∀ V : C, 𝒞 g V → ∃ (n : ℕ) (W : Fin n → C) (b : Limits.Bicone W),
        b.pt = V ∧ Nonempty b.IsBilimit ∧ ∀ i, 𝒞 g (W i) ∧ ModifiedTrace.IsSimple k (W i)) ∧
        (∀ V W : C, 𝒞 g V → 𝒞 g W → ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k W →
          IsEmpty (V ≅ W) → ∀ f : V ⟶ W, f = 0) ∧
        ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → A V) ∧
    (∀ g : G, g ∉ X →
      (∀ U ∈ S g, 𝒞 g U ∧ ModifiedTrace.IsSimple k U) ∧
        ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V →
          ∃! U, U ∈ S g ∧ ∃ z : Z, Nonempty (V ≅ U ⊗ σ z)) ∧
    ∃ ζ : k, ζ ≠ 0 ∧ ∀ g h : G, g ∉ X → h ∉ X → ∀ U ∈ S g,
      modifiedDim A t U ≠ 0 ∧
        ∑ W ∈ S h, modifiedDim A t W • encircle θ W (U ⊗ Uᘁ) =
          (ζ / modifiedDim A t U) • (ModifiedTrace.twistedEvaluation θ U ≫ η_ U Uᘁ) ∧
        ∀ V ∈ S g, U ≠ V → ∑ W ∈ S h, modifiedDim A t W • encircle θ W (U ⊗ Vᘁ) = 0

/-- The scalars `Δ₊` and `Δ₋` are the stabilisation coefficients of the category with twist
`θ`, classes `𝒞 g` of objects of degree `g`, singular degrees `X`, dimensions `d` and
representatives `S g`: for every degree `g` outside `X` and every object `V` of degree `g`,

* a circle with framing `+1` and linking number `-1` with a strand coloured `V`, coloured by the
  Kirby colour `Ω_g = ∑_{U ∈ S g} d(U) U`, acts on the strand as `Δ₊ θ_V⁻¹`: the sum over `U` of
  `d(U)` times the right partial trace over `U` of the two inverse braidings of `V` and `U`
  followed by the twist of `U` is `Δ₊ θ_V⁻¹`;
* a circle with framing `-1` and linking number `+1` with the strand, coloured by `Ω_g`, acts
  on the strand as `Δ₋ θ_V`: the sum over `U` of `d(U)` times the right partial trace over `U`
  of the two braidings of `V` and `U` followed by the inverse of the twist of `U` is `Δ₋ θ_V`.

So the same circles around a strand that carries the twist `θ_V`, respectively `θ_V⁻¹`, act as
`Δ₊`, respectively `Δ₋`, and these scalars depend neither on `g` nor on `V`. -/
def IsSurgeryValue.IsStabilisation (θ : 𝟭 C ≅ 𝟭 C) (𝒞 : G → ObjectProperty C) (X : Set G)
    (d : C → k) (S : G → Finset C) (Δp Δm : k) : Prop :=
  ∀ g, g ∉ X → ∀ V, 𝒞 g V →
    (∑ U ∈ S g, d U • ModifiedTrace.rightPartialTrace θ U
      ((β_ U V).inv ≫ (β_ V U).inv ≫ V ◁ θ.hom.app U)) = Δp • θ.inv.app V ∧
    (∑ U ∈ S g, d U • ModifiedTrace.rightPartialTrace θ U
      ((β_ V U).hom ≫ (β_ U V).hom ≫ V ◁ θ.inv.app U)) = Δm • θ.hom.app V

/-- The scalar `x` is the value of the renormalised invariant `F'` on the closed ribbon graph
`Λ` of the cube when its ribbons `κ i` are coloured by the formal linear combinations `c i` of
objects: `x = ∑_V (∏_i c_i(V_i)) F'(Λ_V)`, the sum over the families `V` of objects `V i` in the
support of `c i`, where `Λ_V` is `Λ` with the ribbon `κ i` recoloured by `V i`.

The value `F'(Λ_V)` is computed on an expression in elementary graphs that presents `Λ_V` up to
isotopy (`RibbonGraphB.Diagram.IsDeformableTo`), by cutting it on an edge coloured by a simple object `P` of `A`: this leaves a graph
`T_P` with one incoming and one outgoing end, which the Reshetikhin–Turaev functor sends to
`⟨T_P⟩ id_P`, and `F'(Λ_V) = d(P) ⟨T_P⟩`. -/
def IsSurgeryValue.IsFormalValue (θ : 𝟭 C ≅ 𝟭 C) (A : ObjectProperty C) (d : C → k) {n : ℕ}
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → C →₀ k) (x : k) : Prop :=
  ∃ v : (Fin n → C) → k,
    (∀ V ∈ Fintype.piFinset fun i => (c i).support,
      ∃ (Λ' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
          RibbonGraphB.Boundary.empty)
        (F : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (P : C),
        Λ.IsRecolouring κ V Λ' ∧
          (∃ D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
              RibbonGraphB.Boundary.empty, D.figure = F.figure ∧ D.IsDeformableTo Λ') ∧
          A P ∧ ModifiedTrace.IsSimple k P ∧
          RibbonDiagramB.IsRenormalizedValueAt θ P (d P) F (v V)) ∧
      x = ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) * v V

/-- The normalisation factor `Δ₊^p Δ₋^s` of a framed link with the linking matrix `B`, where
`(p, s)` is the signature of `B`: the numbers of its positive and of its negative eigenvalues,
counted with multiplicity. -/
def IsSurgeryValue.normalization (Δp Δm : k) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) : k :=
  Δp ^ (B.map (Int.cast : ℤ → ℝ)).posInertia * Δm ^ (B.map (Int.cast : ℤ → ℝ)).negInertia

/-- The scalar `x` is a value of the invariant `N(M, T, ω)` of Costantino, Geer and
Patureau-Mirand, for a ribbon graph `T` in the oriented 3-manifold `M`, coloured by objects of
the `k`-linear ribbon category `C` with twist `θ`, and a class `ω` of `H¹(M ∖ T; G)`:

* `C` is modular relative to `𝒞`, `X` and `σ`, with the modified trace `t` on the ideal `A`,
  of modified dimension `d`, and the representatives `S g` (`IsRelativeModular`);
* `Δ₊`, `Δ₋` are the stabilisation coefficients (`IsSurgeryValue.IsStabilisation`), not zero;
* the colour of every edge of `T` has the degree that `ω` gives to a meridian of the edge;
* a framed link `L` of the 3-sphere, with the tube `Tb`, presents the triple: surgery on `L`
  gives `M` through `φ`; `Λ` is `L ∪ T` read in `ℝ³`, with the annuli `κ i` over the
  components of `L`; `g` is the colouring of its ribbons induced by `ω`, and `g (κ i) ∉ X`;
  `L` is not empty or an edge of `T` is coloured by a simple object of `A`;
* `x = F'(L ∪ T) / (Δ₊^p Δ₋^s)`, with `L_i` coloured by the Kirby colour `Ω_{g (κ i)}`, `F'`
  as in `IsSurgeryValue.IsFormalValue`, `(p, s)` the signature of the linking matrix of `L`.

See more: standard textbooks
Convention: a relation: the value rests on a choice of presentation, harmless by the source's theorem; `k`-linear: `End(𝟙) = k`; `σ 0 ≅ 𝟙`; right duals, additive `G`; no value unless the category is relative modular, `Δ₊`, `Δ₋` are non-zero stabilisation coefficients, the triple compatible; `d = 0` off `A`. -/
def IsSurgeryValue [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
    (𝒞 : G → ObjectProperty C) (X : Set G) (σ : Z → C) (A : ObjectProperty C)
    (t : ∀ P : A.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (S : G → Finset C) (Δp Δm : k)
    (T : RibbonGraphB.InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1) (x : k) :
    Prop :=
  IsRelativeModular θ 𝒞 X σ A t S ∧ Δp ≠ 0 ∧ Δm ≠ 0 ∧
    IsSurgeryValue.IsStabilisation θ 𝒞 X (modifiedDim A t) S Δp Δm ∧
    (∀ (e : Set M) (V : C) (μ : C(Circle, ↥(T.support)ᶜ)), T.IsEdge e V → T.IsMeridian e μ →
      𝒞 (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w) V) ∧
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
        RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons) (g : Fin Λ.graph.ribbons → G) (v : k),
      CGP.IsPresentationColouring Tb φ Λ κ T w g ∧ (∀ i, g (κ i) ∉ X) ∧
        (n ≠ 0 ∨ ∃ ρ, A (Λ.colouring.ribbon ρ) ∧
          ModifiedTrace.IsSimple k (Λ.colouring.ribbon ρ)) ∧
        IsSurgeryValue.IsFormalValue θ A (modifiedDim A t) Λ κ
          (fun i => kirbyColour (modifiedDim A t) (S (g (κ i)))) v ∧
        x = v / IsSurgeryValue.normalization Δp Δm
          (L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1)

end RelativeModular
