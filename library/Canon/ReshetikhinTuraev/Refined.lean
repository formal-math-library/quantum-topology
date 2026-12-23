/-
Refinements of the Reshetikhin–Turaev invariant by degrees of colours.
-/
import Canon.Kirby.SurgeryMeridian
import Canon.Knot.LinkingNumber
import Canon.ReshetikhinTuraev.Invariant
import Canon.TensorCat.GaussSum
import Canon.TensorCat.FusionGrading

/-!
# Refined surgery values

If the simple objects of a modular category have degrees in a group, the Kirby colour is the sum
of its parts of the various degrees.  Colouring each component of a surgery link by the part of a
prescribed degree gives the refined value of the presentation.  The degrees come from a class of
the surgered manifold: its values on the meridians.

## Main definitions

* `ReshetikhinTuraev.IsGradedEvaluation`: the evaluation of a framed link coloured by the parts
  of the Kirby colour of prescribed degrees.
* `ReshetikhinTuraev.IsSpinRefinedValue`: the values of a manifold with a generalised spin
  structure.
* `ReshetikhinTuraev.IsCohomologyRefinedValue`: the values of a manifold with a class in
  `H¹(M; G)`.
* `ReshetikhinTuraev.IsStabilisedValue`: the invariant normalised by the two unknots.
* `ReshetikhinTuraev.IsStabilisedSpinValue`: the values of a manifold with a generalised spin
  structure, normalised by the two unknots.
-/

universe w v u

namespace ReshetikhinTuraev

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

open Classical in
/-- The invariant `F(L; ω_(d 1), …, ω_(d m))` of the closure `L` of the braid word `w` with its
blackboard framing, the component `c` coloured by the part `∑_{deg i = d c} (dim V_i) V_i` of
degree `d c` of the Kirby colour of the family `V`: the sum over the colourings `λ` with
`deg (λ c) = d c` for every component of `(∏_c dim V_(λ c)) * F(L, λ)`. -/
noncomputable def braidClosureValue.gradedKirbySum {J : Type*} [Fintype J] {G : Type*}
    (θ : 𝟭 C ≅ 𝟭 C) (V : J → C) [HasBiproduct V] (deg : J → G) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (d : Component w → G) : k :=
  ∑ col : Component w → J, if ∀ c, deg (col c) = d c then
    (∏ c, TensorCat.ribbonScalarDim k θ (V (col c))) *
      TensorCat.endScalar k (colouredTrace θ V w col) else 0

/-- The scalar `F` is a value of the Reshetikhin–Turaev evaluation `F(L; ω_(d 1), …, ω_(d m))` of
the framed link `L` in the 3-sphere, extended multilinearly in the colours, with the `i`-th
component coloured by the part `ω_(d i) = ∑_{deg a = d i} (dim X_a) X_a` of degree `d i` of the
Kirby colour.

This means: `L` is, up to isotopy with labels and orientations kept, the framed closure of a braid
word `w`, the components named by `e`; `d'` gives to the component `e i` the degree `d i`; the
classes of simple objects are finitely many, their representatives have a direct sum, and `F` is
the sum over the colourings `λ` of the closure with `deg (λ c) = d' c` of
`(∏_c dim X_(λ c)) * F(L, λ)`.

See more: bbc-spin-modular-categories p.19
Convention: a relation, as independence of the braid is a theorem; coloured links are evaluated on closed braids, as in `ReshetikhinTuraev.IsInvariant`, every framed link being isotopic to one; the degree is any function on the classes of simple objects, and an empty sum is `0`. -/
def IsGradedEvaluation {G : Type*} (θ : 𝟭 C ≅ 𝟭 C) (deg : TensorCat.SimpleClass C → G) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → G) (F : k) : Prop :=
  ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m → Component w) (d' : Component w → G),
    Braid.IsFramedClosure w L e ∧ (∀ i, d' (e i) = d i) ∧
      ∃ (_ : Fintype (TensorCat.SimpleClass C))
        (_ : HasBiproduct fun a : TensorCat.SimpleClass C => a.out),
        F = braidClosureValue.gradedKirbySum k θ (fun a : TensorCat.SimpleClass C => a.out)
          deg w d'

/-- The normalisation `Δ₊ ^ (-b₊) * Δ₋ ^ (-b₋) * F` of an evaluation `F` of the framed link `L`,
where `b₊` and `b₋` count the positive and the negative eigenvalues of its linking matrix and
`Δ± = ∑_a θ_a ^ (±1) (dim X_a)²` is the invariant of the unknot with framing `±1` coloured by the
Kirby colour. -/
noncomputable def stabilisedEvaluation (θ : 𝟭 C ≅ 𝟭 C) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (F : k) :
    k :=
  F / (TensorCat.gaussSum k θ 1 ^
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
    TensorCat.gaussSum k θ (-1) ^
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)

/-- The normalisation `F / (Δ₊ ^ b₊ * Δ₋ ^ b₋) * D ^ (b₊ + b₋ - m - 1)` of an evaluation `F` of
the framed link `L` with `m` components, by the unknots with framings `±1` and the scalar `D`.  At
`D = 1` it is `ReshetikhinTuraev.stabilisedEvaluation`; for `Δ₊ Δ₋ = D²` and `D ≠ 0` it is Turaev's
`Δ₋ ^ σ * D ^ (-σ - m - 1) * F`, `σ` the signature of the linking matrix. -/
noncomputable def normalisedEvaluation (θ : 𝟭 C ≅ 𝟭 C) (D : k) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (F : k) :
    k :=
  stabilisedEvaluation k θ L F *
    D ^ ((((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia : ℤ) +
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia - (m : ℤ) - 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The scalar `z` is a value of the refined invariant `τ(M, σ)` of the connected oriented
3-manifold `(M, o)` with the `(G, c)`-spin structure `σ`, for the category with twist `θ` whose
classes of simple objects have the degrees `deg`, and the scalar `D`.

This means: a map `g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the
3-sphere along a tube `T`; `d i` is the value `g_i(σ)` of `σ` on the meridian of the `i`-th of the
`m` components; `F` is a value of `F(L; ω_(g_1), …, ω_(g_m))`; and
`z = F / (Δ₊ ^ b₊ * Δ₋ ^ b₋) * D ^ (b₊ + b₋ - m - 1)`, with `b₊`, `b₋` the numbers of positive
and negative eigenvalues of the linking matrix and `Δ± = ∑_a θ_a ^ (±1) (dim X_a)²` the invariant
of the unknot with framing `±1` coloured by the Kirby colour.

See more: bbc-spin-modular-categories p.21
See more: bbc-spin-modular-categories p.4
See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: `D = 1` is bbc's quotient by the unknots; the scalar `D` generalises it, and with `D² = Δ₊ Δ₋`, `D ≠ 0` it is the normalisation `δ^(-σ) D^(-m-1)`, `δ = D/Δ₋`, of Turaev. Meant for modular `C`, grading `deg`, spin character `c`, as in statements; else same formula; invariance: theorem. -/
def IsSpinRefinedValue [ConnectedSpace M] {G : Type*} [CommGroup G] (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G) (D : k) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} {c : G}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) (z : k) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (d : Fin m → G) (F : k),
    Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, σ.IsMeridianValue g T i (d i)) ∧
      IsGradedEvaluation k θ deg L d F ∧ z = normalisedEvaluation k θ D L F

/-- The scalar `z` is a value of the refined invariant `τ(M, h)` of the connected oriented
3-manifold `(M, o)` with the class `h ∈ H¹(M; G)`, a homomorphism from the fundamental group of
`M` to the abelian group `G`, for the category with twist `θ` whose classes of simple objects
have the degrees `deg`, and the scalar `D`.

This means: a map `g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the
3-sphere along a tube `T`; `d i` is the value `h(μ_i)` of `h` on the meridian of the `i`-th of the
`m` components; `F` is a value of `F(L; ω_(h μ_1), …, ω_(h μ_m))`; and
`z = F / (Δ₊ ^ b₊ * Δ₋ ^ b₋) * D ^ (b₊ + b₋ - m - 1)`, with `b₊`, `b₋` the numbers of positive
and negative eigenvalues of the linking matrix and `Δ± = ∑_a θ_a ^ (±1) (dim X_a)²` the invariant
of the unknot with framing `±1` coloured by the Kirby colour.

See more: bbc-spin-modular-categories p.20
See more: cmrss-reshetikhin-turaev-tqfts p.13
Convention: `D = 1` is bbc's quotient by the unknots; the scalar `D` generalises it, and with `D² = Δ₊ Δ₋`, `D ≠ 0` it is the normalisation `δ^(-σ) D^(-m-1)`, `δ = D/Δ₋`, of Turaev. Meant for modular `C`, bosonic grading `deg`, as statements impose; else same formula; invariance: theorem. -/
def IsCohomologyRefinedValue {G : Type*} [CommGroup G] (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G) (D : k) (o : Manifold.Orientation (𝓡 3) M) {x₀ : M}
    (h : FundamentalGroup M x₀ →* G) (z : k) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (d : Fin m → G) (F : k),
    Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧
      IsGradedEvaluation k θ deg L d F ∧ z = normalisedEvaluation k θ D L F

/-- The scalar `z` is a value of the Reshetikhin–Turaev invariant `τ(M)` of the connected oriented
3-manifold `(M, o)` in the normalisation by the unknots with framings `±1`: for a framed link `L`
along which surgery on the 3-sphere gives `(M, o)`,
`z = F(L; ω, …, ω) / (Δ₊ ^ b₊ * Δ₋ ^ b₋)`, with the Kirby colour `ω = ∑_a (dim X_a) X_a`, the
numbers `b₊`, `b₋` of positive and negative eigenvalues of the linking matrix and
`Δ± = ∑_a θ_a ^ (±1) (dim X_a)²`.

See more: bbc-spin-modular-categories p.19
Convention: a relation, as independence of the presentation is a theorem; the 3-sphere has the value `1`, unlike in `ReshetikhinTuraev.IsInvariant`. -/
def IsStabilisedValue (θ : 𝟭 C ≅ 𝟭 C) (o : Manifold.Orientation (𝓡 3) M) (z : k) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (F : k),
    Kirby.IsSurgery L M o ∧ IsGradedEvaluation k θ (fun _ => ()) L (fun _ => ()) F ∧
      z = stabilisedEvaluation k θ L F

/-- The scalar `z` is a value of the spin invariant `τ(M, σ)` of the connected oriented 3-manifold
`(M, o)` with the `(G, c)`-spin structure `σ`, for the category with twist `θ` whose classes of
simple objects have the degrees `deg`, normalised by the unknots with framings `±1`.  For
`G = ℤ/d`, `d` even, and `c = d/2` these are the `Spin_d` structures; for `G = {1, -1}` and
`c = -1` they are the spin structures.

This means: a map `g` exhibits `(M, o)` as the result of surgery on a framed link `L` in the
3-sphere along a tube `T`; `d i` is the value of `σ` on the meridian of the `i`-th component, so
for spin structures `-1` on the components of the characteristic sublink and `1` on the others;
`F` is a value of `F(L; ω_(d 1), …, ω_(d m))`; and `z = F / (Δ₊ ^ b₊ * Δ₋ ^ b₋)`.

See more: bbc-spin-modular-categories p.19
See more: bbc-spin-modular-categories p.21
Convention: a relation, as independence of the presentation is the theorem; degrees are written multiplicatively; stated for every `(G, c)` as on p.21, so for every even `d`; the 3-sphere has the value `1`. -/
def IsStabilisedSpinValue [ConnectedSpace M] {G : Type*} [CommGroup G] (θ : 𝟭 C ≅ 𝟭 C)
    (deg : TensorCat.SimpleClass C → G) {o : Manifold.Orientation (𝓡 3) M}
    {p₀ : Manifold.OrientedFrameBundle o} {c : G}
    (σ : Manifold.GeneralisedSpinStructure o p₀ c) (z : k) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (T : Knot.Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (d : Fin m → G) (F : k),
    Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, σ.IsMeridianValue g T i (d i)) ∧
      IsGradedEvaluation k θ deg L d F ∧ z = stabilisedEvaluation k θ L F

end ReshetikhinTuraev
