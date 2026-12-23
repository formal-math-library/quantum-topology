import Canon.AlgebraicGeometry.FlagVariety.Springer
import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.RepresentationTheory.Hecke.KazhdanLusztig
import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.Topology.Algebra.Group.Quotient

universe u v

noncomputable section

open LaurentPolynomial

/-- The passage from the classical normalisation of Kazhdan–Lusztig to Soergel's:
`P ↦ v^d P(v⁻²)` from `ℤ[q]` to `ℤ[v, v⁻¹]` (`v = T 1`), applied with `d = ℓ(w) − ℓ(x)`.
See more: Elias–Williamson, *Soergel calculus*, Remark 2.4.
Catalogue: rt-not-relation-between-paper-s-original-kazhdan-lusztig-polynomial. -/
def Polynomial.toSoergelNormalization (d : ℕ) (P : Polynomial ℤ) : ℤ[T;T⁻¹] :=
  T d * Polynomial.aeval (T (-2) : ℤ[T;T⁻¹]) P

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The Kazhdan–Lusztig polynomial `h_{x,w} ∈ ℤ[v]` in Soergel's normalisation
(`H̲_w = H_w + Σ_{x<w} h_{x,w} H_x`, `h_{x,w} ∈ vℤ[v]`): `h_{x,w} = v^{ℓ(w)−ℓ(x)} P_{x,w}(v⁻²)`,
with `P_{x,w}` the polynomial of Kazhdan–Lusztig [KL79].
See more: Elias–Williamson, *Soergel calculus*, Remark 2.4.
Catalogue: rt-not-relation-between-paper-s-original-kazhdan-lusztig-polynomial. -/
def klPolynomialSoergel (x w : W) : ℤ[T;T⁻¹] :=
  (cs.klPolynomialClassical x w).toSoergelNormalization (cs.length w - cs.length x)

end CoxeterSystem

namespace CoxeterMatrix.Realization

open Module TensorProduct

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- The box labelled by a homogeneous `f ∈ (𝔥^*)ⁿ ⊆ R`: the generating morphism `R → R` of
degree `deg f = 2n`, `1 ↦ f`, i.e. multiplication by `f` on the `R`-bimodule `R = R_1`.
See more: Elias–Williamson, *Soergel calculus*, §1.4, unnumbered.
Catalogue: rt-not-polynomial-endomorphism-r. -/
def polynomialBox (n : ℕ) (f : ↥(LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n)) :
    P.StandardBimodule cs 1 →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs 1 where
  toFun m := (f : 𝓡) * (show 𝓡 from m)
  map_add' a b := mul_add (f : 𝓡) (show 𝓡 from a) (show 𝓡 from b)
  map_smul' _ m := mul_left_comm (f : 𝓡) _ (show 𝓡 from m)

end CoxeterMatrix.Realization

open CategoryTheory AlgebraicTopology Topology FlagVariety in
/-- The Springer representation: the Weyl group `W = N_G(T)/T` acting on the homology
`H_i(Bₓ; R)` of every fibre `Bₓ = p⁻¹(x) ⊆ G/B` of the Springer resolution `p : Ñ → 𝒩`
(`FlagVariety.springerResolution`), by the restriction to `𝒩` of the action on
`p_*ℚ_𝔤̃[dim 𝔤] = IC_𝔤(L)`, `L` the local system of the `W`-covering `𝔤̃^rs → 𝔤^rs` of the regular
semisimple elements.

This action is the one that continues the deck transformations (`rep_deck`). Here `𝔱` is the set of
the regular elements of the Lie algebra of `T`, a point of `𝔤̃^rs` is a pair `(gT, y)` with
`y ∈ Ad(g)𝔱`, lying over `(gB, y)`, and `n ∈ N_G(T)` moves it to `(gn⁻¹T, y)`. A cycle `z` in
`𝔤̃^rs` over a small neighbourhood of `x` which is homologous in `𝔤̃` to a cycle `c` of `Bₓ` is
moved by `n` to a cycle homologous to `n • c`. For a complex reductive group `G` every class of
`H_i(Bₓ)` comes in this way from a cycle `z`, so this determines the action.

The sheaf `IC_𝔤(L)` itself is not used, and `G`, `B`, `T`, `𝔟`, `𝔱`, `𝒩` are arbitrary: that `G` is a
semisimple complex group, `𝔟` the Lie algebra of `B` and `𝒩` the nilpotent cone is not asked. Two
consequences in that case are laws here: `W` acts trivially on `H_0(Bₓ)`, and left translation
`Bₓ → B_{g•x}` respects the actions.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
  algebraic maps*, §4.2.2, unnumbered (p. 61-62, prose).
Catalogue: rt-con-springer-representation. -/
structure SpringerRepresentation (R : Type u) [CommRing R] {G 𝔤 : Type u} [Group G]
    [TopologicalSpace G] [TopologicalSpace 𝔤] [MulAction G 𝔤] (B T : Subgroup G)
    (𝔟 𝔱 𝒩 : Set 𝔤) where
  /-- The action of `W = N_G(T)/T` on `H_i(Bₓ; R)`, `Bₓ = {gB | (gB, x) ∈ Ñ}`. -/
  rep (x : 𝔤) (i : ℕ) :
    Representation R (Subgroup.normalizer (T : Set G) ⧸
        T.subgroupOf (Subgroup.normalizer (T : Set G)))
      ((TopCat.singularHomology R i).obj
        (TopCat.of ↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩}))
  /-- `W` acts trivially on `H_0(Bₓ; R)`. -/
  rep_zero (x : 𝔤) (w : Subgroup.normalizer (T : Set G) ⧸
    T.subgroupOf (Subgroup.normalizer (T : Set G))) : rep x 0 w = 1
  /-- `G`-equivariance: for every continuous `φ : Bₓ → B_{g•x}` that is left translation by `g`
  on points, the map induced on `H_i` intertwines `rep x i` and `rep (g • x) i`. -/
  rep_equivariant (g : G) (x : 𝔤) (i : ℕ)
    (φ : C(↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩},
      ↥{y : FlagVariety B | (y, g • x) ∈ springerResolution B 𝔟 𝒩}))
    (hφ : ∀ y, (φ y : FlagVariety B) = g • (y : FlagVariety B))
    (w : Subgroup.normalizer (T : Set G) ⧸ T.subgroupOf (Subgroup.normalizer (T : Set G))) (c) :
    (TopCat.singularHomology R i).map (TopCat.ofHom φ) (rep x i w c) =
      rep (g • x) i w ((TopCat.singularHomology R i).map (TopCat.ofHom φ) c)
  /-- The action continues the deck transformations: every open `V ∋ x` contains an open `U ∋ x`
  as follows. Let `k : Bₓ → 𝔤̃_V`, `k (gB) = (gB, x)`, and `p q : 𝔤̃^rs_U → 𝔤̃_V`,
  `p (gT, y) = (gB, y)`, `q (gT, y) = (gn⁻¹B, y)`, for `n ∈ N_G(T)`. If `p_* z = k_* c`, then
  `q_* z = k_* (n • c)`. Here `𝔤̃_V` is `springerResolution B 𝔟 V`, the part over `V` of the
  Grothendieck–Springer resolution, and `𝔤̃^rs_U` is `springerResolution T 𝔱 U`. -/
  rep_deck (x : 𝔤) (hx : x ∈ 𝒩) (V : Set 𝔤) (hV : IsOpen V) (hxV : x ∈ V) :
    ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ ∀ (n : Subgroup.normalizer (T : Set G)) (i : ℕ)
      (k : C(↥{y : FlagVariety B | (y, x) ∈ springerResolution B 𝔟 𝒩},
        ↥(springerResolution B 𝔟 V)))
      (p q : C(↥(springerResolution T 𝔱 U), ↥(springerResolution B 𝔟 V))),
      (∀ y, (k y : FlagVariety B × 𝔤) = ((y : FlagVariety B), x)) →
      (∀ (g : G) (y : 𝔤) (h : ((g : FlagVariety T), y) ∈ springerResolution T 𝔱 U),
        (p ⟨_, h⟩ : FlagVariety B × 𝔤) = ((g : FlagVariety B), y)) →
      (∀ (g : G) (y : 𝔤) (h : ((g : FlagVariety T), y) ∈ springerResolution T 𝔱 U),
        (q ⟨_, h⟩ : FlagVariety B × 𝔤) = (((g * (n : G)⁻¹ : G) : FlagVariety B), y)) →
      ∀ z c, (TopCat.singularHomology R i).map (TopCat.ofHom p) z =
          (TopCat.singularHomology R i).map (TopCat.ofHom k) c →
        (TopCat.singularHomology R i).map (TopCat.ofHom q) z =
          (TopCat.singularHomology R i).map (TopCat.ofHom k) (rep x i n c)
