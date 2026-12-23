import Canon.Kirby.Surgery.Sanity
import Canon.Lemmas.Braid.ClosureStaircase
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Braid.ClosureSurgeryMirror
import Canon.Lemmas.Braid.ClosureSurgeryOriented
import Canon.Lemmas.BraidRep.Scalar
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.ReshetikhinTuraev.Examples
import Canon.Lemmas.ReshetikhinTuraev.KnotSurgeryValue
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.SimpleClassSum
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold.OrientedDiffeomorphic.Sanity
import Canon.ReshetikhinTuraev.Invariant

/-!
# Tests for the Reshetikhin–Turaev invariant of a closed oriented 3-manifold

The value of a surgery presentation, `ReshetikhinTuraev.braidClosureValue`, and the relation
`ReshetikhinTuraev.IsInvariant` between an oriented manifold and a scalar are tested as follows.

* The parts of the value.  The signature of the linking matrix is `0` on the empty link, on
  the unknot with framing `0` and on the Hopf link with framings `0`, and `1` and `-1` on the
  unknots with framings `1` and `-1`.  The tensor product of a family of morphisms is the
  tensor power `BraidRep.tensorPowMap` on a constant family.  The invariant of a coloured
  closed braid, `ReshetikhinTuraev.braidClosureValue.colouredTrace`, is the identity on the
  empty link, the dimension of the colour on the unknot with framing `0`, the trace of the
  twist of the colour and of its inverse on the unknots with framings `1` and `-1`, and the
  trace of the double braiding of the two colours on the Hopf link.  The sum over the
  colourings, `ReshetikhinTuraev.braidClosureValue.kirbySum`, has the corresponding values.
  Both do not change when the family is reindexed along a bijection and its members are
  replaced by isomorphic objects.  When all components have one colour, the invariant is the
  trace of the braid acting on the tensor power of the colour; if the colour braids with itself
  by a scalar `c`, it is the dimension of the tensor power times `c` for every generator in the
  word and `c⁻¹` for every inverse of a generator.
* The normalised sum `ReshetikhinTuraev.braidClosureValue.ofFamily` of a braid word, for any
  family of objects in a category with a twist: the empty link (the 3-sphere) gives `D⁻¹`; the
  unknot with framing `0` (the product of the 2-sphere and the circle), the unknots with
  framings `1` and `-1` and the Hopf link with framings `0` give explicit scalars in terms of
  the dimensions, the twists and the traces of the double braidings; the unknot with framing
  `-1` gives the scalar `D⁻¹` of the empty link as soon as `Δ` is not zero; for the central
  charge `1` of the source the signature drops out.
* The value of a braid word does not depend on the representatives of the simple objects: it
  is the normalised sum of every finite family of pairwise non-isomorphic simple objects that
  contains a copy of each simple object.
* In every modular category over an algebraically closed field, with `D` a square root of the
  dimension: the product of the 2-sphere and the circle has the value `1`, and the
  presentations of the 3-sphere by the empty link, by the unknot with framing `1` and by the
  Hopf link with framings `0` all have the value `D⁻¹`.
* The relation on a connected manifold gives the surgery invariant of the sources back: the
  scalar is the value of a braid word whose closure presents the manifold.  So the value of
  every surgery presentation of a manifold is an invariant of it; the 3-sphere has the invariant
  `D⁻¹`, and `-D⁻¹` for the other square root; the product of the circle and the 2-sphere,
  presented by the unknot with framing `0`, has the invariant `1`; a manifold presented by the
  unknot with framing `1` or by the Hopf link with framings `0` has the invariant `D⁻¹`; and the
  invariant can be computed with any complete family of pairwise non-isomorphic simple objects.
* Invariance: the invariant passes to 3-manifolds, connected or not, related by an
  orientation-preserving diffeomorphism.
* Reversing the orientation: if a braid word presents `(M, o)`, the value of the mirror word, in
  which every letter is replaced by its inverse, is an invariant of `M` with the opposite
  orientation, and on a connected manifold the invariants of `(M, -o)` are exactly the values of
  the mirror words of the words that present `(M, o)`.  A word that presents `(M, o)` presents
  `(M, -o)` only if `M` has a homeomorphism onto itself that reverses the orientation on an
  open set where it is smooth.  The lens space `L(4, 1)` has none: its invariants, with the
  orientation that comes from the 3-sphere, are the values of words that present it with this
  orientation and not with the opposite one, and conversely; the value of
  `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, whose closure is the unknot with framing `-4`, is an
  invariant of the lens space with the orientation that comes from the 3-sphere, and the value
  of the mirror word `σ₀ σ₁ σ₂ σ₃` is an invariant of the lens space with the opposite one.
  In the semion category over the field with `17` elements, with `D = 6`, these two values are
  `15` and `8`: there the two orientations of the lens space have different invariants.
* Manifolds that are not connected: the connected components of a disjoint union are those of
  the two summands, and the invariants of a disjoint union of two manifolds, connected or not,
  are the products of the invariants of the two, while no surgery on the 3-sphere presents a
  disjoint union of two non-empty manifolds; two disjoint 3-spheres have the invariant
  `D⁻¹ * D⁻¹`; the empty manifold has the invariant `1` and no other.
* The domain: a manifold that has an invariant is compact, of dimension 3, with finitely many
  connected components, all of them open and compact, so the product over the components is a
  finite product and Euclidean space has no invariant; charted over the half-space, it has
  empty boundary; the category is modular and `D ^ 2` is
  its dimension, so a category that is not modular gives none.
* The simple objects: in a category that gives an invariant every simple object has only the
  scalars as endomorphisms, so that its twist is a scalar times the identity, for one scalar
  only.  This holds in every fusion category over an algebraically closed field, where the
  relation is that of the sources, and over every field for vector spaces and for graded vector
  spaces.
* A numerical example that is not modular, the line of degree `1` in the pointed category of
  the bicharacter `(m, n) ↦ 2 ^ (m * n)` on `ℤ`, with twist `6`, dimension `3` and `D = 2`: the
  unknots with framings `1` and `-1` coloured by the line have the invariants `18` and `9 / 2`;
  the sum over the colourings is `1`, `9`, `54`, `27 / 2` and `324` on the five smallest
  links, `Δ = 3 / 2`, and the normalised sums are `1 / 2`, `9 / 4`, `81 / 8`, `9 / 2` and
  `81 / 2`; the normalised sums of the two presentations of the 3-sphere by the empty link and
  by the unknot with framing `1` differ.
* The smallest modular category, finite-dimensional vector spaces with the trivial twist: the
  value of every word is a power of `D`; with `D = 1` the invariant is `1` on every connected
  manifold presented by surgery, on two disjoint 3-spheres and on the empty manifold, and
  nothing else; with `D = -1` the 3-sphere has the invariant `-1` and two disjoint 3-spheres
  have the invariant `1`; with `D = 2`, which is no square root of the dimension, no manifold
  has an invariant.
* Graded vector spaces of a finite abelian group with an abelian 3-cocycle; for the semion
  category over the field with `17` elements, a modular category with two simple objects, and
  `D = 6`, the four presentations of the 3-sphere have the value `D⁻¹ = 3`, which is the
  invariant of the 3-sphere and of every manifold presented by the unknot with framing `1` or
  `-1` or by the Hopf link with framings `0`, and the product of the circle and the 2-sphere
  has the invariant `1`; two disjoint 3-spheres have the invariant `9`, the inverse of the
  dimension `2`, three have the invariant `10 = 3 * 3 * 3`, the disjoint union of a manifold
  presented by the unknot with framing `0` and a manifold presented by the Hopf link has the
  invariant `3`, and the empty manifold has exactly the invariant `1`; with the trivial
  braiding the category is not modular and gives no invariant.  For graded vector spaces a
  closed braid with one component has the sum, over the group, of the products of the scalars
  `c g g` and `(c g g)⁻¹` of its letters; in the semion category `Δ = 14`, and the unknots with
  framings `4` and `-4`, the closures of `σ₀ σ₁ σ₂ σ₃` and of its mirror word, with signatures
  `1` and `-1`, have the sum `2` and the values `14 * 6⁻³ * 2 = 8` and `14⁻¹ * 6⁻¹ * 2 = 15`.
* The semion category over the complex numbers with `D = √2`: the 3-sphere has the invariant
  `1 / √2`, and a lens space `L(p, 1)` has its normalised Gauss sum, which is `0` for `p = 2`.
-/

namespace ReshetikhinTuraev

universe w v u uM

open CategoryTheory MonoidalCategory Limits TensorCat groupCohomology braidClosureValue

section TensorPowMap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Comparison. The tensor product of a constant family of morphisms is the tensor power of the
morphism. -/
theorem tensorPowMap_const {X Y : C} (f : X ⟶ Y) :
    ∀ n : ℕ, tensorPowMap n (fun _ => f) = BraidRep.tensorPowMap f n
  | 0 => rfl
  | n + 1 => by
    change (f ⊗ₘ tensorPowMap n fun _ => f) = (f ⊗ₘ BraidRep.tensorPowMap f n)
    rw [tensorPowMap_const f n]

/-- Property. The tensor product of identities is the identity of the tensor power. -/
theorem tensorPowMap_id (X : C) (n : ℕ) :
    tensorPowMap n (fun _ => 𝟙 X) = 𝟙 (BraidRep.tensorPow X n) := by
  rw [tensorPowMap_const, BraidRep.tensorPowMap_id]

/-- Property. A family of morphisms that is carried by `g` to another family: their tensor
products are carried by the tensor power of `g`. -/
theorem tensorPowMap_comp_tensorPowMap {X Y : C} (g : X ⟶ Y) :
    ∀ (n : ℕ) (f : Fin n → (X ⟶ X)) (f' : Fin n → (Y ⟶ Y)), (∀ a, f a ≫ g = g ≫ f' a) →
      tensorPowMap n f ≫ BraidRep.tensorPowMap g n = BraidRep.tensorPowMap g n ≫ tensorPowMap n f'
  | 0, _, _, _ => rfl
  | n + 1, f, f', h => by
    change (f 0 ⊗ₘ tensorPowMap n fun j => f j.succ) ≫ (g ⊗ₘ BraidRep.tensorPowMap g n) =
      (g ⊗ₘ BraidRep.tensorPowMap g n) ≫ (f' 0 ⊗ₘ tensorPowMap n fun j => f' j.succ)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h 0,
      tensorPowMap_comp_tensorPowMap g n _ _ fun a => h a.succ]

end TensorPowMap

section Signature

/-- Value. The signature of the linking matrix of the closure of a braid word is `0` for the
empty link, for the unknot with framing `0` and for the Hopf link with framings `0`, and it is
`1` and `-1` for the unknots with framings `1` and `-1`. -/
theorem signature_values :
    signature ([] : List (Fin (0 - 1) × Bool)) = 0 ∧
      signature ([] : List (Fin (1 - 1) × Bool)) = 0 ∧
      signature [((0 : Fin (2 - 1)), true)] = 1 ∧
      signature [((0 : Fin (2 - 1)), false)] = -1 ∧
      signature [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] = 0 :=
  ⟨signature_linkingMatrix_nil_zero, signature_linkingMatrix_nil_one,
    signature_linkingMatrix_pos_kink, signature_linkingMatrix_neg_kink,
    signature_linkingMatrix_hopf⟩

/-- Property. The signature of the linking matrix of a closed braid is at most the number of
its components in absolute value. -/
theorem abs_signature_le_card {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    |signature w| ≤ (Fintype.card (Component w) : ℤ) :=
  abs_le.2 ⟨Matrix.neg_card_le_signature _, Matrix.signature_le_card _⟩

end Signature

section Coloured

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

variable {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V]

/-- Value. The invariant of the empty closed braid on no strands, the empty link, is the
identity of the unit object. -/
theorem colouredTrace_nil_zero (hθ : IsTwist θ)
    (col : Component ([] : List (Fin (0 - 1) × Bool)) → I) :
    colouredTrace θ V ([] : List (Fin (0 - 1) × Bool)) col = 𝟙 (𝟙_ C) := by
  have h : (BraidRep.rep (⨁ V) 0 (Braid.BraidGroup.mk 0
      (FreeGroup.mk ([] : List (Fin (0 - 1) × Bool))))).hom = 𝟙 _ := rfl
  unfold colouredTrace
  rw [h, Category.comp_id]
  exact ribbonDim_unit θ hθ.app_unit

/-- Value. The invariant of the closure of the trivial braid on one strand, an unknot with
framing `0`, is the dimension of its colour. -/
theorem colouredTrace_nil_one (hθ : IsTwist θ)
    (col : Component ([] : List (Fin (1 - 1) × Bool)) → I) :
    colouredTrace θ V ([] : List (Fin (1 - 1) × Bool)) col =
      ribbonDim θ (V (col (Component.mk _ 0))) := by
  have h : (BraidRep.rep (⨁ V) 1 (Braid.BraidGroup.mk 1
      (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))).hom = 𝟙 _ := by
    rw [BraidRep.rep_eq_one_of_le_one (⨁ V) le_rfl]
    rfl
  unfold colouredTrace
  rw [h, Category.comp_id]
  have h1 : ribbonTrace θ (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := ribbonDim_unit θ hθ.app_unit
  change ribbonTrace θ ((biproduct.π V _ ≫ biproduct.ι V _) ⊗ₘ 𝟙 (𝟙_ C)) = _
  rw [ribbonTrace_tensorHom hθ, ribbonTrace_π_ι, h1, Category.comp_id]

/-- Value. The invariant of the closure of the generator on two strands, an unknot with
framing `1`, is the trace of the twist of its colour. -/
theorem colouredTrace_pos_kink (hθ : IsTwist θ)
    (col : Component [((0 : Fin (2 - 1)), true)] → I) :
    colouredTrace θ V [((0 : Fin (2 - 1)), true)] col =
      ribbonTrace θ (θ.hom.app (V (col (Component.mk _ 0)))) := by
  have h1 : Component.mk [((0 : Fin (2 - 1)), true)] 1 =
      Component.mk [((0 : Fin (2 - 1)), true)] 0 := by decide
  unfold colouredTrace
  change ribbonTrace θ (((biproduct.π V (col (Component.mk _ 0)) ≫
      biproduct.ι V (col (Component.mk _ 0))) ⊗ₘ ((biproduct.π V (col (Component.mk _ 1)) ≫
      biproduct.ι V (col (Component.mk _ 1))) ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom) = _
  rw [h1, ribbonTrace_cut_rep_σ θ V hθ]

/-- Value. The invariant of the closure of the inverse of the generator on two strands, an
unknot with framing `-1`, is the trace of the inverse twist of its colour, for a ribbon
structure. -/
theorem colouredTrace_neg_kink (hθ : IsRibbon θ)
    (col : Component [((0 : Fin (2 - 1)), false)] → I) :
    colouredTrace θ V [((0 : Fin (2 - 1)), false)] col =
      ribbonTrace θ (θ.inv.app (V (col (Component.mk _ 0)))) := by
  have h1 : Component.mk [((0 : Fin (2 - 1)), false)] 1 =
      Component.mk [((0 : Fin (2 - 1)), false)] 0 := by decide
  unfold colouredTrace
  change ribbonTrace θ (((biproduct.π V (col (Component.mk _ 0)) ≫
      biproduct.ι V (col (Component.mk _ 0))) ⊗ₘ ((biproduct.π V (col (Component.mk _ 1)) ≫
      biproduct.ι V (col (Component.mk _ 1))) ⊗ₘ 𝟙 (𝟙_ C))) ≫
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))⁻¹).hom) = _
  rw [h1, ribbonTrace_cut_rep_σ_inv, hθ.ribbonTrace_braiding_inv_self]

/-- Value. The invariant of the closure of the square of the generator on two strands, a Hopf
link with both framings `0`, is the trace of the double braiding of its two colours. -/
theorem colouredTrace_hopf
    (col : Component [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] → I) :
    colouredTrace θ V [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] col =
      sPairing θ (V (col (Component.mk _ 0))) (V (col (Component.mk _ 1))) := by
  have hw : Braid.BraidGroup.mk 2 (FreeGroup.mk
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]) =
      Braid.BraidGroup.σ (n := 2) (0 : Fin 1) * Braid.BraidGroup.σ (n := 2) (0 : Fin 1) := rfl
  have hR : (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1) *
      Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom =
      (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom ≫
        (BraidRep.rep (⨁ V) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom := by
    rw [map_mul]
    rfl
  unfold colouredTrace
  rw [hw, hR]
  exact ribbonTrace_cut_rep_σ_mul_σ θ V _ _

section Sum

variable (k : Type w) [Field k] [Linear k C] [Fintype I]

/-- Value. The empty closed braid on no strands, coloured by the Kirby colour, has invariant
`1`. -/
theorem kirbySum_nil_zero (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    kirbySum k θ V ([] : List (Fin (0 - 1) × Bool)) = 1 := by
  have : IsEmpty (Component ([] : List (Fin (0 - 1) × Bool))) :=
    ⟨fun c => by obtain ⟨a, -⟩ := Component.mk_surjective _ c; exact a.elim0⟩
  unfold kirbySum
  rw [Fintype.sum_unique, colouredTrace_nil_zero θ V hθ, endScalar_id k h1,
    Finset.univ_eq_empty, Finset.prod_empty, one_mul]

/-- Value. The unknot with framing `0`, coloured by the Kirby colour, has invariant the sum of
the squares of the dimensions of the members of the family. -/
theorem kirbySum_nil_one (hθ : IsTwist θ) :
    kirbySum k θ V ([] : List (Fin (1 - 1) × Bool)) =
      ∑ i, ribbonScalarDim k θ (V i) * ribbonScalarDim k θ (V i) := by
  let _ : Unique (Component ([] : List (Fin (1 - 1) × Bool))) :=
    { default := Component.mk _ 0, uniq := by decide }
  unfold kirbySum
  refine Fintype.sum_equiv (Equiv.funUnique _ I) _ _ fun col => ?_
  rw [Fintype.prod_unique, colouredTrace_nil_one θ V hθ]
  rfl

/-- Value. The unknot with framing `1`, coloured by the Kirby colour, has invariant the sum
over the members of the family of the dimension of `V_i` times the trace of the twist of
`V_i`. -/
theorem kirbySum_pos_kink_trace (hθ : IsTwist θ) :
    kirbySum k θ V [((0 : Fin (2 - 1)), true)] =
      ∑ i, ribbonScalarDim k θ (V i) * endScalar k (ribbonTrace θ (θ.hom.app (V i))) := by
  let _ : Unique (Component [((0 : Fin (2 - 1)), true)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  unfold kirbySum
  refine Fintype.sum_equiv (Equiv.funUnique _ I) _ _ fun col => ?_
  rw [Fintype.prod_unique, colouredTrace_pos_kink θ V hθ]
  rfl

/-- Value. The unknot with framing `1`, coloured by the Kirby colour, has invariant the sum of
`θ_i (dim V_i)²` over the members of the family, when these and the unit object have only
scalar endomorphisms. -/
theorem kirbySum_pos_kink [MonoidalPreadditive C] [MonoidalLinear k C] (hθ : IsTwist θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i)))) :
    kirbySum k θ V [((0 : Fin (2 - 1)), true)] =
      ∑ i, ribbonScalarDim k θ (V i) * (twistScalar k θ (V i) * ribbonScalarDim k θ (V i)) := by
  rw [kirbySum_pos_kink_trace θ V k hθ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← twistScalar_smul_id k θ (hV i), ribbonTrace_smul, endScalar_smul h1]
  rfl

/-- Value. The unknot with framing `-1`, coloured by the Kirby colour, has invariant the sum
over the members of the family of the dimension of `V_i` times the trace of the inverse twist
of `V_i`. -/
theorem kirbySum_neg_kink_trace (hθ : IsRibbon θ) :
    kirbySum k θ V [((0 : Fin (2 - 1)), false)] =
      ∑ i, ribbonScalarDim k θ (V i) * endScalar k (ribbonTrace θ (θ.inv.app (V i))) := by
  let _ : Unique (Component [((0 : Fin (2 - 1)), false)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  unfold kirbySum
  refine Fintype.sum_equiv (Equiv.funUnique _ I) _ _ fun col => ?_
  rw [Fintype.prod_unique, colouredTrace_neg_kink θ V hθ]
  rfl

/-- Value. The unknot with framing `-1`, coloured by the Kirby colour, has invariant the sum of
`θ_i⁻¹ (dim V_i)²` over the members of the family, when these and the unit object have only
scalar endomorphisms. -/
theorem kirbySum_neg_kink [MonoidalPreadditive C] [MonoidalLinear k C] (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i)))) :
    kirbySum k θ V [((0 : Fin (2 - 1)), false)] =
      ∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2 := by
  rw [kirbySum_neg_kink_trace θ V k hθ]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinv : θ.inv.app (V i) = (twistScalar k θ (V i))⁻¹ • 𝟙 (V i) := by
    have h0 := twistScalar_ne_zero k θ (hV i)
    have h2 : twistScalar k θ (V i) • θ.inv.app (V i) = 𝟙 (V i) := by
      have := congrArg (· ≫ θ.inv.app (V i)) (twistScalar_smul_id k θ (hV i))
      simpa using this
    rw [← h2, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [hinv, ribbonTrace_smul, endScalar_smul h1]
  change _ * (_ * ribbonScalarDim k θ (V i)) = _
  ring

/-- Value. The Hopf link with framings `0`, coloured by the Kirby colour, has invariant the sum
of `(dim V_i) (dim V_j) s_{ij}` over the pairs of members of the family. -/
theorem kirbySum_hopf :
    kirbySum k θ V [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] =
      ∑ i, ∑ j, ribbonScalarDim k θ (V i) * ribbonScalarDim k θ (V j) *
        endScalar k (sPairing θ (V i) (V j)) := by
  let e : Fin 2 ≃ Component [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] :=
    Equiv.ofBijective (Component.mk _) ⟨by decide, Component.mk_surjective _⟩
  unfold kirbySum
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl I)).trans (finTwoArrowEquiv I))
    _ _ fun col => ?_
  rw [colouredTrace_hopf, ← Fintype.prod_equiv e (fun a => ribbonScalarDim k θ (V (col (e a))))
    _ (fun _ => rfl), Fin.prod_univ_two]
  rfl

end Sum

end Coloured

section Reindex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

variable {I I' : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V] (V' : I' → C)
  [HasBiproduct V']

/-- Independence of the family. If an isomorphism `Φ` between the direct sums of two families
carries the projection onto the summand `V i` to the projection onto the summand `V' (σ i)`,
for a map `σ` between the index types, then a colouring by the first family and its image under
`σ` give the same invariant. -/
theorem colouredTrace_eq_of_iso (σ : I → I') (Φ : (⨁ V) ≅ ⨁ V')
    (h : ∀ i, (biproduct.π V i ≫ biproduct.ι V i) ≫ Φ.hom =
      Φ.hom ≫ biproduct.π V' (σ i) ≫ biproduct.ι V' (σ i))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    colouredTrace θ V w col = colouredTrace θ V' w (σ ∘ col) := by
  have hFG : BraidRep.tensorPowMap Φ.hom n ≫ BraidRep.tensorPowMap Φ.inv n = 𝟙 _ := by
    rw [← BraidRep.tensorPowMap_comp, Φ.hom_inv_id, BraidRep.tensorPowMap_id]
  have hGF : BraidRep.tensorPowMap Φ.inv n ≫ BraidRep.tensorPowMap Φ.hom n = 𝟙 _ := by
    rw [← BraidRep.tensorPowMap_comp, Φ.inv_hom_id, BraidRep.tensorPowMap_id]
  have hT := tensorPowMap_comp_tensorPowMap Φ.hom n
    (fun a => biproduct.π V (col (Component.mk w a)) ≫ biproduct.ι V (col (Component.mk w a)))
    (fun a => biproduct.π V' (σ (col (Component.mk w a))) ≫
      biproduct.ι V' (σ (col (Component.mk w a)))) (fun a => h _)
  have hR := BraidRep.rep_hom_comp_tensorPowMap Φ.hom n
    (Braid.BraidGroup.mk n (FreeGroup.mk w))
  unfold colouredTrace
  calc ribbonTrace θ (tensorPowMap n (fun a => biproduct.π V (col (Component.mk w a)) ≫
          biproduct.ι V (col (Component.mk w a))) ≫
        (BraidRep.rep (⨁ V) n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom)
      = ribbonTrace θ ((tensorPowMap n (fun a => biproduct.π V (col (Component.mk w a)) ≫
          biproduct.ι V (col (Component.mk w a))) ≫
        (BraidRep.rep (⨁ V) n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom) ≫
          BraidRep.tensorPowMap Φ.hom n ≫ BraidRep.tensorPowMap Φ.inv n) := by
        rw [hFG, Category.comp_id]
    _ = ribbonTrace θ (BraidRep.tensorPowMap Φ.inv n ≫
          (tensorPowMap n (fun a => biproduct.π V (col (Component.mk w a)) ≫
            biproduct.ι V (col (Component.mk w a))) ≫
          (BraidRep.rep (⨁ V) n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom) ≫
            BraidRep.tensorPowMap Φ.hom n) := by
        rw [← Category.assoc, ribbonTrace_comm]
    _ = ribbonTrace θ (tensorPowMap n (fun a => biproduct.π V' (σ (col (Component.mk w a))) ≫
          biproduct.ι V' (σ (col (Component.mk w a)))) ≫
        (BraidRep.rep (⨁ V') n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom) := by
        rw [Category.assoc, hR, reassoc_of% hT, reassoc_of% hGF]

/-- Independence of the family. The invariant of a closed braid coloured by a family does not
change when the family is reindexed along a bijection `σ` and its members are replaced by
isomorphic objects. -/
theorem colouredTrace_eq_of_equiv (σ : I ≃ I') (e : ∀ i, V' (σ i) ≅ V i) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    colouredTrace θ V w col = colouredTrace θ V' w (σ ∘ col) :=
  colouredTrace_eq_of_iso θ V V' σ (biproduct.whiskerEquiv σ e)
    (π_ι_comp_whiskerEquiv_hom V V' σ e) w col

/-- Independence of the family. The invariant of a closed braid coloured by the Kirby colour of
a family does not change when the family is reindexed along a bijection and its members are
replaced by isomorphic objects. -/
theorem kirbySum_eq_of_equiv (k : Type w) [Field k] [Linear k C] [Fintype I] [Fintype I']
    (σ : I ≃ I') (e : ∀ i, V' (σ i) ≅ V i) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    kirbySum k θ V w = kirbySum k θ V' w := by
  unfold kirbySum
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ) _ _ fun col => ?_
  rw [colouredTrace_eq_of_equiv θ V V' σ e w col]
  congr 1
  exact Finset.prod_congr rfl fun c _ => (ribbonScalarDim_eq_of_iso k θ (e (col c))).symm

end Reindex

section Trivial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

/-- Value. For a family with one member whose direct sum has trivial braiding with itself, the
invariant of every coloured closed braid is the dimension of the tensor power. -/
theorem colouredTrace_of_unique_of_braiding_eq_id {I : Type*} [Unique I] (θ : 𝟭 C ≅ 𝟭 C)
    (V : I → C) [HasBiproduct V] (h : (β_ (⨁ V) (⨁ V)).hom = 𝟙 ((⨁ V) ⊗ ⨁ V)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (col : Component w → I) :
    colouredTrace θ V w col = ribbonDim θ (BraidRep.tensorPow (⨁ V) n) := by
  have hπ : ∀ i : I, biproduct.π V i ≫ biproduct.ι V i = 𝟙 (⨁ V) := by
    intro i
    apply biproduct.hom_ext'
    intro j
    rw [Subsingleton.elim j i, biproduct.ι_π_self_assoc, Category.comp_id]
  rw [colouredTrace, rep_eq_one_of_braiding_eq_id h]
  simp only [hπ]
  rw [tensorPowMap_id]
  change ribbonTrace θ (𝟙 _ ≫ 𝟙 _) = _
  rw [Category.comp_id]
  rfl

end Trivial

section OneColour

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C]

variable {I : Type*} (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V]

/-- Value. If every component of the closed braid of `w` has the colour `i`, the invariant of
the coloured closed braid is the trace of the braid of `w` acting on the tensor power of
`V i`. -/
theorem colouredTrace_const (i : I) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    colouredTrace θ V w (fun _ => i) =
      ribbonTrace θ (BraidRep.rep (V i) n (Braid.BraidGroup.mk n (FreeGroup.mk w))).hom := by
  change ribbonTrace θ (tensorPowMap n (fun _ => biproduct.π V i ≫ biproduct.ι V i) ≫ _) = _
  rw [tensorPowMap_const, BraidRep.tensorPowMap_comp, Category.assoc, ribbonTrace_comm,
    Category.assoc, ← BraidRep.rep_hom_of_retract _ _ (biproduct.ι_π_self V i)]

variable (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Value. If the braiding of `V i` with itself is the scalar `c`, and every component of the
closed braid of `w` has the colour `i`, then the invariant of the coloured closed braid is the
dimension of the tensor power of `V i` times a factor `c` for every letter of `w` that is a
generator and a factor `c⁻¹` for every letter that is the inverse of a generator. -/
theorem colouredTrace_const_of_braiding_eq_smul (i : I) {c : k} (hc : c ≠ 0)
    (h : (β_ (V i) (V i)).hom = c • 𝟙 (V i ⊗ V i)) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    colouredTrace θ V w (fun _ => i) =
      (w.map fun l => if l.2 then c else c⁻¹).prod • ribbonDim θ (BraidRep.tensorPow (V i) n) := by
  rw [colouredTrace_const, BraidRep.rep_mk_hom_of_braiding_eq_smul hc h, ribbonTrace_smul]
  rfl

end OneColour

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C] {I : Type*}
  [Fintype I] (θ : 𝟭 C ≅ 𝟭 C) (V : I → C) [HasBiproduct V] (D : k)

/-- Value. The empty word on no strands presents the 3-sphere by the empty link; for a twist,
its value is `D⁻¹`, whatever the family. -/
theorem ofFamily_sphere (hθ : IsTwist θ) (h1 : 𝟙 (𝟙_ C) ≠ 0) :
    ofFamily k θ V D ([] : List (Fin (0 - 1) × Bool)) = D⁻¹ := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_nil_zero, card_component_nil_zero, kirbySum_nil_zero θ V k hθ h1]
  simp

/-- Value. The empty word on one strand is the unknot with framing `0`, which presents the
product of the 2-sphere and the circle; its value is `D⁻² ∑_i (dim V_i)²`. -/
theorem ofFamily_unknot (hθ : IsTwist θ) :
    ofFamily k θ V D ([] : List (Fin (1 - 1) × Bool)) =
      D⁻¹ ^ 2 * ∑ i, ribbonScalarDim k θ (V i) ^ 2 := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_nil_one, card_component_nil_one, kirbySum_nil_one θ V k hθ]
  simp only [zpow_zero, one_mul, neg_zero, Nat.cast_one, zero_sub]
  rw [show (-1 - 1 : ℤ) = -2 by norm_num, zpow_neg, zpow_ofNat, inv_pow]
  simp only [pow_two]

/-- Value. When `D² = ∑_i (dim V_i)²` is not zero, the product of the 2-sphere and the circle
has value `1`. -/
theorem ofFamily_unknot_eq_one (hθ : IsTwist θ)
    (hD : D ^ 2 = ∑ i, ribbonScalarDim k θ (V i) ^ 2) (hD0 : D ≠ 0) :
    ofFamily k θ V D ([] : List (Fin (1 - 1) × Bool)) = 1 := by
  rw [ofFamily_unknot k θ V D hθ, ← hD, inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 2 hD0)

/-- Value. The generator on two strands closes to the unknot with framing `1`; its value is
`Δ D⁻³ ∑_i θ_i (dim V_i)²` with `Δ = ∑_i θ_i⁻¹ (dim V_i)²`, when the members of the family and
the unit object have only scalar endomorphisms. -/
theorem ofFamily_pos_kink [MonoidalPreadditive C] [MonoidalLinear k C]
    (hθ : IsTwist θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i)))) :
    ofFamily k θ V D [((0 : Fin (2 - 1)), true)] =
      (∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2) * D⁻¹ ^ 3 *
        ∑ i, twistScalar k θ (V i) * ribbonScalarDim k θ (V i) ^ 2 := by
  unfold ofFamily signature gaussSumInv
  rw [signature_linkingMatrix_pos_kink, card_component_pos_kink,
    kirbySum_pos_kink θ V k hθ h1 hV]
  simp only [zpow_one, Nat.cast_one]
  rw [show (-1 - 1 - 1 : ℤ) = -3 by norm_num, zpow_neg, zpow_ofNat, inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Value. The unknot with framing `1` presents the 3-sphere: when the two sums
`∑_i θ_i⁻¹ (dim V_i)²` and `∑_i θ_i (dim V_i)²` have product `D² ≠ 0`, as in a modular
category, its value is that of the empty link. -/
theorem ofFamily_pos_kink_eq_sphere [MonoidalPreadditive C] [MonoidalLinear k C]
    (hθ : IsTwist θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i))))
    (hD : (∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2) *
      (∑ i, twistScalar k θ (V i) * ribbonScalarDim k θ (V i) ^ 2) = D ^ 2) (hD0 : D ≠ 0) :
    ofFamily k θ V D [((0 : Fin (2 - 1)), true)] =
      ofFamily k θ V D ([] : List (Fin (0 - 1) × Bool)) := by
  rw [ofFamily_pos_kink k θ V D hθ h1 hV,
    ofFamily_sphere k θ V D hθ (id_ne_zero_of_bijective_algebraMap h1),
    mul_right_comm, hD]
  field_simp

/-- Value. The inverse of the generator on two strands closes to the unknot with framing `-1`;
for a ribbon structure its value is `Δ⁻¹ D⁻¹ ∑_i θ_i⁻¹ (dim V_i)²` with
`Δ = ∑_i θ_i⁻¹ (dim V_i)²`, when the members of the family and the unit object have only scalar
endomorphisms: the inverse braiding gives the inverse twist. -/
theorem ofFamily_neg_kink [MonoidalPreadditive C] [MonoidalLinear k C]
    (hθ : IsRibbon θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i)))) :
    ofFamily k θ V D [((0 : Fin (2 - 1)), false)] =
      (∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2)⁻¹ * D⁻¹ *
        ∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2 := by
  unfold ofFamily signature gaussSumInv
  rw [signature_linkingMatrix_neg_kink, card_component_neg_kink,
    kirbySum_neg_kink θ V k hθ h1 hV]
  simp only [Nat.cast_one, neg_neg]
  rw [show (1 - 1 - 1 : ℤ) = -1 by norm_num, zpow_neg_one, zpow_neg_one]

/-- Value. The unknot with framing `-1` presents the 3-sphere, and the normalisation by `Δ` is
made for it: in every ribbon category in which `Δ = ∑_i θ_i⁻¹ (dim V_i)²` is not zero, its
value is the value `D⁻¹` of the empty link. -/
theorem ofFamily_neg_kink_eq_sphere [MonoidalPreadditive C] [MonoidalLinear k C]
    (hθ : IsRibbon θ) (h1 : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hV : ∀ i, Function.Bijective (algebraMap k (End (V i))))
    (hΔ : ∑ i, (twistScalar k θ (V i))⁻¹ * ribbonScalarDim k θ (V i) ^ 2 ≠ 0) :
    ofFamily k θ V D [((0 : Fin (2 - 1)), false)] = D⁻¹ := by
  rw [ofFamily_neg_kink k θ V D hθ h1 hV, mul_right_comm, inv_mul_cancel₀ hΔ, one_mul]

/-- Value. The square of the generator on two strands closes to the Hopf link with framings
`0`, which presents the 3-sphere; its value is `D⁻³ ∑_{i,j} (dim V_i) (dim V_j) s_{ij}`, where
`s_{ij}` is the trace of the double braiding of `V_i` and `V_j`. -/
theorem ofFamily_hopf :
    ofFamily k θ V D [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] =
      D⁻¹ ^ 3 * ∑ i, ∑ j, ribbonScalarDim k θ (V i) * ribbonScalarDim k θ (V j) *
        endScalar k (sPairing θ (V i) (V j)) := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_hopf, card_component_hopf, kirbySum_hopf]
  simp only [zpow_zero, one_mul, neg_zero, Nat.cast_ofNat, zero_sub]
  rw [show (-2 - 1 : ℤ) = -3 by norm_num, zpow_neg, zpow_ofNat, inv_pow]

/-- Comparison. Up to the factor `D⁻¹` the value is the invariant of the source, the link
invariant `ω(L)` of the Kirby colour times `x ^ (-m) * y ^ (-σ)`, for `x = D` and
`y = D / Δ`; in a modular category these are the square roots of the product and of the
quotient of the values of the unknots with framings `1` and `-1`. -/
theorem ofFamily_eq_normalised (hD0 : D ≠ 0) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ofFamily k θ V D w =
      D⁻¹ * (kirbySum k θ V w * D ^ (-(Fintype.card (Component w) : ℤ)) *
        (D / gaussSumInv k θ V) ^ (-signature w)) := by
  unfold ofFamily
  rw [zpow_sub₀ hD0, zpow_sub₀ hD0, zpow_one, div_zpow, zpow_neg, zpow_neg, zpow_neg]
  field_simp

/-- Comparison with the source, which takes the central charge `1`: when `Δ = D` the
signature does not enter, and the value is the sum `∑_λ (∏_c dim V_(λ c)) * F(L, λ)` over the
colourings, the link invariant of the Kirby colour, normalised by `D ^ (-m - 1)`. -/
theorem ofFamily_of_gaussSumInv_eq (hD0 : D ≠ 0) (hΔ : gaussSumInv k θ V = D) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    ofFamily k θ V D w =
      D ^ (-(Fintype.card (Component w) : ℤ) - 1) * kirbySum k θ V w := by
  rw [ofFamily_eq_normalised k θ V D hD0, hΔ, div_self hD0, one_zpow, mul_one,
    zpow_sub₀ hD0, zpow_one]
  ring

omit [HasBiproduct V] in
/-- Comparison. For a family of representatives of the simple objects of a pre-modular
category, the sum `Δ` is the Gauss sum `τ⁻` of the category. -/
theorem gaussSumInv_eq_gaussSum [∀ i, Simple (V i)] (hθ : IsPremodular k θ)
    (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) :
    gaussSumInv k θ V = gaussSum k θ (-1) := by
  rw [hθ.gaussSum_eq_sum_of_complete k V hinj hsurj (-1)]
  simp [gaussSumInv]

/-- Independence of the family. The value does not change when the family is reindexed along
a bijection and its members are replaced by isomorphic objects. -/
theorem ofFamily_eq_of_equiv {I' : Type*} [Fintype I'] (V' : I' → C) [HasBiproduct V']
    (σ : I ≃ I') (e : ∀ i, V' (σ i) ≅ V i) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ofFamily k θ V D w = ofFamily k θ V' D w := by
  have hΔ : gaussSumInv k θ V = gaussSumInv k θ V' := by
    unfold gaussSumInv
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    rw [twistScalar_eq_of_iso k θ (e i), ribbonScalarDim_eq_of_iso k θ (e i)]
  unfold ofFamily
  rw [hΔ, kirbySum_eq_of_equiv θ V V' k σ e w]

/-- Independence of the representatives. The value of a braid word is the normalised sum
computed with any representatives `r a` of the classes of simple objects. -/
theorem braidClosureValue_eq_ofFamily_of_iso [Fintype (SimpleClass C)] [HasFiniteBiproducts C]
    (r : SimpleClass C → C) (hr : ∀ a, Nonempty (r a ≅ a.out)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k θ D w = ofFamily k θ r D w :=
  (ofFamily_eq_of_equiv k θ r D _ (Equiv.refl _) (fun a => (Classical.choice (hr a)).symm) w).symm

/-- Independence of the family. Let `V` be a finite family of simple objects, pairwise
non-isomorphic, that contains an isomorphic copy of every simple object.  Then the value of a
braid word is the normalised sum computed with the family `V`. -/
theorem braidClosureValue_eq_ofFamily [Fintype (SimpleClass C)] [HasFiniteBiproducts C]
    [∀ i, Simple (V i)] (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k θ D w = ofFamily k θ V D w :=
  (ofFamily_eq_of_equiv k θ V D _ (SimpleClass.equivOfComplete V hinj hsurj)
    (fun j => Classical.choice (SimpleClass.nonempty_out_mk_iso (V j))) w).symm

end Value

section Modular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- Property. The dimension of a modular category over an algebraically closed field is not
zero, so a square root `D` of it is invertible. -/
theorem premodularDim_ne_zero_of_isModular (h : IsModular k θ) : premodularDim k θ ≠ 0 := by
  classical
  obtain ⟨hfin, -⟩ := h.2
  cases nonempty_fintype (SimpleClass C)
  have := h.1.1
  have : Nonempty (SimpleClass C) := ⟨SimpleClass.unit k C⟩
  intro h0
  have h4 := congrArg Matrix.det (h.sMatrix_pow_four k)
  rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one, h0, zero_pow two_ne_zero,
    zero_pow Fintype.card_pos.ne'] at h4
  exact (h.isUnit_det_sMatrix k).ne_zero (pow_eq_zero_iff (by norm_num) |>.mp h4)

variable [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

/-- Value. In a modular category over an algebraically closed field, with `D` a square root of
the dimension, the unknot with framing `0`, which presents the product of the 2-sphere and the
circle, has the value `1`. -/
theorem braidClosureValue_unknot_of_isModular (h : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) :
    braidClosureValue k θ D ([] : List (Fin (1 - 1) × Bool)) = 1 :=
  ofFamily_unknot_eq_one k θ _ D h.1.2.1 (by rw [hD, h.1.premodularDim_eq_sum k])
    fun h0 => premodularDim_ne_zero_of_isModular k h (by rw [← hD, h0]; simp)

/-- Value (the first Kirby move). In a modular category over an algebraically closed field,
with `D` a square root of the dimension, the unknot with framing `1`, which presents the
3-sphere, has the value `D⁻¹` of the empty link: the product of the two Gauss sums is the
dimension. -/
theorem braidClosureValue_pos_kink_of_isModular (h : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) :
    braidClosureValue k θ D [((0 : Fin (2 - 1)), true)] = D⁻¹ := by
  have hF := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hD0 : D ≠ 0 := fun h0 => premodularDim_ne_zero_of_isModular k h (by rw [← hD, h0]; simp)
  rw [braidClosureValue, ofFamily_pos_kink_eq_sphere k θ _ D h.1.2.1 hF.unit_end
      (fun a => IsLocallyFinite.bijective_algebraMap_end k a.out) _ hD0,
    ofFamily_sphere k θ _ D h.1.2.1 (id_ne_zero_of_bijective_algebraMap hF.unit_end)]
  rw [hD, ← h.gaussSum_mul_gaussSum k, h.1.gaussSum_eq_sum k, h.1.gaussSum_eq_sum k, mul_comm]
  simp

/-- Value. In a modular category over an algebraically closed field, with `D` a square root of
the dimension, the Hopf link with framings `0`, which presents the 3-sphere, has the value `D⁻¹`
of the empty link: the S-matrix kills the Kirby colour except on the unit object. -/
theorem braidClosureValue_hopf_of_isModular (h : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ) :
    braidClosureValue k θ D [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] = D⁻¹ := by
  classical
  have hF := h.1.1
  have hD0 : D ≠ 0 := fun h0 => premodularDim_ne_zero_of_isModular k h (by rw [← hD, h0]; simp)
  have key : ∑ i : SimpleClass C, ∑ j : SimpleClass C,
      ribbonScalarDim k θ i.out * ribbonScalarDim k θ j.out *
        endScalar k (sPairing θ i.out j.out) = D ^ 2 := by
    rw [Finset.sum_comm]
    have hj : ∀ j : SimpleClass C, ∑ i : SimpleClass C,
        ribbonScalarDim k θ i.out * ribbonScalarDim k θ j.out *
          endScalar k (sPairing θ i.out j.out) =
        ribbonScalarDim k θ j.out *
          if j = SimpleClass.unit k C then premodularDim k θ else 0 := by
      intro j
      rw [← h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k) j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [sMatrix]; ring
    simp_rw [hj]
    rw [Finset.sum_eq_single (SimpleClass.unit k C) (fun j _ hne => by rw [if_neg hne, mul_zero])
      (fun hn => absurd (Finset.mem_univ _) hn), if_pos rfl,
      ribbonScalarDim_unit_out k θ h.1.2.1, one_mul, hD]
  rw [braidClosureValue, ofFamily_hopf, key]
  field_simp

end Modular

section PointedSum

open TensorCat.Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

variable (t : G → kˣ) (x : Pointed b)

/-- Example. In the pointed category of a bicharacter `b`, with the twist given by scalars `t`
and the one-object family `x`, the empty closed braid on no strands has invariant `1`. -/
theorem kirbySum_pointed_nil_zero
    (ht : ∀ y z : G, t (y + z) = b.toFun y z * b.toFun z y * (t y * t z)) :
    kirbySum k (autOfUnits (b := b) t) (fun _ : Unit => x)
      ([] : List (Fin (0 - 1) × Bool)) = 1 :=
  kirbySum_nil_zero _ _ k ((isTwist_autOfUnits_iff t).2 ht) (Pointed.id_ne_zero _)

/-- Example. In the pointed category, for the one-object family `x`, the unknot with framing
`0` has invariant the square of the dimension `t(x) b(x, -x)`. -/
theorem kirbySum_pointed_nil_one
    (ht : ∀ y z : G, t (y + z) = b.toFun y z * b.toFun z y * (t y * t z)) :
    kirbySum k (autOfUnits (b := b) t) (fun _ : Unit => x)
      ([] : List (Fin (1 - 1) × Bool)) =
        ((t x.deg : k) * b.toFun x.deg (-x.deg)) * ((t x.deg : k) * b.toFun x.deg (-x.deg)) := by
  rw [kirbySum_nil_one _ _ k ((isTwist_autOfUnits_iff t).2 ht), Fintype.sum_unique,
    ribbonScalarDim_autOfUnits]

/-- Example. In the pointed category, for the one-object family `x`, the unknot with framing
`1` has invariant `d * (t(x) * d)`, where `d = t(x) b(x, -x)` is the dimension of `x`. -/
theorem kirbySum_pointed_pos_kink
    (ht : ∀ y z : G, t (y + z) = b.toFun y z * b.toFun z y * (t y * t z)) :
    kirbySum k (autOfUnits (b := b) t) (fun _ : Unit => x)
      [((0 : Fin (2 - 1)), true)] =
        ((t x.deg : k) * b.toFun x.deg (-x.deg)) *
          ((t x.deg : k) * ((t x.deg : k) * b.toFun x.deg (-x.deg))) := by
  rw [kirbySum_pos_kink_trace _ _ k ((isTwist_autOfUnits_iff t).2 ht), Fintype.sum_unique,
    ribbonScalarDim_autOfUnits, endScalar_eq_scalar, scalar_ribbonTrace]
  simp only [Functor.id_obj, scalar_autOfUnits_hom_app]
  ring

/-- Example. In the pointed category, for the one-object family `x`, the Hopf link with
framings `0` has invariant `d * d * (b(x, x) b(x, x) t(2x) b(2x, -2x))`, where
`d = t(x) b(x, -x)` is the dimension of `x`. -/
theorem kirbySum_pointed_hopf :
    kirbySum k (autOfUnits (b := b) t) (fun _ : Unit => x)
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] =
        ((t x.deg : k) * b.toFun x.deg (-x.deg)) * ((t x.deg : k) * b.toFun x.deg (-x.deg)) *
          (b.toFun x.deg x.deg * b.toFun x.deg x.deg * t (x.deg + x.deg) *
            b.toFun (x.deg + x.deg) (-(x.deg + x.deg))) := by
  rw [kirbySum_hopf, Fintype.sum_unique, Fintype.sum_unique, ribbonScalarDim_autOfUnits,
    endScalar_eq_scalar, scalar_sPairing, scalar_autOfUnits_hom_app]
  rfl

end PointedSum

section Line

/-- Value. In the example, the unknot with framing `1` coloured by the line has invariant
`18 = 6 * 3`, the trace of the twist of the line. -/
theorem endScalar_colouredTrace_line_pos_kink
    (col : Component [((0 : Fin (2 - 1)), true)] → Unit) :
    endScalar ℚ (colouredTrace lineTwist lineFamily [((0 : Fin (2 - 1)), true)] col) = 18 :=
  endScalar_ribbonTrace_cut_rep_σ_line

/-- Value. In the example, the unknot with framing `-1` coloured by the line has invariant
`9 / 2`, the trace of the inverse of the braiding of the line with itself. -/
theorem endScalar_colouredTrace_line_neg_kink
    (col : Component [((0 : Fin (2 - 1)), false)] → Unit) :
    endScalar ℚ (colouredTrace lineTwist lineFamily [((0 : Fin (2 - 1)), false)] col) =
      9 / 2 :=
  endScalar_ribbonTrace_cut_rep_σ_inv_line

/-- Value. In the example, the empty closed braid on no strands, coloured by the Kirby colour,
has invariant `1`. -/
theorem kirbySum_line_nil_zero :
    kirbySum ℚ lineTwist lineFamily ([] : List (Fin (0 - 1) × Bool)) = 1 :=
  kirbySum_pointed_nil_zero _ _ lineTwistScalar_add

/-- Value. In the example, the unknot with framing `0`, coloured by the Kirby colour, has
invariant `9 = 3 * 3`. -/
theorem kirbySum_line_nil_one :
    kirbySum ℚ lineTwist lineFamily ([] : List (Fin (1 - 1) × Bool)) = 9 := by
  rw [kirbySum_nil_one _ _ ℚ isTwist_lineTwist, Fintype.sum_unique]
  change ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1) *
    ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1) = 9
  rw [ribbonScalarDim_lineTwist]
  norm_num

/-- Value. In the example, the unknot with framing `1`, coloured by the Kirby colour, has
invariant `54 = 3 * (6 * 3)`. -/
theorem kirbySum_line_pos_kink :
    kirbySum ℚ lineTwist lineFamily [((0 : Fin (2 - 1)), true)] = 54 := by
  have h := kirbySum_pointed_pos_kink lineTwistScalar (TubaWenzl.line 1) lineTwistScalar_add
  have h6 := twistScalar_lineTwist
  have h3 := ribbonScalarDim_lineTwist
  rw [lineTwist, Pointed.twistScalar_autOfUnits] at h6
  rw [lineTwist, Pointed.ribbonScalarDim_autOfUnits] at h3
  rw [h3, h6] at h
  exact h.trans (by norm_num)

/-- Value. In the example, the unknot with framing `-1`, coloured by the Kirby colour, has
invariant `27 / 2 = 3 * (9 / 2)`. -/
theorem kirbySum_line_neg_kink :
    kirbySum ℚ lineTwist lineFamily [((0 : Fin (2 - 1)), false)] = 27 / 2 := by
  unfold kirbySum
  rw [Fintype.sum_unique, endScalar_colouredTrace_line_neg_kink]
  change (∏ _c : Component [((0 : Fin (2 - 1)), false)],
    ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1)) * (9 / 2) = 27 / 2
  rw [Finset.prod_const, Finset.card_univ, card_component_neg_kink, ribbonScalarDim_lineTwist]
  norm_num

/-- Value. In the example, the Hopf link with framings `0`, coloured by the Kirby colour, has
invariant `324 = 3 * 3 * 36`. -/
theorem kirbySum_line_hopf :
    kirbySum ℚ lineTwist lineFamily
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] = 324 := by
  rw [kirbySum_hopf, Fintype.sum_unique, Fintype.sum_unique]
  change ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1) *
    ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1) *
      endScalar ℚ (sPairing lineTwist (TubaWenzl.line 1) (TubaWenzl.line 1)) = 324
  rw [ribbonScalarDim_lineTwist, endScalar_sPairing_lineTwist]
  norm_num

/-- Value. The sum `Δ` of the example is `3 / 2 = 6⁻¹ * 3²`. -/
theorem gaussSumInv_line : gaussSumInv ℚ lineTwist lineFamily = 3 / 2 := by
  unfold gaussSumInv
  rw [Fintype.sum_unique]
  change (twistScalar ℚ lineTwist (TubaWenzl.line 1))⁻¹ *
    ribbonScalarDim ℚ lineTwist (TubaWenzl.line 1) ^ 2 = 3 / 2
  rw [twistScalar_lineTwist, ribbonScalarDim_lineTwist]
  norm_num

/-- Value. In the example the empty link has value `1 / 2`. -/
theorem ofFamily_line_sphere :
    ofFamily ℚ lineTwist lineFamily 2 ([] : List (Fin (0 - 1) × Bool)) = 1 / 2 := by
  rw [ofFamily_sphere ℚ lineTwist lineFamily 2 isTwist_lineTwist
    (Pointed.id_ne_zero _)]
  norm_num

/-- Value. In the example the unknot with framing `0` has value `9 / 4 = 2⁻² * 3²`. -/
theorem ofFamily_line_unknot :
    ofFamily ℚ lineTwist lineFamily 2 ([] : List (Fin (1 - 1) × Bool)) = 9 / 4 := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_nil_one, card_component_nil_one, kirbySum_line_nil_one]
  norm_num

/-- Value. In the example the unknot with framing `1` has value
`81 / 8 = (3 / 2) * 2⁻³ * (3 * 6 * 3)`: the twist `6` enters through the kink and its inverse
through `Δ = 3 / 2`. -/
theorem ofFamily_line_pos_kink :
    ofFamily ℚ lineTwist lineFamily 2 [((0 : Fin (2 - 1)), true)] = 81 / 8 := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_pos_kink, card_component_pos_kink, kirbySum_line_pos_kink,
    gaussSumInv_line]
  norm_num

/-- Value. In the example the unknot with framing `-1` has value
`9 / 2 = (3 / 2)⁻¹ * 2⁻¹ * (3 * (9 / 2))`: the inverse of the generator acts by the inverse of
the braiding. -/
theorem ofFamily_line_neg_kink :
    ofFamily ℚ lineTwist lineFamily 2 [((0 : Fin (2 - 1)), false)] = 9 / 2 := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_neg_kink, card_component_neg_kink, kirbySum_line_neg_kink,
    gaussSumInv_line]
  norm_num

/-- Value. In the example the Hopf link with framings `0` has value
`81 / 2 = 2⁻³ * (3 * 3 * 36)`. -/
theorem ofFamily_line_hopf :
    ofFamily ℚ lineTwist lineFamily 2
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] = 81 / 2 := by
  unfold ofFamily signature
  rw [signature_linkingMatrix_hopf, card_component_hopf, kirbySum_line_hopf]
  norm_num

/-- Non-example. The value is not the bare link invariant of the Kirby colour: on the unknot
with framing `1` of the example the latter is `54`. -/
theorem ofFamily_line_ne_kirbySum :
    ofFamily ℚ lineTwist lineFamily 2 [((0 : Fin (2 - 1)), true)] ≠
      kirbySum ℚ lineTwist lineFamily [((0 : Fin (2 - 1)), true)] := by
  rw [ofFamily_line_pos_kink, kirbySum_line_pos_kink]
  norm_num

/-- Non-example. The example is not a modular category with `D = 2`: the two presentations of
the 3-sphere by the empty link and by the unknot with framing `1` have different values. -/
theorem ofFamily_line_pos_kink_ne_sphere :
    ofFamily ℚ lineTwist lineFamily 2 [((0 : Fin (2 - 1)), true)] ≠
      ofFamily ℚ lineTwist lineFamily 2 ([] : List (Fin (0 - 1) × Bool)) := by
  rw [ofFamily_line_pos_kink, ofFamily_line_sphere]
  norm_num

end Line

section Vec

variable (k : Type u) [Field k] [Fintype (SimpleClass (FGModuleCat.{u} k))]

/-- Value. For the category of finite-dimensional vector spaces with the trivial twist, the sum
`Δ = ∑_i θ_i⁻¹ (dim V_i)²` is `1`. -/
theorem gaussSumInv_fgModuleCat :
    gaussSumInv k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      (fun a : SimpleClass (FGModuleCat.{u} k) => a.out) = 1 := by
  have := fgModuleCatSimpleClassUnique k
  rw [gaussSumInv, Fintype.sum_eq_single default fun a ha => absurd (Subsingleton.elim a _) ha,
    twistScalar, fgModuleCat_endScalar_refl_app k _ (id_nonzero _), ribbonScalarDim,
    fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_simpleClass_out]
  simp

variable [HasBiproduct fun a : SimpleClass (FGModuleCat.{u} k) => a.out]

/-- Value. For the category of finite-dimensional vector spaces with the trivial twist, the
sum over the colourings of the invariants of a closed braid is `1`, whatever the braid word. -/
theorem kirbySum_fgModuleCat {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    kirbySum k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
      (fun a : SimpleClass (FGModuleCat.{u} k) => a.out) w = 1 := by
  have := fgModuleCatSimpleClassUnique k
  have hX := fgModuleCat_finrank_biproduct_simpleClass k
  rw [kirbySum, Fintype.sum_eq_single (fun _ => default) fun col _ =>
    absurd (Subsingleton.elim col _) ‹_›]
  rw [colouredTrace_of_unique_of_braiding_eq_id _ _ (fgModuleCat_braiding_eq_id k _ hX),
    fgModuleCat_endScalar_ribbonDim_refl, fgModuleCat_finrank_tensorPow, hX, one_pow,
    Nat.cast_one, mul_one]
  refine Finset.prod_eq_one fun c _ => ?_
  rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl,
    fgModuleCat_finrank_simpleClass_out, Nat.cast_one]

/-- Value. For the category of finite-dimensional vector spaces with the trivial twist and a
scalar `D`, the value of a braid word whose closure has `m` components and linking matrix of
signature `σ` is `D ^ (-σ - m - 1)`. -/
theorem braidClosureValue_fgModuleCat (D : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k (Iso.refl (𝟭 (FGModuleCat.{u} k))) D w =
        D ^ (-signature w - (Fintype.card (Component w) : ℤ) - 1) := by
  rw [braidClosureValue, ofFamily, gaussSumInv_fgModuleCat, kirbySum_fgModuleCat, one_zpow,
    one_mul, mul_one]

/-- Value. For the category of finite-dimensional vector spaces with the trivial twist and
`D = 1`, a square root of its dimension `1`, the value of every braid word is `1`. -/
theorem braidClosureValue_fgModuleCat_one {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1 w = 1 := by
  rw [braidClosureValue_fgModuleCat, one_zpow]

/-- Value. For the category of finite-dimensional vector spaces with the trivial twist, the
value of every braid word is a positive power of `D⁻¹`: the signature of a matrix is at least
minus its size. -/
theorem braidClosureValue_fgModuleCat_exists_nat (D : k) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    ∃ m : ℕ, braidClosureValue k (Iso.refl (𝟭 (FGModuleCat.{u} k))) D w = D⁻¹ ^ (m + 1) := by
  have h := Matrix.neg_card_le_signature ((linkingMatrix w).map (Int.cast : ℤ → ℝ))
  refine ⟨(signature w + Fintype.card (Component w)).toNat, ?_⟩
  rw [braidClosureValue_fgModuleCat, ← zpow_natCast, inv_zpow', Nat.cast_add, Nat.cast_one,
    Int.toNat_of_nonneg (by unfold signature; omega)]
  congr 1
  ring

end Vec

section VecG

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]
  (ζ : mulAbelianCocycles₃ G kˣ) (D : k)

/-- The endomorphisms of a one-dimensional graded vector space are the scalars. -/
theorem bijective_algebraMap_end_single (g : G) :
    Function.Bijective
      (algebraMap k (End (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g))) :=
  (VecG.singleEndEquiv (ω := mulAbelianCocycles₃.toCocycle ζ) g).symm.bijective

variable [Fintype G]

/-- Value. For graded vector spaces with the braiding `c` of an abelian 3-cocycle and the
family of the lines `δ_g`, the unknot with framing `0` has value `D⁻² |G|`. -/
theorem ofFamily_vecG_unknot :
    ofFamily k (VecG.twist ζ)
        (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D
        ([] : List (Fin (1 - 1) × Bool)) = D⁻¹ ^ 2 * Fintype.card G := by
  rw [ofFamily_unknot k _ _ D (VecG.isTwist_twist ζ)]
  simp [VecG.ribbonScalarDim_twist_single]

/-- Value. For graded vector spaces with the braiding `c` of an abelian 3-cocycle and the
family of the lines `δ_g`, the unknot with framing `1` has value
`(∑_g (c g g)⁻¹) D⁻³ ∑_g c g g`. -/
theorem ofFamily_vecG_pos_kink :
    ofFamily k (VecG.twist ζ)
        (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D
        [((0 : Fin (2 - 1)), true)] =
      (∑ g, (((ζ.1.2 g g)⁻¹ : kˣ) : k)) * D⁻¹ ^ 3 * ∑ g, ((ζ.1.2 g g : kˣ) : k) := by
  rw [ofFamily_pos_kink k _ _ D (VecG.isTwist_twist ζ) VecG.unit_end
    (bijective_algebraMap_end_single ζ)]
  simp [VecG.twistScalar_twist_single, VecG.ribbonScalarDim_twist_single]

/-- Value. For graded vector spaces with the braiding `c` of an abelian 3-cocycle and the
family of the lines `δ_g`, the unknot with framing `-1` has value
`(∑_g (c g g)⁻¹)⁻¹ D⁻¹ ∑_g (c g g)⁻¹`. -/
theorem ofFamily_vecG_neg_kink :
    ofFamily k (VecG.twist ζ)
        (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D
        [((0 : Fin (2 - 1)), false)] =
      (∑ g, (((ζ.1.2 g g)⁻¹ : kˣ) : k))⁻¹ * D⁻¹ * ∑ g, (((ζ.1.2 g g)⁻¹ : kˣ) : k) := by
  rw [ofFamily_neg_kink k _ _ D (VecG.isRibbon_twist ζ) VecG.unit_end
    (bijective_algebraMap_end_single ζ)]
  simp [VecG.twistScalar_twist_single, VecG.ribbonScalarDim_twist_single]

/-- Value. For graded vector spaces with the braiding `c` of an abelian 3-cocycle and the
family of the lines `δ_g`, the Hopf link with framings `0` has value
`D⁻³ ∑_{g,h} c g h * c h g`. -/
theorem ofFamily_vecG_hopf :
    ofFamily k (VecG.twist ζ)
        (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D
        [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] =
      D⁻¹ ^ 3 * ∑ g, ∑ h, ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) := by
  rw [ofFamily_hopf]
  congr 1
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  rw [VecG.ribbonScalarDim_twist_single, VecG.ribbonScalarDim_twist_single,
    VecG.sPairing_twist_single, endScalar_smul_id k (VecG.id_unit_ne_zero _)]
  simp

/-- Independence of the representatives, for graded vector spaces with the braiding of an
abelian 3-cocycle: the value of a braid word is the normalised sum computed with the family of
the lines `δ_g`. -/
theorem braidClosureValue_vecG
    [Fintype (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ)))] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k (VecG.twist ζ) D w = ofFamily k (VecG.twist ζ)
      (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D w :=
  braidClosureValue_eq_ofFamily k _ _ D (fun _ _ h => VecG.single_iso_iff.1 h) (fun X _ => by
    obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
    exact ⟨X.deg i, ⟨(asIso (VecG.incl X i)).symm⟩⟩) w

end VecG

section VecGOneComponent

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The tensor powers of the line `δ_g` have dimension `1`. -/
theorem endScalar_ribbonDim_tensorPow_single (g : G) (n : ℕ) :
    endScalar k (ribbonDim (VecG.twist ζ)
      (BraidRep.tensorPow (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) n)) = 1 := by
  induction n with
  | zero =>
    change endScalar k (ribbonDim (VecG.twist ζ) (𝟙_ _)) = 1
    rw [ribbonDim_unit _ (VecG.isTwist_twist ζ).app_unit]
    exact endScalar_id k (VecG.id_unit_ne_zero _)
  | succ n ih =>
    change endScalar k (ribbonDim (VecG.twist ζ) (_ ⊗ _)) = 1
    rw [ribbonDim_tensor (VecG.isTwist_twist ζ), endScalar_comp VecG.unit_end, ih, mul_one]
    exact VecG.ribbonScalarDim_twist_single ζ g

variable [Fintype G]

/-- Value. For graded vector spaces with the braiding `c` of an abelian 3-cocycle and the
family of the lines `δ_g`, a closed braid with one component, coloured by the Kirby colour, has
invariant the sum over `g` of the product of the scalars of the letters of the word: `c g g`
for a generator and `(c g g)⁻¹` for the inverse of a generator. -/
theorem kirbySum_vecG_of_forall_mk_eq {n : ℕ} (w : List (Fin (n - 1) × Bool)) (a₀ : Fin n)
    (h : ∀ a, Component.mk w a = Component.mk w a₀) :
    kirbySum k (VecG.twist ζ) (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) w =
      ∑ g, (((w.map fun l => if l.2 then ζ.1.2 g g else (ζ.1.2 g g)⁻¹).prod : kˣ) : k) := by
  let _ : Unique (Component w) :=
    { default := Component.mk w a₀
      uniq := fun c => by
        obtain ⟨a, rfl⟩ := Component.mk_surjective w c
        exact h a }
  have hu : ∀ (u : kˣ) (w' : List (Fin (n - 1) × Bool)),
      (w'.map fun l => if l.2 then (u : k) else (u : k)⁻¹).prod =
        (((w'.map fun l => if l.2 then u else u⁻¹).prod : kˣ) : k) := fun u w' => by
    induction w' with
    | nil => simp
    | cons l w' ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Units.val_mul, ih]
      by_cases hl : l.2 <;> simp [hl]
  unfold kirbySum
  refine Fintype.sum_equiv (Equiv.funUnique _ G) _ _ fun col => ?_
  have hcol : col = fun _ => col default := funext fun c => by rw [Unique.eq_default c]
  rw [Fintype.prod_unique, VecG.ribbonScalarDim_twist_single, one_mul, hcol,
    colouredTrace_const_of_braiding_eq_smul _ _ k _ (Units.ne_zero _)
      (VecG.braiding_single_self ζ _), endScalar_smul VecG.unit_end]
  change _ * endScalar k (ribbonDim _ _) = _
  rw [endScalar_ribbonDim_tensorPow_single, mul_one]
  exact hu _ w

end VecGOneComponent

section Semion

/-- The number `17` is prime. -/
local instance fact_prime_seventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- In `ZMod 17` the inverse of `6` is `3`. -/
theorem six_inv : (6 : ZMod 17)⁻¹ = 3 := inv_eq_of_mul_eq_one_right (by decide)

/-- The generator of the group with two elements. -/
def semionGen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The square root `4` of `-1` in the units of `ZMod 17`. -/
def semionImag : (ZMod 17)ˣ := ⟨4, 13, by decide, by decide⟩

/-- The abelian 3-cocycle of the semion over `ZMod 17`: associator scalar `-1` on the triple of
generators, and braiding scalar the square root `4` of `-1` on the pair of generators. -/
def semion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 17)ˣ :=
  ⟨(fun a b c => if a = semionGen ∧ b = semionGen ∧ c = semionGen then -1 else 1,
    fun a b => if a = semionGen ∧ b = semionGen then semionImag else 1), by
    change IsAbelianMulCocycle₃ _ _
    unfold IsAbelianMulCocycle₃ IsMulCocycle₃B
    decide⟩

/-- Example. The semion category over `ZMod 17` is modular. -/
theorem isModular_semion : IsModular (ZMod 17) (VecG.twist semion) := by
  rw [VecG.isModular_twist_iff]
  decide

/-- Example. In the semion category over `ZMod 17` the scalar `D = 6` is a square root of the
dimension `2` of the category. -/
theorem six_sq_eq_premodularDim_semion :
    (6 : ZMod 17) ^ 2 = premodularDim (ZMod 17) (VecG.twist semion) := by
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  decide

/-- Value. In the semion category with `D = 6`, the empty link, which presents the 3-sphere,
has value `D⁻¹ = 3`. -/
theorem ofFamily_semion_sphere :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      ([] : List (Fin (0 - 1) × Bool)) = 3 := by
  rw [ofFamily_sphere _ _ _ _ (VecG.isTwist_twist semion) (VecG.id_unit_ne_zero _)]
  exact six_inv

/-- Value. In the semion category with `D = 6`, the unknot with framing `0`, which presents the
product of the 2-sphere and the circle, has value `1`. -/
theorem ofFamily_semion_unknot :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      ([] : List (Fin (1 - 1) × Bool)) = 1 := by
  rw [ofFamily_vecG_unknot, six_inv]
  decide

/-- Value. In the semion category with `D = 6`, the unknot with framing `1`, which presents
the 3-sphere, has the value `3` of the empty link: `(1 - 4) * 6⁻³ * (1 + 4) = 3`. -/
theorem ofFamily_semion_pos_kink :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      [((0 : Fin (2 - 1)), true)] = 3 := by
  rw [ofFamily_vecG_pos_kink, six_inv]
  decide

/-- Value. In the semion category with `D = 6`, the unknot with framing `-1`, which presents
the 3-sphere, has the value `3` of the empty link: `(1 - 4)⁻¹ * 6⁻¹ * (1 - 4) = 3`. -/
theorem ofFamily_semion_neg_kink :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      [((0 : Fin (2 - 1)), false)] = 3 := by
  rw [ofFamily_vecG_neg_kink, six_inv, mul_right_comm, inv_mul_cancel₀, one_mul]
  decide

/-- Value. In the semion category with `D = 6`, the Hopf link with framings `0`, which
presents the 3-sphere, has the value `3` of the empty link: `6⁻³ * (1 + 1 + 1 - 1) = 3`. -/
theorem ofFamily_semion_hopf :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] = 3 := by
  rw [ofFamily_vecG_hopf, six_inv]
  decide

variable [Fintype (SimpleClass (VecG (ZMod 17) (mulAbelianCocycles₃.toCocycle semion)))]

/-- Value. In the semion category with `D = 6`, the empty link, which presents the 3-sphere,
has the value `D⁻¹ = 3`. -/
theorem braidClosureValue_semion_sphere :
    braidClosureValue (ZMod 17) (VecG.twist semion) 6 ([] : List (Fin (0 - 1) × Bool)) = 3 :=
  (braidClosureValue_vecG semion 6 _).trans ofFamily_semion_sphere

/-- Value. In the semion category with `D = 6`, the unknot with framing `0`, which presents the
product of the 2-sphere and the circle, has the value `1`. -/
theorem braidClosureValue_semion_unknot :
    braidClosureValue (ZMod 17) (VecG.twist semion) 6 ([] : List (Fin (1 - 1) × Bool)) = 1 :=
  (braidClosureValue_vecG semion 6 _).trans ofFamily_semion_unknot

/-- Value. In the semion category with `D = 6`, the unknot with framing `1`, which presents
the 3-sphere, has the value `3` of the empty link. -/
theorem braidClosureValue_semion_pos_kink :
    braidClosureValue (ZMod 17) (VecG.twist semion) 6 [((0 : Fin (2 - 1)), true)] = 3 :=
  (braidClosureValue_vecG semion 6 _).trans ofFamily_semion_pos_kink

/-- Value. In the semion category with `D = 6`, the unknot with framing `-1`, which presents
the 3-sphere, has the value `3` of the empty link. -/
theorem braidClosureValue_semion_neg_kink :
    braidClosureValue (ZMod 17) (VecG.twist semion) 6 [((0 : Fin (2 - 1)), false)] = 3 :=
  (braidClosureValue_vecG semion 6 _).trans ofFamily_semion_neg_kink

/-- Value. In the semion category with `D = 6`, the Hopf link with framings `0`, which
presents the 3-sphere, has the value `3` of the empty link. -/
theorem braidClosureValue_semion_hopf :
    braidClosureValue (ZMod 17) (VecG.twist semion) 6
      [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] = 3 :=
  (braidClosureValue_vecG semion 6 _).trans ofFamily_semion_hopf

/-- Non-example. In the semion category the value is not the bare sum over the colourings: on
the empty link the latter is `1`, and the value is `3`. -/
theorem braidClosureValue_semion_sphere_ne_one :
    braidClosureValue (ZMod 17) (VecG.twist semion) 6 ([] : List (Fin (0 - 1) × Bool)) ≠ 1 := by
  rw [braidClosureValue_semion_sphere]
  decide

end Semion

section SemionStaircase

attribute [local instance] fact_prime_seventeen

/-- The closure of the word `σ₀ σ₁ σ₂ σ₃` on five strands, or of the word of the inverses of
its letters, has one component. -/
theorem card_component_staircase (b : Bool) :
    Fintype.card (Component ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool))) =
      1 := by
  revert b
  decide

/-- Value. The linking matrix of the closure of the word `σ₀ σ₁ σ₂ σ₃` on five strands, the
unknot with framing `4`, has signature `1`, and that of the word of the inverses of its letters,
the unknot with framing `-4`, has signature `-1`. -/
theorem signature_staircase (b : Bool) :
    signature ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) =
      if b then 1 else -1 := by
  have : Subsingleton (Component ([(0, b), (1, b), (2, b), (3, b)] :
      List (Fin (5 - 1) × Bool))) := ⟨fun c d => by
    obtain ⟨a, rfl⟩ := Component.mk_surjective _ c
    obtain ⟨a', rfl⟩ := Component.mk_surjective _ d
    exact Braid.component_staircase_eq b a a'⟩
  unfold signature
  rw [Matrix.signature_map_intCast_of_subsingleton _ (Component.mk _ 0),
    Braid.linkingMatrix_staircase]
  cases b <;> rfl

/-- Value. In the semion category the sum `Δ` is `1 + 4⁻¹ = 14`. -/
theorem gaussSumInv_single_semion :
    gaussSumInv (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) = 14 := by
  unfold gaussSumInv
  simp only [VecG.twistScalar_twist_single, VecG.ribbonScalarDim_twist_single,
    ← Units.val_inv_eq_inv_val]
  decide

/-- Value. In the semion category, the unknot with framing `4` or `-4`, coloured by the Kirby
colour, has invariant `1 + 4 ^ 4 = 1 + 4 ^ (-4) = 2`. -/
theorem kirbySum_semion_staircase (b : Bool) :
    kirbySum (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g)
      ([(0, b), (1, b), (2, b), (3, b)] : List (Fin (5 - 1) × Bool)) = 2 := by
  rw [kirbySum_vecG_of_forall_mk_eq semion _ 0 fun a => Braid.component_staircase_eq b a 0]
  revert b
  decide

/-- Value. In the semion category with `D = 6`, the word `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five
strands, whose closure is the unknot with framing `-4`, has value `14⁻¹ * 6⁻¹ * 2 = 15`. -/
theorem ofFamily_semion_staircase_inv :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      ([(0, false), (1, false), (2, false), (3, false)] : List (Fin (5 - 1) × Bool)) = 15 := by
  have h14 : (14 : ZMod 17)⁻¹ = 11 := inv_eq_of_mul_eq_one_right (by decide)
  have he : -(-1 : ℤ) - ((1 : ℕ) : ℤ) - 1 = -1 := by norm_num
  unfold ofFamily
  rw [signature_staircase, card_component_staircase, gaussSumInv_single_semion,
    kirbySum_semion_staircase, if_neg Bool.false_ne_true, he, zpow_neg_one, h14, zpow_neg_one,
    six_inv]
  decide

/-- Value. In the semion category with `D = 6`, the mirror word `σ₀ σ₁ σ₂ σ₃` on five strands,
whose closure is the unknot with framing `4`, has value `14 * 6⁻³ * 2 = 8`. -/
theorem ofFamily_semion_staircase :
    ofFamily (ZMod 17) (VecG.twist semion)
      (fun g => VecG.single (ZMod 17) (mulAbelianCocycles₃.toCocycle semion) g) 6
      ([(0, true), (1, true), (2, true), (3, true)] : List (Fin (5 - 1) × Bool)) = 8 := by
  have he : -(1 : ℤ) - ((1 : ℕ) : ℤ) - 1 = -((3 : ℕ) : ℤ) := by norm_num
  unfold ofFamily
  rw [signature_staircase, card_component_staircase, gaussSumInv_single_semion,
    kirbySum_semion_staircase, if_pos rfl, he, zpow_one, zpow_neg, zpow_natCast, ← inv_pow,
    six_inv]
  decide

end SemionStaircase

open scoped Manifold ContDiff

section Relation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (D : k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section General

variable [IsManifold I 1 M] {o : Manifold.Orientation I M} {z : k}

variable {k θ D}

/-- Property. A category that gives an invariant is modular. -/
theorem IsInvariant.isModular (h : IsInvariant k θ D M o z) : IsModular k θ :=
  h.1.1

/-- Property. The simple objects of a category that gives an invariant have only the scalars as
endomorphisms: the twist of each of them is a scalar. -/
theorem IsInvariant.isSimpleObject_of_simple (h : IsInvariant k θ D M o z) (X : C)
    (hX : Simple X) : IsSimpleObject k X :=
  h.1.2 X hX

/-- Property. In a category that gives an invariant, the twist of a simple object `X` is the
scalar `twistScalar k θ X` times the identity of `X`, for no other scalar. -/
theorem IsInvariant.twistScalar_smul_id (h : IsInvariant k θ D M o z) (X : C) (hX : Simple X) :
    twistScalar k θ X • 𝟙 X = θ.hom.app X ∧
      ∀ a : k, a • 𝟙 X = θ.hom.app X → a = twistScalar k θ X := by
  have hb := h.isSimpleObject_of_simple X hX
  have ha : twistScalar k θ X • 𝟙 X = θ.hom.app X := endScalar_smul_id_eq hb (θ.hom.app X)
  exact ⟨ha, fun b hb' =>
    smul_id_injective k (id_ne_zero_of_bijective_algebraMap hb) (hb'.trans ha.symm)⟩

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Schur's lemma. Over an algebraically closed field every simple object of a fusion category
has only the scalars as endomorphisms, so the condition on the simple objects in the relation
always holds there: the relation is then that of the sources. -/
theorem isSimpleObject_of_simple_of_isAlgClosed [IsAlgClosed k] [IsFusion k C] (X : C)
    (hX : Simple X) : IsSimpleObject k X := by
  have := IsLocallyFinite.hasKernels (k := k) (C := C)
  have := IsLocallyFinite.finite_hom (k := k) X X
  exact bijective_algebraMap_end_of_simple k X

/-- Property. The scalar `D` of an invariant is a square root of the dimension of the
category. -/
theorem IsInvariant.sq_eq (h : IsInvariant k θ D M o z) : D ^ 2 = premodularDim k θ :=
  h.2.1

/-- Property. A manifold that has an invariant has dimension 3. -/
theorem IsInvariant.finrank_eq (h : IsInvariant k θ D M o z) : Module.finrank ℝ E = 3 :=
  h.2.2.1

/-- Property. A manifold that has an invariant is compact. -/
theorem IsInvariant.compactSpace (h : IsInvariant k θ D M o z) : CompactSpace M :=
  h.2.2.2.1

/-- Property. The connected components of a manifold that has an invariant are open. -/
theorem IsInvariant.isOpen_connectedComponent (h : IsInvariant k θ D M o z) (x : M) :
    IsOpen (connectedComponent x) := by
  obtain ⟨-, -, -, -, τ, hτ, -⟩ := h
  obtain ⟨U, hU, -⟩ := hτ (ConnectedComponents.mk x)
  rw [← connectedComponents_preimage_singleton, ← hU]
  exact U.isOpen

/-- Property. A manifold that has an invariant has finitely many connected components, so the
product over the components is a finite product: no manifold with infinitely many components
has an invariant. -/
theorem IsInvariant.finite_connectedComponents (h : IsInvariant k θ D M o z) :
    Finite (ConnectedComponents M) := by
  have := h.compactSpace
  have hopen : ∀ c : ConnectedComponents M, IsOpen (ConnectedComponents.mk ⁻¹' {c}) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact h.isOpen_connectedComponent x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : ConnectedComponents M => ConnectedComponents.mk ⁻¹' {c}) hopen
    (fun x _ => Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩)
  refine Set.finite_univ_iff.1 (t.finite_toSet.subset fun c _ => ?_)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨c', hc', hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact (show ConnectedComponents.mk x = c' from hx) ▸ hc'

/-- Property. Every connected component of a manifold that has an invariant is compact. -/
theorem IsInvariant.isCompact_connectedComponent (h : IsInvariant k θ D M o z) (x : M) :
    IsCompact (connectedComponent x) :=
  have := h.compactSpace
  isClosed_connectedComponent.isCompact

variable (k θ D)

/-- Value. The empty manifold of dimension 3 has the invariant `1`, the empty product, and no
other, for every modular category and every square root `D` of its dimension. -/
theorem isInvariant_iff_of_isEmpty [IsEmpty M] (o : Manifold.Orientation I M) (z : k) :
    IsInvariant k θ D M o z ↔
      (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
        D ^ 2 = premodularDim k θ ∧ Module.finrank ℝ E = 3 ∧ z = 1 := by
  have : IsEmpty (ConnectedComponents M) :=
    ⟨fun c => c.exists_rep.elim fun x _ => isEmptyElim x⟩
  constructor
  · rintro ⟨hθ, hD, hE, -, τ, -, rfl⟩
    exact ⟨hθ, hD, hE, finprod_of_isEmpty τ⟩
  · rintro ⟨hθ, hD, hE, rfl⟩
    exact ⟨hθ, hD, hE, inferInstance, fun _ => 1, fun c => isEmptyElim c,
      (finprod_of_isEmpty _).symm⟩

variable {k θ D}

/-- Non-example. Euclidean 3-space, which is not compact, has no invariant. -/
theorem not_isInvariant_euclideanSpace (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsInvariant k θ D (EuclideanSpace ℝ (Fin 3)) o z := fun h =>
  have := h.compactSpace
  not_compactSpace_iff.2 inferInstance this

/-- Non-example. A category with infinitely many classes of simple objects is not modular and
gives no invariant. -/
theorem not_isInvariant_of_infinite [Infinite (SimpleClass C)] : ¬ IsInvariant k θ D M o z :=
  fun h => not_finite_iff_infinite.2 ‹_› h.isModular.2.1

/-- Non-example. A symmetric category with two simple objects that are not isomorphic, taken
with the trivial twist, is not modular, so it gives no invariant: the S-matrix of a symmetric
category has rank one. -/
theorem not_isInvariant_refl_of_symmetric {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
    {a b : SimpleClass C} (hab : a ≠ b) : ¬ IsInvariant k (Iso.refl (𝟭 C)) D M o z := fun h => by
  obtain ⟨hfin, hnd⟩ := h.isModular.2
  exact not_nondegenerate_sPairing_refl_of_symmetric k h.isModular.1.1.unit_end hab hnd

end General

section Connected

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : k}

variable {k θ D}

/-- The value of a surgery presentation passes to oriented manifolds related by an
orientation-preserving diffeomorphism. -/
theorem IsInvariant.IsSurgeryValue.of_diffeomorphic {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (h : IsInvariant.IsSurgeryValue k θ D M o z)
    (hd : o.Diffeomorphic o') : IsInvariant.IsSurgeryValue k θ D M' o' z := by
  obtain ⟨n, w, hw, hz⟩ := h
  exact ⟨n, w, hw.of_diffeomorphic hd, hz⟩

/-- An open subset that is the whole manifold, with the restricted orientation, is related to
the manifold by an orientation-preserving diffeomorphism, the inclusion. -/
theorem restrictOpens_diffeomorphic (o : Manifold.Orientation I M) (U : TopologicalSpace.Opens M)
    (hU : (U : Set M) = Set.univ) : (o.restrictOpens U).Diffeomorphic o := by
  have hbij : Function.Bijective (Subtype.val : U → M) :=
    ⟨Subtype.val_injective, fun x => ⟨⟨x, by
      have : x ∈ (U : Set M) := hU ▸ Set.mem_univ x
      exact this⟩, rfl⟩⟩
  exact ⟨(Manifold.isLocalDiffeomorph_subtype_val U).diffeomorphOfBijective hbij,
    o.restrictOpens_preserves U⟩

variable (k θ D)

/-- The connected case gives the surgery invariant of the sources back.  On a connected manifold
the product has one factor: `z` is the invariant of `(M, o)` exactly when the category is
modular, `D ^ 2` is its dimension, and `z` is the value of a braid word whose closure presents
`(M, o)` by surgery on the 3-sphere. -/
theorem isInvariant_iff_of_connectedSpace [ConnectedSpace M] (o : Manifold.Orientation I M)
    (z : k) :
    IsInvariant k θ D M o z ↔ (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
      D ^ 2 = premodularDim k θ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        ∃ (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
          z = braidClosureValue k θ D w := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let _ : Unique (ConnectedComponents M) := uniqueOfSubsingleton (ConnectedComponents.mk x₀)
  have hpre : ∀ c : ConnectedComponents M,
      ConnectedComponents.mk ⁻¹' {c} = (Set.univ : Set M) := fun c =>
    Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
  constructor
  · rintro ⟨hθ, hD, -, -, τ, hτ, rfl⟩
    obtain ⟨U, hU, hinv⟩ := hτ default
    rw [finprod_unique]
    exact ⟨hθ, hD, hinv.of_diffeomorphic (restrictOpens_diffeomorphic o U (hU.trans (hpre _)))⟩
  · rintro ⟨hθ, hD, n, w, hw, hz⟩
    have hs : IsInvariant.IsSurgeryValue k θ D M o z := ⟨n, w, hw, hz⟩
    exact ⟨hθ, hD, hw.finrank_eq, hw.compactSpace, fun _ => z, fun c => ⟨⊤, (hpre c).symm,
      hs.of_diffeomorphic (restrictOpens_diffeomorphic o ⊤ rfl).symm⟩,
      (finprod_unique fun _ : ConnectedComponents M => z).symm⟩

variable {k θ D}

/-- Every surgery presentation gives a value of the relation: if `(M, o)` is obtained by surgery
along the closure of a braid word `w`, then the value of `w` is an invariant of `(M, o)`. -/
theorem IsInvariant.of_isClosureSurgery [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsClosureSurgery w M o) :
    IsInvariant k θ D M o (braidClosureValue k θ D w) := by
  have := hw.connectedSpace
  exact (isInvariant_iff_of_connectedSpace k θ D o _).2
    ⟨⟨hθ, hS⟩, hD, n, w, hw, ‹_›, ‹_›, rfl⟩

/-- Independence of the representatives. Let `V` be a finite family of simple objects, pairwise
non-isomorphic, that contains an isomorphic copy of every simple object.  Then `z` is the
invariant of the connected manifold `(M, o)` exactly when the category is modular, `D ^ 2` is
its dimension, and `z` is the value, computed with the family `V`, of a braid word that
presents `(M, o)`. -/
theorem isInvariant_iff_of_complete [ConnectedSpace M] [HasFiniteBiproducts C] {J : Type*}
    [Fintype J] (V : J → C) [∀ j, Simple (V j)] (hinj : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ V i)) :
    IsInvariant k θ D M o z ↔ (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
      D ^ 2 = premodularDim k θ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosureSurgery w M o ∧ z = ofFamily k θ V D w := by
  have key : ∀ (_ : Fintype (SimpleClass C)) {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      ofFamily k θ V D w = braidClosureValue k θ D w := fun _ _ w =>
    (braidClosureValue_eq_ofFamily k θ V D hinj hsurj w).symm
  rw [isInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨hθ, hD, n, w, hw, hfin, -, rfl⟩
    exact ⟨hθ, hD, n, w, hw, (key hfin w).symm⟩
  · rintro ⟨hθ, hD, n, w, hw, rfl⟩
    have := SimpleClass.finite_of_complete V hinj hsurj
    exact ⟨hθ, hD, n, w, hw, Fintype.ofFinite _, inferInstance, key _ w⟩

variable (k θ D)

/-- The 3-sphere is connected. -/
theorem connectedSpace_sphere_three :
    ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)

/-- Example. The 3-sphere with its standard orientation, presented by the empty link, has the
invariant `D⁻¹`, for every modular category and every square root `D` of its dimension. -/
theorem isInvariant_sphere (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) :
    IsInvariant k θ D (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) D⁻¹ := by
  have hF := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isClosureSurgery hθ hS hD Braid.isClosureSurgery_nil_sphere
  rwa [braidClosureValue, ofFamily_sphere k θ _ D hθ.1.2.1
    (id_ne_zero_of_bijective_algebraMap hF.unit_end)] at h

/-- Example. The invariant depends on the square root of the dimension: computed with `-D` in
place of `D`, the 3-sphere has the invariant `-D⁻¹`. -/
theorem isInvariant_sphere_neg (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    IsInvariant k θ (-D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3) (-D⁻¹) := by
  have h := isInvariant_sphere k θ (-D) hθ hS (by rw [neg_sq, hD])
  rwa [inv_neg] at h

/-- Example. The product `S¹ × S²`, with any orientation, is presented by the unknot with
framing `0`, and its invariant is `1`, for every modular category and every invertible square
root `D` of its dimension: the dimensions of the colours enter, the sum over the colourings
being `∑_a (dim V_a)² = D²`. -/
theorem isInvariant_circle_prod_sphere (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ)
    (hD0 : D ≠ 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsInvariant k θ D (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 1 := by
  have hF := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isClosureSurgery hθ hS hD
    (Braid.isClosureSurgery_nil_circle_prod_sphere o)
  rwa [braidClosureValue, ofFamily_unknot_eq_one k θ _ D hθ.1.2.1
    (by rw [hD, hθ.1.premodularDim_eq_sum k]) hD0] at h

variable {k θ D}

/-- Value (the unknot with framing `0`). For a modular category and an invertible square root
`D` of its dimension, an oriented manifold presented by the unknot with framing `0` has the
invariant `1`: the sum over the colours of the squares of their dimensions is `D²`. -/
theorem isInvariant_of_isClosureSurgery_unknot (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (hD0 : D ≠ 0)
    (hw : Braid.IsClosureSurgery ([] : List (Fin (1 - 1) × Bool)) M o) :
    IsInvariant k θ D M o 1 := by
  have hF := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isClosureSurgery hθ hS hD hw
  rwa [braidClosureValue, ofFamily_unknot_eq_one k θ _ D hθ.1.2.1
    (by rw [hD, hθ.1.premodularDim_eq_sum k]) hD0] at h

/-- Value (the first Kirby move). For a modular category over an algebraically closed field
and a square root `D` of its dimension, an oriented manifold presented by the unknot with
framing `1` has the invariant `D⁻¹` of the 3-sphere: the twists of the colours enter through
the kink and their inverses through `Δ`, and the product of the two Gauss sums is `D²`. -/
theorem isInvariant_of_isClosureSurgery_pos_kink [IsAlgClosed k] (hθ : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ)
    (hw : Braid.IsClosureSurgery ([(0, true)] : List (Fin (2 - 1) × Bool)) M o) :
    IsInvariant k θ D M o D⁻¹ := by
  have hF := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isClosureSurgery hθ isSimpleObject_of_simple_of_isAlgClosed hD hw
  rwa [braidClosureValue_pos_kink_of_isModular k hθ hD] at h

/-- Value (the Hopf link). For a modular category over an algebraically closed field and a
square root `D` of its dimension, an oriented manifold presented by the Hopf link with framings
`0` has the invariant `D⁻¹` of the 3-sphere: the double braidings of the colours enter, and the
S-matrix kills the Kirby colour except on the unit object. -/
theorem isInvariant_of_isClosureSurgery_hopf [IsAlgClosed k] (hθ : IsModular k θ)
    (hD : D ^ 2 = premodularDim k θ)
    (hw : Braid.IsClosureSurgery ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) M o) :
    IsInvariant k θ D M o D⁻¹ := by
  have hF := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  have := IsLocallyFinite.hasFiniteBiproducts (k := k) (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have h := IsInvariant.of_isClosureSurgery hθ isSimpleObject_of_simple_of_isAlgClosed hD hw
  rwa [braidClosureValue_hopf_of_isModular k hθ hD] at h

/-- Reversing the orientation (a value).  If the oriented manifold `(M, o)` is obtained by
surgery along the closure of the braid word `w`, then the value of the mirror word, in which
every letter is replaced by its inverse, is an invariant of `M` with the opposite orientation:
`M` with the opposite orientation is obtained by surgery along the mirror image of the closure
of `w`, with the opposite framings. -/
theorem isInvariant_neg_of_isClosureSurgery [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : Braid.IsClosureSurgery w M o) :
    IsInvariant k θ D M (-o) (braidClosureValue k θ D (w.map fun a => (a.1, !a.2))) :=
  IsInvariant.of_isClosureSurgery hθ hS hD hw.mirror

/-- Reversing the orientation.  The orientation of the manifold enters the relation through the
surgery presentations, and reversing it replaces every presentation by its mirror image: on a
connected manifold, `z` is the invariant of `M` with the opposite orientation exactly when the
category is modular, `D ^ 2` is its dimension, and `z` is the value of the mirror word of a
braid word whose closure presents `(M, o)`. -/
theorem isInvariant_neg_iff_exists_mirror [ConnectedSpace M] (o : Manifold.Orientation I M)
    (z : k) :
    IsInvariant k θ D M (-o) z ↔ (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
      D ^ 2 = premodularDim k θ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        ∃ (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
          z = braidClosureValue k θ D (w.map fun a => (a.1, !a.2)) := by
  have hmm : ∀ {n : ℕ} (w : List (Fin (n - 1) × Bool)),
      (w.map fun a => (a.1, !a.2)).map (fun a => (a.1, !a.2)) = w := fun w => by
    simp [List.map_map, Function.comp_def]
  rw [isInvariant_iff_of_connectedSpace k θ D (-o) z]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, w, hw, i₁, i₂, rfl⟩
    refine ⟨n, w.map fun a => (a.1, !a.2), ?_, i₁, i₂, by rw [hmm]⟩
    have h := hw.mirror
    rwa [Manifold.Orientation.neg_neg] at h
  · rintro ⟨n, w, hw, i₁, i₂, rfl⟩
    exact ⟨n, _, hw.mirror, i₁, i₂, rfl⟩

end Connected

section Diffeomorphism

variable [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'} {z : k}

variable {k θ D}

/-- An orientation-preserving diffeomorphism restricts to an orientation-preserving
diffeomorphism from an open subset onto its image, both with the restricted orientations. -/
theorem restrictOpens_diffeomorphic_of_image (f : M ≃ₘ^∞⟮I, I'⟯ M') (hf : o.Preserves o' f)
    (U : TopologicalSpace.Opens M) (U' : TopologicalSpace.Opens M')
    (hU : f '' (U : Set M) = (U' : Set M')) :
    (o.restrictOpens U).Diffeomorphic (o'.restrictOpens U') := by
  have hmem : ∀ u : U, f u ∈ U' := fun u => by
    have h : f u ∈ (U' : Set M') := hU ▸ Set.mem_image_of_mem f u.2
    exact h
  have hmem' : ∀ u' : U', f.symm u' ∈ U := fun u' => by
    have h : (u' : M') ∈ f '' (U : Set M) := hU ▸ u'.2
    obtain ⟨x, hx, hxu⟩ := h
    rw [← hxu, f.symm_apply_apply]
    exact hx
  let g : U ≃ₘ^∞⟮I, I'⟯ U' :=
    { toFun := fun u => ⟨f u, hmem u⟩
      invFun := fun u' => ⟨f.symm u', hmem' u'⟩
      left_inv := fun u => Subtype.ext (f.symm_apply_apply u)
      right_inv := fun u' => Subtype.ext (f.apply_symm_apply u')
      contMDiff_toFun := fun u => (ContMDiffAt.subtypeVal_comp_iff U' _ u).1
        (contMDiffAt_subtype_iff.2 (f.contMDiff (u : M)))
      contMDiff_invFun := fun u' => (ContMDiffAt.subtypeVal_comp_iff U _ u').1
        (contMDiffAt_subtype_iff.2 (f.symm.contMDiff (u' : M'))) }
  refine ⟨g, fun u => ?_⟩
  obtain ⟨A, hA, hAo⟩ := hf (u : M)
  have hgd : MDifferentiableAt I I' g u := g.mdifferentiable (by simp) u
  have hvd : MDifferentiableAt I I (Subtype.val : U → M) u :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hvd' : MDifferentiableAt I' I' (Subtype.val : U' → M') (g u) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hfd : MDifferentiableAt I I' f (u : M) := f.mdifferentiable (by simp) _
  have h1 := mfderiv_comp (I := I) (I' := I') (I'' := I') u hvd' hgd
  have h2 := mfderiv_comp (I := I) (I' := I) (I'' := I') u hfd hvd
  rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
  have hmf : mfderiv I I' g u = mfderiv I I' f (u : M) := by
    have h3 : mfderiv I I' ((Subtype.val : U' → M') ∘ g) u =
        mfderiv I I' (f ∘ (Subtype.val : U → M)) u := rfl
    rw [h1, h2] at h3
    exact h3
  exact ⟨A, fun v => (hA v).trans (by rw [hmf]; rfl), hAo⟩

/-- Invariance. The invariant passes to oriented 3-manifolds related by an
orientation-preserving diffeomorphism; the manifolds need not be connected: the diffeomorphism
matches the components, and the two products are equal. -/
theorem IsInvariant.of_diffeomorphic (h : IsInvariant k θ D M o z) (hd : o.Diffeomorphic o')
    (hE' : Module.finrank ℝ E' = 3) : IsInvariant k θ D M' o' z := by
  obtain ⟨f, hf⟩ := hd
  obtain ⟨hθ, hD, -, hc, τ, hτ, rfl⟩ := h
  have hcomp : CompactSpace M' := f.toHomeomorph.compactSpace
  let φ : ConnectedComponents M' → ConnectedComponents M :=
    f.symm.continuous.connectedComponentsMap
  let ψ : ConnectedComponents M → ConnectedComponents M' := f.continuous.connectedComponentsMap
  have hφψ : ∀ c, φ (ψ c) = c := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (f.symm_apply_apply x)
  have hψφ : ∀ c', ψ (φ c') = c' := fun c' => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c'
    exact congrArg ConnectedComponents.mk (f.apply_symm_apply y)
  refine ⟨hθ, hD, hE', hcomp, fun c' => τ (φ c'), fun c' => ?_, ?_⟩
  · obtain ⟨U, hU, hinv⟩ := hτ (φ c')
    have himg : f '' (U : Set M) = ConnectedComponents.mk ⁻¹' {c'} := by
      rw [hU]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : ConnectedComponents.mk x = φ c' := hx
        have h1 : ψ (ConnectedComponents.mk x) = c' := by rw [hx', hψφ]
        exact h1
      · intro hy
        have hy' : ConnectedComponents.mk y = c' := hy
        refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
        have h1 : φ (ConnectedComponents.mk y) = φ c' := by rw [hy']
        exact h1
    refine ⟨⟨f '' (U : Set M), f.toHomeomorph.isOpenMap _ U.isOpen⟩, himg, ?_⟩
    exact hinv.of_diffeomorphic (restrictOpens_diffeomorphic_of_image f hf U _ rfl)
  · exact (finprod_eq_of_bijective φ
      ⟨fun a b hab => by rw [← hψφ a, ← hψφ b, hab], fun c => ⟨ψ c, hφψ c⟩⟩ fun _ => rfl).symm

end Diffeomorphism

end Relation

section Sum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (D : k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']

omit [ChartedSpace H M] [ChartedSpace H M'] in
/-- In a disjoint union, the connected component of a point of the left summand is the image of
its connected component in the left summand. -/
theorem connectedComponents_mk_preimage_inl (x : M) :
    ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inl x : M ⊕ M')} =
      Sum.inl '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) := by
  rw [connectedComponents_preimage_singleton, connectedComponents_preimage_singleton]
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨y, rfl⟩ := isClopen_range_inl.connectedComponent_subset (Set.mem_range_self x) hp
    refine ⟨y, ?_, rfl⟩
    have hpre : IsPreconnected (Sum.inl ⁻¹' connectedComponent (Sum.inl x : M ⊕ M')) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl
        (isClopen_range_inl.connectedComponent_subset (Set.mem_range_self x))
    exact hpre.subset_connectedComponent (x := x) mem_connectedComponent hp
  · exact (isConnected_connectedComponent.image _
      continuous_inl.continuousOn).isPreconnected.subset_connectedComponent
      (Set.mem_image_of_mem _ mem_connectedComponent)

omit [ChartedSpace H M] [ChartedSpace H M'] in
/-- In a disjoint union, the connected component of a point of the right summand is the image of
its connected component in the right summand. -/
theorem connectedComponents_mk_preimage_inr (x : M') :
    ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inr x : M ⊕ M')} =
      Sum.inr '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) := by
  rw [connectedComponents_preimage_singleton, connectedComponents_preimage_singleton]
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨y, rfl⟩ := isClopen_range_inr.connectedComponent_subset (Set.mem_range_self x) hp
    refine ⟨y, ?_, rfl⟩
    have hpre : IsPreconnected (Sum.inr ⁻¹' connectedComponent (Sum.inr x : M ⊕ M')) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inr_injective isOpenMap_inr
        (isClopen_range_inr.connectedComponent_subset (Set.mem_range_self x))
    exact hpre.subset_connectedComponent (x := x) mem_connectedComponent hp
  · exact (isConnected_connectedComponent.image _
      continuous_inr.continuousOn).isPreconnected.subset_connectedComponent
      (Set.mem_image_of_mem _ mem_connectedComponent)

/-- An open subset of the left summand of a disjoint union of oriented manifolds, with the
restricted orientation, is the same open subset of the first manifold up to an
orientation-preserving diffeomorphism. -/
theorem restrictOpens_image_inl_diffeomorphic [Nonempty M] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I M') (U₀ : TopologicalSpace.Opens M)
    (U : TopologicalSpace.Opens (M ⊕ M'))
    (hU : (U : Set (M ⊕ M')) = Sum.inl '' (U₀ : Set M)) :
    ((o.sum o').restrictOpens U).Diffeomorphic (o.restrictOpens U₀) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let r : M ⊕ M' → M := Sum.elim id (fun _ => x₀)
  have hmem : ∀ u : U, ∃ x ∈ U₀, (u : M ⊕ M') = Sum.inl x := fun u => by
    have h : (u : M ⊕ M') ∈ Sum.inl '' (U₀ : Set M) := hU ▸ u.2
    obtain ⟨x, hx, hxu⟩ := h
    exact ⟨x, hx, hxu.symm⟩
  have hr : ∀ u : U, r u ∈ U₀ := fun u => by
    obtain ⟨x, hx, hxu⟩ := hmem u
    rw [hxu]
    exact hx
  have hinl : ∀ x : U₀, (Sum.inl (x : M) : M ⊕ M') ∈ U := fun x => by
    have h : (Sum.inl (x : M) : M ⊕ M') ∈ (U : Set (M ⊕ M')) :=
      hU ▸ Set.mem_image_of_mem _ x.2
    exact h
  have hrsmooth : ContMDiff I I ∞ r := ContMDiff.sumElim contMDiff_id contMDiff_const
  let g : U ≃ₘ^∞⟮I, I⟯ U₀ :=
    { toFun := fun u => ⟨r u, hr u⟩
      invFun := fun x => ⟨Sum.inl (x : M), hinl x⟩
      left_inv := fun u => by
        obtain ⟨x, hx, hxu⟩ := hmem u
        apply Subtype.ext
        simp [r, hxu]
      right_inv := fun x => Subtype.ext rfl
      contMDiff_toFun := fun u => (ContMDiffAt.subtypeVal_comp_iff U₀ _ u).1
        (contMDiffAt_subtype_iff.2 (hrsmooth (u : M ⊕ M')))
      contMDiff_invFun := fun x => (ContMDiffAt.subtypeVal_comp_iff U _ x).1
        (contMDiffAt_subtype_iff.2 (ContMDiff.inl (x : M))) }
  refine ⟨g, ?_⟩
  rw [Manifold.Orientation.preserves_iff]
  rintro ⟨p, hp⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ U₀, p = Sum.inl x := hmem ⟨p, hp⟩
  have hgd : MDifferentiableAt I I g (⟨Sum.inl x, hp⟩ : U) := g.mdifferentiable (by simp) _
  have hvd : MDifferentiableAt I I (Subtype.val : U → M ⊕ M') (⟨Sum.inl x, hp⟩ : U) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hvd' : MDifferentiableAt I I (Subtype.val : U₀ → M) (g ⟨Sum.inl x, hp⟩) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hrd : MDifferentiableAt I I r (Sum.inl x) := (hrsmooth _).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I) (⟨Sum.inl x, hp⟩ : U) hvd' hgd
  have h2 := mfderiv_comp (I := I) (I' := I) (I'' := I) (⟨Sum.inl x, hp⟩ : U) hrd hvd
  have hr1 : mfderiv I I r (Sum.inl x) = ContinuousLinearMap.id ℝ E := by
    rw [← Manifold.mfderiv_comp_inl]
    exact mfderiv_id
  rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
  rw [hr1] at h2
  have hmf : mfderiv I I g (⟨Sum.inl x, hp⟩ : U) = ContinuousLinearMap.id ℝ E := by
    have h3 : mfderiv I I ((Subtype.val : U₀ → M) ∘ g) (⟨Sum.inl x, hp⟩ : U) =
        mfderiv I I (r ∘ (Subtype.val : U → M ⊕ M')) (⟨Sum.inl x, hp⟩ : U) := rfl
    rw [h1, h2] at h3
    exact h3
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · change v = mfderiv I I g (⟨Sum.inl x, hp⟩ : U) v
    rw [hmf]
    rfl
  · exact Manifold.Orientation.map_refl_apply (V := E) (o.toFun x)

/-- An open subset of the right summand of a disjoint union of oriented manifolds, with the
restricted orientation, is the same open subset of the second manifold up to an
orientation-preserving diffeomorphism. -/
theorem restrictOpens_image_inr_diffeomorphic [Nonempty M'] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I M') (U₀ : TopologicalSpace.Opens M')
    (U : TopologicalSpace.Opens (M ⊕ M'))
    (hU : (U : Set (M ⊕ M')) = Sum.inr '' (U₀ : Set M')) :
    ((o.sum o').restrictOpens U).Diffeomorphic (o'.restrictOpens U₀) := by
  obtain ⟨x₀⟩ := ‹Nonempty M'›
  let r : M ⊕ M' → M' := Sum.elim (fun _ => x₀) id
  have hmem : ∀ u : U, ∃ x ∈ U₀, (u : M ⊕ M') = Sum.inr x := fun u => by
    have h : (u : M ⊕ M') ∈ Sum.inr '' (U₀ : Set M') := hU ▸ u.2
    obtain ⟨x, hx, hxu⟩ := h
    exact ⟨x, hx, hxu.symm⟩
  have hr : ∀ u : U, r u ∈ U₀ := fun u => by
    obtain ⟨x, hx, hxu⟩ := hmem u
    rw [hxu]
    exact hx
  have hinr : ∀ x : U₀, (Sum.inr (x : M') : M ⊕ M') ∈ U := fun x => by
    have h : (Sum.inr (x : M') : M ⊕ M') ∈ (U : Set (M ⊕ M')) :=
      hU ▸ Set.mem_image_of_mem _ x.2
    exact h
  have hrsmooth : ContMDiff I I ∞ r := ContMDiff.sumElim contMDiff_const contMDiff_id
  let g : U ≃ₘ^∞⟮I, I⟯ U₀ :=
    { toFun := fun u => ⟨r u, hr u⟩
      invFun := fun x => ⟨Sum.inr (x : M'), hinr x⟩
      left_inv := fun u => by
        obtain ⟨x, hx, hxu⟩ := hmem u
        apply Subtype.ext
        simp [r, hxu]
      right_inv := fun x => Subtype.ext rfl
      contMDiff_toFun := fun u => (ContMDiffAt.subtypeVal_comp_iff U₀ _ u).1
        (contMDiffAt_subtype_iff.2 (hrsmooth (u : M ⊕ M')))
      contMDiff_invFun := fun x => (ContMDiffAt.subtypeVal_comp_iff U _ x).1
        (contMDiffAt_subtype_iff.2 (ContMDiff.inr (x : M'))) }
  refine ⟨g, ?_⟩
  rw [Manifold.Orientation.preserves_iff]
  rintro ⟨p, hp⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ U₀, p = Sum.inr x := hmem ⟨p, hp⟩
  have hgd : MDifferentiableAt I I g (⟨Sum.inr x, hp⟩ : U) := g.mdifferentiable (by simp) _
  have hvd : MDifferentiableAt I I (Subtype.val : U → M ⊕ M') (⟨Sum.inr x, hp⟩ : U) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hvd' : MDifferentiableAt I I (Subtype.val : U₀ → M') (g ⟨Sum.inr x, hp⟩) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hrd : MDifferentiableAt I I r (Sum.inr x) := (hrsmooth _).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp (I := I) (I' := I) (I'' := I) (⟨Sum.inr x, hp⟩ : U) hvd' hgd
  have h2 := mfderiv_comp (I := I) (I' := I) (I'' := I) (⟨Sum.inr x, hp⟩ : U) hrd hvd
  have hr1 : mfderiv I I r (Sum.inr x) = ContinuousLinearMap.id ℝ E := by
    rw [← Manifold.mfderiv_comp_inr]
    exact mfderiv_id
  rw [Manifold.mfderiv_opens_subtype_val] at h1 h2
  rw [hr1] at h2
  have hmf : mfderiv I I g (⟨Sum.inr x, hp⟩ : U) = ContinuousLinearMap.id ℝ E := by
    have h3 : mfderiv I I ((Subtype.val : U₀ → M') ∘ g) (⟨Sum.inr x, hp⟩ : U) =
        mfderiv I I (r ∘ (Subtype.val : U → M ⊕ M')) (⟨Sum.inr x, hp⟩ : U) := rfl
    rw [h1, h2] at h3
    exact h3
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · change v = mfderiv I I g (⟨Sum.inr x, hp⟩ : U) v
    rw [hmf]
    rfl
  · exact Manifold.Orientation.map_refl_apply (V := E) (o'.toFun x)

omit [ChartedSpace H M] [ChartedSpace H M'] in
/-- The connected components of a disjoint union are the connected components of the two
summands. -/
theorem bijective_sumElim_connectedComponentsMap :
    Function.Bijective (Sum.elim
      (continuous_inl.connectedComponentsMap :
        ConnectedComponents M → ConnectedComponents (M ⊕ M'))
      (continuous_inr.connectedComponentsMap :
        ConnectedComponents M' → ConnectedComponents (M ⊕ M'))) := by
  have ha : ∀ x y : M, ConnectedComponents.mk (Sum.inl x : M ⊕ M') =
      ConnectedComponents.mk (Sum.inl y) →
      ConnectedComponents.mk x = ConnectedComponents.mk y := fun x y hxy => by
    have hmem : (Sum.inl y : M ⊕ M') ∈
        ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inl x : M ⊕ M')} := hxy.symm
    rw [connectedComponents_mk_preimage_inl] at hmem
    obtain ⟨y', hy', hyy⟩ := hmem
    rw [← Sum.inl_injective hyy]
    exact hy'.symm
  have hb : ∀ x y : M', ConnectedComponents.mk (Sum.inr x : M ⊕ M') =
      ConnectedComponents.mk (Sum.inr y) →
      ConnectedComponents.mk x = ConnectedComponents.mk y := fun x y hxy => by
    have hmem : (Sum.inr y : M ⊕ M') ∈
        ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inr x : M ⊕ M')} := hxy.symm
    rw [connectedComponents_mk_preimage_inr] at hmem
    obtain ⟨y', hy', hyy⟩ := hmem
    rw [← Sum.inr_injective hyy]
    exact hy'.symm
  have hab : ∀ (x : M) (y : M'), ConnectedComponents.mk (Sum.inl x : M ⊕ M') ≠
      ConnectedComponents.mk (Sum.inr y) := fun x y hxy => by
    have hmem : (Sum.inr y : M ⊕ M') ∈
        ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inl x : M ⊕ M')} := hxy.symm
    rw [connectedComponents_mk_preimage_inl] at hmem
    obtain ⟨y', -, hyy⟩ := hmem
    exact Sum.inl_ne_inr hyy
  constructor
  · rintro (c₁ | c₁) (c₂ | c₂) h12
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₁
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₂
      exact congrArg Sum.inl (ha x y h12)
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₁
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₂
      exact (hab x y h12).elim
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₁
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₂
      exact (hab y x h12.symm).elim
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₁
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₂
      exact congrArg Sum.inr (hb x y h12)
  · intro c
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases p with x | y
    · exact ⟨Sum.inl (ConnectedComponents.mk x), rfl⟩
    · exact ⟨Sum.inr (ConnectedComponents.mk y), rfl⟩

/-- The product over the components.  The invariants of the disjoint union of two oriented
manifolds, connected or not, are the products `z * z'` of an invariant `z` of the first and an
invariant `z'` of the second. -/
theorem isInvariant_sum_iff (o : Manifold.Orientation I M) (o' : Manifold.Orientation I M')
    (t : k) :
    IsInvariant k θ D (M ⊕ M') (o.sum o') t ↔
      ∃ z z' : k, IsInvariant k θ D M o z ∧ IsInvariant k θ D M' o' z' ∧ t = z * z' := by
  classical
  let e := Equiv.ofBijective _ (bijective_sumElim_connectedComponentsMap (M := M) (M' := M'))
  constructor
  · intro h
    have hfin := h.finite_connectedComponents
    have hfinM : Finite (ConnectedComponents M) :=
      Finite.of_injective (fun c => e (Sum.inl c)) (e.injective.comp Sum.inl_injective)
    have hfinM' : Finite (ConnectedComponents M') :=
      Finite.of_injective (fun c => e (Sum.inr c)) (e.injective.comp Sum.inr_injective)
    obtain ⟨hθ, hD, hE, hc, τ, hτ, rfl⟩ := h
    have hcM : CompactSpace M :=
      (Topology.IsClosedEmbedding.inl : Topology.IsClosedEmbedding
        (Sum.inl : M → M ⊕ M')).compactSpace
    have hcM' : CompactSpace M' :=
      (Topology.IsClosedEmbedding.inr : Topology.IsClosedEmbedding
        (Sum.inr : M' → M ⊕ M')).compactSpace
    refine ⟨∏ᶠ c, τ (e (Sum.inl c)), ∏ᶠ c, τ (e (Sum.inr c)),
      ⟨hθ, hD, hE, hcM, fun c => τ (e (Sum.inl c)), fun c => ?_, rfl⟩,
      ⟨hθ, hD, hE, hcM', fun c => τ (e (Sum.inr c)), fun c => ?_, rfl⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨U, hU, hinv⟩ := hτ (e (Sum.inl (ConnectedComponents.mk x)))
      have hU' : (U : Set (M ⊕ M')) =
          Sum.inl '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x}) :=
        hU.trans (connectedComponents_mk_preimage_inl x)
      have : Nonempty M := ⟨x⟩
      refine ⟨⟨Sum.inl ⁻¹' (U : Set (M ⊕ M')), continuous_inl.isOpen_preimage _ U.isOpen⟩, ?_, ?_⟩
      · change Sum.inl ⁻¹' (U : Set (M ⊕ M')) = _
        rw [hU', Set.preimage_image_eq _ Sum.inl_injective]
      · refine hinv.of_diffeomorphic (restrictOpens_image_inl_diffeomorphic o o' _ U ?_)
        change (U : Set (M ⊕ M')) = Sum.inl '' (Sum.inl ⁻¹' (U : Set (M ⊕ M')))
        rw [hU', Set.preimage_image_eq _ Sum.inl_injective]
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨U, hU, hinv⟩ := hτ (e (Sum.inr (ConnectedComponents.mk y)))
      have hU' : (U : Set (M ⊕ M')) =
          Sum.inr '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk y}) :=
        hU.trans (connectedComponents_mk_preimage_inr y)
      have : Nonempty M' := ⟨y⟩
      refine ⟨⟨Sum.inr ⁻¹' (U : Set (M ⊕ M')), continuous_inr.isOpen_preimage _ U.isOpen⟩, ?_, ?_⟩
      · change Sum.inr ⁻¹' (U : Set (M ⊕ M')) = _
        rw [hU', Set.preimage_image_eq _ Sum.inr_injective]
      · refine hinv.of_diffeomorphic (restrictOpens_image_inr_diffeomorphic o o' _ U ?_)
        change (U : Set (M ⊕ M')) = Sum.inr '' (Sum.inr ⁻¹' (U : Set (M ⊕ M')))
        rw [hU', Set.preimage_image_eq _ Sum.inr_injective]
    · have := Fintype.ofFinite (ConnectedComponents M)
      have := Fintype.ofFinite (ConnectedComponents M')
      have := Fintype.ofFinite (ConnectedComponents (M ⊕ M'))
      rw [finprod_eq_of_bijective e.symm e.symm.bijective
          (g := fun s => τ (e s)) (fun c => by rw [Equiv.apply_symm_apply]),
        finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
        Fintype.prod_sum_type]
  · rintro ⟨z, z', h, h', rfl⟩
    have hfin := h.finite_connectedComponents
    have hfin' := h'.finite_connectedComponents
    have := h.compactSpace
    have := h'.compactSpace
    obtain ⟨hθ, hD, hE, -, τ, hτ, rfl⟩ := h
    obtain ⟨-, -, -, -, τ', hτ', rfl⟩ := h'
    refine ⟨hθ, hD, hE, inferInstance, fun c => Sum.elim τ τ' (e.symm c), fun c => ?_, ?_⟩
    · obtain ⟨s, rfl⟩ := e.surjective c
      beta_reduce
      rw [Equiv.symm_apply_apply]
      rcases s with c₀ | c₀
      · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c₀
        obtain ⟨U₀, hU₀, hinv⟩ := hτ (ConnectedComponents.mk x)
        have : Nonempty M := ⟨x⟩
        refine ⟨⟨Sum.inl '' (U₀ : Set M), isOpenMap_inl _ U₀.isOpen⟩, ?_, ?_⟩
        · change Sum.inl '' (U₀ : Set M) =
            ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inl x : M ⊕ M')}
          rw [connectedComponents_mk_preimage_inl, hU₀]
        · exact hinv.of_diffeomorphic
            (restrictOpens_image_inl_diffeomorphic o o' U₀ _ rfl).symm
      · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c₀
        obtain ⟨U₀, hU₀, hinv⟩ := hτ' (ConnectedComponents.mk y)
        have : Nonempty M' := ⟨y⟩
        refine ⟨⟨Sum.inr '' (U₀ : Set M'), isOpenMap_inr _ U₀.isOpen⟩, ?_, ?_⟩
        · change Sum.inr '' (U₀ : Set M') =
            ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (Sum.inr y : M ⊕ M')}
          rw [connectedComponents_mk_preimage_inr, hU₀]
        · exact hinv.of_diffeomorphic
            (restrictOpens_image_inr_diffeomorphic o o' U₀ _ rfl).symm
    · have := Fintype.ofFinite (ConnectedComponents M)
      have := Fintype.ofFinite (ConnectedComponents M')
      rw [finprod_eq_of_bijective e.symm e.symm.bijective
          (g := fun s => Sum.elim τ τ' s) (fun _ => rfl),
        finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
        Fintype.prod_sum_type]
      rfl

/-- Example. The disjoint union of two oriented manifolds with invariants `z` and `z'` has the
invariant `z * z'`. -/
theorem isInvariant_sum {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    {z z' : k} (h : IsInvariant k θ D M o z) (h' : IsInvariant k θ D M' o' z') :
    IsInvariant k θ D (M ⊕ M') (o.sum o') (z * z') :=
  (isInvariant_sum_iff k θ D o o' _).2 ⟨z, z', h, h', rfl⟩

/-- Non-example. A disjoint union of two connected manifolds is not connected, and its
invariant is not the value of a surgery presentation: no surgery on the 3-sphere gives it. -/
theorem not_isClosureSurgery_sum [Nonempty M] [Nonempty M'] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I M') {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ¬ Braid.IsClosureSurgery w (M ⊕ M') (o.sum o') := fun hw => by
  have := hw.connectedSpace
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨y⟩ := ‹Nonempty M'›
  have h1 : (Sum.inr y : M ⊕ M') ∈ connectedComponent (Sum.inl x : M ⊕ M') := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  obtain ⟨x', hx'⟩ := isClopen_range_inl.connectedComponent_subset (Set.mem_range_self x) h1
  exact Sum.inl_ne_inr hx'

/-- Example. Two disjoint 3-spheres have the invariant `D⁻¹ * D⁻¹`: every component carries its
own factor `D⁻¹`. -/
theorem isInvariant_sphere_sum_sphere (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    IsInvariant k θ D
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) (D⁻¹ * D⁻¹) :=
  isInvariant_sum k θ D (isInvariant_sphere k θ D hθ hS hD) (isInvariant_sphere k θ D hθ hS hD)

/-- Example. The empty open subset of the 3-sphere is an empty 3-manifold: it has the invariant
`1` and no other, for every modular category and every square root `D` of its dimension. -/
theorem isInvariant_bot_iff (hθ : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = premodularDim k θ) (z : k) :
    IsInvariant k θ D
      (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      ((Manifold.sphereOrientation 3).restrictOpens ⊥) z ↔ z = 1 := by
  have : IsEmpty (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨fun x => x.2⟩
  rw [isInvariant_iff_of_isEmpty]
  exact ⟨fun h => h.2.2.2, fun h => ⟨⟨hθ, hS⟩, hD, finrank_euclideanSpace_fin, h⟩⟩

end Sum

section VecRelation

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces have finite direct sums. -/
local instance : HasFiniteBiproducts (FGModuleCat.{u} k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : k}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M] in
/-- A simple finite-dimensional vector space is a line, and its endomorphisms are the scalars:
the condition on the simple objects in the relation holds for vector spaces over every field. -/
theorem isSimpleObject_fgModuleCat_of_simple (X : FGModuleCat.{u} k) (hX : Simple X) :
    IsSimpleObject k X :=
  (fgModuleCat_bijective_algebraMap_end_iff X).2 ((fgModuleCat_simple_iff_finrank_eq_one X).1 hX)

/-- Example. The category of finite-dimensional vector spaces with the trivial twist is the
smallest modular category, of dimension `1`, so that `D` is `1` or `-1`.  Its invariants of a
connected manifold are the numbers `D ^ (-σ - m - 1)` of the surgery presentations of the
manifold, with `m` the number of components of the link and `σ` the signature of its linking
matrix. -/
theorem isInvariant_fgModuleCat_iff [ConnectedSpace M] (D : k) :
    IsInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) D M o z ↔
      D ^ 2 = 1 ∧ ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        z = D ^ (-signature w - (Fintype.card (Component w) : ℤ) - 1) := by
  rw [isInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨-, hD, n, w, hw, hfin, hsum, rfl⟩
    exact ⟨by rw [hD, premodularDim_fgModuleCat_refl], n, w, hw,
      braidClosureValue_fgModuleCat k D w⟩
  · rintro ⟨hD, n, w, hw, rfl⟩
    have := fgModuleCatSimpleClassUnique k
    exact ⟨⟨isModular_fgModuleCat_refl k, isSimpleObject_fgModuleCat_of_simple k⟩,
      by rw [hD, premodularDim_fgModuleCat_refl], n, w, hw,
      inferInstance, inferInstance, (braidClosureValue_fgModuleCat k D w).symm⟩

/-- Example. For vector spaces and `D = 1` the invariant is `1` on every connected oriented
manifold obtained by surgery along a closed braid, and nothing else is an invariant. -/
theorem isInvariant_fgModuleCat_one_iff [ConnectedSpace M] :
    IsInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1 M o z ↔
      z = 1 ∧ ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o := by
  rw [isInvariant_fgModuleCat_iff]
  constructor
  · rintro ⟨-, n, w, hw, rfl⟩
    exact ⟨one_zpow _, n, w, hw⟩
  · rintro ⟨rfl, n, w, hw⟩
    exact ⟨one_pow 2, n, w, hw, (one_zpow _).symm⟩

/-- Example. For vector spaces and `D = 1`, the invariant of the 3-sphere is `1` and no other
scalar. -/
theorem isInvariant_fgModuleCat_one_sphere_iff (z : k) :
    IsInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) z ↔
        z = 1 := by
  have := connectedSpace_sphere_three
  rw [isInvariant_fgModuleCat_one_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, 0, [], Braid.isClosureSurgery_nil_sphere⟩⟩

/-- Example. For vector spaces over the rationals and the square root `D = -1` of the
dimension, the 3-sphere has the invariant `-1`. -/
theorem isInvariant_fgModuleCat_neg_one_sphere :
    IsInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) (-1) := by
  have h := isInvariant_sphere ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1)
    (isModular_fgModuleCat_refl ℚ) (isSimpleObject_fgModuleCat_of_simple ℚ)
    (by rw [premodularDim_fgModuleCat_refl]; norm_num)
  rwa [show ((-1 : ℚ))⁻¹ = -1 by norm_num] at h

/-- Non-example. For vector spaces over the rationals, `2` is not a square root of the
dimension `1`, so no scalar is an invariant computed with `D = 2`, on any manifold. -/
theorem not_isInvariant_fgModuleCat_two {z : ℚ} :
    ¬ IsInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) 2 M o z := fun h => by
  have h2 := h.sq_eq
  rw [premodularDim_fgModuleCat_refl] at h2
  norm_num at h2

/-- Example. For finite-dimensional vector spaces with the trivial twist and `D = 1`, two
disjoint 3-spheres have the invariant `1` and no other. -/
theorem isInvariant_fgModuleCat_one_sphere_sum_sphere_iff (z : k) :
    IsInvariant k (Iso.refl (𝟭 (FGModuleCat.{u} k))) 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) z ↔ z = 1 := by
  rw [isInvariant_sum_iff]
  simp only [isInvariant_fgModuleCat_one_sphere_iff]
  constructor
  · rintro ⟨z₁, z₂, rfl, rfl, rfl⟩
    exact one_mul 1
  · rintro rfl
    exact ⟨1, 1, rfl, rfl, (one_mul 1).symm⟩

/-- Example. For vector spaces over the rationals and the square root `D = -1` of the
dimension, one 3-sphere has the invariant `-1` and two disjoint 3-spheres have the invariant
`1`, the product of the invariants of the two components. -/
theorem isInvariant_fgModuleCat_neg_one_sphere_sum_sphere :
    IsInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) 1 := by
  have h := isInvariant_sum ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) (-1)
    isInvariant_fgModuleCat_neg_one_sphere isInvariant_fgModuleCat_neg_one_sphere
  rwa [show ((-1 : ℚ)) * (-1) = 1 by norm_num] at h

/-- Example. For vector spaces over the rationals with `D = 1`, the empty open subset of the
3-sphere, an empty manifold, has the invariant `1` and no other. -/
theorem isInvariant_fgModuleCat_bot_iff :
    ∀ z : ℚ, IsInvariant ℚ (Iso.refl (𝟭 (FGModuleCat.{0} ℚ))) 1
      (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      ((Manifold.sphereOrientation 3).restrictOpens ⊥) z ↔ z = 1 :=
  isInvariant_bot_iff ℚ _ 1 (isModular_fgModuleCat_refl ℚ)
    (isSimpleObject_fgModuleCat_of_simple ℚ) (by rw [premodularDim_fgModuleCat_refl]; norm_num)

end VecRelation

section VecGRelation

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] [Fintype G]
  (ζ : mulAbelianCocycles₃ G kˣ) (D : k)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : k}

omit [Fintype G] [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] in
/-- A simple graded vector space is isomorphic to a line `δ_g`, whose endomorphisms are the
scalars: the condition on the simple objects in the relation holds for graded vector spaces
over every field, algebraically closed or not. -/
theorem isSimpleObject_vecG_of_simple (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (hX : Simple X) : IsSimpleObject k X := by
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
  exact (VecG.isSimpleObject_single (X.deg i)).of_iso (asIso (VecG.incl X i))

/-- Independence of the representatives, for graded vector spaces with the braiding of an
abelian 3-cocycle: the invariants of a connected manifold `(M, o)` are the values, computed with
the family of the lines `δ_g`, of the braid words that present `(M, o)`. -/
theorem isInvariant_vecG_iff [ConnectedSpace M] :
    IsInvariant k (VecG.twist ζ) D M o z ↔ IsModular k (VecG.twist ζ) ∧
      D ^ 2 = premodularDim k (VecG.twist ζ) ∧ ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
        Braid.IsClosureSurgery w M o ∧ z = ofFamily k (VecG.twist ζ)
          (fun g => VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) D w := by
  rw [isInvariant_iff_of_complete _ (fun _ _ h => VecG.single_iso_iff.1 h) fun X _ => by
    obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple X
    exact ⟨X.deg i, ⟨(asIso (VecG.incl X i)).symm⟩⟩]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isSimpleObject_vecG_of_simple ζ⟩, h.2⟩⟩

end VecGRelation

section SemionRelation

attribute [local instance] fact_prime_seventeen

/-- Example. The semion category over the field with `17` elements is a modular category with
two simple objects, and `D = 6` is a square root of its dimension `2`; the invariant of the
3-sphere is `D⁻¹ = 3`. -/
theorem isInvariant_semion_sphere :
    IsInvariant (ZMod 17) (VecG.twist semion) 6
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 3 := by
  have h := isInvariant_sphere (ZMod 17) (VecG.twist semion) 6 isModular_semion
    (isSimpleObject_vecG_of_simple semion) six_sq_eq_premodularDim_semion
  rwa [six_inv] at h

/-- Example. In the semion category over the field with `17` elements, with `D = 6`, the
product `S¹ × S²` with any orientation has the invariant `1 = 6⁻² * (1 + 1)`. -/
theorem isInvariant_semion_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsInvariant (ZMod 17) (VecG.twist semion) 6
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o 1 :=
  isInvariant_circle_prod_sphere (ZMod 17) (VecG.twist semion) 6 isModular_semion
    (isSimpleObject_vecG_of_simple semion) six_sq_eq_premodularDim_semion (by decide) o

/-- Example (a manifold that is not connected). In the semion category with `D = 6`, two
disjoint 3-spheres have the invariant `9 = 3 * 3`, the inverse of the dimension `2`: the
product of the invariants of the two components. -/
theorem isInvariant_semion_sphere_sum_sphere :
    IsInvariant (ZMod 17) (VecG.twist semion) 6
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)) 9 := by
  have h := isInvariant_sum (ZMod 17) (VecG.twist semion) 6 isInvariant_semion_sphere
    isInvariant_semion_sphere
  rwa [show (3 : ZMod 17) * 3 = 9 by decide] at h

/-- Example (three components). In the semion category with `D = 6`, three disjoint 3-spheres
have the invariant `10 = 3 * 3 * 3`: the disjoint union of a manifold that is not connected with
a further component. -/
theorem isInvariant_semion_three_spheres :
    IsInvariant (ZMod 17) (VecG.twist semion) 6
      ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ⊕
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (((Manifold.sphereOrientation 3).sum (Manifold.sphereOrientation 3)).sum
        (Manifold.sphereOrientation 3)) 10 := by
  have h := isInvariant_sum (ZMod 17) (VecG.twist semion) 6 isInvariant_semion_sphere_sum_sphere
    isInvariant_semion_sphere
  rwa [show (9 : ZMod 17) * 3 = 10 by decide] at h

/-- Example. In the semion category with `D = 6`, the empty open subset of the 3-sphere has the
invariant `1` and no other. -/
theorem isInvariant_semion_bot_iff (z : ZMod 17) :
    IsInvariant (ZMod 17) (VecG.twist semion) 6
      (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      ((Manifold.sphereOrientation 3).restrictOpens ⊥) z ↔ z = 1 :=
  isInvariant_bot_iff (ZMod 17) _ 6 isModular_semion (isSimpleObject_vecG_of_simple semion)
    six_sq_eq_premodularDim_semion z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : ZMod 17}

/-- Value. In the semion category with `D = 6`, an oriented manifold presented by the unknot
with framing `0` has the invariant `1 = 6⁻² * (1 + 1)`. -/
theorem isInvariant_semion_of_isClosureSurgery_unknot
    (hw : Braid.IsClosureSurgery ([] : List (Fin (1 - 1) × Bool)) M o) :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 M o 1 :=
  have := hw.connectedSpace
  (isInvariant_vecG_iff semion 6).2 ⟨isModular_semion, six_sq_eq_premodularDim_semion, 1, _, hw,
    ofFamily_semion_unknot.symm⟩

/-- Value. In the semion category with `D = 6`, an oriented manifold presented by the unknot
with framing `1` has the invariant `3 = (1 + 4⁻¹) * 6⁻³ * (1 + 4)`, that of the 3-sphere: the
twist `4` of the semion enters through the kink and its inverse through `Δ`. -/
theorem isInvariant_semion_of_isClosureSurgery_pos_kink
    (hw : Braid.IsClosureSurgery ([(0, true)] : List (Fin (2 - 1) × Bool)) M o) :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 M o 3 :=
  have := hw.connectedSpace
  (isInvariant_vecG_iff semion 6).2 ⟨isModular_semion, six_sq_eq_premodularDim_semion, 2, _, hw,
    ofFamily_semion_pos_kink.symm⟩

/-- Value. In the semion category with `D = 6`, an oriented manifold presented by the unknot
with framing `-1` has the invariant `3`, that of the 3-sphere. -/
theorem isInvariant_semion_of_isClosureSurgery_neg_kink
    (hw : Braid.IsClosureSurgery ([(0, false)] : List (Fin (2 - 1) × Bool)) M o) :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 M o 3 :=
  have := hw.connectedSpace
  (isInvariant_vecG_iff semion 6).2 ⟨isModular_semion, six_sq_eq_premodularDim_semion, 2, _, hw,
    ofFamily_semion_neg_kink.symm⟩

/-- Value. In the semion category with `D = 6`, an oriented manifold presented by the Hopf link
with framings `0` has the invariant `3 = 6⁻³ * (1 + 1 + 1 - 1)`, that of the 3-sphere: the
double braiding `-1` of the semion with itself enters. -/
theorem isInvariant_semion_of_isClosureSurgery_hopf
    (hw : Braid.IsClosureSurgery ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) M o) :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 M o 3 :=
  have := hw.connectedSpace
  (isInvariant_vecG_iff semion 6).2 ⟨isModular_semion, six_sq_eq_premodularDim_semion, 2, _, hw,
    ofFamily_semion_hopf.symm⟩

/-- Value (a manifold that is not connected). In the semion category with `D = 6`, the disjoint
union of a manifold presented by the unknot with framing `0` and a manifold presented by the
Hopf link with framings `0` has the invariant `3 = 1 * 3`. -/
theorem isInvariant_semion_sum_of_isClosureSurgery {M M' : Type uM} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    (hw : Braid.IsClosureSurgery ([] : List (Fin (1 - 1) × Bool)) M o)
    (hw' : Braid.IsClosureSurgery ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool)) M' o') :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 (M ⊕ M') (o.sum o') 3 := by
  have h := isInvariant_sum (ZMod 17) (VecG.twist semion) 6
    (isInvariant_semion_of_isClosureSurgery_unknot hw)
    (isInvariant_semion_of_isClosureSurgery_hopf hw')
  rwa [one_mul] at h

/-- Non-example. In the semion category `2` is the dimension, not a square root of it, so no
scalar is an invariant computed with `D = 2`. -/
theorem not_isInvariant_semion_two : ¬ IsInvariant (ZMod 17) (VecG.twist semion) 2 M o z :=
  fun h => by
    have h2 := h.sq_eq
    rw [← six_sq_eq_premodularDim_semion] at h2
    exact absurd h2 (by decide)

/-- Non-example. Graded vector spaces of the group with two elements with the trivial associator
and braiding form a symmetric category, which is not modular: it gives no invariant. -/
theorem not_isInvariant_vecG_one (D : ZMod 17) :
    ¬ IsInvariant (ZMod 17)
      (VecG.twist (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 17)ˣ)) D M o z :=
  fun h => by
    have h2 := h.isModular
    rw [VecG.isModular_twist_iff] at h2
    exact absurd (h2 semionGen fun _ => rfl) (by decide)

end SemionRelation

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {b : Bicharacter G k}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {z : k}

/-- Non-example. The pointed category of a bicharacter on a group with at least two elements
consists of lines of different degrees, and has no direct sums: it is not a fusion category, so
it gives no invariant of a non-empty manifold. -/
theorem not_isInvariant_pointed [Nontrivial G] [Nonempty M] (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b))
    (D : k) : ¬ IsInvariant k θ D M o z := by
  rintro ⟨-, -, -, -, τ, hτ, -⟩
  obtain ⟨U, -, n, w, -, -, hsum, -⟩ := hτ (ConnectedComponents.mk (Classical.arbitrary M))
  obtain ⟨g, g', hne⟩ := exists_pair_ne G
  have key : ∀ a : SimpleClass (Pointed b),
      a.out.deg = (⨁ fun a : SimpleClass (Pointed b) => a.out).deg := by
    intro a
    by_contra hdeg
    have h1 := congrArg Pointed.scalar
      (biproduct.ι_π_self (fun a : SimpleClass (Pointed b) => a.out) a)
    rw [Pointed.scalar_comp, Pointed.scalar_eq_zero _ hdeg, zero_mul, Pointed.scalar_id] at h1
    exact zero_ne_one h1
  have h2 := (key (SimpleClass.mk (⟨g⟩ : Pointed b))).trans
    (key (SimpleClass.mk (⟨g'⟩ : Pointed b))).symm
  rw [Pointed.out_mk, Pointed.out_mk] at h2
  exact hne h2

/-- Value and non-example. In the example the line has twist `6` and dimension `3`; with
`D = 2`, the normalised sum over the colourings by the line alone is
`81 / 8 = (3² / 6) * 2⁻³ * (3 * (6 * 3))` on the unknot with framing `1` and `1 / 2` on the
empty link.  These are two presentations of the 3-sphere with different values, and the example
yields no invariant: its category, the lines of all integer degrees, is not a fusion category,
and no scalar is the invariant of the 3-sphere computed with it. -/
theorem ofFamily_line_pos_kink_and_not_isInvariant_sphere :
    twistScalar ℚ lineTwist (lineFamily ()) = 6 ∧
      ribbonScalarDim ℚ lineTwist (lineFamily ()) = 3 ∧
      ofFamily ℚ lineTwist lineFamily 2 [((0 : Fin (2 - 1)), true)] = 81 / 8 ∧
      ofFamily ℚ lineTwist lineFamily 2 ([] : List (Fin (0 - 1) × Bool)) = 1 / 2 ∧
      ∀ z : ℚ, ¬ IsInvariant ℚ lineTwist 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) z :=
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  ⟨twistScalar_lineTwist, ribbonScalarDim_lineTwist, ofFamily_line_pos_kink,
    ofFamily_line_sphere, fun _ => not_isInvariant_pointed lineTwist 2⟩

end Pointed

section Closed

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- Property. A manifold that has an invariant is closed: if it is charted over the half-space,
as a manifold that may have a boundary, then it is compact and its boundary is empty. -/
theorem IsInvariant.compactSpace_and_boundary_eq_empty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {z : k} (h : IsInvariant k θ D M o z) :
    CompactSpace M ∧ (𝓡∂ 3).boundary M = ∅ := by
  refine ⟨h.2.2.2.1, ?_⟩
  rw [← TopManifold.boundary_eq_modelBoundary]
  refine TopManifold.boundary_eq_empty_of_forall_exists_chart fun x => ?_
  obtain ⟨-, -, -, -, τ, hτ, -⟩ := h
  obtain ⟨U, hU, n, w, ⟨m, L, e, -, hs⟩, -⟩ := hτ (ConnectedComponents.mk x)
  have hx : x ∈ U := by
    have : x ∈ (U : Set M) := by rw [hU]; rfl
    exact this
  obtain ⟨Ψ, hΨ⟩ := Kirby.SurgerySanity.exists_openPartialHomeomorph L U _ hs ⟨x, hx⟩
  have hne : Nonempty U := ⟨⟨x, hx⟩⟩
  refine ⟨(U.openPartialHomeomorphSubtypeCoe hne).symm.trans Ψ, ?_⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
  refine ⟨?_, ?_⟩
  · rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hx
  · show (U.openPartialHomeomorphSubtypeCoe hne).symm x ∈ Ψ.source
    have hxe : (U.openPartialHomeomorphSubtypeCoe hne).symm x = ⟨x, hx⟩ :=
      (U.openPartialHomeomorphSubtypeCoe hne).left_inv (x := ⟨x, hx⟩)
        (by rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]; trivial)
    rw [hxe]
    exact hΨ

end Closed

section Orientation

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- No braid word presents the lens space `L(4, 1)` with both of its orientations: the two
manifolds presented by one word are related by a homeomorphism that keeps the orientation at some
point where it is smooth, and the lens space has no homeomorphism onto itself that reverses the
orientation there. -/
theorem not_isClosureSurgery_lens_and_neg {n : ℕ} {w : List (Fin (n - 1) × Bool)} :
    ¬ (Braid.IsClosureSurgery w (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
      Braid.IsClosureSurgery w (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup)) := by
  rintro ⟨h, h'⟩
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hor⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  exact Kirby.SurgerySanity.not_preservesAt_neg_lens e x
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) (hor x hx)

/-- The lens space `L(4, 1)`, with the orientation that comes from the 3-sphere, is obtained by
surgery along the closure of the word `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, the unknot with
framing `-4`. -/
theorem isClosureSurgery_staircase_inv_lens :
    Braid.IsClosureSurgery ([(0, false), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  have h := Kirby.SurgerySanity.isSurgery_greatCircle_neg_four_lens
  rw [Knot.SphereTube.greatCircle_eq_unknot_toSphere] at h
  exact ⟨1, _, _, Braid.isFramedClosure_staircase false, h⟩

/-- The lens space `L(4, 1)` is connected. -/
theorem connectedSpace_lens : ConnectedSpace (SphereQuotient Quaternion.quarterSubgroup) :=
  isClosureSurgery_staircase_inv_lens.connectedSpace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C) (D : k)

/-- Orientation. The invariants of a connected oriented manifold `(M, o)` without boundary are
the values of the braid words that present `(M, o)`, and such a word presents `(M, -o)` only if
`M` has a homeomorphism onto itself which, on a non-empty open set, is smooth and reverses the
orientation. -/
theorem isInvariant_iff_exists_isClosureSurgery_and_neg_imp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [ConnectedSpace M] (o : Manifold.Orientation 𝓘(ℝ, E) M) (z : k) :
    IsInvariant k θ D M o z ↔ (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧
      D ^ 2 = premodularDim k θ ∧
      ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), Braid.IsClosureSurgery w M o ∧
        (Braid.IsClosureSurgery w M (-o) → ∃ (e : M ≃ₜ M) (U : Set M), IsOpen U ∧ U.Nonempty ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e U ∧ ∀ x ∈ U, o.PreservesAt (-o) e x) ∧
        ∃ (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
          z = braidClosureValue k θ D w := by
  rw [isInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨hθ, hD, n, w, hw, hz⟩
    exact ⟨hθ, hD, n, w, hw, fun hw' => hw.exists_homeomorph_contMDiffOn_preservesAt hw', hz⟩
  · rintro ⟨hθ, hD, n, w, hw, -, hz⟩
    exact ⟨hθ, hD, n, w, hw, hz⟩

/-- Orientation on a chiral manifold. The invariants of the lens space `L(4, 1)`, with the
orientation that comes from the 3-sphere, are the values of the braid words that present the
lens space with this orientation, and none of these words presents the lens space with the
opposite orientation. -/
theorem isInvariant_lens_iff (z : k) :
    IsInvariant k θ D (SphereQuotient Quaternion.quarterSubgroup)
        (SphereQuotient.orientation Quaternion.quarterSubgroup) z ↔
      (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧ D ^ 2 = premodularDim k θ ∧
        ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          Braid.IsClosureSurgery w (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ¬ Braid.IsClosureSurgery w (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ∃ (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
            z = braidClosureValue k θ D w := by
  have := connectedSpace_lens
  rw [isInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨hθ, hD, n, w, hw, hz⟩
    exact ⟨hθ, hD, n, w, hw, fun hw' => not_isClosureSurgery_lens_and_neg ⟨hw, hw'⟩, hz⟩
  · rintro ⟨hθ, hD, n, w, hw, -, hz⟩
    exact ⟨hθ, hD, n, w, hw, hz⟩

/-- Orientation on a chiral manifold, reversed. The invariants of the lens space `L(4, 1)` with
the orientation opposite to the one that comes from the 3-sphere are the values of the braid
words that present the lens space with the opposite orientation, and none of these words
presents the lens space with the orientation that comes from the 3-sphere. -/
theorem isInvariant_lens_neg_iff (z : k) :
    IsInvariant k θ D (SphereQuotient Quaternion.quarterSubgroup)
        (-SphereQuotient.orientation Quaternion.quarterSubgroup) z ↔
      (IsModular k θ ∧ ∀ X : C, Simple X → IsSimpleObject k X) ∧ D ^ 2 = premodularDim k θ ∧
        ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
          Braid.IsClosureSurgery w (SphereQuotient Quaternion.quarterSubgroup)
            (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ¬ Braid.IsClosureSurgery w (SphereQuotient Quaternion.quarterSubgroup)
            (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
          ∃ (_ : Fintype (SimpleClass C)) (_ : HasBiproduct fun a : SimpleClass C => a.out),
            z = braidClosureValue k θ D w := by
  have := connectedSpace_lens
  rw [isInvariant_iff_of_connectedSpace]
  constructor
  · rintro ⟨hθ, hD, n, w, hw, hz⟩
    exact ⟨hθ, hD, n, w, hw, fun hw' => not_isClosureSurgery_lens_and_neg ⟨hw', hw⟩, hz⟩
  · rintro ⟨hθ, hD, n, w, hw, -, hz⟩
    exact ⟨hθ, hD, n, w, hw, hz⟩

variable {k θ D}

/-- Example on a chiral manifold. For a modular category and a square root `D` of its
dimension, the value of the word `σ₀⁻¹ σ₁⁻¹ σ₂⁻¹ σ₃⁻¹` on five strands, whose closure is the
unknot with framing `-4`, is an invariant of the lens space `L(4, 1)` with the orientation that
comes from the 3-sphere; the word presents the lens space with this orientation and not with
the opposite one. -/
theorem isInvariant_lens_staircase_inv [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    Braid.IsClosureSurgery ([(0, false), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
    ¬ Braid.IsClosureSurgery ([(0, false), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
    IsInvariant k θ D (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup)
      (braidClosureValue k θ D ([(0, false), (1, false), (2, false), (3, false)] :
        List (Fin (5 - 1) × Bool))) :=
  ⟨isClosureSurgery_staircase_inv_lens,
    fun h => not_isClosureSurgery_lens_and_neg ⟨isClosureSurgery_staircase_inv_lens, h⟩,
    IsInvariant.of_isClosureSurgery hθ hS hD isClosureSurgery_staircase_inv_lens⟩

/-- Example on a chiral manifold, reversed. For a modular category and a square root `D` of its
dimension, the value of the mirror word `σ₀ σ₁ σ₂ σ₃` on five strands, whose closure is the
unknot with framing `4`, is an invariant of the lens space `L(4, 1)` with the orientation
opposite to the one that comes from the 3-sphere; the mirror word presents the lens space with
the opposite orientation and not with the one that comes from the 3-sphere. -/
theorem isInvariant_lens_neg_staircase [Fintype (SimpleClass C)]
    [HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsModular k θ)
    (hS : ∀ X : C, Simple X → IsSimpleObject k X) (hD : D ^ 2 = premodularDim k θ) :
    Braid.IsClosureSurgery ([(0, true), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
    ¬ Braid.IsClosureSurgery ([(0, true), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
    IsInvariant k θ D (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup)
      (braidClosureValue k θ D ([(0, true), (1, true), (2, true), (3, true)] :
        List (Fin (5 - 1) × Bool))) := by
  have h : Braid.IsClosureSurgery ([(0, true), (1, true), (2, true), (3, true)] :
      List (Fin (5 - 1) × Bool)) (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) :=
    isClosureSurgery_staircase_inv_lens.mirror
  exact ⟨h, fun h' => not_isClosureSurgery_lens_and_neg ⟨h', h⟩,
    IsInvariant.of_isClosureSurgery hθ hS hD h⟩

end Orientation

section SemionLens

open Manifold3

attribute [local instance] fact_prime_seventeen Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Value on a chiral manifold. In the semion category over `ZMod 17` with `D = 6`, the lens
space `L(4, 1)` with the orientation that comes from the 3-sphere has the invariant `15`, the
value of the unknot with framing `-4`. -/
theorem isInvariant_semion_lens :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 (SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) 15 := by
  have := connectedSpace_lens
  exact (isInvariant_vecG_iff semion 6).2 ⟨isModular_semion, six_sq_eq_premodularDim_semion, 5,
    _, isClosureSurgery_staircase_inv_lens, ofFamily_semion_staircase_inv.symm⟩

/-- Value on a chiral manifold, reversed. In the semion category over `ZMod 17` with `D = 6`,
the lens space `L(4, 1)` with the orientation opposite to the one that comes from the 3-sphere
has the invariant `8`, the value of the unknot with framing `4`: reversing the orientation
changes the value `15` of the surgery presentation. -/
theorem isInvariant_semion_lens_neg :
    IsInvariant (ZMod 17) (VecG.twist semion) 6 (SphereQuotient Quaternion.quarterSubgroup)
      (-SphereQuotient.orientation Quaternion.quarterSubgroup) 8 := by
  have := connectedSpace_lens
  exact (isInvariant_vecG_iff semion 6).2 ⟨isModular_semion, six_sq_eq_premodularDim_semion, 5,
    _, isClosureSurgery_staircase_inv_lens.mirror, ofFamily_semion_staircase.symm⟩

end SemionLens

section ComplexSemion

/-- Values over the complex numbers. In the semion category over `ℂ` with `D = √2`, the 3-sphere
has the invariant `1 / √2` and the lens space `L(2, 1)`, oriented as the result of a surgery, has
the invariant `0`. -/
theorem isInvariant_complexSemion_sphere_and_lens :
    IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3)
        (1 / (√2 : ℝ)) ∧
      ∃ M : BordismB.ClosedOrientedManifold 3,
        Nonempty (Manifold3.LensSpace 2 1 ≃ₜ M.carrier) ∧
        IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ) M.carrier M.orientation 0 :=
  ⟨isInvariant_semion_sphere_complex, exists_isInvariant_semion_lensSpace_two⟩

/-- Gauss sums of lens spaces. In the semion category over `ℂ` with `D = √2`, surgery on the
unknot with framing `p > 0` gives the lens space `L(p, 1)` with an orientation for which it has
the invariant `(1 - i) (1 + i ^ p) / (√2) ^ 3`. -/
theorem exists_isInvariant_complexSemion_lens {p : ℕ} (hp : 0 < p) :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      Nonempty (Manifold3.LensSpace p 1 ≃ₜ M.carrier) ∧
      IsInvariant ℂ (VecG.twist VecG.semion) (√2 : ℝ) M.carrier M.orientation
        ((1 - Complex.I) * (1 + Complex.I ^ p) / (√2 : ℝ) ^ 3) :=
  have ⟨M, _, hM, h⟩ := exists_isInvariant_semion_lensSpace hp
  ⟨M, hM, h⟩

end ComplexSemion

end ReshetikhinTuraev
