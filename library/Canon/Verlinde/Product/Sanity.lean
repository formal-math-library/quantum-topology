/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Verlinde.Product
import Canon.Verlinde.Basic.Sanity
import Canon.Lemmas.LinearAlgebra.PiProdFunction
import Canon.Lemmas.FurtherNotions.FusionRing.Data
import Canon.Lemmas.FurtherNotions.FusionRing.Isomorphism
import Canon.Lemmas.Verlinde.TypeA1Class

/-!
# Tests for `Canon.Verlinde.Product`

General facts, for every finite family of Cartan data with a level for each: the classes of the
tuples of weights belong to the Verlinde algebra; the class of the vacuum is the unit; the value
of a class is the product of the values of the classes of the factors; the fusion coefficients
are the products of those of the factors; the tuples of weights are the tuples of dominant
weights `x j` with `⟨x j, θ_j^∨⟩ ≤ k j`; if the Verlinde rings of the factors are spanned over `ℤ`
by their classes, so is the Verlinde algebra of the family, and if the classes of the factors are
linearly independent, so are those of the family, so that the Verlinde algebra is then the free
abelian group on the classes of the tuples of weights.  The empty family, the trivial group, has
the ring of integers.  Outside the source's domain, a family with a member that is not the datum
of a simple group has no tuple of weights, and its ring is the zero ring.

The Verlinde algebra is the fusion ring of the conformal blocks: for every family of data of simple
groups the classes are a basis over `ℤ`, and the coefficients of their products are the dimensions
of the spaces of conformal blocks at three points of the sphere.

For the family with one member the Verlinde algebra is the Verlinde ring `Verlinde.ring` of
`Canon.Verlinde.Basic`.

The worked example is `SU(2) × ⋯ × SU(2)` with any finite number of factors, at any level
`k = (k_j)`: the classes `[V_n]`, `n j ≤ k j`, have the values `∏ j, sin ((n_j + 1) x_j) / sin x_j`;
they are multiplied by the truncated Clebsch–Gordan rule in each index; they are a basis of the
Verlinde algebra over `ℤ`, which is free of rank `∏ j, (k j + 1)` and spans the algebra of all
complex functions over `ℂ`; half the unit is not in it.  For `SU(2) × SU(2)`: at the level
`(1, 1)` the four classes are the characters of the product of two groups with two elements; at
the level `(0, 1)` the rank is `2`, not `1` or `4`; the decomposable datum of type `A₁ × A₁`, in
contrast, has the zero ring as its `Verlinde.ring`.

The last example has two factors of different types, `SU(2) × Spin(5)` at the level `(K, 1)`:
the values of the classes, the rank `3 (K + 1)` and the fusion rule of the spin representation.
-/

namespace Verlinde.ProductSanity

open QuantumGroup QuantumGroup.CartanDatum Finset

/-! ### Every family of Cartan data -/

section general

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (C : ∀ j, CartanDatum (I j)) (k : J → ℕ)

/-- The class of a tuple of weights of the levels `k j` belongs to the Verlinde algebra. -/
theorem productClass_mem_productRing {x : ∀ j, I j → ℤ}
    (hx : ∀ j, x j ∈ levelWeights (C j) (k j)) : productClass C k x ∈ productRing C k :=
  Subring.subset_closure ⟨x, hx, rfl⟩

/-- **The unit is the class of the vacuum.** For a family of Cartan data of finite type the
class of the tuple of the trivial representations is the function `1`, the unit of the Verlinde
algebra. -/
theorem productClass_zero (hC : ∀ j, (C j).IsFiniteType) : productClass C k 0 = 1 := by
  funext σ
  change ∏ j, simpleClass (C j) (k j) 0 (σ j) = 1
  exact Finset.prod_eq_one fun j _ => by rw [simpleClass_zero (C j) (k j) (hC j)]; rfl

/-- **The unit of the ring is the class of the vacuum.** For a family of Cartan data of finite
type an element of the Verlinde algebra is the unit exactly when it is the class of the tuple of
the trivial representations. -/
theorem productRing_eq_one_iff (hC : ∀ j, (C j).IsFiniteType) (a : productRing C k) :
    a = 1 ↔ (a : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) = productClass C k 0 := by
  rw [productClass_zero C k hC]
  exact Subtype.ext_iff

/-- **Outer tensor products.** The value of the class `[V_x]` at a tuple `σ` of weights is the
product of the values at `σ j` of the classes of the representations `V_{x j}` of the factors. -/
theorem productClass_apply (x : ∀ j, I j → ℤ) (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :
    productClass C k x σ = ∏ j, simpleClass (C j) (k j) (x j) (σ j) :=
  rfl

/-- **The fusion coefficients of a product group are the products of those of the factors.**  If
in every factor the product of the classes of `x j` and `y j` is the sum over a finite set `s j`
of weights `z` of `n j z` times the class of `z`, then the product of the classes of the tuples
`x` and `y` is the sum, over the tuples `z` with `z j` in `s j`, of `∏ j, n j (z j)` times the
class of `z`. -/
theorem productClass_mul_productClass [DecidableEq J] (x y : ∀ j, I j → ℤ)
    (s : ∀ j, Finset (I j → ℤ)) (n : ∀ j, (I j → ℤ) → ℕ)
    (h : ∀ j, simpleClass (C j) (k j) (x j) * simpleClass (C j) (k j) (y j) =
      ∑ z ∈ s j, n j z • simpleClass (C j) (k j) z) :
    productClass C k x * productClass C k y =
      ∑ z ∈ Fintype.piFinset s, (∏ j, n j (z j)) • productClass C k z := by
  funext σ
  rw [Finset.sum_apply]
  change (∏ j, simpleClass (C j) (k j) (x j) (σ j)) * ∏ j, simpleClass (C j) (k j) (y j) (σ j) =
    ∑ z ∈ Fintype.piFinset s, (∏ j, n j (z j)) • ∏ j, simpleClass (C j) (k j) (z j) (σ j)
  rw [← Finset.prod_mul_distrib, Finset.sum_congr rfl fun z _ =>
    (Finset.prod_smul univ (fun j => n j (z j)) fun j => simpleClass (C j) (k j) (z j) (σ j)).symm,
    ← Finset.prod_univ_sum s fun j z => n j z • simpleClass (C j) (k j) z (σ j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (congrFun (h j) (σ j)).trans (Finset.sum_apply (σ j) (s j) _)

/-- **The fusion product of the ring.**  If the elements `a` and `b` of the Verlinde algebra are
the classes of the tuples `x` and `y`, and in every factor the product of the classes of `x j`
and `y j` is the sum over a finite set `s j` of weights `z` of `n j z` times the class of `z`,
then `a b` is the sum, over the tuples `z` with `z j` in `s j`, of the classes of `z` with the
coefficients `N_{xy}^z = ∏ j, n j (z j)`, which are natural numbers. -/
theorem productRing_mul_eq [DecidableEq J] (x y : ∀ j, I j → ℤ)
    (s : ∀ j, Finset (I j → ℤ)) (n : ∀ j, (I j → ℤ) → ℕ)
    (h : ∀ j, simpleClass (C j) (k j) (x j) * simpleClass (C j) (k j) (y j) =
      ∑ z ∈ s j, n j z • simpleClass (C j) (k j) z)
    (a b : productRing C k)
    (ha : (a : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) = productClass C k x)
    (hb : (b : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) = productClass C k y) :
    ((a * b : productRing C k) : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) =
      ∑ z ∈ Fintype.piFinset s, (∏ j, n j (z j)) • productClass C k z := by
  rw [Subring.coe_mul, ha, hb]
  exact productClass_mul_productClass C k x y s n h

omit [Fintype J] [∀ j, DecidableEq (I j)] in
/-- **The index set of the source.** For a family of Cartan data, the classes that generate the
Verlinde algebra are those of the tuples `x` of the sets `P_{k j}` of `CartanDatum.levelWeights`:
every `x j` is a dominant weight of a datum of finite type and indecomposable, and its pairing with
the coroot of the highest root is at most `k j`. -/
theorem forall_mem_levelWeights_iff (x : ∀ j, I j → ℤ) :
    (∀ j, x j ∈ levelWeights (C j) (k j)) ↔ ∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable ∧
      (C j).IsDominant (x j) ∧ (C j).corootPairing (C j).highestRoot (x j) ≤ k j := by
  refine forall_congr' fun j => ?_
  rw [← Finset.mem_coe, coe_levelWeights (C j) (k j)]
  exact (C j).mem_levelWeights_iff

/-- **The classes of the source.** For a family of Cartan data, the class
`[V_x]` of every tuple `x` of dominant weights with `⟨x j, θ_j^∨⟩ ≤ k j` of data of finite type
and indecomposable belongs to the Verlinde algebra. -/
theorem productClass_mem_productRing_of_isDominant
    (x : ∀ j, I j → ℤ) (hx : ∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable ∧
      (C j).IsDominant (x j) ∧ (C j).corootPairing (C j).highestRoot (x j) ≤ k j) :
    productClass C k x ∈ productRing C k :=
  productClass_mem_productRing C k ((forall_mem_levelWeights_iff C k x).2 hx)

/-- **Outside the source's domain.** If a member of the family is not of finite type, or not
indecomposable, so that it is not the datum of a simple group, then there is no tuple of weights
and the Verlinde algebra is the zero ring. -/
theorem productRing_eq_zero_of_not (j₀ : J)
    (h : ¬((C j₀).IsFiniteType ∧ (C j₀).IsIndecomposable)) :
    IsEmpty (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) ∧ ∀ a b : productRing C k, a = b := by
  have h0 : IsEmpty (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :=
    ⟨fun σ => Finset.eq_empty_iff_forall_notMem.1 (levelWeights_eq_empty (C j₀) (k j₀) h)
      (σ j₀).1 (σ j₀).2⟩
  exact ⟨h0, fun a b => Subtype.ext (funext fun σ => h0.elim σ)⟩

/-- If every factor has a weight of its level, as the data of simple groups have, the Verlinde
algebra is not the zero ring. -/
theorem nontrivial_productRing (h : ∀ j, (levelWeights (C j) (k j)).Nonempty) :
    Nontrivial (productRing C k) := by
  choose σ hσ using h
  refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
  have h1 : (1 : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) (fun j => ⟨σ j, hσ j⟩) = 0 :=
    congrFun (congrArg Subtype.val h10) _
  exact one_ne_zero h1

/-- **The trivial group.** For the empty family, the group with no simple factor, there is one
tuple of weights, the class of the empty tuple is the unit, and the Verlinde algebra is the
ring of integers: the least subring of the ring of functions. -/
theorem productRing_of_isEmpty [IsEmpty J] : productRing C k = ⊥ := by
  refine le_antisymm (Subring.closure_le.2 ?_) bot_le
  rintro _ ⟨x, -, rfl⟩
  have h : productClass C k x = 1 := by
    funext σ
    change ∏ j, simpleClass (C j) (k j) (x j) (σ j) = 1
    rw [Finset.univ_eq_empty, Finset.prod_empty]
  rw [h]
  exact one_mem _

/-- **The ring of a product is spanned by the classes when the rings of the factors are.**  If
in every factor the Verlinde ring is the set of the combinations with integer coefficients of
the classes of the weights of its level, then the Verlinde algebra of the family is the set of
the combinations with integer coefficients of the classes `[V_x]` of the tuples `x` of such
weights: the classes span the free abelian group of the source. -/
theorem mem_productRing_iff_mem_span
    (h : ∀ j, ∀ f ∈ ring (C j) (k j),
      f ∈ Submodule.span ℤ (simpleClass (C j) (k j) '' ↑(levelWeights (C j) (k j))))
    (f : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) :
    f ∈ productRing C k ↔
      f ∈ Submodule.span ℤ (productClass C k '' {x | ∀ j, x j ∈ levelWeights (C j) (k j)}) := by
  set S := Submodule.span ℤ (productClass C k '' {x | ∀ j, x j ∈ levelWeights (C j) (k j)})
    with hS
  have key : ∀ g : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)} → ℂ,
      (∀ j, g j ∈ ring (C j) (k j)) →
      (fun σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)} => ∏ j, g j (σ j)) ∈ S := fun g hg =>
    Submodule.pi_prod_mem_span (R := ℤ) (fun j => simpleClass (C j) (k j))
      (fun j => levelWeights (C j) (k j)) g fun j => h j (g j) (hg j)
  have hone : (1 : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) ∈ S := by
    have h1 := key (fun _ => 1) fun j => one_mem _
    have e : (fun σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)} =>
        ∏ j, (1 : {σ // σ ∈ levelWeights (C j) (k j)} → ℂ) (σ j)) = 1 := by
      funext σ
      exact Finset.prod_const_one
    rwa [e] at h1
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    intro a ha b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨y, hy, rfl⟩
        have h2 := key (fun j => simpleClass (C j) (k j) (x j) * simpleClass (C j) (k j) (y j))
          fun j => mul_mem (simpleClass_mem_ring (C j) (k j) (hx j))
            (simpleClass_mem_ring (C j) (k j) (hy j))
        have e : (fun σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)} =>
            ∏ j, (simpleClass (C j) (k j) (x j) * simpleClass (C j) (k j) (y j)) (σ j)) =
            productClass C k x * productClass C k y := by
          funext σ
          exact Finset.prod_mul_distrib
        rwa [e] at h2
      · rw [mul_zero]
        exact S.zero_mem
      · intro b c _ _ hb hc
        rw [mul_add]
        exact S.add_mem hb hc
      · intro c b _ hb
        rw [mul_smul_comm]
        exact S.smul_mem c hb
    · rw [zero_mul]
      exact S.zero_mem
    · intro a c _ _ ha hc
      rw [add_mul]
      exact S.add_mem ha hc
    · intro c a _ ha
      rw [smul_mul_assoc]
      exact S.smul_mem c ha
  constructor
  · intro hf
    refine Subring.closure_induction (p := fun f _ => f ∈ S) ?_ S.zero_mem hone ?_ ?_ ?_ hf
    · exact fun f hf => Submodule.subset_span hf
    · exact fun a b _ _ ha hb => S.add_mem ha hb
    · exact fun a _ ha => S.neg_mem ha
    · exact fun a b _ _ ha hb => hmul a ha b hb
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · exact fun f hf => Subring.subset_closure hf
    · exact zero_mem _
    · exact fun a b _ _ ha hb => add_mem ha hb
    · exact fun c a _ ha => zsmul_mem ha c

/-- **The classes are independent when those of the factors are.**  If in every factor the
classes of the weights of its level are linearly independent functions, then so are the classes
`[V_x]` of the tuples `x` of such weights: with `mem_productRing_iff_mem_span` they are then a
basis of the Verlinde algebra over `ℤ`, and a basis over `ℂ` of the algebra of all functions. -/
theorem linearIndependent_productClass
    (h : ∀ j, LinearIndependent ℂ fun x : {x // x ∈ levelWeights (C j) (k j)} =>
      (simpleClass (C j) (k j) x : {σ // σ ∈ levelWeights (C j) (k j)} → ℂ)) :
    LinearIndependent ℂ fun x : ∀ j, {x // x ∈ levelWeights (C j) (k j)} =>
      productClass C k fun j => (x j : I j → ℤ) :=
  LinearIndependent.pi_prod
    (fun j (x : {x // x ∈ levelWeights (C j) (k j)}) => simpleClass (C j) (k j) x) h
    fun _ => rfl

/-- **The free abelian group of the source.**  If in every factor the Verlinde ring is spanned
over `ℤ` by the classes of the weights of its level and these classes are linearly independent,
then the classes `[V_x]` of the tuples `x` of weights are a basis over `ℤ` of the Verlinde
algebra of the family. -/
theorem exists_basis_productRing
    (hspan : ∀ j, ∀ f ∈ ring (C j) (k j),
      f ∈ Submodule.span ℤ (simpleClass (C j) (k j) '' ↑(levelWeights (C j) (k j))))
    (hli : ∀ j, LinearIndependent ℂ fun x : {x // x ∈ levelWeights (C j) (k j)} =>
      (simpleClass (C j) (k j) x : {σ // σ ∈ levelWeights (C j) (k j)} → ℂ)) :
    ∃ b : Module.Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k),
      ∀ x, (b x : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) =
        productClass C k fun j => (x j : I j → ℤ) := by
  classical
  let v : (∀ j, {x // x ∈ levelWeights (C j) (k j)}) → productRing C k := fun x =>
    ⟨productClass C k fun j => (x j : I j → ℤ),
      productClass_mem_productRing C k fun j => (x j).2⟩
  have hv : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℤ fun x : ∀ j, {x // x ∈ levelWeights (C j) (k j)} =>
        productClass C k fun j => (x j : I j → ℤ) :=
      (linearIndependent_productClass C k hli).restrict_scalars (R := ℤ) fun a b h => by
        simpa using h
    exact LinearIndependent.of_comp (productRing C k).subtype.toAddMonoidHom.toIntLinearMap h1
  have e : productClass C k '' {x | ∀ j, x j ∈ levelWeights (C j) (k j)} =
      Set.range fun x : ∀ j, {x // x ∈ levelWeights (C j) (k j)} =>
        productClass C k fun j => (x j : I j → ℤ) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun j => ⟨x j, hx j⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun j => x j, fun j => (x j).2, rfl⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨f, hf⟩ -
    have hf' := (mem_productRing_iff_mem_span C k hspan f).1 hf
    rw [e] at hf'
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hf'
    have h : (⟨∑ x, c x • productClass C k fun j => (x j : I j → ℤ), hf⟩ : productRing C k) =
        ∑ x, c x • v x := by
      apply Subtype.ext
      simp [v]
    rw [h]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  exact ⟨Module.Basis.mk hv hsp, fun x => by rw [Module.Basis.mk_apply]⟩

/-- **The rank.**  Under the same hypotheses the Verlinde algebra of the family is a free
abelian group whose rank is the number of the tuples of weights. -/
theorem finrank_productRing
    (hspan : ∀ j, ∀ f ∈ ring (C j) (k j),
      f ∈ Submodule.span ℤ (simpleClass (C j) (k j) '' ↑(levelWeights (C j) (k j))))
    (hli : ∀ j, LinearIndependent ℂ fun x : {x // x ∈ levelWeights (C j) (k j)} =>
      (simpleClass (C j) (k j) x : {σ // σ ∈ levelWeights (C j) (k j)} → ℂ)) :
    Module.Free ℤ (productRing C k) ∧
      Module.finrank ℤ (productRing C k) = ∏ j, (levelWeights (C j) (k j)).card := by
  classical
  obtain ⟨b, -⟩ := exists_basis_productRing C k hspan hli
  refine ⟨Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Fintype.card_coe _

/-- **The rings of the factors generate the ring of the product.**  For a family of data of
simple Lie algebras, each with its own level, the Verlinde algebra is generated by the copies of
the rings `Verlinde.ring (C j) (k j)` of the factors, the functions `σ ↦ f (σ j)`: it is the image
of their tensor product. -/
theorem productRing_eq_closure_ring (hC : ∀ j, (C j).IsFiniteType)
    (hI : ∀ j, (C j).IsIndecomposable) :
    productRing C k = Subring.closure
      {F : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ |
        ∃ j, ∃ f ∈ ring (C j) (k j), F = fun σ => f (σ j)} := by
  classical
  refine le_antisymm (Subring.closure_le.2 ?_) (Subring.closure_le.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have e : productClass C k x = ∏ j, fun σ => simpleClass (C j) (k j) (x j) (σ j) := by
      funext σ
      rw [Finset.prod_apply]
      rfl
    rw [SetLike.mem_coe, e]
    exact prod_mem fun j _ =>
      Subring.subset_closure ⟨j, _, simpleClass_mem_ring (C j) (k j) (hx j), rfl⟩
  · rintro _ ⟨j, f, hf, rfl⟩
    let e : ({σ // σ ∈ levelWeights (C j) (k j)} → ℂ) →+*
        ((∀ i, {σ // σ ∈ levelWeights (C i) (k i)}) → ℂ) :=
      RingHom.pi fun σ => Pi.evalRingHom (fun _ => ℂ) (σ j)
    suffices h : ∀ x ∈ levelWeights (C j) (k j),
        e (simpleClass (C j) (k j) x) ∈ productRing C k by
      have hle : ring (C j) (k j) ≤ (productRing C k).comap e :=
        Subring.closure_le.2 fun g hg => by
          obtain ⟨x, hx, rfl⟩ := hg
          exact h x hx
      exact hle hf
    intro x hx
    have hy : ∀ i, Function.update (0 : ∀ i, I i → ℤ) j x i ∈ levelWeights (C i) (k i) := by
      intro i
      rcases eq_or_ne i j with rfl | hij
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hij]
        exact zero_mem_levelWeights (C i) (hC i) (hI i) (k i)
    have hval : e (simpleClass (C j) (k j) x) =
        productClass C k (Function.update 0 j x) := by
      funext σ
      change simpleClass (C j) (k j) x (σ j) =
        ∏ i, simpleClass (C i) (k i) (Function.update (0 : ∀ i, I i → ℤ) j x i) (σ i)
      rw [Finset.prod_eq_single j (fun i _ hij => by
        rw [Function.update_of_ne hij]
        exact congrFun (simpleClass_zero (C i) (k i) (hC i)) (σ i)) (by simp),
        Function.update_self]
    rw [hval]
    exact productClass_mem_productRing C k hy

end general

/-! ### The fusion ring of the conformal blocks -/

section conformalBlocks

open CFT LieAlgebra Module FurtherNotions FurtherNotions.FusionRing
open scoped Manifold ContDiff

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The free abelian group on the classes.**  For every family of data of simple groups the
classes `[V_x]` of the tuples `x` of weights of the levels `k j` are a basis over `ℤ` of the
Verlinde algebra. -/
theorem exists_basis_productRing_of_isFiniteType {I : J → Type*} [∀ j, Fintype (I j)]
    [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} (hC : ∀ j, (C j).IsFiniteType)
    (hI : ∀ j, (C j).IsIndecomposable) (k : J → ℕ) :
    ∃ b : Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k),
      ∀ x, (b x : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) =
        productClass C k fun j => (x j : I j → ℤ) := by
  obtain ⟨b, hb⟩ := exists_basis_levelClass hC hI k
  exact ⟨b, fun x => congrArg Subtype.val (hb x)⟩

variable {I : J → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  {C : ∀ j, CartanDatum (I j)} (hC : ∀ j, (C j).IsFiniteType) (hI : ∀ j, (C j).IsIndecomposable)

include hC hI

/-- **The fusion coefficients are the dimensions of the conformal blocks.**  Let the simple Lie
algebras `g j` have the Cartan data `C j`.  The classes of the representations `V_x` of level `k`
are a basis of the Verlinde algebra over `ℤ`, and the coefficient at `V_z` of the product of the
classes of `V_x` and `V_y` is the dimension of the space of conformal blocks of `V_x`, `V_y` and the
dual of `V_z` at three points of the sphere. -/
theorem exists_basis_productRing_mul_eq_finsum {g : J → Type} [∀ j, LieRing (g j)]
    [∀ j, LieAlgebra ℂ (g j)] [∀ j, FiniteDimensional ℂ (g j)] [∀ j, IsSimple ℂ (g j)]
    {A : ∀ j, AffineDatum (I j) (g j)} (hA : ∀ j i i', (A j).gen.A i i' = (C j).cartan i' i)
    (hcm : ∀ j, (A j).comark = (C j).comark) (k : J → ℕ) {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X]
    (hX : Surface.IsOfType X 0 0 0) (P : InsertionData X (Fin 3)) :
    ∃ b : Basis (∀ j, (A j).Label (k j)) ℤ (productRing C k),
      (∀ x, (b x : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) =
        productClass C k fun j i => ((x j).1 i : ℤ)) ∧
      ∀ x y : ∀ j, (A j).Label (k j), b x * b y = ∑ᶠ z : ∀ j, (A j).Label (k j),
        finrank ℂ (conformalBlocks P fun i => productRep A k
          (![x, y, fun j => (A j).dualLabel (k j) (z j)] i)) • b z :=
  exists_basis_mul_eq_finsum hC hI hA hcm hX P

/-- **The Verlinde algebra is the fusion ring of the conformal blocks.**  For every family of data
of simple groups there are simple Lie algebras with these data, and the free abelian group on their
representations of level `k`, with the dimensions of the spaces of conformal blocks at three points
of the sphere as fusion coefficients, is isomorphic to the Verlinde algebra.  The isomorphism takes
`V_x` to its class. -/
theorem exists_ringEquiv_fusionRing :
    ∃ (g : J → Type) (_ : ∀ j, LieRing (g j)) (_ : ∀ j, LieAlgebra ℂ (g j))
      (_ : ∀ j, FiniteDimensional ℂ (g j)) (_ : ∀ j, IsSimple ℂ (g j))
      (A : ∀ j, AffineDatum (I j) (g j)), (∀ j i i', (A j).gen.A i i' = (C j).cartan i' i) ∧
      ∀ (k : J → ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
        [CompactSpace X] [ConnectedSpace X], Surface.IsOfType X 0 0 0 →
        ∀ P : InsertionData X (Fin 3), ∃ e : FusionRing (fusionNumber A k P) ≃+* productRing C k,
          ∀ x, (e (FusionRing.of _ x) : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) =
            productClass C k fun j i => ((x j).1 i : ℤ) := by
  choose g _ _ _ _ A hA hcm using fun j => exists_lieAlgebra (hC j) (hI j)
  exact ⟨g, inferInstance, inferInstance, inferInstance, inferInstance, A, hA,
    fun k X _ _ _ _ _ hX P => exists_ringEquiv_productRing hC hI hA hcm hX P⟩

end conformalBlocks

/-! ### One simple factor -/

/-- **One simple factor gives the Verlinde ring.**  For the family with the one member `C` and
the level `k`, a function `f` of the tuples `(σ)` of one weight belongs to the Verlinde algebra
of the family exactly when the function `σ ↦ f (σ)` belongs to the Verlinde ring
`Verlinde.ring C k` of `C` at level `k`. -/
theorem mem_productRing_unit_iff {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (k : ℕ) (f : (Unit → {σ // σ ∈ levelWeights C k}) → ℂ) :
    f ∈ productRing (fun _ : Unit => C) (fun _ => k) ↔
      (fun σ : {σ // σ ∈ levelWeights C k} => f fun _ => σ) ∈ ring C k := by
  let e : ((Unit → {σ // σ ∈ levelWeights C k}) → ℂ) →+* ({σ // σ ∈ levelWeights C k} → ℂ) :=
    RingHom.pi fun σ => Pi.evalRingHom (fun _ => ℂ) fun _ => σ
  have hclass : ∀ x : Unit → I → ℤ,
      e (productClass (fun _ : Unit => C) (fun _ => k) x) = simpleClass C k (x ()) := by
    intro x
    funext σ
    change ∏ j : Unit, simpleClass C k (x j) σ = simpleClass C k (x ()) σ
    rw [Fintype.prod_unique]
  have hmap : (productRing (fun _ : Unit => C) fun _ => k).map e = ring C k := by
    rw [productRing, RingHom.map_closure, ring]
    congr 1
    ext g
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x (), hx (), (hclass x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨fun _ => x, fun _ => hx, rfl⟩, hclass _⟩
  constructor
  · intro hf
    rw [← hmap]
    exact Subring.mem_map.2 ⟨f, hf, rfl⟩
  · intro hf
    rw [← hmap] at hf
    obtain ⟨g, hg, hgf⟩ := hf
    have e1 : g = f := by
      funext τ
      exact congrFun hgf (τ ())
    rwa [← e1]

/-- For one factor the class of the tuple `(x)` is the class of `x` in the Verlinde ring. -/
theorem productClass_unit_apply {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (k : ℕ) (x : I → ℤ) (σ : {σ // σ ∈ levelWeights C k}) :
    productClass (fun _ : Unit => C) (fun _ => k) (fun _ => x) (fun _ => σ) =
      simpleClass C k x σ := by
  change ∏ j : Unit, simpleClass C k x σ = simpleClass C k x σ
  rw [Fintype.prod_unique]

/-! ### Products of copies of `SU(2)` -/

section typeA1

variable {J : Type*} [Fintype J]

/-- The class `[V_n]` of the representation `V_{n_1} ⊠ ⋯ ⊠ V_{n_r}` of the loop group of
`SU(2) × ⋯ × SU(2)`, with one factor for each `j`, at the level `k`: the class of the tuple of
the highest weights `n j` of `sl₂`. -/
noncomputable def classPowA1 (k n : J → ℕ) :
    (∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ :=
  productClass (fun _ : J => typeA 1) k fun j _ => (n j : ℤ)

/-- **The values of the classes.** For `SU(2) × ⋯ × SU(2)` the value of the class `[V_n]` at
the tuple `σ` is the product of the values `sin ((n_j + 1) x_j) / sin x_j` of the characters of
the representations of dimension `n_j + 1` at the angles `x_j = (σ_j + 1) π / (k_j + 2)`. -/
theorem classPowA1_apply (k n : J → ℕ) (σ : ∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) :
    classPowA1 k n σ = ∏ j,
      ((Real.sin (((n j : ℝ) + 1) * (Real.pi * (((σ j).1 0 : ℝ) + 1) / ((k j : ℝ) + 2))) /
        Real.sin (Real.pi * (((σ j).1 0 : ℝ) + 1) / ((k j : ℝ) + 2)) : ℝ) : ℂ) := by
  change ∏ j, simpleClass (typeA 1) (k j) (fun _ => (n j : ℤ)) (σ j) = _
  exact Finset.prod_congr rfl fun j _ => by rw [simpleClass_typeA1]; rfl

/-- The value of the class `[V_n]` is the product of the values of the classes of the factors. -/
theorem classPowA1_apply' (k n : J → ℕ) (σ : ∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) :
    classPowA1 k n σ = ∏ j, classTypeA1 (k j) (n j) (σ j) :=
  classPowA1_apply k n σ

/-- The classes `[V_n]` with `n j ≤ k j` for every `j` belong to the Verlinde algebra. -/
theorem classPowA1_mem_productRing (k n : J → ℕ) (hn : ∀ j, n j ≤ k j) :
    classPowA1 k n ∈ productRing (fun _ : J => typeA 1) k :=
  productClass_mem_productRing _ k fun j =>
    (mem_levelWeights_typeA1 (k j) _).2 ⟨by positivity, by exact_mod_cast hn j⟩

/-- The class of the vacuum is the unit. -/
theorem classPowA1_zero (k : J → ℕ) : classPowA1 k 0 = 1 := by
  funext σ
  rw [classPowA1_apply']
  exact Finset.prod_eq_one fun j _ => by rw [Pi.zero_apply, classTypeA1_zero]; rfl

/-- **The fusion rule of `SU(2) × ⋯ × SU(2)`**: the truncated Clebsch–Gordan rule in each
factor.  For `m j, n j ≤ k j` the product `[V_m] [V_n]` is the sum of the classes
`[V_{m + n - 2 l}]` over the tuples `l` with `max (m j + n j - k j) 0 ≤ l j ≤ min (m j) (n j)`:
every fusion coefficient is `0` or `1`, the product over the factors of those of `SU(2)` at the
levels `k j`. -/
theorem classPowA1_mul [DecidableEq J] (k m n : J → ℕ) (hm : ∀ j, m j ≤ k j)
    (hn : ∀ j, n j ≤ k j) :
    classPowA1 k m * classPowA1 k n =
      ∑ l ∈ Fintype.piFinset fun j => Icc (m j + n j - k j) (min (m j) (n j)),
        classPowA1 k fun j => m j + n j - 2 * l j := by
  funext σ
  rw [Finset.sum_apply]
  simp only [Pi.mul_apply, classPowA1_apply']
  rw [← Finset.prod_mul_distrib,
    ← Finset.prod_univ_sum (fun j => Icc (m j + n j - k j) (min (m j) (n j)))
      fun j l => classTypeA1 (k j) (m j + n j - 2 * l) (σ j)]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (congrFun (classTypeA1_mul_truncated (k j) (m j) (n j) (hm j) (hn j)) (σ j)).trans
    (Finset.sum_apply (σ j) _ _)

/-- **The fusion product of the Verlinde algebra of `SU(2) × ⋯ × SU(2)`.**  If the elements `a`
and `b` of the ring are the classes `[V_m]` and `[V_n]`, with `m j, n j ≤ k j`, then `a b` is the
sum of the classes `[V_{m + n - 2 l}]` over the tuples `l` with
`max (m j + n j - k j) 0 ≤ l j ≤ min (m j) (n j)`, the truncated Clebsch–Gordan rule in each
factor: the fusion coefficients are `0` or `1`. -/
theorem productRing_mul_typeA1 [DecidableEq J] (k m n : J → ℕ) (hm : ∀ j, m j ≤ k j)
    (hn : ∀ j, n j ≤ k j) (a b : productRing (fun _ : J => typeA 1) k)
    (ha : (a : (∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ) = classPowA1 k m)
    (hb : (b : (∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ) = classPowA1 k n) :
    ((a * b : productRing (fun _ : J => typeA 1) k) :
        (∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ) =
      ∑ l ∈ Fintype.piFinset fun j => Icc (m j + n j - k j) (min (m j) (n j)),
        classPowA1 k fun j => m j + n j - 2 * l j := by
  rw [Subring.coe_mul, ha, hb]
  exact classPowA1_mul k m n hm hn

/-- Every element of the Verlinde ring of `sl₂` at level `k` is a combination with integer
coefficients of the classes of the weights of level at most `k`. -/
theorem mem_span_simpleClass_typeA1 (k : ℕ) (f : complexification (typeA 1) k)
    (hf : f ∈ ring (typeA 1) k) :
    f ∈ Submodule.span ℤ (simpleClass (typeA 1) k '' ↑(levelWeights (typeA 1) k)) := by
  obtain ⟨c, rfl⟩ := (mem_ring_typeA1_iff k f).1 hf
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨fun _ => (n : ℤ), Finset.mem_coe.2 ((mem_levelWeights_typeA1 k _).2
    ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 n.2⟩), simpleClass_typeA1 k n⟩

/-- **The basis of the source, spanning.** The Verlinde algebra of `SU(2) × ⋯ × SU(2)` at the
level `k` is the set of the combinations with integer coefficients of the classes `[V_n]` with
`n j ≤ k j` for every `j`, one for each tuple of weights of the levels `k j`. -/
theorem mem_productRing_typeA1_iff [DecidableEq J] (k : J → ℕ)
    (f : (∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ) :
    f ∈ productRing (fun _ : J => typeA 1) k ↔
      ∃ c : (∀ j, Fin (k j + 1)) → ℤ, ∑ a, c a • classPowA1 k (fun j => (a j : ℕ)) = f := by
  rw [mem_productRing_iff_mem_span _ k fun j => mem_span_simpleClass_typeA1 (k j),
    ← Submodule.mem_span_range_iff_exists_fun ℤ]
  have e : productClass (fun _ : J => typeA 1) k ''
      {x | ∀ j, x j ∈ levelWeights (typeA 1) (k j)} =
      Set.range fun a : ∀ j, Fin (k j + 1) => classPowA1 k fun j => (a j : ℕ) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' := fun j => (mem_levelWeights_typeA1 (k j) (x j)).1 (hx j)
      refine ⟨fun j => ⟨(x j 0).toNat, ?_⟩, ?_⟩
      · have := hx' j
        omega
      · change productClass _ k (fun j _ => (((x j 0).toNat : ℕ) : ℤ)) = productClass _ k x
        congr 1
        funext j i
        rw [Int.toNat_of_nonneg (hx' j).1, Fin.eq_zero i]
    · rintro ⟨a, rfl⟩
      refine ⟨fun j _ => ((a j : ℕ) : ℤ), fun j => (mem_levelWeights_typeA1 (k j) _).2
        ⟨Int.natCast_nonneg _, ?_⟩, rfl⟩
      have h : ((a j : ℕ) : ℤ) ≤ (k j : ℤ) := by exact_mod_cast Nat.lt_succ_iff.1 (a j).2
      exact h
  rw [e]

/-- **The basis of the source, independence.** The classes `[V_n]` with `n j ≤ k j` for every
`j` are linearly independent functions: the Verlinde algebra of `SU(2) × ⋯ × SU(2)` is the free
abelian group on these classes. -/
theorem linearIndependent_classPowA1 [DecidableEq J] (k : J → ℕ) :
    LinearIndependent ℂ fun a : ∀ j, Fin (k j + 1) => classPowA1 k fun j => (a j : ℕ) := by
  have h := LinearIndependent.pi_prod (K := ℂ)
    (X := fun j => {σ // σ ∈ levelWeights (typeA 1) (k j)})
    (fun j (n : Fin (k j + 1)) =>
      (classTypeA1 (k j) n : {σ // σ ∈ levelWeights (typeA 1) (k j)} → ℂ))
    (fun j => linearIndependent_classTypeA1 (k j))
    (fun j => by rw [Fintype.card_fin, Fintype.card_coe, card_levelWeights_typeA1])
  have e : (fun a : ∀ j, Fin (k j + 1) => classPowA1 k fun j => (a j : ℕ)) =
      fun (a : ∀ j, Fin (k j + 1)) (σ : ∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) =>
        ∏ j, classTypeA1 (k j) (a j) (σ j) := by
    funext a σ
    exact classPowA1_apply' k _ σ
  rw [e]
  exact h

/-- **The basis of the source.** The Verlinde algebra of `SU(2) × ⋯ × SU(2)` at the level `k`
has a basis over `ℤ` indexed by the tuples `n` with `n j ≤ k j`, the tuples of weights of the
levels `k j`, whose member at `n` is the class `[V_n]`: the function with the value
`∏ j, sin ((n_j + 1) x_j) / sin x_j` at the tuple `σ` of weights, where
`x_j = (σ_j + 1) π / (k_j + 2)`. -/
theorem exists_basis_productRing_typeA1 [DecidableEq J] (k : J → ℕ) :
    ∃ b : Module.Basis (∀ j, Fin (k j + 1)) ℤ (productRing (fun _ : J => typeA 1) k),
      ∀ (n : ∀ j, Fin (k j + 1)) (σ : ∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}),
        (b n : (∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ) σ = ∏ j,
          ((Real.sin ((((n j : ℕ) : ℝ) + 1) *
              (Real.pi * (((σ j).1 0 : ℝ) + 1) / ((k j : ℝ) + 2))) /
            Real.sin (Real.pi * (((σ j).1 0 : ℝ) + 1) / ((k j : ℝ) + 2)) : ℝ) : ℂ) := by
  let v : (∀ j, Fin (k j + 1)) → productRing (fun _ : J => typeA 1) k := fun a =>
    ⟨classPowA1 k fun j => (a j : ℕ),
      classPowA1_mem_productRing k _ fun j => Nat.lt_succ_iff.1 (a j).2⟩
  have hli : LinearIndependent ℤ v := by
    have h1 : LinearIndependent ℤ
        fun a : ∀ j, Fin (k j + 1) => classPowA1 k fun j => (a j : ℕ) :=
      (linearIndependent_classPowA1 k).restrict_scalars (R := ℤ) fun a b h => by
        simpa using h
    exact LinearIndependent.of_comp
      (productRing (fun _ : J => typeA 1) k).subtype.toAddMonoidHom.toIntLinearMap h1
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    rintro ⟨f, hf⟩ -
    obtain ⟨c, rfl⟩ := (mem_productRing_typeA1_iff k f).1 hf
    have h : (⟨∑ a, c a • classPowA1 k fun j => (a j : ℕ), hf⟩ :
        productRing (fun _ : J => typeA 1) k) = ∑ a, c a • v a := by
      apply Subtype.ext
      simp [v]
    rw [h]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨Module.Basis.mk hli hsp, fun n σ => ?_⟩
  rw [Module.Basis.mk_apply]
  exact classPowA1_apply k _ σ

/-- **The rank.** The Verlinde algebra of `SU(2) × ⋯ × SU(2)` at the level `k` is a free abelian
group of rank `∏ j, (k j + 1)`, the number of the tuples of weights of the levels `k j`. -/
theorem finrank_productRing_typeA1 [DecidableEq J] (k : J → ℕ) :
    Module.Free ℤ (productRing (fun _ : J => typeA 1) k) ∧
      Module.finrank ℤ (productRing (fun _ : J => typeA 1) k) = ∏ j, (k j + 1) := by
  obtain ⟨b, -⟩ := exists_basis_productRing_typeA1 k
  refine ⟨Module.Free.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => Fintype.card_fin _

/-- **The complexification.** The Verlinde algebra of `SU(2) × ⋯ × SU(2)` spans over `ℂ` the
algebra of all the complex functions on the tuples of weights: with the rank over `ℤ`, this
algebra is the Verlinde algebra with complex coefficients. -/
theorem span_productRing_typeA1 [DecidableEq J] (k : J → ℕ) :
    Submodule.span ℂ (productRing (fun _ : J => typeA 1) k :
      Set ((∀ j, {σ // σ ∈ levelWeights (typeA 1) (k j)}) → ℂ)) = ⊤ := by
  have h := (linearIndependent_classPowA1 k).span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi, Fintype.card_pi]
    exact Finset.prod_congr rfl fun j _ => by
      rw [Fintype.card_fin, Fintype.card_coe, card_levelWeights_typeA1])
  refine top_le_iff.1 (h ▸ Submodule.span_mono ?_)
  rintro _ ⟨a, rfl⟩
  exact classPowA1_mem_productRing k _ fun j => Nat.lt_succ_iff.1 (a j).2

/-- **Not in the ring.** Half the unit is not in the Verlinde algebra of `SU(2) × ⋯ × SU(2)`:
its coefficient on the class of the vacuum is not an integer. -/
theorem half_notMem_productRing_typeA1 [DecidableEq J] (k : J → ℕ) :
    (fun _ => (1 / 2 : ℂ)) ∉ productRing (fun _ : J => typeA 1) k := by
  intro hf
  obtain ⟨c, hc⟩ := (mem_productRing_typeA1_iff k _).1 hf
  have h0 : classPowA1 k (fun j => ((0 : Fin (k j + 1)) : ℕ)) = 1 := by
    have e : (fun j => ((0 : Fin (k j + 1)) : ℕ)) = (0 : J → ℕ) := funext fun j => rfl
    rw [e, classPowA1_zero]
  have hsum : ∑ a : ∀ j, Fin (k j + 1),
      ((c a : ℂ) - if a = (fun j => (0 : Fin (k j + 1))) then (1 / 2 : ℂ) else 0) •
        classPowA1 k (fun j => (a j : ℕ)) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, h0]
    have hc' : ∑ a : ∀ j, Fin (k j + 1), (c a : ℂ) • classPowA1 k (fun j => (a j : ℕ)) =
        fun _ => (1 / 2 : ℂ) := by
      rw [← hc]
      exact Finset.sum_congr rfl fun a _ => (Int.cast_smul_eq_zsmul ℂ (c a) _)
    rw [hc']
    funext σ
    simp
  have h1 := Fintype.linearIndependent_iff.1 (linearIndependent_classPowA1 k) _ hsum
    (fun j => (0 : Fin (k j + 1)))
  rw [if_pos rfl, sub_eq_zero] at h1
  have h2 : ((2 * c fun j => (0 : Fin (k j + 1)) : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by
    push_cast
    rw [h1]
    norm_num
  have h3 := Int.cast_injective h2
  omega

end typeA1

/-! ### `SU(2) × SU(2)` -/

/-- **`SU(2) × SU(2)` at the level `(1, 1)`: the values.** The class of `V_1 ⊠ V_1` belongs to
the Verlinde algebra and has the value `(-1) ^ (σ_0 + σ_1)` at the pair `(σ_0, σ_1)` of weights
`0` or `1`: it is the product of the two nontrivial characters of the group with two elements,
one in each variable. -/
theorem productClass_typeA1_level_one :
    productClass (fun _ : Fin 2 => typeA 1) (fun _ => 1) (fun _ _ => 1) ∈
        productRing (fun _ : Fin 2 => typeA 1) (fun _ => 1) ∧
      ∀ σ : ∀ _ : Fin 2, {σ // σ ∈ levelWeights (typeA 1) 1},
        productClass (fun _ : Fin 2 => typeA 1) (fun _ => 1) (fun _ _ => 1) σ =
          (if (σ 0).1 0 = 0 then 1 else -1) * (if (σ 1).1 0 = 0 then 1 else -1) := by
  refine ⟨productClass_mem_productRing _ _ fun _ =>
    (TypeA1.mem_levelWeights 1 _).2 ⟨zero_le_one, le_of_eq Nat.cast_one.symm⟩, fun σ => ?_⟩
  change ∏ j : Fin 2, simpleClass (typeA 1) 1 (fun _ => 1) (σ j) = _
  rw [Fin.prod_univ_two, TypeA1.simpleClass_level_one_apply, TypeA1.simpleClass_level_one_apply]

/-- **`SU(2) × SU(2)` at the level `(1, 1)`: the fusion rules.** If the elements `a` and `b` of
the Verlinde algebra are the classes of `V_1 ⊠ V_0` and of `V_0 ⊠ V_1`, then `a a = b b = 1` and
`a b` is the class of `V_1 ⊠ V_1`: with the rank `4`, the Verlinde algebra is the group ring of
the product of two groups with two elements. -/
theorem productRing_typeA1_level_one_mul
    (a b : productRing (fun _ : Fin 2 => typeA 1) fun _ => 1)
    (ha : (a : (∀ _ : Fin 2, {σ // σ ∈ levelWeights (typeA 1) 1}) → ℂ) =
      classPowA1 (fun _ : Fin 2 => 1) ![1, 0])
    (hb : (b : (∀ _ : Fin 2, {σ // σ ∈ levelWeights (typeA 1) 1}) → ℂ) =
      classPowA1 (fun _ : Fin 2 => 1) ![0, 1]) :
    a * a = 1 ∧ b * b = 1 ∧
      ((a * b : productRing (fun _ : Fin 2 => typeA 1) fun _ => 1) :
        (∀ _ : Fin 2, {σ // σ ∈ levelWeights (typeA 1) 1}) → ℂ) =
          classPowA1 (fun _ : Fin 2 => 1) ![1, 1] := by
  have z0 : ∀ τ : {σ // σ ∈ levelWeights (typeA 1) 1}, classTypeA1 1 0 τ = 1 := fun τ =>
    congrFun (classTypeA1_zero 1) τ
  have sq : ∀ τ : {σ // σ ∈ levelWeights (typeA 1) 1},
      classTypeA1 1 1 τ * classTypeA1 1 1 τ = 1 := fun τ =>
    congrFun classTypeA1_level_one_mul τ
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, ?_⟩ <;> rw [Subring.coe_mul] <;>
    simp only [ha, hb] <;> funext σ <;>
    simp only [Pi.mul_apply, classPowA1_apply', Fin.prod_univ_two]
  · change classTypeA1 1 1 (σ 0) * classTypeA1 1 0 (σ 1) *
      (classTypeA1 1 1 (σ 0) * classTypeA1 1 0 (σ 1)) = 1
    rw [z0, mul_one, sq]
  · change classTypeA1 1 0 (σ 0) * classTypeA1 1 1 (σ 1) *
      (classTypeA1 1 0 (σ 0) * classTypeA1 1 1 (σ 1)) = 1
    rw [z0, one_mul, sq]
  · change classTypeA1 1 1 (σ 0) * classTypeA1 1 0 (σ 1) *
      (classTypeA1 1 0 (σ 0) * classTypeA1 1 1 (σ 1)) =
      classTypeA1 1 1 (σ 0) * classTypeA1 1 1 (σ 1)
    rw [z0, z0, mul_one, one_mul]

/-- **One level for each factor.** For `SU(2) × SU(2)` at the level `(0, 1)`, the level `j` on
the factor `j`, the class of `V_0 ⊠ V_1` belongs to the Verlinde algebra, and its value at a
pair of weights is `1` or `-1` as the second weight is `0` or `1`. -/
theorem productClass_typeA1_level_zero_one
    (σ : ∀ j : Fin 2, {σ // σ ∈ levelWeights (typeA 1) (j : ℕ)}) :
    productClass (fun _ : Fin 2 => typeA 1) (fun j => (j : ℕ)) (fun j _ => (j : ℤ)) ∈
        productRing (fun _ : Fin 2 => typeA 1) (fun j => (j : ℕ)) ∧
      productClass (fun _ : Fin 2 => typeA 1) (fun j => (j : ℕ)) (fun j _ => (j : ℤ)) σ =
        if (σ 1).1 0 = 0 then 1 else -1 := by
  refine ⟨productClass_mem_productRing _ _ fun j =>
    (TypeA1.mem_levelWeights _ _).2 ⟨Int.natCast_nonneg _, le_rfl⟩, ?_⟩
  change ∏ j : Fin 2, simpleClass (typeA 1) (j : ℕ) (fun _ => ((j : ℕ) : ℤ)) (σ j) = _
  rw [Fin.prod_univ_two]
  have h0 : simpleClass (typeA 1) ((0 : Fin 2) : ℕ) (fun _ => (((0 : Fin 2) : ℕ) : ℤ)) (σ 0) =
      1 := TypeA1.simpleClass_zero_apply 0 (σ 0)
  have h1 : simpleClass (typeA 1) ((1 : Fin 2) : ℕ) (fun _ => (((1 : Fin 2) : ℕ) : ℤ)) (σ 1) =
      if (σ 1).1 0 = 0 then 1 else -1 := TypeA1.simpleClass_level_one_apply (σ 1)
  rw [h0, h1, one_mul]

/-- **The ranks.** The Verlinde algebra of `SU(2) × SU(2)` is free of rank `4` at the level
`(1, 1)` and of rank `2` at the level `(0, 1)`: the rank is the product of the numbers
`k j + 1` of weights of the two factors, each at its own level. -/
theorem finrank_productRing_typeA1_fin_two :
    Module.finrank ℤ (productRing (fun _ : Fin 2 => typeA 1) fun _ => 1) = 4 ∧
      Module.finrank ℤ (productRing (fun _ : Fin 2 => typeA 1) fun j => (j : ℕ)) = 2 := by
  constructor
  · rw [(finrank_productRing_typeA1 _).2, Fin.prod_univ_two]
    rfl
  · rw [(finrank_productRing_typeA1 _).2, Fin.prod_univ_two]
    rfl

/-- **The integral form.** Half the unit is not in the Verlinde algebra of `SU(2) × SU(2)` at
the level `(0, 0)`, which is the ring of integers and not the field of complex numbers. -/
theorem half_notMem_productRing_typeA1_level_zero :
    (fun _ => (1 / 2 : ℂ)) ∉ productRing (fun _ : Fin 2 => typeA 1) fun _ => 0 :=
  half_notMem_productRing_typeA1 _

/-- **The group is entered by its simple factors.** The datum of type `A₁ × A₁` of the Lie
algebra of `SU(2) × SU(2)`, which is decomposable, has the zero ring as its Verlinde ring
`Verlinde.ring`, at every level; the family of the two data of type `A₁` of the factors has a
Verlinde algebra which is not the zero ring, at every pair of levels. -/
theorem nontrivial_productRing_typeA1_fin_two (k : Fin 2 → ℕ) (l : ℕ) :
    Nontrivial (productRing (fun _ : Fin 2 => typeA 1) k) ∧
      Subsingleton (ring Witness.typeA1A1 l) :=
  ⟨nontrivial_productRing _ k fun j => ⟨0, zero_mem_levelWeights_typeA1 (k j)⟩,
    (ring_typeA1A1 l).1⟩

/-! ### Two factors of different types: `SU(2) × Spin(5)` -/

/-- The Cartan data of the simple factors of `SU(2) × Spin(5)`: the datum `typeA 1` of `sl₂` for
the factor `false` and the datum `typeB2` of `so₅` for the factor `true`. -/
def typeA1B2 : ∀ b : Bool, CartanDatum (Fin (cond b 2 1))
  | false => typeA 1
  | true => typeB2

/-- The classes of the weights of `sl₂` of level at most `k` are linearly independent. -/
theorem linearIndependent_simpleClass_typeA1 (k : ℕ) :
    LinearIndependent ℂ fun x : {x // x ∈ levelWeights (typeA 1) k} =>
      (simpleClass (typeA 1) k x : {σ // σ ∈ levelWeights (typeA 1) k} → ℂ) := by
  have hx : ∀ x : {x // x ∈ levelWeights (typeA 1) k}, 0 ≤ x.1 0 ∧ x.1 0 ≤ k := fun x =>
    (mem_levelWeights_typeA1 k x.1).1 x.2
  let g : {x // x ∈ levelWeights (typeA 1) k} → Fin (k + 1) := fun x =>
    ⟨(x.1 0).toNat, by have := hx x; omega⟩
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    funext i
    have h' : (x.1 0).toNat = (y.1 0).toNat := congrArg Fin.val h
    have h1 := hx x
    have h2 := hx y
    rw [Fin.eq_zero i]
    omega
  have e : (fun x : {x // x ∈ levelWeights (typeA 1) k} =>
      (simpleClass (typeA 1) k x : {σ // σ ∈ levelWeights (typeA 1) k} → ℂ)) =
      (fun n : Fin (k + 1) => classTypeA1 k n) ∘ g := by
    funext x
    have hx' : x.1 = fun _ => (((x.1 0).toNat : ℕ) : ℤ) := by
      funext i
      rw [Int.toNat_of_nonneg (hx x).1, Fin.eq_zero i]
    change simpleClass (typeA 1) k x.1 = classTypeA1 k (x.1 0).toNat
    rw [← simpleClass_typeA1, ← hx']
  rw [e]
  exact (linearIndependent_classTypeA1 k).comp g hg

/-- Every element of the Verlinde ring of `so₅` at level `1` is a combination with integer
coefficients of the classes of the three weights of level at most `1`. -/
theorem mem_span_simpleClass_typeB2_level_one (f : complexification typeB2 1)
    (hf : f ∈ ring typeB2 1) :
    f ∈ Submodule.span ℤ (simpleClass typeB2 1 '' ↑(levelWeights typeB2 1)) := by
  obtain ⟨a, b, c, rfl⟩ := (mem_ring_typeB2_level_one_iff f).1 hf
  have hm : ∀ x ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)),
      simpleClass typeB2 1 x ∈
        Submodule.span ℤ (simpleClass typeB2 1 '' ↑(levelWeights typeB2 1)) := fun x hx =>
    Submodule.subset_span ⟨x, by rw [levelWeights_typeB2_one]; exact hx, rfl⟩
  have h1 : (1 : complexification typeB2 1) = simpleClass typeB2 1 ![0, 0] := by
    have e : (![0, 0] : Fin 2 → ℤ) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [e, simpleClass_zero typeB2 1 typeB2_isFiniteType_and_isIndecomposable.1]
  rw [h1]
  exact add_mem (add_mem (Submodule.smul_mem _ a (hm _ (by simp)))
    (Submodule.smul_mem _ b (hm _ (by simp)))) (Submodule.smul_mem _ c (hm _ (by simp)))

/-- The classes of the three weights of `so₅` of level at most `1` are linearly independent. -/
theorem linearIndependent_simpleClass_typeB2 :
    LinearIndependent ℂ fun x : {x // x ∈ levelWeights typeB2 1} =>
      (simpleClass typeB2 1 x : {σ // σ ∈ levelWeights typeB2 1} → ℂ) := by
  have hx : ∀ x : {x // x ∈ levelWeights typeB2 1},
      x.1 = ![0, 0] ∨ x.1 = ![1, 0] ∨ x.1 = ![0, 1] := fun x => by
    obtain ⟨y, hy⟩ := x
    rw [levelWeights_typeB2_one] at hy
    simpa using hy
  have h10 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
  have h01 : (![0, 1] : Fin 2 → ℤ) ≠ ![0, 0] := by decide
  have h011 : (![0, 1] : Fin 2 → ℤ) ≠ ![1, 0] := by decide
  let g : {x // x ∈ levelWeights typeB2 1} → Fin 3 := fun x =>
    if x.1 = ![0, 0] then 0 else if x.1 = ![1, 0] then 1 else 2
  have hg0 : ∀ x : {x // x ∈ levelWeights typeB2 1}, x.1 = ![0, 0] → g x = 0 := fun x h =>
    if_pos h
  have hg1 : ∀ x : {x // x ∈ levelWeights typeB2 1}, x.1 = ![1, 0] → g x = 1 := fun x h => by
    change (if x.1 = ![0, 0] then (0 : Fin 3) else if x.1 = ![1, 0] then 1 else 2) = 1
    rw [if_neg (h ▸ h10), if_pos h]
  have hg2 : ∀ x : {x // x ∈ levelWeights typeB2 1}, x.1 = ![0, 1] → g x = 2 := fun x h => by
    change (if x.1 = ![0, 0] then (0 : Fin 3) else if x.1 = ![1, 0] then 1 else 2) = 2
    rw [if_neg (h ▸ h01), if_neg (h ▸ h011)]
  have hg : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    rcases hx x with h1 | h1 | h1 <;> rcases hx y with h2 | h2 | h2 <;>
      first
      | exact h1.trans h2.symm
      | (exfalso
         first
         | rw [hg0 x h1, hg1 y h2] at h
         | rw [hg0 x h1, hg2 y h2] at h
         | rw [hg1 x h1, hg0 y h2] at h
         | rw [hg1 x h1, hg2 y h2] at h
         | rw [hg2 x h1, hg0 y h2] at h
         | rw [hg2 x h1, hg1 y h2] at h
         exact absurd h (by decide))
  have e : (fun x : {x // x ∈ levelWeights typeB2 1} =>
      (simpleClass typeB2 1 x : {σ // σ ∈ levelWeights typeB2 1} → ℂ)) =
      ![(1 : complexification typeB2 1), simpleClass typeB2 1 ![1, 0],
        simpleClass typeB2 1 ![0, 1]] ∘ g := by
    funext x
    have h00 : simpleClass typeB2 1 ![0, 0] = (1 : complexification typeB2 1) := by
      have e : (![0, 0] : Fin 2 → ℤ) = 0 := by
        funext j
        fin_cases j <;> rfl
      rw [e, simpleClass_zero typeB2 1 typeB2_isFiniteType_and_isIndecomposable.1]
    rcases hx x with h | h | h
    · change simpleClass typeB2 1 x.1 = _
      rw [Function.comp_apply, hg0 x h, h, h00]
      rfl
    · change simpleClass typeB2 1 x.1 = _
      rw [Function.comp_apply, hg1 x h, h]
      rfl
    · change simpleClass typeB2 1 x.1 = _
      rw [Function.comp_apply, hg2 x h, h]
      rfl
  rw [e]
  exact linearIndependent_simpleClass_typeB2_level_one.comp g hg

/-- **`SU(2) × Spin(5)` at the level `(K, 1)`: the values.** The value of the class `[V_x]` at a
pair of weights is the product of the value of the class of `x true` of `so₅` at level `1` and of
the value of the class of `x false` of `sl₂` at level `K`. -/
theorem productClass_typeA1B2_apply (K : ℕ) (x : ∀ b : Bool, Fin (cond b 2 1) → ℤ)
    (σ : ∀ b : Bool, {σ // σ ∈ levelWeights (typeA1B2 b) (cond b 1 K)}) :
    productClass typeA1B2 (fun b => cond b 1 K) x σ =
      simpleClass typeB2 1 (x true) (σ true) * simpleClass (typeA 1) K (x false) (σ false) := by
  change ∏ b : Bool, simpleClass (typeA1B2 b) (cond b 1 K) (x b) (σ b) = _
  rw [Fintype.prod_bool]
  rfl

/-- **`SU(2) × Spin(5)` at the level `(K, 1)`: the rank.** The Verlinde algebra of the family of
the data of `sl₂` at level `K` and of `so₅` at level `1` is a free abelian group of rank
`3 (K + 1)`, with the classes of the pairs of a weight `n ≤ K` of `sl₂` and of one of the three
weights of `so₅` of level at most `1` as a basis. -/
theorem finrank_productRing_typeA1B2 (K : ℕ) :
    Module.Free ℤ (productRing typeA1B2 fun b => cond b 1 K) ∧
      Module.finrank ℤ (productRing typeA1B2 fun b => cond b 1 K) = 3 * (K + 1) := by
  have h := finrank_productRing typeA1B2 (fun b => cond b 1 K)
    (fun b => by
      cases b
      · exact mem_span_simpleClass_typeA1 K
      · exact mem_span_simpleClass_typeB2_level_one)
    (fun b => by
      cases b
      · exact linearIndependent_simpleClass_typeA1 K
      · exact linearIndependent_simpleClass_typeB2)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [Fintype.prod_bool]
  change (levelWeights typeB2 1).card * (levelWeights (typeA 1) K).card = 3 * (K + 1)
  rw [card_levelWeights_typeA1, levelWeights_typeB2_one]
  rfl

/-- **`SU(2) × Spin(5)` at the level `(K, 1)`: a fusion rule.** If the elements `a` and `b` of
the Verlinde algebra are the classes of `V_0 ⊠ S` and of `V_0 ⊠ V`, with `S` the spin
representation and `V` the vector representation of `so₅`, then `a a = 1 + b`: the fusion rule
of the Ising model in the second factor. -/
theorem productRing_typeA1B2_spin_mul_spin (K : ℕ) (s v : ∀ b : Bool, Fin (cond b 2 1) → ℤ)
    (hs : s true = ![1, 0]) (hs' : s false = 0) (hv : v true = ![0, 1]) (hv' : v false = 0)
    (a b : productRing typeA1B2 fun b => cond b 1 K)
    (ha : (a : (∀ b : Bool, {σ // σ ∈ levelWeights (typeA1B2 b) (cond b 1 K)}) → ℂ) =
      productClass typeA1B2 (fun b => cond b 1 K) s)
    (hb : (b : (∀ b : Bool, {σ // σ ∈ levelWeights (typeA1B2 b) (cond b 1 K)}) → ℂ) =
      productClass typeA1B2 (fun b => cond b 1 K) v) :
    a * a = 1 + b := by
  apply Subtype.ext
  rw [Subring.coe_mul, Subring.coe_add, Subring.coe_one, ha, hb]
  funext σ
  have h0 : simpleClass (typeA 1) K 0 (σ false) = 1 := TypeA1.simpleClass_zero_apply K (σ false)
  have h1 := congrFun simpleClass_typeB2_level_one_spin_mul_spin (σ true)
  change productClass typeA1B2 _ s σ * productClass typeA1B2 _ s σ =
    1 + productClass typeA1B2 _ v σ
  rw [productClass_typeA1B2_apply, productClass_typeA1B2_apply, hs, hs', hv, hv', h0, mul_one,
    mul_one]
  exact h1

end Verlinde.ProductSanity
