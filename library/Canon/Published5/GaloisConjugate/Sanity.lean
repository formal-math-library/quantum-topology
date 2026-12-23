import Canon.Models.Published5.FibonacciMap
import Canon.Published5.GaloisConjugate
import Canon.TensorCat.QuantumSixJ.Sanity

/-!
# Tests for Galois conjugates

* The defining property: the identity functor from a braided categorification to its Galois
  conjugate by `σ` is a braided equivalence of categories that takes the multiple of a morphism by
  `a` to its multiple by `σ a`. This determines the conjugate up to braided equivalence, and braided
  equivalent categorifications have braided equivalent conjugates.
* The numbers that present the category are conjugated: the `6j`-symbols in the same bases, and the
  scalars by which objects braid with themselves.
* Conjugation is an action of the automorphisms of the field.
* The example of the source: the Galois conjugates of the Fibonacci category are the categories
  `YangLee.FibonacciConjugate σ`. Those for which `σ √5 = -√5` are not braided equivalent to the
  Fibonacci category, so conjugation gives new categories with the same fusion rules.
-/

namespace Published5.GaloisConjugateSanity

open CategoryTheory MonoidalCategory TubaWenzl TensorCat YangLee

universe w' w v u v₂ u₂

section Twist

variable {k : Type w'} [Field k] (σ : k ≃+* k) {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C]

/-- A basis of a space of morphisms stays a basis when the scalars act through an automorphism of
the field. -/
noncomputable def twistBasis {ι : Type*} {X Y : C} (b : Module.Basis ι k (X ⟶ Y)) :
    Module.Basis ι k ((LinearTwist.toTwist (σ.symm : k →+* k) C).obj X ⟶
      (LinearTwist.toTwist (σ.symm : k →+* k) C).obj Y) :=
  @Module.Basis.mapCoeffs ι k (X ⟶ Y) _ _ (Linear.homModule X Y) b k _
    (LinearTwist.homModule (σ.symm : k →+* k) C X Y) σ
    fun a f => congrArg (· • f) (σ.symm_apply_apply a)

/-- The members of the basis are the same morphisms. -/
theorem twistBasis_apply {ι : Type*} {X Y : C} (b : Module.Basis ι k (X ⟶ Y)) (i : ι) :
    twistBasis σ b i = (LinearTwist.toTwist (σ.symm : k →+* k) C).map (b i) :=
  @Module.Basis.mapCoeffs_apply ι k (X ⟶ Y) _ _ (Linear.homModule X Y) b k _
    (LinearTwist.homModule (σ.symm : k →+* k) C X Y) σ
    (fun a f => congrArg (· • f) (σ.symm_apply_apply a)) i

variable [IsAlgClosed k] [MonoidalCategory C]

/-- When the scalars of a semisimple tensor category act through an automorphism of the field, the
`6j`-symbols in the same bases are conjugated by this automorphism. -/
theorem quantumSixJ_twist (hC : IsTensor k C) (hs : IsSemisimple C) [MonoidalPreadditive C]
    [MonoidalLinear k C] [MonoidalPreadditive (LinearTwist (σ.symm : k →+* k) C)]
    [MonoidalLinear k (LinearTwist (σ.symm : k →+* k) C)] [DecidableEq (SimpleClass C)]
    [DecidableEq (SimpleClass (LinearTwist (σ.symm : k →+* k) C))] [hf : Fintype (SimpleClass C)]
    {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
    [hι : ∀ a b c, Fintype (ι a b c)]
    (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))
    (β' : ∀ a b c : SimpleClass (LinearTwist (σ.symm : k →+* k) C),
      Module.Basis (ι a b c) k (fusionSpace k (LinearTwist (σ.symm : k →+* k) C) a b c))
    (hβ : ∀ (a b c : SimpleClass C) (i : ι a b c),
      β' a b c i = (β a b c i : c.out ⟶ a.out ⊗ b.out))
    (i₁ i₂ i₃ i₄ n m : SimpleClass C) (A : ι n i₃ i₄) (B : ι i₁ i₂ n) (C' : ι i₁ m i₄)
    (D : ι i₂ i₃ m) :
    quantumSixJ k (LinearTwist (σ.symm : k →+* k) C) β' i₁ i₂ i₃ i₄ n m A B C' D =
      σ (quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C' D) := by
  let : Fintype (SimpleClass (LinearTwist (σ.symm : k →+* k) C)) := hf
  have := isTensor_linearTwist σ.symm C hC
  have : IsSemisimple (LinearTwist (σ.symm : k →+* k) C) := hs
  let : ∀ a b c : SimpleClass (LinearTwist (σ.symm : k →+* k) C), Fintype (ι a b c) := hι
  refine QuantumSixJSanity.quantumSixJ_eq_of_comp_eq_sum k β' i₁ i₂ i₃ i₄ n A B
    (fun m C' D => σ (quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C' D)) ?_ m C' D
  have h := QuantumSixJSanity.comp_whiskerRight_comp_associator_hom_eq_sum k β i₁ i₂ i₃ i₄ n A B
  have hL := congrArg₂ (fun (f : i₄.out ⟶ n.out ⊗ i₃.out) (g : n.out ⟶ i₁.out ⊗ i₂.out) =>
    f ≫ g ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom) (hβ n i₃ i₄ A) (hβ i₁ i₂ n B)
  refine (hL.trans h).trans ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  have hR := congrArg₂ (fun (f : i₄.out ⟶ i₁.out ⊗ m.out) (g : m.out ⟶ i₂.out ⊗ i₃.out) =>
    f ≫ i₁.out ◁ g) (hβ i₁ m i₄ p.1) (hβ i₂ i₃ m p.2)
  exact (congrArg₂ (· • ·) (σ.symm_apply_apply _) hR).symm

end Twist

section General

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (σ : k ≃+* k) (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- The identity functor, from a braided categorification to its Galois conjugate. -/
def toConjugate : 𝒞.C ⥤ (galoisConjugate σ 𝒞).C :=
  LinearTwist.toTwist (σ.symm : k →+* k) 𝒞.C

local instance braided_toConjugate : (toConjugate σ 𝒞).Braided :=
  inferInstanceAs (LinearTwist.toTwist (σ.symm : k →+* k) 𝒞.C).Braided

local instance additive_toConjugate : (toConjugate σ 𝒞).Additive :=
  inferInstanceAs (LinearTwist.toTwist (σ.symm : k →+* k) 𝒞.C).Additive

local instance isEquivalence_toConjugate : (toConjugate σ 𝒞).IsEquivalence :=
  inferInstanceAs (LinearTwist.toTwist (σ.symm : k →+* k) 𝒞.C).IsEquivalence

/-- The identity functor takes the multiple of a morphism by `a` to its multiple by `σ a`. -/
theorem toConjugate_map_smul (a : k) {X Y : 𝒞.C} (f : X ⟶ Y) :
    (toConjugate σ 𝒞).map (a • f) = σ a • (toConjugate σ 𝒞).map f :=
  congrArg (· • f) (σ.symm_apply_apply a).symm

/-- The defining property: a braided categorification and its Galois conjugate are related by a
braided monoidal equivalence of categories that is additive, takes the multiple of a morphism by
`a` to its multiple by `σ a`, and is compatible with the identifications of the ring. -/
theorem exists_semilinear_equivalence :
    ∃ (F : 𝒞.C ⥤ (galoisConjugate σ 𝒞).C) (_ : F.Braided), F.IsEquivalence ∧ F.Additive ∧
      (∀ (a : k) {X Y : 𝒞.C} (f : X ⟶ Y), F.map (a • f) = σ a • F.map f) ∧
      ∀ (x : A) (X : 𝒞.C), 𝒞.iso.1 x = GrothendieckRing.mk X →
        (galoisConjugate σ 𝒞).iso.1 x = GrothendieckRing.mk (F.obj X) :=
  ⟨toConjugate σ 𝒞, inferInstance, inferInstance, inferInstance,
    fun a _ _ f => toConjugate_map_smul σ 𝒞 a f, fun _ _ h => h⟩

/-- The property determines the Galois conjugate up to braided equivalence: a braided linear
category `D` with such a semilinear equivalence from `𝒞` is braided equivalent to the conjugate. -/
theorem isBraidedEquivalent_of_semilinear {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [BraidedCategory D] (F : 𝒞.C ⥤ D) [hb : F.Braided]
    [he : F.IsEquivalence] [ha : F.Additive]
    (hF : ∀ (a : k) {X Y : 𝒞.C} (f : X ⟶ Y), F.map (a • f) = σ a • F.map f) :
    IsBraidedEquivalent k (galoisConjugate σ 𝒞).C D := by
  let G : (galoisConjugate σ 𝒞).C ⥤ D := F
  have : G.Braided := hb
  have : G.IsEquivalence := he
  have : G.Additive := ha
  have : G.Linear k := ⟨fun {X Y} f a => (hF (σ.symm a) f).trans
    (congrArg (· • F.map f) (σ.apply_symm_apply a))⟩
  exact ⟨G, inferInstance, IsTensorFunctor.of_isEquivalence G, inferInstance⟩

/-- Braided equivalent categorifications, of whatever rings, have braided equivalent Galois
conjugates. -/
theorem isBraidedEquivalent_galoisConjugate {A' : Type*} [Ring A'] {B' : Set A'}
    (𝒟 : BraidedCategorification.{w', _, v₂, u₂} k B') (h : IsBraidedEquivalent k 𝒞.C 𝒟.C) :
    IsBraidedEquivalent k (galoisConjugate σ 𝒞).C (galoisConjugate σ 𝒟).C := by
  obtain ⟨G, hG, ht, he⟩ := h
  have := ht.additive
  exact isBraidedEquivalent_of_semilinear σ 𝒞 (G ⋙ toConjugate σ 𝒟) fun a X Y f => by
    rw [Functor.comp_map, Functor.comp_map, ht.map_smul, toConjugate_map_smul]

/-- The eigenvalues of the braiding are conjugated: if an object of the class `x` braids with itself
by the scalar `c`, then in the Galois conjugate an object of the class `x` braids with itself by
`σ c`. -/
theorem exists_braiding_self_eq_smul {x : A} {c : k}
    (h : ∃ X : 𝒞.C, 𝒞.iso.1 x = GrothendieckRing.mk X ∧ (β_ X X).hom = c • 𝟙 (X ⊗ X)) :
    ∃ X : (galoisConjugate σ 𝒞).C, (galoisConjugate σ 𝒞).iso.1 x = GrothendieckRing.mk X ∧
      (β_ X X).hom = σ c • 𝟙 (X ⊗ X) := by
  obtain ⟨X, hX, hc⟩ := h
  exact ⟨(toConjugate σ 𝒞).obj X, hX, hc.trans (toConjugate_map_smul σ 𝒞 c (𝟙 (X ⊗ X)))⟩

local instance isTensor_C : IsTensor k 𝒞.C := 𝒞.isTensor

local instance monoidalPreadditive_C : MonoidalPreadditive 𝒞.C := 𝒞.isTensor.monoidalPreadditiveB

local instance monoidalLinear_C : MonoidalLinear k 𝒞.C := 𝒞.isTensor.monoidalLinear

/-- The `6j`-symbols are conjugated: bases of the spaces of morphisms from simple objects to tensor
products of two simple objects stay bases in the Galois conjugate, and the `6j`-symbols in these
bases are the images under `σ` of those of the braided categorification. -/
theorem exists_quantumSixJ_eq [DecidableEq (SimpleClass 𝒞.C)]
    [d : DecidableEq (SimpleClass (galoisConjugate σ 𝒞).C)] [Fintype (SimpleClass 𝒞.C)]
    {ι : SimpleClass 𝒞.C → SimpleClass 𝒞.C → SimpleClass 𝒞.C → Type*}
    [∀ a b c, Fintype (ι a b c)]
    (β : ∀ a b c : SimpleClass 𝒞.C, Module.Basis (ι a b c) k (fusionSpace k 𝒞.C a b c)) :
    ∃ β' : ∀ a b c : SimpleClass (galoisConjugate σ 𝒞).C,
        Module.Basis (ι a b c) k (fusionSpace k (galoisConjugate σ 𝒞).C a b c),
      (∀ (a b c : SimpleClass 𝒞.C) (i : ι a b c),
        β' a b c i = (toConjugate σ 𝒞).map (β a b c i : c.out ⟶ a.out ⊗ b.out)) ∧
      ∀ (i₁ i₂ i₃ i₄ n m : SimpleClass 𝒞.C) (A : ι n i₃ i₄) (B : ι i₁ i₂ n) (C : ι i₁ m i₄)
        (D : ι i₂ i₃ m),
        quantumSixJ k (galoisConjugate σ 𝒞).C β' i₁ i₂ i₃ i₄ n m A B C D =
          σ (quantumSixJ k 𝒞.C β i₁ i₂ i₃ i₄ n m A B C D) := by
  let : DecidableEq (SimpleClass (LinearTwist (σ.symm : k →+* k) 𝒞.C)) := d
  have ht := isTensor_linearTwist σ.symm 𝒞.C 𝒞.isTensor
  have := ht.monoidalPreadditiveB
  have := ht.monoidalLinear
  have h₁ (a b c : SimpleClass 𝒞.C) (i : ι a b c) := twistBasis_apply σ (C := 𝒞.C) (β a b c) i
  have h₂ := quantumSixJ_twist σ (C := 𝒞.C) 𝒞.isTensor 𝒞.isSemisimple β
    (fun a b c => twistBasis σ (C := 𝒞.C) (β a b c)) h₁
  exact ⟨fun a b c => twistBasis σ (C := 𝒞.C) (β a b c), h₁, h₂⟩

omit [IsAlgClosed k] in
/-- Two `k`-linear structures on a category are equal if their scalars act alike. -/
theorem linear_ext {C : Type u} [Category.{v} C] [Preadditive C] (L₁ L₂ : Linear k C)
    (h : ∀ (X Y : C) (a : k) (f : X ⟶ Y),
      (L₁.homModule X Y).toSMul.smul a f = (L₂.homModule X Y).toSMul.smul a f) : L₁ = L₂ := by
  obtain ⟨m₁, _, _⟩ := L₁
  obtain ⟨m₂, _, _⟩ := L₂
  obtain rfl : @m₁ = @m₂ := by
    funext X Y
    exact Module.ext' _ _ (h X Y)
  rfl

/-- Replacing the linear structure of a braided categorification by an equal one changes
nothing. -/
theorem eq_of_linear_eq (L : Linear k 𝒞.C) (h : @IsTensor k _ 𝒞.C _ _ L _) (hL : L = 𝒞.linear) :
    { 𝒞 with linear := L, isTensor := h } = 𝒞 := by
  subst hL
  rfl

/-- The identity of the field conjugates a braided categorification to itself. -/
theorem galoisConjugate_refl : galoisConjugate (RingEquiv.refl k) 𝒞 = 𝒞 :=
  eq_of_linear_eq 𝒞 (LinearTwist.linear ((RingEquiv.refl k).symm : k →+* k) 𝒞.C)
    (isTensor_linearTwist _ _ 𝒞.isTensor) (linear_ext _ _ fun _ _ _ _ => rfl)

/-- Conjugating by `τ` and then by `σ` is conjugating by the composite. -/
theorem galoisConjugate_galoisConjugate (τ : k ≃+* k) :
    galoisConjugate σ (galoisConjugate τ 𝒞) = galoisConjugate (τ.trans σ) 𝒞 :=
  rfl

end General

section Fibonacci

/-- Every braided fusion category over an algebraically closed field is, up to braided equivalence, a
braided categorification of its Grothendieck ring. -/
theorem exists_isBraidedEquivalent_of_isFusion {k : Type w'} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] (h : IsFusion k C) :
    ∃ 𝒞 : BraidedCategorification.{w', u, v, u} k (GrothendieckRing.simpleClasses C),
      IsBraidedEquivalent k 𝒞.C C := by
  obtain ⟨a, ha⟩ := h.abelian
  subst ha
  have : IsTensor k C := { h.toIsMultitensor with unit_end := h.unit_end }
  have : IsSemisimple C := h.toIsSemisimple
  exact ⟨⟨C, ⟨RingEquiv.refl _, Set.image_id _⟩⟩, IsBraidedEquivalent.refl k C⟩

/-- Example of the source: the Galois conjugate by `σ` of the Fibonacci category, as a braided
categorification of any ring, is the category with the same fusion rules whose `F`-symbols and
`R`-symbols are the images under `σ` of those of the Fibonacci category. -/
theorem isBraidedEquivalent_fibonacciConjugate {A : Type w} [Ring A] {B : Set A}
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)
    (h : IsBraidedEquivalent ℂ 𝒞.C (FibonacciConjugate (RingHom.id ℂ)).Obj) (σ : ℂ ≃+* ℂ) :
    IsBraidedEquivalent ℂ (galoisConjugate σ 𝒞).C (FibonacciConjugate (σ : ℂ →+* ℂ)).Obj := by
  obtain ⟨G, hG, ht, he⟩ := h
  have := ht.additive
  have := isEquivalence_fibonacciMap σ (RingHom.id ℂ)
  have h := isBraidedEquivalent_of_semilinear σ 𝒞
    (G ⋙ fibonacciMap (σ : ℂ →+* ℂ) (RingHom.id ℂ)) fun a X Y f => by
      rw [Functor.comp_map, Functor.comp_map, ht.map_smul, fibonacciMap_map_smul]
      rfl
  rwa [RingHom.comp_id] at h

/-- A Galois conjugate may be a new category: some automorphism `σ` of `ℂ` conjugates a braided
categorification that is the Fibonacci category to one that is not braided equivalent to it, a
Yang-Lee category. -/
theorem exists_not_isBraidedEquivalent :
    ∃ (𝒞 : BraidedCategorification.{0, 1, 0, 1} ℂ
        (GrothendieckRing.simpleClasses (FibonacciConjugate (RingHom.id ℂ)).Obj)) (σ : ℂ ≃+* ℂ),
      IsBraidedEquivalent ℂ 𝒞.C (FibonacciConjugate (RingHom.id ℂ)).Obj ∧
      IsBraidedEquivalent ℂ (galoisConjugate σ 𝒞).C (FibonacciConjugate (σ : ℂ →+* ℂ)).Obj ∧
      ¬ IsBraidedEquivalent ℂ 𝒞.C (galoisConjugate σ 𝒞).C := by
  obtain ⟨𝒞, h⟩ := exists_isBraidedEquivalent_of_isFusion
    (FibonacciConjugate.isFusion (RingHom.id ℂ))
  obtain ⟨σ, hσ⟩ := CategorySanity.exists_yangLee
  have h' := isBraidedEquivalent_fibonacciConjugate 𝒞 h σ
  exact ⟨𝒞, σ, h, h', fun e => not_isBraidedEquivalent_yangLee (σ := σ) hσ
    ((h.symm.trans e).trans h')⟩

end Fibonacci

end Published5.GaloisConjugateSanity
