import Canon.Published3.FusionCategory.SplittingBases
import Canon.Lemmas.Anyon.FSymbol
import Canon.Lemmas.FSymbol.Multiplicity
import Canon.Lemmas.FSymbol.Normalized
import Canon.Lemmas.FSymbol.OfSimples
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.TensorCat.QuantumSixJ.Sanity
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for splitting bases and F-symbols

* The splitting space of `c` into `a` and `b` is a line if `N a b c` holds and zero if not, the
  dual basis vector is determined by the basis vector, and every semisimple category without
  fusion multiplicities over an algebraically closed field has splitting bases.
* The left trees are a basis of the splittings of `d` into `(a ⊗ b) ⊗ c`, the right trees one of
  the splittings into `a ⊗ (b ⊗ c)`, and the fusion trees are dual to them.
* The associativity isomorphism carries a left tree to the sum of the right trees with the
  F-symbols as coefficients, its inverse a right tree to the sum of the left trees with the inverse
  F-symbols. The two matrices are inverse to each other; over the complex numbers the F-symbols
  satisfy `Anyon.Pentagon`; they are `1` when one of the three particles is the vacuum.
* A gauge transformation multiplies the F-symbols by the known quotient of its factors.
* The Fibonacci category has splitting bases, with the block `[[a, b], [b, -a]]` of F-symbols; the
  category of vector spaces has none with more than one label.
-/

namespace Published3.SplittingBasesSanity

universe w v u uS

open CategoryTheory MonoidalCategory Module

/-! ### The basis vectors -/

section Bases

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {S : Type uS} [Fintype S]
  {N : S → S → S → Prop} {vacuum : S} (B : SplittingBases k C N vacuum)

open Classical in
/-- The splitting space of `c` into `a` and `b` is a line when the fusion rules allow it, and zero
otherwise. -/
theorem finrank_splittingSpace (a b c : S) :
    finrank k (B.X c ⟶ B.X a ⊗ B.X b) = if N a b c then 1 else 0 :=
  B.toRealization.fusionCoeff_eq a b c

/-- The basis vector spans the splitting space. -/
theorem exists_eq_smul_v (a b c : S) (f : B.X c ⟶ B.X a ⊗ B.X b) : ∃ r : k, f = r • B.v a b c :=
  ⟨_, B.eq_coeff_smul_v f⟩

/-- The dual basis vector is the only morphism that is inverse to the basis vector on the side of
`c`. -/
theorem eq_w_of_v_comp {a b c : S} (f : B.X a ⊗ B.X b ⟶ B.X c)
    (hf : B.v a b c ≫ f = 𝟙 (B.X c)) : f = B.w a b c := by
  rw [B.eq_coeff_smul_w f, hf, B.coeff_id, one_smul]

/-- The vacuum splits off trivially: its basis vectors undo the unit isomorphisms. -/
theorem v_vacuum (a : S) :
    B.v vacuum a a ≫ B.unitIso.inv ▷ B.X a ≫ (λ_ (B.X a)).hom = 𝟙 (B.X a) ∧
      B.v a vacuum a ≫ B.X a ◁ B.unitIso.inv ≫ (ρ_ (B.X a)).hom = 𝟙 (B.X a) := by
  rw [B.isUnital.v_left, B.isUnital.v_right]
  simp [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc]

end Bases

/-- Every semisimple category over an algebraically closed field whose simple objects have
multiplicity-free fusion rules has splitting bases for its simple objects. -/
theorem exists_splittingBases {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [TensorCat.IsLocallyFinite k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [TensorCat.IsSemisimple C] {S : Type uS}
    [Fintype S] (X : S → C) (hX : ∀ a, Simple (X a)) (hinj : ∀ a b, Nonempty (X a ≅ X b) → a = b)
    (hsurj : ∀ Z : C, Simple Z → ∃ a, Nonempty (Z ≅ X a)) (vacuum : S)
    (hunit : Nonempty (𝟙_ C ≅ X vacuum)) (hfree : ∀ a b c, finrank k (X c ⟶ X a ⊗ X b) ≤ 1) :
    ∃ B : SplittingBases k C (fun a b c => finrank k (X c ⟶ X a ⊗ X b) = 1) vacuum, B.X = X := by
  classical
  obtain ⟨i⟩ := hunit
  obtain ⟨R, ε, hR, -, hRX⟩ := FSymbol.Realization.exists_of_simples (k := k)
    (N := fun a b c => finrank k (X c ⟶ X a ⊗ X b) = 1) X hX hinj hsurj vacuum ⟨i⟩
    (fun a b => by
      rw [FSymbol.finrank_hom_of_iso (k := k) X hX hinj
        ((whiskerRightIso i.symm (X a)) ≪≫ λ_ (X a)) b]
      rcases eq_or_ne a b with rfl | h
      · simp
      · simp [h, h.symm])
    (fun a b => by
      rw [FSymbol.finrank_hom_of_iso (k := k) X hX hinj
        ((whiskerLeftIso (X a) i.symm) ≪≫ ρ_ (X a)) b]
      rcases eq_or_ne a b with rfl | h
      · simp
      · simp [h, h.symm])
    (fun _ _ _ h => h) (fun a b c h => by have := hfree a b c; omega)
  exact ⟨{ toRealization := R, unitIso := ε, isUnital := hR }, hRX⟩

/-! ### The trees -/

section Trees

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {S : Type uS} [Fintype S]
  {N : S → S → S → Prop} {vacuum : S} (B : SplittingBases k C N vacuum)

open Classical in
/-- The left fusion trees are dual to the left splitting trees. -/
theorem leftSplittingTree_comp_leftFusionTree (a b c d e e' : S) :
    B.leftSplittingTree a b c d e ≫ B.leftFusionTree a b c d e' =
      if e = e' ∧ N a b e ∧ N e c d then 𝟙 (B.X d) else 0 := by
  have h := B.coeff_left_left a b c d e e'
  rw [B.eq_coeff_smul d (B.leftSplittingTree a b c d e ≫ B.leftFusionTree a b c d e')]
  simp only [SplittingBases.leftSplittingTree, SplittingBases.leftFusionTree, Category.assoc, h]
  split_ifs <;> simp

open Classical in
/-- The right fusion trees are dual to the right splitting trees. -/
theorem rightSplittingTree_comp_rightFusionTree (a b c d f f' : S) :
    B.rightSplittingTree a b c d f ≫ B.rightFusionTree a b c d f' =
      if f = f' ∧ N b c f ∧ N a f d then 𝟙 (B.X d) else 0 := by
  have h := B.coeff_right_right a b c d f f'
  rw [B.eq_coeff_smul d (B.rightSplittingTree a b c d f ≫ B.rightFusionTree a b c d f')]
  simp only [SplittingBases.rightSplittingTree, SplittingBases.rightFusionTree, Category.assoc, h]
  split_ifs <;> simp

/-- The left splitting trees span the splittings of `d` into `(a ⊗ b) ⊗ c`. -/
theorem exists_eq_sum_leftSplittingTree {a b c d : S}
    (g : B.X d ⟶ (B.X a ⊗ B.X b) ⊗ B.X c) :
    ∃ r : S → k, g = ∑ e, r e • B.leftSplittingTree a b c d e :=
  ⟨_, B.eq_sum_left g⟩

/-- The right splitting trees span the splittings of `d` into `a ⊗ (b ⊗ c)`. -/
theorem exists_eq_sum_rightSplittingTree {a b c d : S}
    (g : B.X d ⟶ B.X a ⊗ (B.X b ⊗ B.X c)) :
    ∃ r : S → k, g = ∑ f, r f • B.rightSplittingTree a b c d f :=
  ⟨_, B.eq_sum_right g⟩

/-! ### The F-symbols -/

/-- The associativity isomorphism carries a left splitting tree to the sum of the right splitting
trees with the F-symbols as coefficients. -/
theorem leftSplittingTree_associator (a b c d e : S) :
    B.leftSplittingTree a b c d e ≫ (α_ (B.X a) (B.X b) (B.X c)).hom =
      ∑ f, B.fSymbol a b c d e f • B.rightSplittingTree a b c d f :=
  (Category.assoc _ _ _).trans (B.assoc_hom a b c d e)

/-- The inverse associativity isomorphism carries a right splitting tree to the sum of the left
splitting trees with the inverse F-symbols as coefficients. -/
theorem rightSplittingTree_associator_inv (a b c d f : S) :
    B.rightSplittingTree a b c d f ≫ (α_ (B.X a) (B.X b) (B.X c)).inv =
      ∑ e, B.fSymbolInv a b c d f e • B.leftSplittingTree a b c d e :=
  (Category.assoc _ _ _).trans (B.assoc_inv a b c d f)

open Classical in
/-- The matrix of the inverse F-symbols is inverse to the F-matrix, on both sides. -/
theorem fSymbol_mul_fSymbolInv (a b c d : S) :
    (∀ e e', ∑ f, B.fSymbol a b c d e f * B.fSymbolInv a b c d f e' =
      if e = e' ∧ N a b e ∧ N e c d then 1 else 0) ∧
    ∀ f f', ∑ e, B.fSymbolInv a b c d f e * B.fSymbol a b c d e f' =
      if f = f' ∧ N b c f ∧ N a f d then 1 else 0 :=
  ⟨B.fSymbol_isInverse.1 a b c d, B.fSymbol_isInverse.2 a b c d⟩

/-- An F-symbol is zero unless the fusion rules allow both trees. -/
theorem fSymbol_ne_zero {a b c d e f : S} (h : B.fSymbol a b c d e f ≠ 0) :
    N a b e ∧ N e c d ∧ N b c f ∧ N a f d :=
  B.fSymbol_supported a b c d e f h

end Trees

/-- Over the complex numbers the F-symbols satisfy the pentagon equation. -/
theorem pentagon {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
    [∀ a b c, Decidable (N a b c)] {vacuum : S} (B : SplittingBases ℂ C N vacuum) :
    Anyon.Pentagon N B.fSymbol :=
  (Anyon.pentagon_iff_fSymbol_pentagon B.fSymbol_supported).2 B.fSymbol_pentagon

section Field

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {S : Type uS} [Fintype S]
  {N : S → S → S → Prop} {vacuum : S} (B : SplittingBases k C N vacuum)

/-- The F-symbols with the vacuum in one of the three places are `1`. -/
theorem fSymbol_vacuum {a b c : S} (h : N a b c) :
    B.fSymbol vacuum a b c a c = 1 ∧ B.fSymbol a vacuum b c a b = 1 ∧
      B.fSymbol a b vacuum c c b = 1 := by
  classical
  have hn := B.fSymbol_normalized B.isUnital
  exact ⟨hn.left_unit B.fSymbol_pentagon B.fSymbol_supported B.fSymbol_isInverse
    B.isUnital.fusion_left h, hn a b c h, hn.right_unit B.fSymbol_pentagon B.fSymbol_supported
    B.fSymbol_isInverse B.isUnital.fusion_right h⟩

/-- A gauge transformation multiplies the basis vectors by its factors. -/
theorem v_rescale (g : S → S → S → kˣ) {z : kˣ} (hg : ∀ a, g vacuum a a = z ∧ g a vacuum a = z)
    (a b c : S) : (B.rescale g hg).v a b c = (g a b c : k) • B.v a b c :=
  rfl

/-- The isomorphism of the unit object with the object of the vacuum is multiplied by the common
factor of the products with the vacuum. -/
theorem unitIso_rescale (g : S → S → S → kˣ) {z : kˣ}
    (hg : ∀ a, g vacuum a a = z ∧ g a vacuum a = z) :
    (B.rescale g hg).unitIso.hom = (z : k) • B.unitIso.hom :=
  rfl

/-- The F-symbols after a gauge transformation: the factors of the left tree are in the numerator,
those of the right tree in the denominator. -/
theorem fSymbol_rescale (g : S → S → S → kˣ) {z : kˣ}
    (hg : ∀ a, g vacuum a a = z ∧ g a vacuum a = z) (a b c d e f : S) :
    (B.rescale g hg).fSymbol a b c d e f =
      (g a b e * g e c d : k) / (g b c f * g a f d) * B.fSymbol a b c d e f := by
  have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (B.toRealization.rescale_fSymbol g) a) b) c) d) e) f
  refine h.trans ?_
  simp only [FSymbol.gauge, Units.val_mul, Units.val_inv_eq_inv_val, SplittingBases.fSymbol]
  field_simp

end Field

open TensorCat in
/-- Link with `TensorCat.quantumSixJ`: let the labels be the isomorphism classes of the simple
objects of `C`, and carry the basis vectors along isomorphisms to the simple objects that are fixed
in the classes. Then the F-symbols are the quantum 6j-symbols of the vectors so obtained. -/
theorem quantumSixJ_eq_fSymbol {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]
    [Fintype (SimpleClass C)] {N : SimpleClass C → SimpleClass C → SimpleClass C → Prop}
    {vacuum : SimpleClass C} (B : SplittingBases k C N vacuum) (e : ∀ i, i.out ≅ B.X i)
    (β : ∀ a b c, Module.Basis (PLift (N a b c)) k (fusionSpace k C a b c))
    (hβ : ∀ a b c (h : N a b c), (e c).inv ≫ (β a b c ⟨h⟩ : c.out ⟶ a.out ⊗ b.out) ≫
      ((e a).hom ⊗ₘ (e b).hom) = B.v a b c)
    {a b c d n m : SimpleClass C} (h₁ : N a b n) (h₂ : N n c d) (h₃ : N b c m)
    (h₄ : N a m d) :
    quantumSixJ k C β a b c d n m ⟨h₂⟩ ⟨h₁⟩ ⟨h₄⟩ ⟨h₃⟩ = B.fSymbol a b c d n m := by
  classical
  refine QuantumSixJSanity.quantumSixJ_eq_of_comp_eq_sum_of_iso k β B.X e a b c d n ⟨h₂⟩ ⟨h₁⟩
    (fun m _ _ => B.fSymbol a b c d n m) ?_ m ⟨h₄⟩ ⟨h₃⟩
  rw [hβ, hβ]
  refine (B.assoc_hom a b c d n).trans (Finset.sum_congr rfl fun m _ => ?_)
  by_cases h : N a m d ∧ N b c m
  · rw [Fintype.sum_subsingleton _ (⟨h.1⟩, ⟨h.2⟩), hβ, hβ]
    rfl
  · have h0 : B.fSymbol a b c d n m = 0 := by
      by_contra hne
      have h' := B.fSymbol_supported a b c d n m hne
      exact h ⟨h'.2.2.2, h'.2.2.1⟩
    simp only [h0, zero_smul, Finset.sum_const_zero]
    exact (congrArg (· • (B.v a m d ≫ B.X a ◁ B.v b c m)) h0).trans (zero_smul _ _)

/-! ### Examples -/

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type w} [Field k] (d : Datum k)

/-- The splitting bases of the Fibonacci category: the label `0` is the vacuum and the label `1` is
the Fibonacci particle. -/
noncomputable def fibonacci : SplittingBases k (Fib d) fusion 0 where
  toRealization := Fib.realization d
  unitIso := Iso.refl _
  isUnital := Fib.realization_isUnital d

/-- The F-matrix of three Fibonacci particles with a total charge of the same kind. -/
theorem fSymbol_fibonacci :
    (fibonacci d).fSymbol 1 1 1 1 0 0 = d.a ∧ (fibonacci d).fSymbol 1 1 1 1 0 1 = d.b ∧
      (fibonacci d).fSymbol 1 1 1 1 1 0 = d.b ∧ (fibonacci d).fSymbol 1 1 1 1 1 1 = -d.a := by
  have h : (fibonacci d).fSymbol = FSymbol.Fibonacci.fSymbol d.a d.b := Fib.realization_fSymbol d
  simp [h, FSymbol.Fibonacci.fSymbol, fusion]

end Fibonacci

/-- The category of vector spaces has no splitting bases with two or more labels: it has only one
simple object. -/
theorem subsingleton_of_splittingBases_moduleCat {k : Type w} [Field k] {S : Type uS} [Fintype S]
    {N : S → S → S → Prop} {vacuum : S} (B : SplittingBases k (ModuleCat.{w} k) N vacuum) :
    Subsingleton S := by
  refine ⟨fun a b => ?_⟩
  by_contra hab
  have hne : ∀ c, ∃ x : B.X c, x ≠ 0 := by
    intro c
    by_contra! h
    have h1 := B.coeff_id c
    rw [show 𝟙 (B.X c) = 0 from ModuleCat.hom_ext (LinearMap.ext fun x => by simp [h x]),
      B.coeff_zero] at h1
    exact zero_ne_one h1
  obtain ⟨x, hx⟩ := hne a
  obtain ⟨y, hy⟩ := hne b
  obtain ⟨f, hf⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k x).1 hx)
  have h0 := B.hom_eq_zero a b hab (ModuleCat.ofHom (f.smulRight y))
  have h1 : f x • y = 0 := congrArg (fun g => g.hom x) h0
  exact (smul_ne_zero hf hy) h1

end Published3.SplittingBasesSanity
