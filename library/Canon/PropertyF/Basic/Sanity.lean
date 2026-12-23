import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Canon.PropertyF.Basic
import Canon.Lemmas.PropertyF.Basic
import Canon.Lemmas.PropertyF.Generator
import Canon.Lemmas.PointedCenter.Dual
import Canon.TensorCat.GroupTheoretical
import Canon.TensorCat.Invertible.Sanity
import Canon.TensorCat.Integral
import Canon.Lemmas.FSymbol.FPdim
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.GradedLines.Basic
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.QuantumSl2.TiltingPropertyF
import Canon.Lemmas.QuantumSl2.TiltingWeylSeq
import Canon.TensorCat.GroupTheoretical.Sanity

/-!
# Tests for finite braid group images and property F

The two properties are given back in the form of the sources (factoring through finite groups),
linked to each other, shown for symmetric categories and for finite-dimensional vector spaces,
transported along braided functors, reduced to full subcategories and to retracts, shown for
pointed and for group-theoretical braided fusion categories, for the twisted quantum doubles of
finite groups and for the toric code. Graded lines with braiding `q ^ (a * b)` have finite braid
group images exactly when `q` has finite order, and never property F, being no fusion category. In a braided fusion category they can be read on
the tensor powers of one generating object. They fail for the Fibonacci categories, fusion
categories that are not weakly integral, under every braiding, and so for the Fibonacci category
over the complex numbers with its braiding at `e^{πi/5}`. For the Verlinde categories
`(A₁, ℓ - 2)` of quantum `sl₂` they hold exactly for `ℓ ∈ {2, 3, 4, 6}`: for `ℓ = 4` the category
has property F without being integral or group-theoretical, for `ℓ = 5, 7, 9` it has not.
-/

namespace PropertyF.Sanity

open CategoryTheory MonoidalCategory GradedLines

universe w v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Finite braid group images in the form of the source: for every object `X` and every `n ≥ 2`
the action of `B_n` on `X^{⊗n}` factors through a finite group. -/
theorem hasFiniteBraidGroupImages_iff_factors :
    HasFiniteBraidGroupImages C ↔
      ∀ (X : C) (n : ℕ), 2 ≤ n → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (p : Braid.BraidGroup n →* G) (q : G →* Aut (BraidRep.tensorPow X n)),
        BraidRep.rep X n = q.comp p :=
  hasFiniteBraidGroupImages_iff_exists_factor

/-- With finite braid group images, every braid acts on every tensor power by an automorphism
of finite order. -/
theorem isOfFinOrder_rep (h : HasFiniteBraidGroupImages C) (X : C) (n : ℕ)
    (b : Braid.BraidGroup n) : IsOfFinOrder (BraidRep.rep X n b) := by
  have hfin : Finite (BraidRep.rep X n).range := h X n
  have h1 : IsOfFinOrder (⟨BraidRep.rep X n b, b, rfl⟩ : (BraidRep.rep X n).range) :=
    isOfFinOrder_of_finite _
  have h2 := MonoidHom.isOfFinOrder (BraidRep.rep X n).range.subtype h1
  exact h2

/-- A single tensor power with infinite braid group image, for instance of `B_3`, refutes
finite braid group images. -/
theorem not_hasFiniteBraidGroupImages_of_infinite (X : C) (n : ℕ)
    (h : (Set.range (BraidRep.rep X n)).Infinite) : ¬ HasFiniteBraidGroupImages C :=
  fun hC => h (hC X n)

/-- A symmetric monoidal category has finite braid group images. -/
theorem hasFiniteBraidGroupImages_symmetric (S : Type u) [Category.{v} S] [MonoidalCategory S]
    [SymmetricCategory S] : HasFiniteBraidGroupImages S :=
  hasFiniteBraidGroupImages_of_symmetric S

/-- Finite braid group images descend along a faithful braided functor. -/
theorem hasFiniteBraidGroupImages_of_faithful {D : Type u} [Category.{v} D] [MonoidalCategory D]
    [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Faithful]
    (h : HasFiniteBraidGroupImages D) : HasFiniteBraidGroupImages C :=
  h.of_faithful F

/-- Finite braid group images is invariant under braided equivalence. -/
theorem hasFiniteBraidGroupImages_iff_equivalence {D : Type u} [Category.{v} D]
    [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.IsEquivalence] :
    HasFiniteBraidGroupImages C ↔ HasFiniteBraidGroupImages D :=
  hasFiniteBraidGroupImages_iff_of_equivalence F

/-- Finite braid group images pass to full monoidal subcategories. -/
theorem hasFiniteBraidGroupImages_fullSubcategory (h : HasFiniteBraidGroupImages C)
    (P : ObjectProperty C) [P.IsMonoidal] : HasFiniteBraidGroupImages P.FullSubcategory :=
  h.fullSubcategory P

/-- Finite braid group images is a property of objects: a category has it exactly when every
object lies in a full monoidal subcategory that has it. -/
theorem hasFiniteBraidGroupImages_iff_fullSubcategories :
    HasFiniteBraidGroupImages C ↔
      ∀ X : C, ∃ (P : ObjectProperty C) (_ : P.IsMonoidal), P X ∧
        HasFiniteBraidGroupImages P.FullSubcategory :=
  hasFiniteBraidGroupImages_iff_forall_fullSubcategory

/-- Finite braid group images can be checked on a class of objects of which every object is a
retract. -/
theorem hasFiniteBraidGroupImages_of_retracts
    (h : ∀ Y : C, ∃ (X : C) (i : Y ⟶ X) (p : X ⟶ Y), i ≫ p = 𝟙 Y ∧
      ∀ n, (Set.range (BraidRep.rep X n)).Finite) : HasFiniteBraidGroupImages C :=
  hasFiniteBraidGroupImages_of_retract h

end Braided

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Property F in the form of the source: the representations of the braid groups on the
spaces `Hom(a, X^{⊗m})`, `a` simple, factor over finite groups. -/
theorem hasPropertyF_iff_factors :
    HasPropertyF k C ↔ TensorCat.IsFusion k C ∧
      ∀ (X : C) (m : ℕ) (a : C), Simple a → ∃ (G : Type) (_ : Group G) (_ : Finite G)
        (p : Braid.BraidGroup m →* G) (q : G →* Module.End k (a ⟶ BraidRep.tensorPow X m)),
        BraidRep.homRep k a X m = q.comp p :=
  hasPropertyF_iff_exists_factor k

/-- In a braided fusion category finite braid group images imply property F. -/
theorem hasPropertyF_of_hasFiniteBraidGroupImages [TensorCat.IsFusion k C]
    (h : HasFiniteBraidGroupImages C) :
    HasPropertyF k C :=
  h.hasPropertyF k

/-- With property F, every braid acts on every morphism from a simple object to a tensor power
with a finite orbit. -/
theorem finite_orbit (h : HasPropertyF k C) (X : C) (m : ℕ) (a : C) (ha : Simple a)
    (f : a ⟶ BraidRep.tensorPow X m) :
    (Set.range fun b : Braid.BraidGroup m => f ≫ (BraidRep.rep X m b).hom).Finite := by
  have h1 := (h.2 X m a ha).image (fun ρ : Module.End k (a ⟶ BraidRep.tensorPow X m) => ρ f)
  refine h1.subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨BraidRep.homRep k a X m b, ⟨b, rfl⟩, rfl⟩

end Linear

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [TensorCat.IsFusion k C]

/-- Definition 2.1 of Naidu and Rowell: a braided fusion category has property F exactly when
the braid groups have finite images in the automorphisms of all tensor powers, that is, in the
units of the algebras `End(X^{⊗n})`. -/
theorem hasPropertyF_iff_semisimple : HasPropertyF k C ↔ HasFiniteBraidGroupImages C :=
  hasPropertyF_iff_hasFiniteBraidGroupImages k

/-- A braided fusion category has property F exactly when the images of the braid groups in the
algebras `End(X^{⊗n})` are finite, for every object `X` and every `n`. -/
theorem hasPropertyF_iff_finite_end :
    HasPropertyF k C ↔ ∀ (X : C) (n : ℕ),
      (Set.range fun b : Braid.BraidGroup n =>
        ((BraidRep.rep X n b).hom : End (BraidRep.tensorPow X n))).Finite := by
  rw [hasPropertyF_iff_semisimple k]
  refine forall₂_congr fun X n => ?_
  rw [← Set.finite_image_iff (s := Set.range (BraidRep.rep X n))
    (f := fun g : Aut (BraidRep.tensorPow X n) => (g.hom : End (BraidRep.tensorPow X n)))
    (fun g _ g' _ e => Iso.ext e), ← Set.range_comp]
  rfl

/-- In a braided fusion category property F can be read on the morphism spaces out of the tensor
powers as well: the braid group `B_m` acts on `Hom(X^{⊗m}, a)`, by composition before the
morphism, through finitely many maps, for every object `X`, every `m` and every simple `a`. -/
theorem hasPropertyF_iff_precomp :
    HasPropertyF k C ↔ ∀ (X : C) (m : ℕ) (a : C), Simple a →
      (Set.range fun c : Braid.BraidGroup m =>
        Linear.leftComp k a (BraidRep.rep X m c).hom).Finite :=
  hasPropertyF_iff_finite_range_leftComp k

end Fusion

section Generator

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [TensorCat.IsFusion k C]

/-- A generating object decides, as in Lemma 2.4 of Naidu and Rowell for one object: in a
braided fusion category in which every simple object is a retract of a tensor power of `X`,
finite braid group images, and property F, hold exactly when the braid groups have finite images
on the tensor powers of `X` alone. -/
theorem hasFiniteBraidGroupImages_iff_generator (X : C)
    (hgen : ∀ S : C, Simple S → ∃ a : ℕ, Nonempty (Retract S (BraidRep.tensorPow X a))) :
    (HasFiniteBraidGroupImages C ↔ ∀ n : ℕ, (Set.range (BraidRep.rep X n)).Finite) ∧
      (HasPropertyF k C ↔ ∀ n : ℕ, (Set.range (BraidRep.rep X n)).Finite) := by
  have : TensorCat.IsSemisimple C := TensorCat.IsMultifusion.toIsSemisimple (k := k)
  have h1 : HasFiniteBraidGroupImages C ↔ ∀ n : ℕ, (Set.range (BraidRep.rep X n)).Finite :=
    ⟨fun h n => h X n, fun h =>
      (hasPropertyF_iff_semisimple k).1 (TensorCat.hasPropertyF_of_generator X h hgen)⟩
  exact ⟨h1, (hasPropertyF_iff_semisimple k).trans h1⟩

end Generator

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces form a braided fusion category with finite braid group
images. -/
theorem hasFiniteBraidGroupImages_fgModuleCat :
    TensorCat.IsFusion k (FGModuleCat.{u} k) ∧ HasFiniteBraidGroupImages (FGModuleCat.{u} k) :=
  ⟨TensorCat.fgModuleCat_isFusion, hasFiniteBraidGroupImages_of_symmetric _⟩

/-- Finite-dimensional vector spaces have property F. -/
theorem hasPropertyF_fgModuleCat : HasPropertyF k (FGModuleCat.{u} k) :=
  have : TensorCat.IsFusion k (FGModuleCat.{u} k) := TensorCat.fgModuleCat_isFusion
  (hasFiniteBraidGroupImages_of_symmetric _).hasPropertyF k

end Vec

/-- Finite-dimensional rational vector spaces have property F. -/
theorem hasPropertyF_fgModuleCat_rat : HasPropertyF ℚ (FGModuleCat.{0} ℚ) :=
  hasPropertyF_fgModuleCat ℚ

section Center

/-- The Drinfeld centre of a pointed fusion category over an algebraically closed field has
finite braid group images. -/
theorem hasFiniteBraidGroupImages_center_pointed {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [TensorCat.IsFusion k D] (hD : TensorCat.IsPointed D) :
    HasFiniteBraidGroupImages (Center D) :=
  hasFiniteBraidGroupImages_center_of_isPointed (k := k) hD

/-- A pointed braided fusion category over an algebraically closed field has finite braid group
images and property F. -/
theorem hasPropertyF_pointed {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [TensorCat.IsFusion k C] (hC : TensorCat.IsPointed C) :
    HasFiniteBraidGroupImages C ∧ HasPropertyF k C :=
  ⟨hasFiniteBraidGroupImages_of_isPointed (k := k) hC,
    (hasFiniteBraidGroupImages_of_isPointed (k := k) hC).hasPropertyF k⟩

/-- A braided fusion category over an algebraically closed field that is Morita equivalent to
a pointed fusion category has finite braid group images. -/
theorem hasFiniteBraidGroupImages_groupTheoretical {k : Type w} [Field k] [IsAlgClosed k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [TensorCat.IsFusion k C] (h : TensorCat.IsGroupTheoretical k C) :
    HasFiniteBraidGroupImages C := by
  obtain ⟨-, D, _, _, _, _, _, hP, hM⟩ := h
  exact PointedCenter.hasFiniteBraidGroupImages_of_isMoritaEquivalent hP hM

end Center

section Double

/-- The twisted quantum double of a finite group `G`: the category of `G`-graded vector spaces
with associativity twisted by a 3-cocycle, over an algebraically closed field, is a pointed
fusion category, and its Drinfeld centre has finite braid group images. -/
theorem hasFiniteBraidGroupImages_center_vecG {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Finite G] (ω : groupCohomology.mulCocycles₃ G kˣ) :
    TensorCat.IsFusion k (TensorCat.VecG k ω) ∧ TensorCat.IsPointed (TensorCat.VecG k ω) ∧
      HasFiniteBraidGroupImages (Center (TensorCat.VecG k ω)) :=
  ⟨inferInstance, TensorCat.isPointed_vecG k ω,
    hasFiniteBraidGroupImages_center_of_isPointed (k := k) (TensorCat.isPointed_vecG k ω)⟩

/-- The toric code, the Drinfeld centre of the vector spaces graded by the group with two
elements over an algebraically closed field in which `2` is invertible, has finite braid group
images and property F. -/
theorem hasPropertyF_toricCode (k : Type u) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    HasFiniteBraidGroupImages (TensorCat.DrinfeldCenter
        (TensorCat.VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) ∧
      HasPropertyF k (TensorCat.DrinfeldCenter
        (TensorCat.VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) := by
  have h : HasFiniteBraidGroupImages (TensorCat.DrinfeldCenter
      (TensorCat.VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ))) :=
    hasFiniteBraidGroupImages_center_of_isPointed (k := k) (TensorCat.isPointed_vecG k 1)
  have := TensorCat.VecG.isFusion_drinfeldCenter (k := k)
    (ω := (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)) (by simpa using h2)
  exact ⟨h, h.hasPropertyF k⟩

/-- In the toric code over a field in which `2` is invertible there is a simple object on whose
tensor square the generator of `B_2` acts by `-1`, and not by the identity. -/
theorem rep_toricCode (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ ε : TensorCat.DrinfeldCenter
        (TensorCat.VecG k (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)),
      Simple ε ∧
      (BraidRep.rep ε 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom =
        (-1 : k) • 𝟙 (BraidRep.tensorPow ε 2) ∧
      BraidRep.rep ε 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) ≠ 1 := by
  obtain ⟨X, hS, -, hmul, -, hβ, -⟩ := TensorCat.VecG.exists_toric_simples_drinfeldCenter k h2
  have hβε : (β_ (X (1, 1)) (X (1, 1))).hom = (-1 : k) • 𝟙 _ := by
    have h := hβ (1, 1)
    have hv : ((1 : ZMod 2), (1 : ZMod 2)).1.val * ((1 : ZMod 2), (1 : ZMod 2)).2.val = 1 := by
      decide
    rw [hv, pow_one] at h
    exact h
  have h1 : (BraidRep.rep (X (1, 1)) 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))).hom =
      (-1 : k) • 𝟙 (BraidRep.tensorPow (X (1, 1)) 2) := by
    have h := BraidRep.rep_two_σ_hom (X (1, 1))
    rw [hβε, Linear.comp_smul, Category.comp_id] at h
    have h' : ((-1 : k) • 𝟙 (BraidRep.tensorPow (X (1, 1)) 2)) ≫ X (1, 1) ◁ (ρ_ (X (1, 1))).hom =
        (-1 : k) • X (1, 1) ◁ (ρ_ (X (1, 1))).hom :=
      (Linear.smul_comp _ _ _ (-1 : k) (𝟙 (BraidRep.tensorPow (X (1, 1)) 2))
        (X (1, 1) ◁ (ρ_ (X (1, 1))).hom)).trans (congrArg _ (Category.id_comp _))
    exact (cancel_mono (X (1, 1) ◁ (ρ_ (X (1, 1))).hom)).mp (h.trans h'.symm)
  refine ⟨X (1, 1), hS _, h1, fun h => ?_⟩
  have h3 : (-1 : k) • 𝟙 (BraidRep.tensorPow (X (1, 1)) 2) = 𝟙 _ := by
    rw [← h1, h]
    rfl
  have h4 : 𝟙 (BraidRep.tensorPow (X (1, 1)) 2) = 0 := by
    have h5 : (2 : k) • 𝟙 (BraidRep.tensorPow (X (1, 1)) 2) = 0 := by
      have h6 : (1 : k) • 𝟙 (BraidRep.tensorPow (X (1, 1)) 2) -
          (-1 : k) • 𝟙 (BraidRep.tensorPow (X (1, 1)) 2) = 0 := by
        rw [h3, one_smul, sub_self]
      rw [← sub_smul] at h6
      have h7 : (1 : k) - (-1) = 2 := by norm_num
      rwa [h7] at h6
    exact (smul_eq_zero.mp h5).resolve_left h2
  obtain ⟨e⟩ := hmul (1, 1) (1, 1)
  have hsimple : Simple (X ((1, 1) + (1, 1))) := hS _
  let e' : BraidRep.tensorPow (X (1, 1)) 2 ≅ X ((1, 1) + (1, 1)) :=
    whiskerLeftIso (X (1, 1)) (ρ_ (X (1, 1))) ≪≫ e.symm
  refine id_nonzero (X ((1, 1) + (1, 1))) ?_
  rw [← e'.inv_hom_id, ← Category.id_comp e'.hom, h4, Limits.zero_comp, Limits.comp_zero]

end Double

section Lines

/-- Integer-graded lines with braiding `q ^ (a * b)` have finite braid group images exactly when
`q` has finite order. -/
theorem hasFiniteBraidGroupImages_lines_iff_isOfFinOrder {k : Type w} [CommRing k] (q : kˣ) :
    HasFiniteBraidGroupImages (Lines (intBichar q)) ↔ IsOfFinOrder q := by
  rw [hasFiniteBraidGroupImages_lines_iff]
  constructor
  · intro h
    have h1 := h 1
    rwa [braidUnit_intBichar, mul_one, zpow_one] at h1
  · intro h a
    rw [braidUnit_intBichar]
    exact h.zpow

/-- Integer-graded lines are no fusion category, having no zero object, and so do not have
property F, even with a braiding of finite order, although their braid group images are then
finite: the notion is one of braided fusion categories. -/
theorem not_hasPropertyF_intLines {k : Type w} [Field k] (q : kˣ) :
    ¬ HasPropertyF k (Lines (intBichar q)) :=
  not_hasPropertyF_lines _

/-- Rational lines with the sign braiding `(-1) ^ (a * b)` have finite braid group images. -/
theorem hasFiniteBraidGroupImages_lines_sign :
    HasFiniteBraidGroupImages (Lines (intBichar ratNegOne)) := by
  rw [hasFiniteBraidGroupImages_lines_iff]
  intro a
  exact isOfFinOrder_ratNegOne_zpow _

/-- Rational lines with braiding `2 ^ (a * b)` do not have finite braid group images. -/
theorem not_hasFiniteBraidGroupImages_lines_two :
    ¬ HasFiniteBraidGroupImages (Lines (intBichar ratTwo)) := by
  rw [hasFiniteBraidGroupImages_lines_iff_isOfFinOrder]
  exact not_isOfFinOrder_ratTwo

/-- Rational lines with the sign braiding have finite braid group images but, not being a fusion
category, not property F. -/
theorem not_hasPropertyF_lines_sign :
    HasFiniteBraidGroupImages (Lines (intBichar ratNegOne)) ∧
      ¬ HasPropertyF ℚ (Lines (intBichar ratNegOne)) :=
  ⟨hasFiniteBraidGroupImages_lines_sign, not_hasPropertyF_lines _⟩

end Lines

section Fibonacci

open FSymbol.Fibonacci

variable {k : Type v} [Field k] [CharZero k] (d : Datum k) [BraidedCategory (Fib d)]

/-- A Fibonacci category over a field of characteristic zero, with simple objects `𝟙` and `τ`
and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, does not have finite braid group images, whatever braiding it is given:
the braid group on three strands has infinite image on `τ^{⊗3}`. -/
theorem not_hasFiniteBraidGroupImages_fib : ¬ HasFiniteBraidGroupImages (Fib d) :=
  not_hasFiniteBraidGroupImages_of_fibonacci (Fib.realization d) d.a_mul_self_add d.b_mul_self
    (Fib.realization_fSymbol d)

/-- A Fibonacci category over a field of characteristic zero is a fusion category without
property F, whatever braiding it is given: the simple object `τ` already fails on three
strands. -/
theorem isFusion_fib_and_not_hasPropertyF :
    TensorCat.IsFusion k (Fib d) ∧ ¬ HasPropertyF k (Fib d) :=
  ⟨Fib.isFusion d, not_hasPropertyF_of_fibonacci (Fib.realization d)
    ((Fib.realization d).simple (Fib.realization_generates d) 1) d.a_mul_self_add d.b_mul_self
    (Fib.realization_fSymbol d)⟩

/-- The Fibonacci categories agree with the conjecture that finite braid group images go with
weak integrality: they have neither, their dimension being `(5 + √5) / 2`. -/
theorem hasFiniteBraidGroupImages_fib_iff_isWeaklyIntegral [IsAlgClosed k] :
    HasFiniteBraidGroupImages (Fib d) ↔ TensorCat.IsWeaklyIntegral k (Fib d) :=
  iff_of_false (not_hasFiniteBraidGroupImages_fib d)
    fun ⟨_, h⟩ => not_exists_int_FPdimCat_Fib d h

/-- The Fibonacci category over the complex numbers with its braiding at `e^{πi/5}` does not
have finite braid group images. -/
theorem not_hasFiniteBraidGroupImages_fib_complex :
    ¬ HasFiniteBraidGroupImages (Fib complexDatum) :=
  not_hasFiniteBraidGroupImages_fib complexDatum

/-- The Fibonacci category over the complex numbers with its braiding at `e^{πi/5}`, a braided
fusion category of rank two, does not have property F. -/
theorem not_hasPropertyF_fib_complex : ¬ HasPropertyF ℂ (Fib complexDatum) :=
  (isFusion_fib_and_not_hasPropertyF complexDatum).2

end Fibonacci

section Verlinde

open QuantumSl2

/-- The Verlinde categories of quantum `sl₂`, the modular categories `(A₁, ℓ - 2)`: when
`q ^ 2 = s ^ 4` is a primitive root of unity of order `ℓ ≥ 2`, the category has property F
exactly for `ℓ ∈ {2, 3, 4, 6}`, and it has finite braid group images for the same `ℓ`. -/
theorem hasPropertyF_verlindeCat_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (s : ℂˣ)
    (h : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    (HasPropertyF ℂ (VerlindeCat s) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ)) ∧
      (HasFiniteBraidGroupImages (VerlindeCat s) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ)) :=
  ⟨(VerlindeCat.tfae_propertyF hℓ h).out 1 2, (VerlindeCat.tfae_propertyF hℓ h).out 0 2⟩

/-- The same at the roots of unity of the sources: for `q = e^{πi/ℓ}`, with the square root
`s = e^{πi/(2ℓ)}`, the category `(A₁, ℓ - 2)` is a fusion category, and it has property F
exactly for `ℓ ∈ {2, 3, 4, 6}`. -/
theorem hasPropertyF_verlindeCat_exp_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (4 * ℓ))) :
    TensorCat.IsFusion ℂ (VerlindeCat s) ∧
      (HasPropertyF ℂ (VerlindeCat s) ↔ ℓ ∈ ({2, 3, 4, 6} : Set ℕ)) := by
  have hℓ0 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4 : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / ℓ) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hω := Complex.isPrimitiveRoot_exp ℓ (by omega)
  rw [← h4] at hω
  exact ⟨VerlindeCat.isFusion hℓ hω, (hasPropertyF_verlindeCat_iff hℓ s hω).1⟩

/-- The category `(A₁, 1)`, `ℓ = 3`, has property F. -/
theorem hasPropertyF_verlindeCat_three (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 12)) :
    HasPropertyF ℂ (VerlindeCat s) := by
  have h := hasPropertyF_verlindeCat_exp_iff (ℓ := 3) (by norm_num) s
    (by rw [hs]; norm_num)
  exact h.2.2 (by simp)

/-- The category `(A₁, 2)`, `ℓ = 4`: it has property F and finite braid group images, although
it is not integral, having a simple object of Frobenius–Perron dimension `√2`, and so is not
group-theoretical. Property F is not confined to the group-theoretical categories. -/
theorem hasPropertyF_verlindeCat_four (s : ℂˣ) (h : IsPrimitiveRoot ((s : ℂ) ^ 4) 4) :
    HasPropertyF ℂ (VerlindeCat s) ∧ HasFiniteBraidGroupImages (VerlindeCat s) ∧
      (∃ X : VerlindeCat s, Simple X ∧ TensorCat.FPdim X = √2) ∧
      ¬ TensorCat.IsIntegral ℂ (VerlindeCat s) ∧
      ¬ TensorCat.IsGroupTheoretical ℂ (VerlindeCat s) := by
  have hF : TensorCat.IsFusion ℂ (VerlindeCat s) := VerlindeCat.isFusion (by norm_num) h
  have h1 := hasPropertyF_verlindeCat_iff (by norm_num) s h
  have h2 := VerlindeCat.not_isIntegral_four h
  exact ⟨h1.1.2 (by simp), h1.2.2 (by simp), h2.2, h2.1, fun hG => h2.1 hG.isIntegral⟩

/-- The category `(A₁, 2)` at `q = e^{πi/4}`, with the square root `s = e^{πi/8}`, has
property F. -/
theorem hasPropertyF_verlindeCat_four_exp :
    HasPropertyF ℂ (VerlindeCat (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 16))
      (Complex.exp_ne_zero _))) := by
  have h := hasPropertyF_verlindeCat_exp_iff (ℓ := 4) (by norm_num)
    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / 16)) (Complex.exp_ne_zero _))
    (by rw [Units.val_mk0]; norm_num)
  exact h.2.2 (by simp)

/-- The categories `(A₁, 3)`, `(A₁, 5)` and `(A₁, 7)`, `ℓ = 5, 7, 9`, do not have property F,
and do not have finite braid group images. -/
theorem not_hasPropertyF_verlindeCat_odd {ℓ : ℕ} (hℓ : ℓ = 5 ∨ ℓ = 7 ∨ ℓ = 9) (s : ℂˣ)
    (h : IsPrimitiveRoot ((s : ℂ) ^ 4) ℓ) :
    ¬ HasPropertyF ℂ (VerlindeCat s) ∧ ¬ HasFiniteBraidGroupImages (VerlindeCat s) := by
  have h1 := hasPropertyF_verlindeCat_iff (ℓ := ℓ) (by omega) s h
  have hn : ℓ ∉ ({2, 3, 4, 6} : Set ℕ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact ⟨fun hP => hn (h1.1.1 hP), fun hP => hn (h1.2.1 hP)⟩

end Verlinde

end PropertyF.Sanity
