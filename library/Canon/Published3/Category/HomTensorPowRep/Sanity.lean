import Canon.Published3.Category.HomTensorPowRep
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.BraidRep.HomRep
import Canon.Lemmas.FusionMat.Braiding
import Canon.Lemmas.FusionMat.Fibonacci
import Canon.Lemmas.GradedLines.Basic

/-!
# Tests for the braid group representation on the morphisms out of a tensor power

* Composition `Hom(A, X^{⊗n}) × Hom(X^{⊗n}, Y) → Hom(A, Y)` is invariant under the braid group,
  which acts on the first factor by `BraidRep.homRep`.
* On two strands the generator acts by composition with the inverse braiding `X ⊗ X ⟶ X ⊗ X`.
* The action is natural in `Y`, trivial on at most one strand, and gives the inverse of the
  automorphism of `X^{⊗n}` on the identity morphism.
* Graded lines: a generator divides a morphism by `χ(a, a)`; with the braiding `2 ^ (a * b)` the
  generator of `B_2` halves the identity of the square of the line of degree `1`.
* Fibonacci anyons: `B_3` acts on `Hom(τ^{⊗3}, τ)` through infinitely many maps.
-/

namespace Published3.HomTensorPowRep

open CategoryTheory MonoidalCategory BraidRep GradedLines

universe w v u

section General

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- Property. A product of braids acts with the right factor first. -/
theorem mul_apply (X Y : C) (n : ℕ) (b c : Braid.BraidGroup n) (f : tensorPow X n ⟶ Y) :
    homTensorPowRep k X Y n (b * c) f =
      homTensorPowRep k X Y n b (homTensorPowRep k X Y n c f) := by
  rw [map_mul]
  rfl

/-- Property. Composition is invariant: a braid acts on `g : A ⟶ X^{⊗n}` and on `f : X^{⊗n} ⟶ Y`
so that the composite does not change. -/
theorem homRep_comp_apply (A X Y : C) (n : ℕ) (b : Braid.BraidGroup n) (g : A ⟶ tensorPow X n)
    (f : tensorPow X n ⟶ Y) : homRep k A X n b g ≫ homTensorPowRep k X Y n b f = g ≫ f := by
  have key (e : tensorPow X n ≅ tensorPow X n) : (g ≫ e.hom) ≫ e.inv ≫ f = g ≫ f := by
    rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact key (rep X n b)

/-- Property. The representation is determined by the invariance of composition. -/
theorem eq_apply_of_comp_eq (X Y : C) (n : ℕ) (b : Braid.BraidGroup n) (f f' : tensorPow X n ⟶ Y)
    (h : ∀ g : tensorPow X n ⟶ tensorPow X n, homRep k (tensorPow X n) X n b g ≫ f' = g ≫ f) :
    f' = homTensorPowRep k X Y n b f := by
  have key (e : tensorPow X n ≅ tensorPow X n) (h : (e.inv ≫ e.hom) ≫ f' = e.inv ≫ f) :
      f' = e.inv ≫ f := by
    rwa [Iso.inv_hom_id, Category.id_comp] at h
  exact key (rep X n b) (h (rep X n b).inv)

/-- Property. On two strands, a morphism out of `X^{⊗2}` being read as one out of `X ⊗ X`, the
generator acts by composition with the inverse of the braiding `c_{X,X}`. -/
theorem two_apply (X Y : C) (g : X ⊗ X ⟶ Y) :
    homTensorPowRep k X Y 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) (X ◁ (ρ_ X).hom ≫ g) =
      X ◁ (ρ_ X).hom ≫ (β_ X X).inv ≫ g := by
  have key (e : tensorPow X 2 ≅ tensorPow X 2) (r : tensorPow X 2 ⟶ X ⊗ X)
      (h : e.hom ≫ r = r ≫ (β_ X X).hom) : e.inv ≫ r ≫ g = r ≫ (β_ X X).inv ≫ g := by
    rw [Iso.inv_comp_eq, ← Category.assoc e.hom, h, Category.assoc, Iso.hom_inv_id_assoc]
  exact key (rep X 2 (Braid.BraidGroup.σ (n := 2) (0 : Fin 1))) _ (rep_two_σ_hom X)

/-- Property. The action is natural in the target object. -/
theorem apply_comp (X : C) {Y Y' : C} (n : ℕ) (b : Braid.BraidGroup n) (f : tensorPow X n ⟶ Y)
    (h : Y ⟶ Y') :
    homTensorPowRep k X Y' n b (f ≫ h) = homTensorPowRep k X Y n b f ≫ h :=
  (Category.assoc _ f h).symm

/-- Property. On the identity of `X^{⊗n}` a braid gives the inverse of its automorphism. -/
theorem apply_id (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    homTensorPowRep k X (tensorPow X n) n b (𝟙 _) = (rep X n b).inv :=
  Category.comp_id _

/-- Property. On at most one strand the representation is trivial. -/
theorem eq_one_of_le_one (X Y : C) {n : ℕ} (h : n ≤ 1) (b : Braid.BraidGroup n) :
    homTensorPowRep k X Y n b = 1 := by
  have := Braid.BraidGroup.subsingleton_of_le_one h
  rw [Subsingleton.elim b 1, map_one]

end General

section Lines

variable {A : Type u} [AddCommMonoid A] {k : Type w} [CommRing k] (χ : A →+ A →+ Additive kˣ)

/-- Value. For graded lines a generator divides a morphism out of a tensor power of the line of
degree `a` by the scalar `χ(a, a)`. -/
theorem scalar_σ_apply (a : A) (n : ℕ) (i : Fin n) (Y : Lines χ)
    (f : tensorPow (Lines.of χ a) (n + 1) ⟶ Y) :
    Lines.scalar (homTensorPowRep k (Lines.of χ a) Y (n + 1)
      (Braid.BraidGroup.σ (n := n + 1) i) f) * braidUnit χ a a = Lines.scalar f := by
  have h := congrArg Lines.scalar (homRep_comp_apply k (tensorPow (Lines.of χ a) (n + 1))
    (Lines.of χ a) Y (n + 1) (Braid.BraidGroup.σ (n := n + 1) i) (𝟙 _) f)
  rw [Lines.scalar_comp, Lines.scalar_comp, Lines.scalar_id, one_mul, homRep_id, rep_σ] at h
  rw [← h, mul_comm]
  congr 1
  exact (Lines.scalar_gen (Lines.of χ a) n i).symm

/-- Value. With the braiding `2 ^ (a * b)` the generator of `B_2` sends the identity of the square
of the line of degree `1` to half the identity. -/
theorem scalar_lines_two :
    Lines.scalar (homTensorPowRep ℚ (Lines.of (intBichar ratTwo) 1)
      (tensorPow (Lines.of (intBichar ratTwo) 1) 2) 2
        (Braid.BraidGroup.σ (n := 2) (0 : Fin 1)) (𝟙 _)) = 1 / 2 := by
  have h := scalar_σ_apply (intBichar ratTwo) 1 1 0 _
    (𝟙 (tensorPow (Lines.of (intBichar ratTwo) 1) 2))
  rw [Lines.scalar_id] at h
  have h2 : ((braidUnit (intBichar ratTwo) 1 1 : ℚˣ) : ℚ) = 2 := by simp
  rw [h2] at h
  exact eq_div_of_mul_eq two_ne_zero h

end Lines

section Fibonacci

open FSymbol FSymbol.Fibonacci BraidRep.Fibonacci

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

omit [MonoidalLinear k C] in
/-- Property. For a realisation of the Fibonacci fusion rules `τ ⊗ τ = 1 ⊕ τ`, the braid group on
three strands acts on `Hom(τ^{⊗3}, τ)` through infinitely many maps as soon as it does so on
`Hom(τ, τ^{⊗3})`: composition pairs the two spaces perfectly. -/
theorem infinite_range_of_homRep (R : Realization k C fusion)
    (h : (Set.range (homRep k (R.X 1) (R.X 1) 3)).Infinite) :
    (Set.range (homTensorPowRep k (R.X 1) (R.X 1) 3)).Infinite := by
  let φ := tensorPowThreeIso (R.X 1)
  let T : Fin 2 → (R.X 1 ⟶ tensorPow (R.X 1) 3) := fun x => leftTree R x ≫ φ.hom
  let U : Fin 2 → (tensorPow (R.X 1) 3 ⟶ R.X 1) := fun y =>
    φ.inv ≫ R.w 1 1 y ▷ R.X 1 ≫ R.w y 1 1
  let Φ : Module.End k (tensorPow (R.X 1) 3 ⟶ R.X 1) → Fin 2 → Fin 2 → k := fun ρ x y =>
    R.coeff 1 (T x ≫ ρ (U y))
  let Ψ : Module.End k (R.X 1 ⟶ tensorPow (R.X 1) 3) → Fin 2 → Fin 2 → k := fun ρ x y =>
    R.coeff 1 (ρ (T x) ≫ U y)
  have hT : ∀ f : R.X 1 ⟶ tensorPow (R.X 1) 3,
      f = R.coeff 1 (f ≫ U 0) • T 0 + R.coeff 1 (f ≫ U 1) • T 1 := fun f => by
    have h1 := congrArg (fun g => g ≫ φ.hom) (eq_leftTree_add_leftTree R (f ≫ φ.inv))
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Preadditive.add_comp,
      Linear.smul_comp] using h1
  have hΨ : Function.Injective Ψ := fun ρ ρ' hρ => by
    have h1 : ∀ x, ρ (T x) = ρ' (T x) := fun x => by
      rw [hT (ρ (T x)), hT (ρ' (T x))]
      have h2 := congrFun hρ x
      exact congrArg₂ (fun a b => a • T 0 + b • T 1) (congrFun h2 0) (congrFun h2 1)
    ext f
    rw [hT f, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h1]
  intro hfin
  refine h (Set.Finite.of_finite_image ((hfin.image Φ).subset ?_) hΨ.injOn)
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  refine ⟨homTensorPowRep k (R.X 1) (R.X 1) 3 b⁻¹, ⟨b⁻¹, rfl⟩, ?_⟩
  funext x y
  have h1 := homRep_comp_apply k (R.X 1) (R.X 1) (R.X 1) 3 b (T x)
    (homTensorPowRep k (R.X 1) (R.X 1) 3 b⁻¹ (U y))
  rw [← mul_apply, mul_inv_cancel, map_one, Module.End.one_apply] at h1
  exact congrArg (R.coeff 1) h1.symm

/-- Example. In a Fibonacci category over a field of characteristic zero, whatever the braiding,
the braid group on three strands acts on `Hom(τ^{⊗3}, τ)` through infinitely many maps. -/
theorem infinite_range_fib {k : Type v} [Field k] [CharZero k] (d : Datum k)
    [BraidedCategory (Fib d)] :
    (Set.range (homTensorPowRep k (Fib.obj d 1) (Fib.obj d 1) 3)).Infinite :=
  infinite_range_of_homRep (Fib.realization d)
    (Fibonacci.not_finite_range_homRep (Fib.realization d) d.a_mul_self_add d.b_mul_self
      (Fib.realization_fSymbol d))

end Fibonacci

end Published3.HomTensorPowRep
