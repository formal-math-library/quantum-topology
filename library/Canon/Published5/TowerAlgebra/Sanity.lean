import Canon.BraidRep.Basic
import Canon.Published5.TowerAlgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the tower algebra of a sequence of objects
-/

namespace Published5.TowerAlgebra

open CategoryTheory MonoidalCategory

universe w v u

/-- For a constant sequence, the objects of the tower are the tensor powers. -/
theorem towerObj_const {C : Type 1} [LargeCategory C] [MonoidalCategory C] (A : C) (n : ℕ) :
    towerObj (fun _ => A) n = BraidRep.tensorPow A n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (A ⊗ ·) ih

section

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : ℕ → C)

/-- An endomorphism `f` of `P n` and the endomorphism `X n ⊗ f` of `P (n + 1)` have the same
class. -/
theorem of_whiskerLeft (n : ℕ) (f : towerObj X n ⟶ towerObj X n) :
    of k X (n + 1) (X n ◁ f : X n ⊗ towerObj X n ⟶ X n ⊗ towerObj X n) = of k X n f := by
  rw [← of_endMap n (n + 1) n.le_succ f, Tower.endMap_succ k X n n le_rfl, Tower.endMap_self]
  rfl

/-- The universal property of the direct limit. -/
theorem existsUnique_lift {B : Type v} [Ring B] [Algebra k B]
    (g : ∀ n, End (towerObj X n) →ₐ[k] B)
    (hg : ∀ n (f : towerObj X n ⟶ towerObj X n),
      g (n + 1) (X n ◁ f : X n ⊗ towerObj X n ⟶ X n ⊗ towerObj X n) = g n f) :
    ∃! φ : TowerAlgebra k X →ₐ[k] B, ∀ n f, φ (of k X n f) = g n f := by
  refine ⟨DirectLimit.Algebra.lift (fun n => End (towerObj X n)) (Tower.endMap k X) B g
    fun i j h f => ?_, fun n f => rfl, fun φ hφ => ?_⟩
  · induction j, h using Nat.le_induction with
    | base => rw [Tower.endMap_self]
    | succ n hn ih => rw [Tower.endMap_succ k X i n hn, ← ih]; exact hg n _
  · ext a
    obtain ⟨n, a, rfl⟩ := a.eventually.exists
    exact hφ n a

/-- If tensoring with the further objects is faithful, then `End (P n)` embeds in the tower
algebra. -/
theorem of_injective (n : ℕ) (h : ∀ m ≥ n, (tensorLeft (X m)).Faithful) :
    Function.Injective (of k X n) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨N, hN, _, hf⟩ := Quotient.exact (hf.trans (map_zero (of k X n)).symm)
  replace hf : Tower.endMap k X n N hN f = 0 := hf.trans (map_zero _)
  induction N, hN using Nat.le_induction with
  | base => rwa [Tower.endMap_self] at hf
  | succ m hm ih =>
    have := h m hm
    rw [Tower.endMap_succ k X n m hm] at hf
    exact ih hm ((tensorLeft (X m)).map_injective
      (hf.trans MonoidalPreadditive.whiskerLeft_zero.symm))

/-- If tensoring with the further objects is full, then each element of the tower algebra comes
from `End (P n)`. -/
theorem of_surjective (n : ℕ) (h : ∀ m ≥ n, (tensorLeft (X m)).Full) :
    Function.Surjective (of k X n) := by
  intro a
  obtain ⟨N, ⟨a, rfl⟩, hN⟩ := (a.eventually.and (Filter.eventually_ge_atTop n)).exists
  induction N, hN using Nat.le_induction with
  | base => exact ⟨a, rfl⟩
  | succ m hm ih =>
    have := h m hm
    obtain ⟨a, rfl⟩ := (tensorLeft (X m)).map_surjective a
    exact (ih a).imp fun b hb => hb.trans (of_whiskerLeft k X m a).symm

end

/-- If one of the objects is zero, then so is the tower algebra. -/
theorem subsingleton (k : Type) [CommRing k] {C : Type 1} [LargeCategory C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] (X : ℕ → C) (n : ℕ)
    (h : Limits.IsZero (X n)) : Subsingleton (TowerAlgebra k X) := by
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (of k X (n + 1)), ← map_one (of k X (n + 1))]
  congr 1
  change (0 : X n ⊗ towerObj X n ⟶ X n ⊗ towerObj X n) = 𝟙 _
  rw [← id_whiskerRight, h.eq_of_src (𝟙 (X n)) 0, MonoidalPreadditive.zero_whiskerRight]

/-- If all objects are isomorphic to the unit object, then the tower algebra is the endomorphism
algebra of the unit object. -/
theorem of_zero_bijective (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (X : ℕ → C) (h : ∀ n, Nonempty (X n ≅ 𝟙_ C)) : Function.Bijective (of k X 0) := by
  have e (n : ℕ) : tensorLeft (X n) ≅ 𝟭 C :=
    NatIso.ofComponents (fun Y => whiskerRightIso (h n).some Y ≪≫ λ_ Y) fun f => by
      simp [whisker_exchange_assoc]
  have := fun n => Functor.Faithful.of_iso (e n).symm
  have := fun n => Functor.Full.of_iso (e n).symm
  exact ⟨of_injective k X 0 fun n _ => inferInstance, of_surjective k X 0 fun n _ => inferInstance⟩

/-- If the unit object is a retract of `A`, then tensoring with `A` is faithful. -/
theorem faithful_tensorLeft {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}
    (r : Retract (𝟙_ C) A) : (tensorLeft A).Faithful where
  map_injective {Y Z} f g h := by
    have (f : Y ⟶ Z) : f = (λ_ Y).inv ≫ r.i ▷ Y ≫ A ◁ f ≫ r.r ▷ Z ≫ (λ_ Z).hom := by
      rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, r.retract]
      simp
    rw [this f, this g]
    exact congrArg (fun x => (λ_ Y).inv ≫ r.i ▷ Y ≫ x ≫ r.r ▷ Z ≫ (λ_ Z).hom) h

/-- The tower algebra of the constant sequence `ℚ²` of vector spaces is not commutative. -/
theorem not_commute : ¬∀ a b : TowerAlgebra ℚ fun _ : ℕ => ModuleCat.of ℚ (Fin 2 → ℚ),
    a * b = b * a := by
  intro h
  let A := ModuleCat.of ℚ (Fin 2 → ℚ)
  have r : Retract (𝟙_ (ModuleCat ℚ)) A :=
    { i := ModuleCat.ofHom (LinearMap.single ℚ (fun _ => ℚ) 0)
      r := ModuleCat.ofHom (LinearMap.proj 0)
      retract := ModuleCat.hom_ext (LinearMap.proj_comp_single_same ℚ (fun _ => ℚ) 0) }
  let α : A ⟶ A := ModuleCat.ofHom (Matrix.toLin' !![0, 1; 0, 0])
  let β : A ⟶ A := ModuleCat.ofHom (Matrix.toLin' !![0, 0; 1, 0])
  let a : End (towerObj (fun _ : ℕ => A) 1) := α ▷ 𝟙_ _
  let b : End (towerObj (fun _ : ℕ => A) 1) := β ▷ 𝟙_ _
  have h1 := h (of ℚ _ 1 a) (of ℚ _ 1 b)
  rw [← map_mul, ← map_mul] at h1
  have h2 : β ▷ 𝟙_ _ ≫ α ▷ 𝟙_ _ = α ▷ 𝟙_ _ ≫ β ▷ 𝟙_ _ :=
    of_injective ℚ _ 1 (fun _ _ => faithful_tensorLeft r) h1
  have h3 : β ≫ α = α ≫ β := by
    have := congrArg (fun f => (ρ_ A).inv ≫ f ≫ (ρ_ A).hom) h2
    simpa using this
  have h4 : (!![0, 1; 0, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) =
      !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact congrArg ModuleCat.Hom.hom h3
  simpa using congrFun (congrFun h4 0) 0

end Published5.TowerAlgebra
