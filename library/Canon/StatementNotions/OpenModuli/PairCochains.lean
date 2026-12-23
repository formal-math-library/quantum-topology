/-
The cochain complex of a pair of spaces in degrees zero and one.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.Topology.Homotopy.Path

/-!
# The cochains of a pair of spaces

The cohomology of a pair `(S, A)` in degrees zero and one is that of the complex that sends an
integer function on `S` to the cocycle of its differences at the ends of paths.

## Main definitions

* `StatementNotions.OpenModuli.relCoboundary`: the complex of a pair.
* `StatementNotions.OpenModuli.relRestrict`: the restriction of cochains along a map of pairs.
-/

open Set DetCohomology

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]

/-- The function `c` on the paths of `S` is an integer 1-cocycle of the pair `(S, A)`. -/
structure IsRelCocycle (A : Set S) (c : ∀ x y : S, Path x y → ℤ) : Prop where
  trans : ∀ {x y z} (p : Path x y) (q : Path y z), c _ _ (p.trans q) = c _ _ p + c _ _ q
  homotopic : ∀ {x y} {p q : Path x y}, p.Homotopic q → c _ _ p = c _ _ q
  eq_zero : ∀ {x y} (p : Path x y), (∀ t, p t ∈ A) → c _ _ p = 0

/-- The integer functions on `S` that vanish on `A`. -/
def relFunctions (A : Set S) : Submodule ℤ (S → ℤ) where
  carrier := {f | ∀ x ∈ A, f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' r f hf x hx := by simp [hf x hx]

/-- The integer 1-cocycles of the pair `(S, A)`. -/
def relCocycles (A : Set S) : Submodule ℤ (∀ x y : S, Path x y → ℤ) where
  carrier := {c | IsRelCocycle A c}
  add_mem' hc he := ⟨fun p q => by simp only [Pi.add_apply, hc.trans, he.trans, add_add_add_comm],
    fun h => by simp only [Pi.add_apply, hc.homotopic h, he.homotopic h],
    fun p h => by simp [hc.eq_zero p h, he.eq_zero p h]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  smul_mem' r c hc := ⟨fun p q => by simp [hc.trans, mul_add],
    fun h => by simp [hc.homotopic h], fun p h => by simp [hc.eq_zero p h]⟩

/-- The complex of the pair `(S, A)`, whose cohomology is that of the pair in degrees `0` and `1`:
a function is sent to its differences at the ends of paths. -/
def relCoboundary (A : Set S) : relFunctions A →ₗ[ℤ] relCocycles A where
  toFun f := ⟨fun x y _ => f.1 y - f.1 x, fun _ _ => (sub_add_sub_cancel' _ _ _).symm,
    fun _ => rfl, fun {x y} p hp => by
      rw [f.2 x (by simpa using hp 0), f.2 y (by simpa using hp 1), sub_self]⟩
  map_add' f g := by
    ext x y p
    exact add_sub_add_comm _ _ _ _
  map_smul' r f := by
    ext x y p
    exact (mul_sub _ _ _).symm

/-- The restriction of cochains along a map of pairs. -/
def relRestrict (f : C(S, T)) {A : Set S} {B : Set T} (h : MapsTo f A B) :
    Square (relCoboundary B) (relCoboundary A) where
  φ₀ :=
    { toFun := fun g => ⟨g.1 ∘ f, fun _ hx => g.2 _ (h hx)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  φ₁ :=
    { toFun := fun c => ⟨fun _ _ p => c.1 _ _ (p.map f.continuous),
        fun p q => (congrArg (c.1 _ _) (p.map_trans q f.continuous)).trans (c.2.trans _ _),
        fun hpq => c.2.homotopic (hpq.map f), fun _ hp => c.2.eq_zero _ fun t => h (hp t)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm _ := rfl

end StatementNotions.OpenModuli
