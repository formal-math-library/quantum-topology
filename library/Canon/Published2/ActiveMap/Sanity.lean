/-
Tests for the active morphisms of tuples of finite ordinals.
-/
import Canon.InfinityCat.DeltaMonoidal.Sanity
import Canon.Published2.ActiveMap

/-!
# Tests for `Published2.IsActive`

The case of one map, composites, the faces of the triangle, the active maps from `[1]` and the
factorisation of a morphism into an active and an inert one. For finite tuples the notion is the
library's for `Δⁿ`.
-/

namespace Published2.ActiveMapTests

open CategoryTheory Simplicial InfinityCat

/-- A single map is active when it preserves the least and the greatest element. -/
theorem isActive_single_iff {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    IsActive (K := fun _ : Unit => ⦋m⦌) (L := fun _ => ⦋n⦌) (fun _ => f) ↔
      f.toOrderHom 0 = 0 ∧ f.toOrderHom (Fin.last m) = Fin.last n :=
  ⟨fun h => h (), fun h _ => h⟩

/-- For finite tuples the notion is the library's for the products of copies of the simplex
category. -/
theorem isActive_iff_deltaN {n : ℕ} {K L : Fin n → SimplexCategory} (f : K ⟶ L) :
    IsActive f ↔ DeltaN.IsActive ((DeltaN.lift.{0} n).map f) :=
  Iff.rfl

/-- Identities are active, and so are composites of active morphisms. -/
theorem isActive_id_comp {ι : Type*} {K L M : ι → SimplexCategory} {f : K ⟶ L} {g : L ⟶ M}
    (hf : IsActive f) (hg : IsActive g) : IsActive (𝟙 K) ∧ IsActive (f ≫ g) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun i => ⟨(congrArg (g i).toOrderHom (hf i).1).trans (hg i).1,
    (congrArg (g i).toOrderHom (hf i).2).trans (hg i).2⟩⟩

/-- The inner face of the triangle is active, and the outer faces are not. -/
theorem isActive_δ_iff (i : Fin 3) :
    IsActive (K := fun _ : Unit => ⦋1⦌) (L := fun _ => ⦋2⦌) (fun _ => SimplexCategory.δ i) ↔
      i = 1 := by
  rw [isActive_single_iff]
  revert i
  decide

/-- One component that is not active is enough for a pair not to be active. -/
theorem not_isActive_pair : ¬ IsActive (K := fun _ : Fin 2 => ⦋1⦌) (L := ![⦋1⦌, ⦋2⦌])
    (Fin.cons (𝟙 _) (Fin.cons (SimplexCategory.δ 0) finZeroElim)) := fun h => by
  have h1 := (h 1).1
  revert h1
  decide

/-- There is exactly one active morphism from `([1], …, [1])` to each tuple. -/
theorem existsUnique_isActive {ι : Type*} (L : ι → SimplexCategory) :
    ∃! f : (fun _ => ⦋1⦌) ⟶ L, IsActive f := by
  have h : ∀ i, ∃! f : ⦋1⦌ ⟶ L i, IsActiveMap f := fun i => by
    obtain ⟨f, hf, hu⟩ := DeltaMonoidalSanity.existsUnique_isActive.{0} (L i).len
    exact ⟨f, hf 0, fun g hg => hu g fun _ => hg⟩
  choose f hf hu using h
  exact ⟨f, hf, fun g hg => funext fun i => hu i _ (hg i)⟩

/-- Every morphism is an active morphism followed by one whose components are inclusions of
intervals. -/
theorem exists_isActive_comp {ι : Type*} {K L : ι → SimplexCategory} (f : K ⟶ L) :
    ∃ (M : ι → SimplexCategory) (g : K ⟶ M) (h : M ⟶ L),
      IsActive g ∧ (∀ i, IsInertMap (h i)) ∧ g ≫ h = f := by
  choose M g h hg hh hf using fun i =>
    DeltaMonoidalSanity.exists_isActive_isInert_comp.{0} (f i)
  exact ⟨M, g, h, fun i => hg i 0, fun i => hh i 0, funext hf⟩

end Published2.ActiveMapTests
