import Canon.InfinityCat.SymmetricMonoidal
import Canon.Published3.InfinityCat.ActivePart

/-!
# Tests of the active part of an ∞-operad

An edge over a map of pointed sets is active if the map is, and a simplex if its edges are. The
fold maps are active and the maps `ρ^i` are not; the underlying ∞-category consists of active
morphisms.
-/

namespace Published3.ActivePartSanity

universe w

open CategoryTheory Simplicial _root_.InfinityCat Opposite

variable {O : SSet.{w}} {p : O ⟶ NFin.{w}}

/-- An edge over the map `α` of pointed sets is active exactly when `α` sends only the base point to
the base point. -/
theorem mem_activePart_iff {m n : ℕ} {α : FinPtd.of.{w} m ⟶ FinPtd.of n} {e : O _⦋1⦌}
    (he : p.app _ e = ComposableArrows.mk₁ α) : e ∈ (activePart p).obj _ ↔ ∀ a, α a ≠ none := by
  change (∀ (i j : Fin 2) (h : i ≤ j) (a), (p.app _ e).map (homOfLE h) a ≠ none) ↔ _
  rw [he]
  refine ⟨fun h a => h 0 1 zero_le_one a, fun h i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | hij'
  · rw [show homOfLE hij = 𝟙 i from rfl, CategoryTheory.Functor.map_id]
    exact fun a => Option.some_ne_none a
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact h

/-- The map that sends all points but the base point to one point is active. -/
theorem fold_mem (n : ℕ) : (NFin.fold.{w} n).edge ∈ (activePart (𝟙 NFin.{w})).obj _ :=
  (mem_activePart_iff rfl).2 fun _ => Option.some_ne_none _

/-- The maps `ρ^i`, which forget all points but one, are not active if there are other points. -/
theorem rho_notMem (n : ℕ) (i : Fin (n + 2)) :
    (NFin.rho.{w} (n + 2) i).edge ∉ (activePart (𝟙 NFin.{w})).obj _ := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact fun h => (mem_activePart_iff rfl).1 h j (if_neg hj)

/-- A simplex is active exactly when all its edges are. -/
theorem mem_activePart_iff_edges {d : ℕ} {σ : O _⦋d⦌} : σ ∈ (activePart p).obj _ ↔
    ∀ f : ⦋1⦌ ⟶ ⦋d⦌, O.map f.op σ ∈ (activePart p).obj _ := by
  refine ⟨fun h f => (activePart p).map f.op h, fun h i j hij => ?_⟩
  have h1 := h (SimplexCategory.mkOfLe i j hij)
  change ∀ (i' j' : Fin 2) (h' : i' ≤ j') (a), (p.app _ (O.map _ σ)).map (homOfLE h') a ≠ none at h1
  rw [NatTrans.naturality_apply p _ σ] at h1
  exact h1 0 1 zero_le_one

/-- The underlying ∞-category consists of active morphisms. -/
theorem underlying_le : (underlying p : O.Subcomplex) ≤ activePart p := by
  rintro ⟨d⟩ σ hσ i j hij
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hσ
  rw [← hf]
  exact fun a => Option.some_ne_none a

end Published3.ActivePartSanity
