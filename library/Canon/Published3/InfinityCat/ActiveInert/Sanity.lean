/-
Tests for the active–inert factorisation of maps of multi-simplices.
-/
import Canon.Published3.InfinityCat.ActiveInert
import Mathlib.CategoryTheory.MorphismProperty.Factorization

/-!
# Tests for the active–inert factorisation

* It is a factorisation into an active map followed by an inert one, and the only one.
* The middle object of an active map is its target, that of an inert map its source.
* Values: the edge from `1` to `3` of the 4-simplex.
-/

namespace Published3.ActiveInertSanity

open CategoryTheory Simplicial MultiSimplex

variable {n : ℕ} {X Y : Fin n → SimplexCategory}

/-- The active–inert factorisation: an active map followed by an inert one. -/
def factorization (f : X ⟶ Y) :
    MorphismProperty.MapFactorizationData (active n) (inert n) f where
  Z := spannedInterval f
  i := activePart f
  p := inertPart f
  fac := by
    funext k
    ext x
    exact Nat.sub_add_cancel ((f k).toOrderHom.monotone (Fin.zero_le x))
  hi k := ⟨Fin.ext (Nat.sub_self _), rfl⟩
  hp k x := by
    change (x : ℕ) + (f k).toOrderHom 0 = 0 + (f k).toOrderHom 0 + x
    omega

/-- **Uniqueness.** Every factorisation into an active map followed by an inert one is this one. -/
theorem eq_factorization (f : X ⟶ Y)
    (F : MorphismProperty.MapFactorizationData (active n) (inert n) f) : F = factorization f := by
  obtain ⟨Z, i, p, fac, hi, hp⟩ := F
  have h0 : ∀ k x, ((p k).toOrderHom ((i k).toOrderHom x) : ℕ) = (f k).toOrderHom x := fun k x => by
    rw [← fac]
    rfl
  have h1 : ∀ k, ((p k).toOrderHom 0 : ℕ) = (f k).toOrderHom 0 := fun k => by
    rw [← h0, (hi k).1]
  have h2 : Z = spannedInterval f := funext fun k => SimplexCategory.ext <| by
    have h := hp k (Fin.last _)
    rw [← (hi k).2, h0, h1, (hi k).2, Fin.val_last] at h
    exact (Nat.sub_eq_of_eq_add' h).symm
  subst h2
  have h3 : i = activePart f := by
    funext k
    ext x
    have h := hp k ((i k).toOrderHom x)
    rw [h0, h1] at h
    exact (Nat.sub_eq_of_eq_add' h).symm
  have h4 : p = inertPart f := by
    funext k
    ext x
    have h := hp k x
    rw [h1] at h
    exact h.trans (Nat.add_comm _ _)
  subst h3 h4
  rfl

/-- The middle object of an active map is its target. -/
theorem spannedInterval_of_active {f : X ⟶ Y} (hf : active n f) : spannedInterval f = Y :=
  congrArg (·.Z) (eq_factorization f ⟨Y, f, 𝟙 Y, Category.comp_id f, hf,
    fun _ _ => (Nat.zero_add _).symm⟩).symm

/-- The middle object of an inert map is its source. -/
theorem spannedInterval_of_inert {f : X ⟶ Y} (hf : inert n f) : spannedInterval f = X :=
  congrArg (·.Z) (eq_factorization f ⟨X, 𝟙 X, f, Category.id_comp f, fun _ => ⟨rfl, rfl⟩, hf⟩).symm

/-! ### The edge from `1` to `3` of the 4-simplex -/

/-- **Value.** The edge from `1` to `3` spans the interval `{1, 2, 3}`, a 2-simplex. -/
theorem spannedInterval_edge :
    spannedInterval (n := 1) (fun _ => (SimplexCategory.mkOfLe 1 3 (by decide) : ⦋1⦌ ⟶ ⦋4⦌)) =
      fun _ => ⦋2⦌ := rfl

/-- **Value.** Its active part is the edge from `0` to `2` of this 2-simplex. -/
theorem activePart_edge :
    ((activePart (n := 1) (fun _ => (SimplexCategory.mkOfLe 1 3 (by decide) : ⦋1⦌ ⟶ ⦋4⦌))
      0).toOrderHom 1 : ℕ) = 2 := rfl

/-- **Value.** Its inert part sends the vertex `0` of the 2-simplex to `1`. -/
theorem inertPart_edge :
    ((inertPart (n := 1) (fun _ => (SimplexCategory.mkOfLe 1 3 (by decide) : ⦋1⦌ ⟶ ⦋4⦌))
      0).toOrderHom 0 : ℕ) = 1 := rfl

end Published3.ActiveInertSanity
