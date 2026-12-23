/-
Tests for the regular representations of a group.
-/
import Canon.Published2.GroupVonNeumann.Regular
import Canon.Subfactor.Witnesses.GroupVonNeumann

/-!
# Tests for the regular representations of a group

The translates of functions and of basis vectors, the commutation of left and right translations,
the flip that exchanges them, the link with the translations of the examples of the library, and
values in the symmetric group of degree three.
-/

namespace Published2.GroupVonNeumann.RegularSanity

open _root_.GroupVonNeumann (GroupL2 delta lpReindex)

variable {G : Type*} [Group G]

/-- Value. The left translate of a function `f` by `g` is the function `h ↦ f (g⁻¹ * h)`. -/
theorem leftRegular_apply (g : G) (f : GroupL2 G) (h : G) :
    (leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G) f h = f (g⁻¹ * h) :=
  rfl

/-- Value. The right translate of a function `f` by `g` is the function `h ↦ f (h * g)`. -/
theorem rightRegular_apply (g : G) (f : GroupL2 G) (h : G) :
    (rightRegular G g : GroupL2 G →L[ℂ] GroupL2 G) f h = f (h * g) :=
  _root_.GroupVonNeumann.rightRegular_apply g f h

/-- Value. Left translation by `g` takes the basis vector of `h` to that of `g * h`. -/
theorem leftRegular_delta (g h : G) :
    (leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G) (delta h) = delta (g * h) :=
  _root_.GroupVonNeumann.leftRegular_delta g h

/-- Value. Right translation by `g` takes the basis vector of `h` to that of `h * g⁻¹`. -/
theorem rightRegular_delta (g h : G) :
    (rightRegular G g : GroupL2 G →L[ℂ] GroupL2 G) (delta h) = delta (h * g⁻¹) :=
  _root_.GroupVonNeumann.rightRegular_delta g h

/-- Link. These are the translations of the examples of the library. -/
theorem coe_eq (g : G) :
    (leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G) = _root_.GroupVonNeumann.leftRegular G g ∧
      (rightRegular G g : GroupL2 G →L[ℂ] GroupL2 G) = _root_.GroupVonNeumann.rightRegular G g :=
  ⟨rfl, rfl⟩

/-- Property. Left translations commute with right translations. -/
theorem commute (g h : G) : Commute (leftRegular G g) (rightRegular G h) :=
  Subtype.ext (_root_.GroupVonNeumann.leftRegular_mul_rightRegular g h)

/-- Property. The unitary operator that takes the basis vector of `h` to that of `h⁻¹` carries the
left translations to the right translations. -/
theorem flip_leftRegular (g : G) (f : GroupL2 G) :
    lpReindex (Equiv.inv G) ((leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G)
      (lpReindex (Equiv.inv G) f)) = (rightRegular G g : GroupL2 G →L[ℂ] GroupL2 G) f := by
  ext h
  rw [rightRegular_apply]
  show f ((g⁻¹ * h⁻¹)⁻¹) = f (h * g)
  rw [← mul_inv_rev, inv_inv]

/-- Property. Both representations are faithful. -/
theorem injective : Function.Injective (leftRegular G) ∧ Function.Injective (rightRegular G) := by
  have key : ∀ {a b : G}, (delta a : GroupL2 G) = delta b → a = b := fun {a b} h => by
    by_contra hab
    have := congrArg (fun f : GroupL2 G => f a) h
    simp only [_root_.GroupVonNeumann.delta_apply_self,
      _root_.GroupVonNeumann.delta_apply_ne hab] at this
    exact one_ne_zero this
  constructor
  · intro g h e
    have := congrArg (fun u : unitary (GroupL2 G →L[ℂ] GroupL2 G) =>
      (u : GroupL2 G →L[ℂ] GroupL2 G) (delta 1)) e
    simp only [leftRegular_delta, mul_one] at this
    exact key this
  · intro g h e
    have := congrArg (fun u : unitary (GroupL2 G →L[ℂ] GroupL2 G) =>
      (u : GroupL2 G →L[ℂ] GroupL2 G) (delta 1)) e
    simp only [rightRegular_delta, one_mul] at this
    exact inv_injective (key this)

/-- Property. In a commutative group left translation by `g` is right translation by `g⁻¹`. -/
theorem leftRegular_eq_of_comm {A : Type*} [CommGroup A] (g : A) :
    leftRegular A g = rightRegular A g⁻¹ := by
  ext f h
  rw [leftRegular_apply, rightRegular_apply, mul_comm]

/-- Non-example. In the symmetric group of degree three, left translation by the transposition of
`0` and `1` is not right translation by any element. -/
theorem leftRegular_swap_ne (g : Equiv.Perm (Fin 3)) :
    leftRegular (Equiv.Perm (Fin 3)) (Equiv.swap 0 1) ≠ rightRegular (Equiv.Perm (Fin 3)) g := by
  intro e
  have key : ∀ h, Equiv.swap 0 1 * h = h * g⁻¹ := fun h => by
    by_contra hne
    have h1 := congrArg (fun u : unitary (GroupL2 (Equiv.Perm (Fin 3)) →L[ℂ]
      GroupL2 (Equiv.Perm (Fin 3))) =>
        (u : GroupL2 (Equiv.Perm (Fin 3)) →L[ℂ] GroupL2 (Equiv.Perm (Fin 3))) (delta h)
          (Equiv.swap 0 1 * h)) e
    simp only [leftRegular_delta, rightRegular_delta, _root_.GroupVonNeumann.delta_apply_self,
      _root_.GroupVonNeumann.delta_apply_ne hne] at h1
    exact one_ne_zero h1
  have h1 := key 1
  have h2 := key (Equiv.swap 1 2)
  rw [mul_one, one_mul] at h1
  rw [← h1] at h2
  exact absurd h2 (by decide)

end Published2.GroupVonNeumann.RegularSanity
