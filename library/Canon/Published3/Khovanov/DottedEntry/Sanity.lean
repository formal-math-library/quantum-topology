/-
Tests for the matrix entries of dotted cobordisms.
-/
import Canon.BarNatan.ElementaryCobordism
import Canon.BarNatan.KhovanovEntry
import Canon.Khovanov.RankTwoCube
import Canon.Lemmas.Links3.Khovanov.DottedEntry
import Canon.Published3.Khovanov.DottedEntry

/-!
# Tests for the matrix entries of dotted cobordisms

The disks with dots, the two pairs of pants, the handle and the closed surfaces give the structure
constants of the algebra `R[X]/(X² - hX - t)`.  The matrices satisfy the gluing law and the
neck-cutting relation, and for `h = t = 0` and no dots they are those of Khovanov's field theory.
-/

namespace Published3

namespace DottedEntrySanity

open BarNatan KhovanovB Finset
open scoped QuadraticAlgebra

universe u

/-- The connected surface of genus `g` with `d` dots from `a` circles to `b` circles. -/
def connected (a b g d : ℕ) : DottedCobordism (Smoothing.circles a) (Smoothing.circles b) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- The closed connected surface of genus `g` with `d` dots. -/
def closedSurface (g d : ℕ) : DottedCobordism (Smoothing.circles 0) (Smoothing.circles 0) :=
  (DottedCobordism.id (Smoothing.circles 0)).addClosed g d

/-! ### Values, for `X² = 3X + 5` -/

/-- Value. The disk bounded by an outgoing circle is `1`; with one dot it is `X`, and with two dots
it is `X² = 3X + 5`. -/
theorem entry_disk :
    (dottedEntry (3 : ℤ) 5 (connected 0 1 0 0) ∅ ∅ = 1 ∧
      dottedEntry (3 : ℤ) 5 (connected 0 1 0 0) ∅ {(0 : Fin 1)} = 0) ∧
    (dottedEntry (3 : ℤ) 5 (connected 0 1 0 1) ∅ ∅ = 0 ∧
      dottedEntry (3 : ℤ) 5 (connected 0 1 0 1) ∅ {(0 : Fin 1)} = 1) ∧
    dottedEntry (3 : ℤ) 5 (connected 0 1 0 2) ∅ ∅ = 5 ∧
      dottedEntry (3 : ℤ) 5 (connected 0 1 0 2) ∅ {(0 : Fin 1)} = 3 := by
  decide

/-- Value. The disk bounded by an incoming circle is the counit, `ε 1 = 0` and `ε X = 1`. -/
theorem entry_counit : dottedEntry (3 : ℤ) 5 (connected 1 0 0 0) ∅ ∅ = 0 ∧
    dottedEntry (3 : ℤ) 5 (connected 1 0 0 0) {(0 : Fin 1)} ∅ = 1 := by
  decide

/-- Value. The cylinder with a handle multiplies by `2X - 3`: it takes `1` to `2X - 3` and `X` to
`2X² - 3X = 3X + 10`. -/
theorem entry_handle :
    (dottedEntry (3 : ℤ) 5 (connected 1 1 1 0) ∅ ∅ = -3 ∧
      dottedEntry (3 : ℤ) 5 (connected 1 1 1 0) ∅ {(0 : Fin 1)} = 2) ∧
    dottedEntry (3 : ℤ) 5 (connected 1 1 1 0) {(0 : Fin 1)} ∅ = 10 ∧
      dottedEntry (3 : ℤ) 5 (connected 1 1 1 0) {(0 : Fin 1)} {(0 : Fin 1)} = 3 := by
  decide

/-- Value. The spheres with no, one, two and three dots are `0`, `1`, `3` and `3² + 5`, and the
torus is `2`, the rank of the algebra. -/
theorem entry_closed :
    dottedEntry (3 : ℤ) 5 (closedSurface 0 0) ∅ ∅ = 0 ∧
    dottedEntry (3 : ℤ) 5 (closedSurface 0 1) ∅ ∅ = 1 ∧
    dottedEntry (3 : ℤ) 5 (closedSurface 0 2) ∅ ∅ = 3 ∧
    dottedEntry (3 : ℤ) 5 (closedSurface 0 3) ∅ ∅ = 14 ∧
    dottedEntry (3 : ℤ) 5 (closedSurface 1 0) ∅ ∅ = 2 := by
  decide

/-- Non-example. The pair of pants with one incoming circle does not take `1` to
`1 ⊗ X + X ⊗ 1` alone: the coefficient of `1 ⊗ 1` is `-3`. -/
theorem entry_split_one : dottedEntry (3 : ℤ) 5 (connected 1 2 0 0) ∅ ∅ = -3 := by
  decide

/-! ### The structure constants of the algebra -/

variable {R : Type u} [CommRing R] (h t : R)

/-- The matrix entries of a connected surface with boundary. -/
theorem dottedEntry_connected {a b : ℕ} (hab : a + b ≠ 0) (g d : ℕ)
    (S : Finset (Smoothing.circles a).Loop) (S' : Finset (Smoothing.circles b).Loop) :
    dottedEntry h t (connected a b g d) S S' = componentValue h t g (d + S.card) S'ᶜ.card := by
  have hcls : ∀ x, (connected a b g d).toCobordism.cls x = univ := fun x =>
    filter_true_of_mem fun _ _ => trivial
  have hne : (univ : Finset (Port (Smoothing.circles a) (Smoothing.circles b))).Nonempty := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨Sum.inr (Sum.inr (⟨0, by omega⟩ : Fin b)), mem_univ _⟩
    · exact ⟨Sum.inr (Sum.inl (⟨0, ha⟩ : Fin a)), mem_univ _⟩
  have himg : univ.image (connected a b g d).toCobordism.cls = {univ} := by
    rw [image_congr fun x _ => hcls x]
    exact image_const hne _
  rw [dottedEntry, himg, prod_singleton]
  change componentValue h t (univ.sup fun _ => g) ((univ.sup fun _ => d) + _) _ *
    (Multiset.map _ 0).prod = _
  rw [sup_const hne, sup_const hne, Multiset.map_zero, Multiset.prod_zero, mul_one,
    filter_true_of_mem fun _ _ => mem_univ _, filter_true_of_mem fun _ _ => mem_univ _]

/-- Value. The pair of pants with one outgoing circle is the product of the algebra. -/
theorem entry_mul (a b c : Bool) :
    dottedEntry h t (connected 2 1 0 0) {i : Fin 2 | (if i = 0 then a else b) = true}
      {_i : Fin 1 | c = true} = rankTwoMulCoeff h t a b c := by
  refine (dottedEntry_connected h t (by decide) 0 0 _ _).trans ?_
  have h1 : #{i : Fin 2 | (if i = 0 then a else b) = true} = a.toNat + b.toNat := by
    revert a b
    decide
  have h2 : #({_i : Fin 1 | c = true} : Finset (Fin 1))ᶜ = (!c).toNat := by
    revert c
    decide
  refine (congrArg₂ (componentValue h t 0) ((Nat.zero_add _).trans h1) h2).trans ?_
  cases a <;> cases b <;> cases c <;>
    simp [rankTwoMulCoeff, componentValue, rankTwoCounit, pow_two, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.algebraMap_re]

/-- Value. The pair of pants with one incoming circle is the coproduct of the algebra. -/
theorem entry_comul (a b c : Bool) :
    dottedEntry h t (connected 1 2 0 0) {_i : Fin 1 | a = true}
      {i : Fin 2 | (if i = 0 then b else c) = true} = rankTwoComulCoeff h t a b c := by
  refine (dottedEntry_connected h t (by decide) 0 0 _ _).trans ?_
  have h1 : #{_i : Fin 1 | a = true} = a.toNat := by
    revert a
    decide
  have h2 : #({i : Fin 2 | (if i = 0 then b else c) = true} : Finset (Fin 2))ᶜ =
      (!b).toNat + (!c).toNat := by
    revert b c
    decide
  refine (congrArg₂ (componentValue h t 0) ((Nat.zero_add _).trans h1) h2).trans ?_
  cases a <;> cases b <;> cases c <;>
    simp [rankTwoComulCoeff, componentValue, rankTwoCounit, pow_two,
      QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.algebraMap_re]

/-! ### Laws -/

/-- Property. The matrix of a composite is the product of the matrices, for any two dotted
cobordisms. -/
theorem entry_comp {O O' O'' : Smoothing 0} (C : DottedCobordism O O')
    (C' : DottedCobordism O' O'') (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    dottedEntry h t (C.comp C') S S'' =
      ∑ S' : Finset O'.Loop, dottedEntry h t C S S' * dottedEntry h t C' S' S'' :=
  dottedEntry_comp h t C C' S S''

/-- Property. The product cobordism on any collection of circles has the identity matrix. -/
theorem entry_id (O : Smoothing 0) (S S' : Finset O.Loop) :
    dottedEntry h t (DottedCobordism.id O) S S' = if S = S' then 1 else 0 :=
  dottedEntry_id h t O S S'

/-- Property. A tube anywhere in a surface is the sum of the two pairs of disks one of which carries
a dot, minus `h` times the pair of disks without dots. -/
theorem entry_neck {O O' : Smoothing 0} (D : DottedCobordism (O.addLoops 2) O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dottedEntry h t ((DottedCobordism.neck O).comp D) S S' =
      dottedEntry h t ((DottedCobordism.caps O ![1, 0]).comp D) S S' +
        dottedEntry h t ((DottedCobordism.caps O ![0, 1]).comp D) S S' -
        h * dottedEntry h t ((DottedCobordism.caps O ![0, 0]).comp D) S S' :=
  dottedEntry_neck_comp h t D S S'

/-- Property. For `h = t = 0` a cobordism without dots has the matrix of Khovanov's field theory. -/
theorem entry_ofCobordism {O O' : Smoothing 0} (C : Cobordism O O') (S : Finset O.Loop)
    (S' : Finset O'.Loop) :
    dottedEntry (0 : ℤ) 0 (DottedCobordism.ofCobordism C) S S' = C.khovanovEntry S S' :=
  dottedEntry_ofCobordism C S S'

end DottedEntrySanity

end Published3
