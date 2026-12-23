/-
The comparison map from the algebras of Birman, Murakami and Wenzl to the algebras of the planar
algebra BMW of V. F. R. Jones, Planar algebras I, Example 2.4.
-/
import Canon.Lemmas.BMWPlanar.RelationsAlone

/-!
# The comparison map from the Birman–Murakami–Wenzl algebras to the planar algebra BMW

The planar algebra BMW is presented by two labels `R` and `Q` and the relations (i) to (v) of the
source.  Its algebra on `n` strings contains, for every pair of neighbouring strings, the
crossing on these strings (the box `R` or `Q`, whichever the shading there asks for) and the
tangle that joins their two upper end points and their two lower end points.  These elements
satisfy the defining relations of the Birman–Murakami–Wenzl algebra with the same parameters,
so the presentation of that algebra gives an algebra map to the algebra of the planar algebra:
the comparison map.

## Main definitions

* `PlanarAlgebraB.BMW.comparison a x n`: the comparison map on `n` strings.
-/

namespace PlanarAlgebraB

namespace BMW

open BMWAlgebraB

section relations

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- In the algebra on `n` strings presented by the relations (i) to (v) of BMW alone, the
crossings, their inverses and the cups above caps satisfy the relations of Birman and Wenzl.
On at least one string the value of a closed string follows from (i) to (v); on no string there
is no crossing. -/
theorem isFamily_crossing_relations (n : ℕ) :
    IsFamily a (x : K) (delta a x) (n - 1) (crossing (relations a (x : K)) n)
      (crossingInv (relations a (x : K)) n) (cupCapAt (relations a (x : K)) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> intros <;> omega
  · obtain ⟨f, hf⟩ := Presented.exists_algEquiv_of_relationSpan_eq
      (relationSpan_relationsWithLoop (a := a) (x := x) hn)
    have hw : ∀ w : List (Slice Label),
        f (Presented.ofWord K (relationsWithLoop a x) n w) =
          Presented.ofWord K (relations a (x : K)) n w := by
      intro w
      unfold Presented.ofWord
      split_ifs with h
      · exact hf _
      · exact map_zero _
    exact (isFamily_crossing a x n).of_algHom f.toAlgHom (fun i _ => hw _) (fun i _ => hw _)
      fun i _ => hw _

/-- The class of the box that the shading asks for on the strings `i`, `i + 1` is the crossing
there. -/
theorem mk_place_eq_crossing {n i : ℕ} (hi : i + 2 ≤ n) :
    Presented.mk K (relations a (x : K)) n (MonoidAlgebra.of K _
      (place (if i % 2 = 0 then Label.R else Label.Q) n i)) = crossing (relations a (x : K)) n i :=
  (ofWord_placeWord_eq_mk_place _ _ hi).symm

/-- The class of the other box on the strings `i`, `i + 1` is the inverse crossing there. -/
theorem mk_place_eq_crossingInv {n i : ℕ} (hi : i + 2 ≤ n) :
    Presented.mk K (relations a (x : K)) n (MonoidAlgebra.of K _
        (place (if i % 2 = 0 then Label.Q else Label.R) n i)) =
      crossingInv (relations a (x : K)) n i :=
  (ofWord_placeWord_eq_mk_place _ _ hi).symm

/-- The cup above the cap on two neighbouring strings among `n` strings is a tangle. -/
theorem valid_cup_cap {n : ℕ} (i : Fin (n - 1)) :
    Valid false n ([Slice.cup i, Slice.cap i] : List (Slice Label)) n :=
  Letter.Fits.valid (l := Letter.e i) (by show (i : ℕ) + 2 ≤ n; have := i.isLt; omega)

/-- The class of the cup above the cap on the strings `i`, `i + 1`. -/
theorem mk_cup_cap_eq_cupCapAt {n : ℕ} (i : Fin (n - 1)) :
    Presented.mk K (relations a (x : K)) n (MonoidAlgebra.of K _
        (TangleB.ofWord [Slice.cup i, Slice.cap i] (valid_cup_cap i))) =
      cupCapAt (relations a (x : K)) n i :=
  (Presented.ofWord_of_valid (valid_cup_cap i)).symm

end relations

variable (a x : ℂˣ) (n : ℕ)

/-- The crossing on the strings `i`, `i + 1` of the algebra on `n` strings of the planar algebra
BMW, as a unit: the class of `R` placed there when `i` is even and of `Q` placed there when `i`
is odd, whose inverse is the class of the other label placed there. -/
noncomputable def crossingUnit (i : Fin (n - 1)) : (Presented ℂ (relations a (x : ℂ)) n)ˣ where
  val := Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
    (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i))
  inv := Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
    (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i))
  val_inv := by
    have hi : (i : ℕ) + 2 ≤ n := by have := i.isLt; omega
    rw [mk_place_eq_crossing a x hi, mk_place_eq_crossingInv a x hi]
    exact (isFamily_crossing_relations a x n).g_mul_h i i.isLt
  inv_val := by
    have hi : (i : ℕ) + 2 ≤ n := by have := i.isLt; omega
    rw [mk_place_eq_crossing a x hi, mk_place_eq_crossingInv a x hi]
    exact (isFamily_crossing_relations a x n).h_mul_g i i.isLt

/-- The cup above the cap on the strings `i`, `i + 1` of the algebra on `n` strings of the planar
algebra BMW: the class of the tangle that joins the upper end points of these two strings to
each other and their lower end points to each other, all other strings being straight. -/
noncomputable def cupCapClass (i : Fin (n - 1)) : Presented ℂ (relations a (x : ℂ)) n :=
  Presented.mk ℂ (relations a (x : ℂ)) n (MonoidAlgebra.of ℂ _
    (TangleB.ofWord [Slice.cup i, Slice.cap i] (valid_cup_cap i)))

variable {n}

/-- The crossing as a unit is the crossing of the family of crossings. -/
theorem val_crossingUnit (i : Fin (n - 1)) :
    (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) =
      crossing (relations a (x : ℂ)) n i :=
  mk_place_eq_crossing a x (by have := i.isLt; omega)

/-- The inverse of the crossing as a unit is the inverse crossing of the family. -/
theorem val_inv_crossingUnit (i : Fin (n - 1)) :
    (((crossingUnit a x n i)⁻¹ : (Presented ℂ (relations a (x : ℂ)) n)ˣ) :
        Presented ℂ (relations a (x : ℂ)) n) = crossingInv (relations a (x : ℂ)) n i :=
  mk_place_eq_crossingInv a x (by have := i.isLt; omega)

/-- The cup above the cap is the cup above the cap of the family of crossings. -/
theorem cupCapClass_eq (i : Fin (n - 1)) :
    cupCapClass a x n i = cupCapAt (relations a (x : ℂ)) n i :=
  mk_cup_cap_eq_cupCapAt a x i

/-- Kauffman's exchange relation for the crossings of the planar algebra BMW. -/
theorem crossingUnit_add_inv (i : Fin (n - 1)) :
    (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) +
        ((crossingUnit a x n i)⁻¹ : (Presented ℂ (relations a (x : ℂ)) n)ˣ) =
      (x : ℂ) • (1 + cupCapClass a x n i) := by
  rw [val_crossingUnit, val_inv_crossingUnit, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).skein i i.isLt

/-- The braid relation for the crossings of the planar algebra BMW. -/
theorem crossingUnit_braid (i j : Fin (n - 1)) (h : j.val = i.val + 1) :
    (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) * crossingUnit a x n j *
        crossingUnit a x n i =
      crossingUnit a x n j * crossingUnit a x n i * crossingUnit a x n j := by
  rw [val_crossingUnit, val_crossingUnit, h]
  exact (isFamily_crossing_relations a x n).braid i (by have := j.isLt; omega)

/-- Crossings of the planar algebra BMW on distant pairs of strings commute. -/
theorem crossingUnit_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) * crossingUnit a x n j =
      crossingUnit a x n j * crossingUnit a x n i := by
  rw [val_crossingUnit, val_crossingUnit]
  exact (isFamily_crossing_relations a x n).g_comm i j h j.isLt

/-- Three cups above caps on neighbouring strings. -/
theorem cupCapClass_mul_mul (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    cupCapClass a x n i * cupCapClass a x n j * cupCapClass a x n i = cupCapClass a x n i := by
  rw [cupCapClass_eq, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).e_e_e i j h i.isLt j.isLt

/-- Two crossings above a cup above the cap. -/
theorem crossingUnit_mul_mul_cupCapClass (i j : Fin (n - 1))
    (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) * crossingUnit a x n j *
        cupCapClass a x n i = cupCapClass a x n j * cupCapClass a x n i := by
  rw [val_crossingUnit, val_crossingUnit, cupCapClass_eq, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).g_g_e i j h i.isLt j.isLt

/-- A cup above the cap above two crossings. -/
theorem cupCapClass_mul_mul_crossingUnit (i j : Fin (n - 1))
    (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    cupCapClass a x n i * (crossingUnit a x n j : Presented ℂ (relations a (x : ℂ)) n) *
        crossingUnit a x n i = cupCapClass a x n i * cupCapClass a x n j := by
  rw [val_crossingUnit, val_crossingUnit, cupCapClass_eq, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).e_g_g i j h i.isLt j.isLt

/-- A crossing above the cup above the cap on the same strings untwists. -/
theorem crossingUnit_mul_cupCapClass (i : Fin (n - 1)) :
    (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) * cupCapClass a x n i =
      ((a⁻¹ : ℂˣ) : ℂ) • cupCapClass a x n i := by
  rw [val_crossingUnit, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).g_mul_e i i.isLt

/-- The cup above the cap above a crossing on the same strings untwists. -/
theorem cupCapClass_mul_crossingUnit (i : Fin (n - 1)) :
    cupCapClass a x n i * (crossingUnit a x n i : Presented ℂ (relations a (x : ℂ)) n) =
      ((a⁻¹ : ℂˣ) : ℂ) • cupCapClass a x n i := by
  rw [val_crossingUnit, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).e_mul_g i i.isLt

/-- A crossing between two cups above caps on neighbouring strings untwists. -/
theorem cupCapClass_mul_crossingUnit_mul (i j : Fin (n - 1))
    (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    cupCapClass a x n i * (crossingUnit a x n j : Presented ℂ (relations a (x : ℂ)) n) *
        cupCapClass a x n i = (a : ℂ) • cupCapClass a x n i := by
  rw [val_crossingUnit, cupCapClass_eq]
  exact (isFamily_crossing_relations a x n).e_g_e i j h i.isLt j.isLt

variable (n)

/-- The comparison map from the Birman–Murakami–Wenzl algebra on `n` strands, with parameters
the non-zero complex numbers `a` and `x`, to the algebra on `n` strings of the planar algebra
BMW with the same parameters, which is the algebra of linear combinations of labelled
`n`-tangles modulo the relations (i) to (v): the homomorphism of algebras given by the
presentation of the Birman–Murakami–Wenzl algebra that sends

* the generator `g i` to the crossing on the strings `i`, `i + 1`, that is to `R` placed there
  when `i` is even and to `Q` placed there when `i` is odd, so that the inverse of `g i` goes to
  the other label placed there, which is the inverse of the crossing;
* the generator `e i` to the tangle that joins the upper end points of the strings `i`, `i + 1`
  to each other and their lower end points to each other.

See more: standard textbooks
Convention: counted from 0, far left unshaded, so by `PlanarAlgebraB.BMW.place` the box on strings `i`, `i + 1` is `R` upright for even `i`, `Q` a quarter turn for odd `i`; `l`, `m` of BMW are `a`, `x`, with `g i * e i = a⁻¹ e i`, `g i + (g i)⁻¹ = x (1 + e i)`; at `n = 0` (not in the source) it is the scalars. -/
noncomputable def comparison :
    BMWAlgebraB ℂ a x n →ₐ[ℂ] Presented ℂ (relations a (x : ℂ)) n :=
  BMWAlgebraB.lift a x (crossingUnit a x n) (cupCapClass a x n) (crossingUnit_add_inv a x)
    (crossingUnit_braid a x) (crossingUnit_comm a x) (cupCapClass_mul_mul a x)
    (crossingUnit_mul_mul_cupCapClass a x) (cupCapClass_mul_mul_crossingUnit a x)
    (crossingUnit_mul_cupCapClass a x) (cupCapClass_mul_crossingUnit a x)
    (cupCapClass_mul_crossingUnit_mul a x)

end BMW

end PlanarAlgebraB
