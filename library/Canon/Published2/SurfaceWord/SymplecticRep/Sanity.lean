import Canon.Lemmas.Links2.SurfaceWord.BoundaryAut
import Canon.Lemmas.Links2.SurfaceWord.SymplecticRep
import Canon.Published2.HumphriesHomology.Sanity
import Canon.Published2.SurfaceWord.SymplecticRep

/-!
# Tests for the symplectic representation

A Dehn twist about one of Humphries' curves acts by the transvection along the class of the curve,
and a twist about a separating curve acts trivially. With other names for the generators of the
fundamental group the representation is `Published3.BoundaryAut.toSp`.
-/

namespace Published2.SymplecticRepSanity

open FreeGroup (of map)
open HumphriesHomology.Sanity (intersectionForm_isAlt intersectionForm_apply)
open SurfaceWord
open Matrix Published2.SurfaceGroup

variable {g : ℕ}

/-- The class of a word in first homology. -/
private abbrev cls : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative (Fin g ⊕ Fin g → ℤ) :=
  (homologyClass ℤ g).comp (PresentedGroup.mk _)

private theorem cls_of (x : Fin g ⊕ Fin g) :
    (cls (of x) : Multiplicative (Fin g ⊕ Fin g → ℤ)).toAdd = Pi.single x 1 :=
  homologyClass_of ℤ x

/-- Property. A twist about a separating curve acts trivially. -/
theorem boundingTwist_eq_one {p k : ℕ} (h : p + k ≤ g) : symplecticRep g (boundingTwist h) = 1 :=
  symplecticRep_boundingTwist h

private theorem twist_apply (c x : Fin g ⊕ Fin g → ℤ) :
    (HumphriesHomology.twist (intersectionForm_isAlt g) c).toLinearMap x =
      x + (∑ i, (x (.inl i) * c (.inr i) - x (.inr i) * c (.inl i))) • c := by
  rw [← intersectionForm_apply]
  rfl

/-- A mapping class acts by a transvection if it does so on the classes of the generators. -/
private theorem mulVec_eq_twist {φ : stabilizer g} {c : Fin g ⊕ Fin g → ℤ}
    (ha : ∀ i, (cls (φ.1 (a i))).toAdd = Pi.single (.inl i) 1 + c (.inr i) • c)
    (hb : ∀ i, (cls (φ.1 (b i))).toAdd = Pi.single (.inr i) 1 - c (.inl i) • c)
    (v : Fin g ⊕ Fin g → ℤ) :
    (symplecticRep g φ).1 *ᵥ v = HumphriesHomology.twist (intersectionForm_isAlt g) c v := by
  have h : (symplecticRep g φ).1.mulVecLin =
      (HumphriesHomology.twist (intersectionForm_isAlt g) c).toLinearMap := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
    refine (symplecticRep_single φ x).trans (Eq.trans ?_ (twist_apply c (Pi.single x 1)).symm)
    rcases x with i | i
    · exact (ha i).trans (by simp [Pi.single_apply])
    · exact (hb i).trans (by simp [Pi.single_apply, sub_eq_add_neg])
  exact DFunLike.congr_fun h v

/-- Property. The twist about `a i` is the transvection along the class of `a i`. -/
theorem symplecticRep_twistA (i : Fin g) (v : Fin g ⊕ Fin g → ℤ) :
    (symplecticRep g (twistA i)).1 *ᵥ v =
      HumphriesHomology.twist (intersectionForm_isAlt g) (Pi.single (.inl i) 1) v := by
  refine mulVec_eq_twist (fun k => ?_) (fun k => ?_) v
  · rw [twistA_a, cls_of]
    simp
  · rw [twistA_b]
    by_cases h : k = i
    · subst h
      rw [if_pos rfl, map_mul, map_inv, toAdd_mul, toAdd_inv, cls_of, cls_of]
      simp [sub_eq_add_neg]
    · rw [if_neg h, cls_of]
      simp [h]

/-- Property. The twist about `b i` is the transvection along the class of `b i`. -/
theorem symplecticRep_twist (i : Fin g) (v : Fin g ⊕ Fin g → ℤ) :
    (symplecticRep g (twist i)).1 *ᵥ v =
      HumphriesHomology.twist (intersectionForm_isAlt g) (Pi.single (.inr i) 1) v := by
  refine mulVec_eq_twist (fun k => ?_) (fun k => ?_) v
  · rw [twist_a]
    by_cases h : k = i
    · subst h
      rw [if_pos rfl, map_mul, toAdd_mul, cls_of, cls_of]
      simp
    · rw [if_neg h, cls_of]
      simp [h]
  · rw [twist_b, cls_of]
    simp

/-- Property. The twist about the curve that joins the handles `i` and `j = i + 1` is the
transvection along the class of this curve, which is the difference of those of `a j` and `a i`. -/
theorem symplecticRep_twistC {i j : Fin g} (h : i.1 + 2 ≤ g) (hj : j.1 = i.1 + 1)
    (v : Fin g ⊕ Fin g → ℤ) :
    (symplecticRep g (twistC h)).1 *ᵥ v =
      HumphriesHomology.twist (intersectionForm_isAlt g)
        (Pi.single (.inl j) 1 - Pi.single (.inl i) 1) v := by
  have hij : i ≠ j := fun e => by rw [e] at hj; omega
  have hc : (cls (joiningCurve i j)).toAdd = Pi.single (.inl j) 1 - Pi.single (.inl i) 1 := by
    rw [joiningCurve]
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, cls_of]
    abel
  refine mulVec_eq_twist (fun l => ?_) (fun l => ?_) v
  · by_cases hl : l = i
    · subst hl
      rw [twistC_fst_a, cls_of]
      simp
    by_cases hl' : l = j
    · subst hl'
      rw [twistC_snd_a h hj, map_mul cls, map_mul cls, map_inv cls, mul_inv_cancel_comm, cls_of]
      simp
    rw [(twistC_of_ne h hj hl hl').1, cls_of]
    simp
  · by_cases hl : l = i
    · subst hl
      rw [twistC_fst_b h hj, map_mul, toAdd_mul, hc, cls_of]
      simp [hij]
      abel
    by_cases hl' : l = j
    · subst hl'
      rw [twistC_snd_b h hj, map_mul, map_inv, toAdd_mul, toAdd_inv, hc, cls_of]
      simp [hl]
      abel
    rw [(twistC_of_ne h hj hl hl').2, cls_of]
    simp [hl, hl']

/-- Neighbour. With the names of the generators in `Published3.BoundaryAut` the representation is
`Published3.BoundaryAut.toSp`. -/
theorem toSp_toBoundaryAut (φ : stabilizer g) :
    Published3.BoundaryAut.toSp g (toBoundaryAut g φ) = symplecticRep g φ := by
  have h : Published3.BoundaryAut.exponents.comp (map Published3.BoundaryAut.letter) =
      cls (g := g) := by
    refine FreeGroup.ext_hom _ _ fun x => Eq.trans ?_ (homologyClass_of ℤ x).symm
    simp only [Published3.BoundaryAut.exponents, MonoidHom.comp_apply, FreeGroup.map.of,
      FreeGroup.lift_apply_of, Published3.BoundaryAut.letter_injective.eq_iff]
    exact congrArg Multiplicative.ofAdd (funext fun y => (Pi.single_apply x 1 y).symm)
  refine Subtype.ext (Matrix.ext_of_mulVec_single fun x => ?_)
  refine Eq.trans ?_ (symplecticRep_single φ x).symm
  refine (mulVec_single_one _ x).trans (congrArg Multiplicative.toAdd ?_)
  refine Eq.trans (congrArg Published3.BoundaryAut.exponents ?_) (DFunLike.congr_fun h (φ.1 (of x)))
  rw [← FreeGroup.map.of (f := Published3.BoundaryAut.letter)]
  exact toBoundaryAut_map φ (of x)

end Published2.SymplecticRepSanity
