import Canon.Lemmas.Links3.Surface.BoundingPairMap
import Canon.Published3.Surface.BoundingPairMap
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic

/-!
# Tests of the bounding pair maps

The standard bounding pair map conjugates the handles between the two curves and multiplies `a_h` by
their word.  It is the quotient of two commuting Dehn twists about homologous curves, lies in the
Torelli group, and is not trivial, while the two twists act on the homology.
-/

namespace Published3.BoundingPairMapSanity

open commutatorElement
open FreeGroup (of)
open BoundaryAut

variable {g : ℕ}

/-- The twist about `b_h` fixes the other curve of the pair. -/
theorem curveTwist_self_pairLoop (p h : Fin g) :
    (curveTwist h h).1 (pairLoop p h) = pairLoop p h := by
  have h1 : (curveTwist h h).1 (handleWord g p h) = handleWord g p h :=
    map_handleWord (curveTwist h h).1.toMonoidHom (MonoidHom.id _) fun i _ h1 s => by
      have h2 : (i, s) ≠ (h, 0) := fun h3 => h1.ne (congrArg (fun y => y.1.val) h3)
      simpa [h2] using curveTwist_self h (i, s)
  simp [pairLoop, h1, curveTwist_self]

/-- The twists about the two curves of a bounding pair commute. -/
theorem commute_curveTwist (p h : Fin g) : Commute (curveTwist p h) (curveTwist h h) := by
  have key (x) : (curveTwist p h).1 ((curveTwist h h).1 (of x)) =
      (curveTwist h h).1 ((curveTwist p h).1 (of x)) := by
    by_cases h3 : x = (h, 0)
    · subst h3
      simp [curveTwist_self, curveTwist_self_pairLoop, curveTwist_of, mul_assoc]
    · rw [curveTwist_self, if_neg h3, curveTwist_of, if_neg h3]
      split_ifs <;> simp [curveTwist_self, curveTwist_self_pairLoop, h3]
  refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (?_ :
    (curveTwist p h).1.toMonoidHom.comp (curveTwist h h).1.toMonoidHom =
      (curveTwist h h).1.toMonoidHom.comp (curveTwist p h).1.toMonoidHom) x)
  exact FreeGroup.ext_hom _ _ key

/-- The values of the standard bounding pair map. -/
theorem boundingPairMap_one (p h : Fin g) (x : Fin g × Fin 2) :
    (boundingPairMap 1 p h).1 (of x) =
      if p ≤ x.1 ∧ x.1 < h then pairLoop p h * of x * (pairLoop p h)⁻¹
      else if x = (h, 0) then handleWord g p h * of x else of x :=
  boundingPairMap_one_of p h x

/-- The two curves are homologous. -/
theorem abelianization_pairLoop (p h : Fin g) :
    Abelianization.of (pairLoop p h) = Abelianization.of (of (h, 1)) := by
  rw [pairLoop, map_mul, abelianization_handleWord, one_mul, map_mul, map_mul, map_inv, mul_comm,
    inv_mul_cancel_left]

/-- Bounding pair maps lie in the Torelli group. -/
theorem mem_torelli (φ : BoundaryAut g) (p h : Fin g) : (boundingPairMap φ p h).1 ∈ torelli g :=
  boundingPairMap_mem_torelli φ p h

/-- A homomorphism that only sees the handle `p`. -/
private theorem lift_handleWord_of_lt {G : Type*} [Group G] {p h : Fin g} (hp : p < h) (u v : G) :
    FreeGroup.lift (fun x => if x = (p, 0) then u else if x = (p, 1) then v else 1)
      (handleWord g p h) = ⁅u, v⁆ := by
  rw [← handleWord_mul (Nat.le_succ p) hp, map_mul, handleWord_succ, map_commutatorElement,
    map_handleWord _ 1 fun i h1 _ s => ?_]
  · simp
  · have h2 : i ≠ p := fun h3 => (h3 ▸ h1 : p.val + 1 ≤ p.val).not_gt (Nat.lt_succ_self _)
    simp [h2]

/-- A Dehn twist about a single curve of the pair is not in the Torelli group. -/
theorem curveTwist_notMem_torelli (p h : Fin g) : (curveTwist p h).1 ∉ torelli g := by
  intro h1
  have h2 := h1.2 (of (h, 0))
  rw [curveTwist_of, if_neg fun h3 => h3.2.false, if_pos rfl, map_mul, abelianization_pairLoop,
    mul_eq_right] at h2
  have h3 := congrArg
    (Abelianization.lift (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ))) h2
  simp at h3

/-- The bounding pair map is trivial only if no handle lies between the curves. -/
theorem boundingPairMap_eq_one_iff (φ : BoundaryAut g) (p h : Fin g) :
    boundingPairMap φ p h = 1 ↔ h ≤ p := by
  have h0 : boundingPairMap φ p h = 1 ↔ boundingPairMap 1 p h = 1 := by
    simp [boundingPairMap, conj_eq_one_iff]
  rw [h0]
  constructor
  · intro h1
    by_contra! h2
    have h3 := boundingPairMap_one p h (h, 0)
    rw [h1, if_neg fun h4 => h4.2.false, if_pos rfl] at h3
    have h4 := lift_handleWord_of_lt h2 (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    rw [right_eq_mul.1 h3, map_one] at h4
    revert h4
    decide
  · intro h1
    refine Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun (FreeGroup.ext_hom
      (boundingPairMap 1 p h).1.toMonoidHom (MonoidHom.id _) fun x => ?_) x)
    refine (boundingPairMap_one p h x).trans ?_
    rw [if_neg fun h2 => (h1.trans h2.1).not_gt h2.2, handleWord_of_le h1, one_mul]
    split_ifs with h2
    exacts [h2 ▸ rfl, rfl]

end Published3.BoundingPairMapSanity
